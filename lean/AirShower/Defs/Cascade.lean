-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Linear cascade polytope and observatory co-design (definitions for Theorems 2.9 and 2.10)

`C` indexes the full transport columns, `M0` the reduced injection weights, `Nb` the cosmic-ray
energy bins, `Nν` the neutrino bins. `q = Ψ q₀`.
-/

@[expose] public section
noncomputable section

namespace AirShower

open Matrix

variable {C M0 Nb Nν : Type*} [Fintype C] [Fintype M0] [Fintype Nb] [Fintype Nν]

/-- Data of the multi-messenger feasibility problem of Theorem 2.9. -/
structure CascadeData (C M0 Nb Nν : Type*) where
  /-- total cosmic-ray flux operator `T_tot` -/
  Ttot : Matrix Nb C ℝ
  /-- proton flux operator `T_p` -/
  Tp : Matrix Nb C ℝ
  /-- cosmogenic neutrino flux operator `T_ν` -/
  Tnu : Matrix Nν C ℝ
  /-- cascade γ-ray energy density functional `t_γ` -/
  tgam : C → ℝ
  /-- luminosity weights `e_lum` -/
  elum : C → ℝ
  /-- evolution map `Ψ` from reduced injection weights to full column weights -/
  Psi : Matrix C M0 ℝ
  /-- observed total flux `J_obs` -/
  Jobs : Nb → ℝ
  /-- flux uncertainties `σ_J` -/
  sigJ : Nb → ℝ
  /-- proton-fraction ceilings `w_p^max` -/
  wpmax : Nb → ℝ
  /-- neutrino caps `J_ν^cap` -/
  Jcap : Nν → ℝ
  /-- γ-ray cap `ω_γ^cap` -/
  omcap : ℝ
  /-- luminosity cap `L_max` -/
  Lmax : ℝ

namespace CascadeData

variable (D : CascadeData C M0 Nb Nν)

/-- Post-evolution luminosity coefficients `e_lumᵀ Ψ`. -/
def lumCoeff : M0 → ℝ := D.elum ᵥ* D.Psi

/-- The joint feasibility set `𝓕(τ)` of eq. (2.13). -/
def feas (τ : ℝ) : Set (M0 → ℝ) :=
  {q₀ | (∀ j, 0 ≤ q₀ j) ∧
    (∀ i, |(D.Ttot *ᵥ (D.Psi *ᵥ q₀)) i - D.Jobs i| ≤ τ * D.sigJ i) ∧
    (∀ i, (D.Tp *ᵥ (D.Psi *ᵥ q₀)) i ≤ D.wpmax i * (D.Ttot *ᵥ (D.Psi *ᵥ q₀)) i) ∧
    (∀ j, (D.Tnu *ᵥ (D.Psi *ᵥ q₀)) j ≤ D.Jcap j) ∧
    D.tgam ⬝ᵥ (D.Psi *ᵥ q₀) ≤ D.omcap ∧
    D.elum ⬝ᵥ (D.Psi *ᵥ q₀) ≤ D.Lmax}

/-- Row index of the stacked linear system of `𝓕(τ)`. -/
abbrev Row (M0 Nb Nν : Type*) := M0 ⊕ Nb ⊕ Nb ⊕ Nb ⊕ Nν ⊕ Unit ⊕ Unit

open Classical in
/-- Stacked constraint matrix: `q₀ ≥ 0`, upper box, lower box, proton ceiling, neutrino caps,
γ-ray cap, luminosity cap. -/
def sysA : Matrix (Row M0 Nb Nν) M0 ℝ :=
  Matrix.of <| Sum.elim (fun j => -(Pi.single j (1 : ℝ) : M0 → ℝ)) <|
    Sum.elim (fun i => (D.Ttot * D.Psi) i) <|
    Sum.elim (fun i => -((D.Ttot * D.Psi) i)) <|
    Sum.elim (fun i => (D.Tp * D.Psi) i - D.wpmax i • (D.Ttot * D.Psi) i) <|
    Sum.elim (fun j => (D.Tnu * D.Psi) j) <|
    Sum.elim (fun _ => D.tgam ᵥ* D.Psi) (fun _ => D.elum ᵥ* D.Psi)

/-- Right-hand side at `τ = 0`. -/
def sysB0 : Row M0 Nb Nν → ℝ :=
  Sum.elim (fun _ => 0) <| Sum.elim D.Jobs <| Sum.elim (fun i => -D.Jobs i) <|
    Sum.elim (fun _ => 0) <| Sum.elim D.Jcap <| Sum.elim (fun _ => D.omcap) (fun _ => D.Lmax)

/-- Coefficient of `τ` in the right-hand side. -/
def sysBτ : Row M0 Nb Nν → ℝ :=
  Sum.elim (fun _ => 0) <| Sum.elim D.sigJ <| Sum.elim D.sigJ <|
    Sum.elim (fun _ => 0) <| Sum.elim (fun _ => 0) <| Sum.elim (fun _ => 0) (fun _ => 0)

/-- Right-hand side `b(τ) = b₀ + τ b_τ`. -/
def sysB (τ : ℝ) : Row M0 Nb Nν → ℝ := D.sysB0 + τ • D.sysBτ

/-- Feasible box tolerances. -/
def tolSet : Set ℝ := {τ | 0 ≤ τ ∧ (D.feas τ).Nonempty}

/-- Feasible set of the single linear program in the variables `(q₀, τ)` whose minimum of `τ` is
`τ_min`; each constraint is affine in `(q₀, τ)`. -/
def tauLP : Set ((M0 → ℝ) × ℝ) :=
  {z | 0 ≤ z.2 ∧ ∀ r, (D.sysA *ᵥ z.1) r - z.2 * D.sysBτ r ≤ D.sysB0 r}

/-- Luminosity fraction of a source vector above a rigidity threshold, weights `eR`. -/
def lumFrac (eR : C → ℝ) (q₀ : M0 → ℝ) : ℝ :=
  (eR ⬝ᵥ (D.Psi *ᵥ q₀)) / (D.elum ⬝ᵥ (D.Psi *ᵥ q₀))

/-- Feasible set of the Charnes–Cooper linear program in `(q̃, s)`. -/
def ccLP (τ : ℝ) : Set ((M0 → ℝ) × ℝ) :=
  {z | 0 ≤ z.2 ∧ D.sysA *ᵥ z.1 ≤ z.2 • D.sysB τ ∧ D.elum ⬝ᵥ (D.Psi *ᵥ z.1) = 1}

/-- Objective of the Charnes–Cooper linear program. -/
def ccObj (eR : C → ℝ) (z : (M0 → ℝ) × ℝ) : ℝ := eR ⬝ᵥ (D.Psi *ᵥ z.1)

end CascadeData

/-! ## Co-design (Theorem 2.10) -/

/-- Channel investments `x = (x_FD, x_Muon, x_POEMMA, x_ν)`. -/
abbrev Invest := Fin 4 → ℝ

/-- FD proton-ceiling gain `g_FD(x) = 1 - 0.45 [1 - (1 + 12 x)^(-1/2)]`. -/
def gFD (x : ℝ) : ℝ := 1 - 0.45 * (1 - (1 + 12 * x) ^ (-(1 / 2 : ℝ)))

/-- Muon proton-ceiling gain `g_Muon(x) = 1 - 0.40 [1 - (1 + 10 x)^(-1/2)]`. -/
def gMuon (x : ℝ) : ℝ := 1 - 0.40 * (1 - (1 + 10 * x) ^ (-(1 / 2 : ℝ)))

/-- Benchmark channel model of Theorem 2.10 on bins `Nb` (with representative `lgE`). -/
structure CoDesign (C M0 Nb Nν : Type*) where
  /-- the baseline problem; its `sigJ`, `wpmax`, `Jcap` are replaced by the scaled ones -/
  base : CascadeData C M0 Nb Nν
  /-- `log₁₀(E/eV)` of each bin -/
  lgE : Nb → ℝ
  /-- open-data counts `N_open` -/
  Nopen : Nb → ℝ
  /-- flux uncertainty from effective counts and systematic floor (form left general) -/
  sigOf : Nb → ℝ → ℝ → ℝ
  /-- baseline proton ceilings `w_{p,base}^max` -/
  wbase : Nb → ℝ
  /-- baseline neutrino caps `J_ν,cap(0)` -/
  Jcap0 : Nν → ℝ
  /-- fixed box tolerance `τ_fixed` -/
  τ : ℝ
  /-- rigidity weights `e_{R ≥ 10^19.3 V}` -/
  eR : C → ℝ
  /-- neutrino bins at `1 EeV` and `0.3 EeV` -/
  nu1 : Nν
  nu03 : Nν

namespace CoDesign

variable (P : CoDesign C M0 Nb Nν)

/-- Effective counts `N_eff(x)`. -/
def Neff (x : Invest) (i : Nb) : ℝ :=
  if P.lgE i < 19.65 then P.Nopen i * (1 + 2 * (x 0 + x 1)) else P.Nopen i * (1 + 25 * x 2)

/-- Systematic floor. -/
def sysFloor (x : Invest) (i : Nb) : ℝ :=
  if P.lgE i < 19.65 then 0.05 else 0.05 / Real.sqrt (1 + 1.5 * x 2)

/-- Scaled proton ceiling `w_p^max(x)`. -/
def wp (x : Invest) (i : Nb) : ℝ :=
  if 19.715 < P.lgE i then 1 else
    P.wbase i * (if 19.05 ≤ P.lgE i then gFD (x 0) else 1) *
      (if 18.65 ≤ P.lgE i ∧ P.lgE i ≤ 19.25 then gMuon (x 1) else 1)

/-- The problem at investment `x`. -/
def data (x : Invest) : CascadeData C M0 Nb Nν :=
  { P.base with
    sigJ := fun i => P.sigOf i (P.Neff x i) (P.sysFloor x i)
    wpmax := P.wp x
    Jcap := fun j => P.Jcap0 j / (1 + 18 * x 3) }

/-- `𝓕(x)`. -/
def feas (x : Invest) : Set (M0 → ℝ) := (P.data x).feas P.τ

/-- `f_19.3(x)`: largest high-rigidity luminosity fraction over `𝓕(x) \ {0}`. -/
def f193 (x : Invest) : ℝ := sSup ((P.data x).lumFrac P.eR '' (P.feas x \ {0}))

/-- Largest neutrino flux in bin `j` over `𝓕(x)`. -/
def Jmax (x : Invest) (j : Nν) : ℝ :=
  sSup ((fun q₀ => ((P.data x).Tnu *ᵥ ((P.data x).Psi *ᵥ q₀)) j) '' P.feas x)

/-- Composite cone-blindness objective `D_cone(x)` of eq. (2.14). -/
def Dcone (x : Invest) : ℝ :=
  0.50 * (P.f193 x / P.f193 0) + 0.25 * (P.Jmax x P.nu1 / P.Jmax 0 P.nu1) +
    0.25 * (P.Jmax x P.nu03 / P.Jmax 0 P.nu03)

end CoDesign

end AirShower
