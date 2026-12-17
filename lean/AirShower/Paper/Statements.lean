-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AirShower.Defs.Mixture
public import AirShower.Defs.Histogram
public import AirShower.Defs.Hybrid
public import AirShower.Defs.Cascade
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import AirShower.Proofs.Geometry
public import AirShower.Proofs.Consequences
public import AirShower.Proofs.TierHybrid
public import AirShower.Proofs.Histogram
public import AirShower.Proofs.Cascade
public import AirShower.Proofs.CoDesign
public import AirShower.Proofs.Rigidity
public import AirShower.Proofs.Hybrid
public import AirShower.Proofs.Small

/-!
# Statements: "Air-Shower Variance Breaks the Hadronic-Model Barrier in Ultra-High-Energy Cosmic Rays"

One theorem per formalized claim of Section 2, named by the paper's numbering. Species form any
finite type `ι` with a distinguished proton `p` (the paper's case is `Fin 56`, `p = 0`); `σ A` is the
`X_max` standard deviation of species `A` and `μ A` its mean, at one fixed energy and model.
Sections 3–7 (data, tables, runs, open questions) and Remarks 2.2 and 2.8 are not formalized.
-/

public section
noncomputable section

namespace AirShower

open MeasureTheory ProbabilityTheory Matrix

/-! ## Theorem 2.1 -/

/-- **Theorem 2.1** (fixed-energy additive-shift invariance). For every composition `w` and every
common shift `Δ` of all species means, the mixture variance (2.1) is unchanged. -/
theorem thm_2_1 {ι : Type*} [Fintype ι] (σ μ w : ι → ℝ) (hw : probability w) (Δ : ℝ) :
    mixVar w (fun A => μ A + Δ) (fun A => σ A ^ 2) = mixVar w μ (fun A => σ A ^ 2) :=
  common_shift μ _ hw Δ

/-! ## Theorem 2.3 -/

section Tier1

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-- **Theorem 2.3(1)**, Hessian: along any direction `d`, `V(w + t d) = V(w) + t g·d - t² (d·μ)²`;
the Hessian `H = -2 μ μᵀ` is negative semidefinite with rank at most one and `dᵀ H d = -2 (d·μ)²`. -/
theorem thm_2_3_1_hessian (σ μ w d : ι → ℝ) (t : ℝ) :
    mixVar (fun i => w i + t * d i) μ (fun A => σ A ^ 2) =
        mixVar w μ (fun A => σ A ^ 2) +
          t * ((avg d (fun A => σ A ^ 2) + avg d fun i => μ i ^ 2) - 2 * avg w μ * avg d μ) -
          t ^ 2 * avg d μ ^ 2 ∧
      (-((-2 : ℝ) • vecMulVec μ μ)).PosSemidef ∧ ((-2 : ℝ) • vecMulVec μ μ).rank ≤ 1 ∧
      ∀ d' : ι → ℝ, d' ⬝ᵥ ((-2 : ℝ) • vecMulVec μ μ) *ᵥ d' = -2 * avg d' μ ^ 2 :=
  ⟨directional_mix μ _ w d t, hessian_rank μ⟩

/-- **Theorem 2.3(1)**, concavity of `V` on the simplex. -/
theorem thm_2_3_1_concave (σ μ : ι → ℝ) :
    ConcaveOn ℝ {w | probability w} fun w => mixVar w μ (fun A => σ A ^ 2) :=
  mixture_concave μ _

/-- **Theorem 2.3(1)**, extreme-point attainment: for every proton fraction `t`, the minimum of `V`
over the slice `{w : w_p = t}` is `min_{h ≠ p} v_h(t)` (eq. 2.2), attained at the mixture of the
proton and the single heavy species `h`. -/
theorem thm_2_3_1_extreme (p : ι) (σ μ : ι → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ h, h ≠ p ∧
      IsLeast {a | ∃ w, probability w ∧ w p = t ∧ mixVar w μ (fun A => σ A ^ 2) = a}
        (pairVar t (σ p ^ 2) (σ h ^ 2) (μ p) (μ h)) ∧
      (∀ i, i ≠ p → pairVar t (σ p ^ 2) (σ h ^ 2) (μ p) (μ h) ≤
        pairVar t (σ p ^ 2) (σ i ^ 2) (μ p) (μ i)) ∧
      probability (edge p h t) ∧ edge p h t p = t ∧
      mixVar (edge p h t) μ (fun A => σ A ^ 2) = pairVar t (σ p ^ 2) (σ h ^ 2) (μ p) (μ h) := by
  obtain ⟨h, hne, hleast, hmin⟩ := attained_min μ (fun A => σ A ^ 2) p ht
  exact ⟨h, hne, hleast, hmin, edge_probability p h ht, by simp [edge, Ne.symm hne],
    edge_variance μ _ p h t⟩

/-- **Theorem 2.3(2)**, first case: if `V_obs ≥ σ_p²`, pure proton is feasible and `w_p^max = 1`. -/
theorem thm_2_3_2_pure (p : ι) (σ μ : ι → ℝ) {Vobs : ℝ} (h : σ p ^ 2 ≤ Vobs) :
    IsGreatest (fractions p μ (fun A => σ A ^ 2) Vobs) 1 :=
  pure_available μ _ h

/-- **Theorem 2.3(2)**, second case: if `V_obs < min_A σ_A²`, no composition is feasible. -/
theorem thm_2_3_2_empty (p : ι) (σ μ : ι → ℝ) {Vobs : ℝ} (h : ∀ A, Vobs < σ A ^ 2) :
    {w : ι → ℝ | probability w ∧ mixVar w μ (fun A => σ A ^ 2) ≤ Vobs} = ∅ := by
  have hfr := none_available μ (fun A => σ A ^ 2) p h
  refine Set.eq_empty_iff_forall_notMem.mpr fun w hw => ?_
  have : w p ∈ fractions p μ (fun A => σ A ^ 2) Vobs := ⟨w, hw.1, rfl, hw.2⟩
  rw [hfr] at this
  exact this

/-- **Theorem 2.3(2)**, third case: if `σ_h² ≤ V_obs < σ_p²`, the feasible proton fractions of the
pair `(p, h)` form `[0, w*_h]` with the rationalized endpoint (2.3), and `w*_h ∈ [0, 1)`. -/
theorem thm_2_3_2_interval (p h : ι) (σ μ : ι → ℝ) {Vobs : ℝ} (hh : σ h ^ 2 ≤ Vobs)
    (hp : Vobs < σ p ^ 2) :
    {t ∈ Set.Icc (0 : ℝ) 1 | pairVar t (σ p ^ 2) (σ h ^ 2) (μ p) (μ h) ≤ Vobs} =
        Set.Icc 0 (endpoint (σ p ^ 2) (σ h ^ 2) (μ p) (μ h) Vobs) ∧
      endpoint (σ p ^ 2) (σ h ^ 2) (μ p) (μ h) Vobs ∈ Set.Ico 0 1 := by
  obtain ⟨hmem, -, hiff⟩ := edge_interval (x := μ p) (y := μ h) hh hp
  refine ⟨?_, hmem⟩
  ext t
  simp only [Set.mem_setOf_eq, Set.mem_Icc]
  constructor
  · rintro ⟨⟨h0, h1⟩, hv⟩
    exact ⟨h0, (hiff t h1).mp hv⟩
  · rintro ⟨h0, he⟩
    have h1 : t ≤ 1 := he.trans hmem.2.le
    exact ⟨⟨h0, h1⟩, (hiff t h1).mpr he⟩

/-- **Theorem 2.3(2)**, continuity of the rationalized endpoint at zero mean gap: as a function of
`Δμ`, `w*` is continuous at `Δμ = 0`, where it equals `(V_obs - σ_h²)/(σ_p² - σ_h²)`. -/
theorem thm_2_3_2_continuous {sp sh Vobs : ℝ} (hlt : sh ^ 2 < sp ^ 2) :
    ContinuousAt (fun x => 2 * (Vobs - sh ^ 2) /
        (sp ^ 2 - sh ^ 2 + x ^ 2 + √((sp ^ 2 - sh ^ 2 + x ^ 2) ^ 2 - 4 * x ^ 2 * (Vobs - sh ^ 2)))) 0 ∧
      2 * (Vobs - sh ^ 2) / (sp ^ 2 - sh ^ 2 + 0 ^ 2 +
          √((sp ^ 2 - sh ^ 2 + 0 ^ 2) ^ 2 - 4 * 0 ^ 2 * (Vobs - sh ^ 2))) =
        (Vobs - sh ^ 2) / (sp ^ 2 - sh ^ 2) :=
  endpoint_at_zero hlt

/-- **Theorem 2.3(2)**, the multi-model ceiling: when `V_obs < σ_{m,p}²` for every model and some
heavy species of some model has `σ_{m,h}² ≤ V_obs`, the largest feasible proton fraction over all
models is attained and equals `max_{m,h} w*_{m,h}` over the feasible pairs. -/
theorem thm_2_3_2_max {M : Type*} [Fintype M] (p : ι) (σ μ : M → ι → ℝ) {Vobs : ℝ}
    (hp : ∀ m, Vobs < σ m p ^ 2) (hex : ∃ m h, h ≠ p ∧ σ m h ^ 2 ≤ Vobs) :
    ∃ m h, h ≠ p ∧ σ m h ^ 2 ≤ Vobs ∧
      IsGreatest {t | ∃ k, t ∈ fractions p (μ k) (fun A => σ k A ^ 2) Vobs}
        (endpoint (σ m p ^ 2) (σ m h ^ 2) (μ m p) (μ m h) Vobs) ∧
      ∀ k j, j ≠ p → σ k j ^ 2 ≤ Vobs →
        endpoint (σ k p ^ 2) (σ k j ^ 2) (μ k p) (μ k j) Vobs ≤
          endpoint (σ m p ^ 2) (σ m h ^ 2) (μ m p) (μ m h) Vobs :=
  exact_max μ (fun m A => σ m A ^ 2) p Vobs hp hex

/-- **Theorem 2.3(3a)**, width stretch `σ ↦ (1+ε)σ`, `|ε| ≤ δ < 1`: the feasible proton fractions
shrink as `ε` grows, so the largest ceiling is at `ε = -δ`; and with `σ_{m,1} ≥ 0` the pure-proton
orthant distance `T²_var` is smallest at `ε = -δ`. -/
theorem thm_2_3_3a {κ : Type*} [Fintype κ] (p : ι) (σ μ : ι → ℝ) (Vobs : ℝ) {δ ε : ℝ}
    (hε : |ε| ≤ δ) (hδ : δ < 1)
    (Q : Matrix κ κ ℝ) (hQ : Q.PosSemidef) (s obs : κ → ℝ) (hs : ∀ b, 0 ≤ s b) :
    AntitoneOn (fun e => fractions p μ (fun i => ((1 + e) * σ i) ^ 2) Vobs) (Set.Ioi (-1)) ∧
      fractions p μ (fun i => ((1 + ε) * σ i) ^ 2) Vobs ⊆
        fractions p μ (fun i => ((1 + -δ) * σ i) ^ 2) Vobs ∧
      orthantDistSq Q s obs (-δ) ≤ orthantDistSq Q s obs ε :=
  ⟨width_antitone p μ σ Vobs, stretch μ σ p Vobs δ ε hε hδ, orthant_distance Q hQ s obs hs hε⟩

/-- **Theorem 2.3(3b)**, mass-width family `σ_A²(β) = σ_Fe² + (σ_p² - σ_Fe²)(1 - ln A/ln 56)^β` with
masses `1 ≤ A ≤ 56` and `0 ≤ σ_Fe ≤ σ_p`: every `σ_A²(β)` is non-increasing in `β > 0`, so `v_h` is
smallest and the feasible proton fractions largest at the upper endpoint `β_max`. -/
theorem thm_2_3_3b (p h : ι) (μ A : ι → ℝ) (hA : ∀ i, A i ∈ Set.Icc 1 56) {sp sf β βmax : ℝ}
    (hf : 0 ≤ sf) (hfp : sf ≤ sp) (hβ : 0 < β) (hβmax : β ≤ βmax) (Vobs : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∀ i, massVar (sp ^ 2) (sf ^ 2) βmax (A i) ≤ massVar (sp ^ 2) (sf ^ 2) β (A i)) ∧
      pairVar t (massVar (sp ^ 2) (sf ^ 2) βmax (A p)) (massVar (sp ^ 2) (sf ^ 2) βmax (A h)) (μ p) (μ h)
        ≤ pairVar t (massVar (sp ^ 2) (sf ^ 2) β (A p)) (massVar (sp ^ 2) (sf ^ 2) β (A h)) (μ p) (μ h) ∧
      fractions p μ (fun i => massVar (sp ^ 2) (sf ^ 2) β (A i)) Vobs ⊆
        fractions p μ (fun i => massVar (sp ^ 2) (sf ^ 2) βmax (A i)) Vobs :=
  mass_family p h μ A hA hf hfp hβ hβmax Vobs ht

end Tier1

/-! ## Theorem 2.4 -/

section Tier23

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-- **Theorem 2.4(1)**, the Tier-2 floor: for arbitrary means `μ`,
`V(w) ≥ w_p σ_p² + (1 - w_p) σ_min²`. -/
theorem thm_2_4_1_floor (p : ι) (σ μ w : ι → ℝ) (hσ : ∀ A, 0 ≤ σ A) (hw : probability w) :
    w p * σ p ^ 2 + (1 - w p) * sigmaMin p σ ^ 2 ≤ mixVar w μ (fun A => σ A ^ 2) :=
  thm_2_4_1_floor_proved p σ μ w hσ hw

/-- **Theorem 2.4(1)**, the Tier-2 ceiling: if `σ_p² > σ_min²`, every feasible proton fraction for any
means is at most `min(1, (V_obs - σ_min²)/(σ_p² - σ_min²))` (2.7). -/
theorem thm_2_4_1_ceiling (p : ι) (σ : ι → ℝ) (hσ : ∀ A, 0 ≤ σ A) {Vobs : ℝ}
    (hgap : sigmaMin p σ ^ 2 < σ p ^ 2) (μ : ι → ℝ) {t : ℝ}
    (ht : t ∈ fractions p μ (fun A => σ A ^ 2) Vobs) :
    t ≤ min 1 ((Vobs - sigmaMin p σ ^ 2) / (σ p ^ 2 - sigmaMin p σ ^ 2)) :=
  thm_2_4_1_ceiling_proved p σ hσ hgap μ ht

/-- **Theorem 2.4(1)**, equal widths: if `σ_p² = σ_min² ≤ V_obs`, every `w_p ∈ [0,1]` is feasible for
some mean-depth vector (the sup over `μ` defining `w_p^max(∀μ)`). -/
theorem thm_2_4_1_equal (p : ι) (σ : ι → ℝ) (hσ : ∀ A, 0 ≤ σ A) {Vobs : ℝ}
    (heq : σ p ^ 2 = sigmaMin p σ ^ 2) (hV : sigmaMin p σ ^ 2 ≤ Vobs) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ μ : ι → ℝ, t ∈ fractions p μ (fun A => σ A ^ 2) Vobs :=
  thm_2_4_1_equal_proved p σ hσ heq hV ht

/-- **Theorem 2.4(1)**, empty case: if `V_obs < min(σ_p², σ_min²)`, no proton fraction is feasible
for any means. -/
theorem thm_2_4_1_empty (p : ι) (σ : ι → ℝ) (hσ : ∀ A, 0 ≤ σ A) {Vobs : ℝ}
    (hV : Vobs < min (σ p ^ 2) (sigmaMin p σ ^ 2)) (μ : ι → ℝ) :
    fractions p μ (fun A => σ A ^ 2) Vobs = ∅ :=
  thm_2_4_1_empty_proved p σ hσ hV μ

/-- **Theorem 2.4(1)**, narrow proton: if `σ_p < σ_min` and `σ_p² ≤ V_obs < σ_min²`, pure proton stays
feasible for any means. -/
theorem thm_2_4_1_proton (p : ι) (σ : ι → ℝ) (hσ : ∀ A, 0 ≤ σ A) {Vobs : ℝ}
    (hlt : σ p < sigmaMin p σ) (hV : σ p ^ 2 ≤ Vobs) (hV' : Vobs < sigmaMin p σ ^ 2) (μ : ι → ℝ) :
    (1 : ℝ) ∈ fractions p μ (fun A => σ A ^ 2) Vobs :=
  (pure_available μ (fun A => σ A ^ 2) hV).1

end Tier23

/-- **Theorem 2.4(2)**, Tier 3: proton depth `X_max = X₁ + ΔX` with `X₁ ~ Exp` of mean `λ`, `ΔX` of
standard deviation `s ≥ s_min ≥ 0`, and `|Cov(X₁, ΔX)| ≤ ρ λ s` (the correlation cap
`|Corr| ≤ ρ`): `Var(X₁ + ΔX) ≥ V_floor(λ; s_min, ρ)` of eq. (2.8). -/
theorem thm_2_4_2_floor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {l s s₀ ρ : ℝ} (hl : 0 < l) (h0 : 0 ≤ s₀) (hs : s₀ ≤ s) (hρ : 0 ≤ ρ)
    (hx : HasLaw X (expMeasure l⁻¹) P) (hy : MemLp Y 2 P) (hv : Var[Y; P] = s ^ 2)
    (hc : |cov[X, Y; P]| ≤ ρ * l * s) :
    varianceFloor l s₀ ρ ≤ Var[X + Y; P] :=
  atmosphere hl h0 hs hρ hx hy hv hc

/-- **Theorem 2.4(2)**, exactness of (2.8) over scalar moment pairs: over standard deviations
`s ≥ s_min` and covariances `|c| ≤ ρ λ s`, the least value of `λ² + 2c + s²` is `V_floor`, attained at
`s* = max(s_min, ρλ)`. -/
theorem thm_2_4_2_exact {l s₀ ρ : ℝ} (hl : 0 < l) (h0 : 0 ≤ s₀) (hρ : 0 ≤ ρ) :
    IsLeast {v | ∃ s c, s₀ ≤ s ∧ |c| ≤ ρ * l * s ∧ v = l ^ 2 + 2 * c + s ^ 2}
        (varianceFloor l s₀ ρ) ∧
      s₀ ≤ max s₀ (ρ * l) ∧
      l ^ 2 + max s₀ (ρ * l) ^ 2 - 2 * ρ * l * max s₀ (ρ * l) = varianceFloor l s₀ ρ :=
  ⟨floor_min hl h0 hρ, (floor_optimum hl h0 hρ).1, (floor_optimum hl h0 hρ).2.1⟩

/-- **Theorem 2.4(2)**, `σ_ΔX,min = 0`: `V_floor = (1 - ρ²) λ²`, attained at `s = ρ λ`; a literal
Dirac cascade (`Var ΔX = 0`) has `Cov = 0` and `Var = λ²`. -/
theorem thm_2_4_2_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {l ρ : ℝ} (hl : 0 < l) (hρ : 0 ≤ ρ) (hx : HasLaw X (expMeasure l⁻¹) P)
    (hy : MemLp Y 2 P) (hv : Var[Y; P] = 0) :
    varianceFloor l 0 ρ = (1 - ρ ^ 2) * l ^ 2 ∧
      l ^ 2 + (ρ * l) ^ 2 - 2 * ρ * l * (ρ * l) = varianceFloor l 0 ρ ∧
      cov[X, Y; P] = 0 ∧ Var[X + Y; P] = l ^ 2 :=
  thm_2_4_2_zero_proved hl hρ hx hy hv

/-- **Theorem 2.4(2)**, cross-section bound: in a pure-proton universe with `V_floor(m/σ) ≤ V_obs`
(`λ = m_air/σ_p-air`), `σ_p-air ≥ m_air √(1 - ρ²)/√V_obs`. -/
theorem thm_2_4_2_cross {m cross ρ Vobs : ℝ} (hm : 0 < m) (hc : 0 < cross) (hρ : ρ ∈ Set.Ico 0 1)
    (hv : varianceFloor (m / cross) 0 ρ ≤ Vobs) :
    m * √(1 - ρ ^ 2) / √Vobs ≤ cross :=
  cross_section hm hc hρ hv

/-- **Theorem 2.4(2)**, conditional proton ceiling (2.9): if the proton variance is at least
`V_floor` and heavy widths are only known to be `≥ 0`, every feasible proton fraction is at most
`min(1, V_obs / V_floor)`. -/
theorem thm_2_4_2_ceiling {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι) (σ μ : ι → ℝ)
    {l s₀ ρ Vobs t : ℝ} (hl : 0 < l) (hρ : ρ ∈ Set.Ico 0 1) (hp : varianceFloor l s₀ ρ ≤ σ p ^ 2)
    (ht : t ∈ fractions p μ (fun A => σ A ^ 2) Vobs) :
    t ≤ min 1 (Vobs / varianceFloor l s₀ ρ) :=
  conditional_ceiling p μ _ hl hρ hp (fun i _ => sq_nonneg (σ i)) ht

/-! ## Theorem 2.5 -/

section Histogram

variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K]

/-- **Theorem 2.5(1)**: with positive efficiencies `Z`, `w ↦ w̃` is a bijection of the simplex onto
itself with inverse `w̃ ↦ w`, the observed normalized histogram of `w` is `P w̃`, and every
pure-species vertex is fixed (`w = e_A ↔ w̃ = e_A`). -/
theorem thm_2_5_1 (P : Matrix K S ℝ) (Z : S → ℝ) (hZ : ∀ A, 0 < Z A) :
    Set.BijOn (obsWeights Z) (stdSimplex ℝ S) (stdSimplex ℝ S) ∧
      Set.InvOn (astroWeights Z) (obsWeights Z) (stdSimplex ℝ S) (stdSimplex ℝ S) ∧
      (∀ w ∈ stdSimplex ℝ S, obsHist P Z w = P *ᵥ obsWeights Z w) ∧
      ∀ w ∈ stdSimplex ℝ S, ∀ A, obsWeights Z w = Pi.single A 1 ↔ w = Pi.single A 1 :=
  thm_2_5_1_proved P Z hZ

/-- **Theorem 2.5(2)**: for counts `n ≥ 0` and `N > 0`, the deviance (2.10) is convex on the simplex
where it is finite (`devDomain`, itself convex; the deviance is `+∞` elsewhere and the real
expression `deviance` is only used on `devDomain`), so every local minimum is global
(one optimal value); when the occupied-bin rows of `P` have full column rank it is strictly convex
and the minimizer is unique. -/
theorem thm_2_5_2 (P : Matrix K S ℝ) (n : K → ℝ) (N : ℝ) (hN : 0 < N) (hn : ∀ k, 0 ≤ n k) :
    Convex ℝ (devDomain P n) ∧ ConvexOn ℝ (devDomain P n) (deviance P n N) ∧
      (∀ w ∈ devDomain P n, IsLocalMinOn (deviance P n N) (devDomain P n) w →
        IsMinOn (deviance P n N) (devDomain P n) w) ∧
      (OccupiedFullRank P n →
        StrictConvexOn ℝ (devDomain P n) (deviance P n N) ∧
          ∀ w₁ ∈ devDomain P n, ∀ w₂ ∈ devDomain P n,
            IsMinOn (deviance P n N) (devDomain P n) w₁ →
              IsMinOn (deviance P n N) (devDomain P n) w₂ → w₁ = w₂) :=
  thm_2_5_2_proved P n N hN hn

/-- **Theorem 2.5(2)**, existence of the optimum: when every occupied bin has positive probability
under every species (as for Gumbel densities folded with a Gaussian resolution), the deviance is
finite on the whole simplex and attains its minimum there. -/
theorem thm_2_5_2_exists [Nonempty S] (P : Matrix K S ℝ) (n : K → ℝ) (N : ℝ) (hN : 0 < N)
    (hn : ∀ k, 0 ≤ n k) (hP : ∀ k, 0 < n k → ∀ A, 0 < P k A) :
    devDomain P n = stdSimplex ℝ S ∧
      ∃ w ∈ stdSimplex ℝ S, IsMinOn (deviance P n N) (stdSimplex ℝ S) w :=
  thm_2_5_2_exists_proved P n N hN hn hP

end Histogram

/-! ## Theorem 2.6 -/

/-- **Theorem 2.6** (mean-only non-identifiability): for compositions with different mean depths,
the shift `Δ = μ_{w⁽¹⁾} - μ_{w⁽²⁾}` gives zero mean discrepancy, and whenever their variances differ
they stay separated in `V` after the shift. -/
theorem thm_2_6 {ι : Type*} [Fintype ι] (σ μ : ι → ℝ) {u z : ι → ℝ} (hz : probability z)
    (hmeans : avg u μ ≠ avg z μ) :
    avg u μ - avg z μ ≠ 0 ∧ (avg z fun i => μ i + (avg u μ - avg z μ)) = avg u μ ∧
      (mixVar u μ (fun A => σ A ^ 2) ≠ mixVar z μ (fun A => σ A ^ 2) →
        mixVar u μ (fun A => σ A ^ 2) ≠
          mixVar z (fun i => μ i + (avg u μ - avg z μ)) (fun A => σ A ^ 2)) :=
  ⟨sub_ne_zero.mpr hmeans, by rw [avg_add_const μ hz]; ring,
    fun hv => (twins μ _ hz hmeans hv).2.2⟩

/-- **Theorem 2.6**, pure species: if `σ ≥ 0` is strictly monotone in the species order, any two
distinct pure species (`edge A₁ A₂ 1 = e_{A₁}`, `edge A₁ A₂ 0 = e_{A₂}`) have different `V`. -/
theorem thm_2_6_pure {ι : Type*} [Fintype ι] [LinearOrder ι] (σ μ : ι → ℝ)
    (hσ : ∀ A, 0 ≤ σ A) (hmono : StrictMono σ ∨ StrictAnti σ) {A₁ A₂ : ι} (hne : A₁ ≠ A₂) :
    mixVar (edge A₁ A₂ 1) μ (fun A => σ A ^ 2) ≠ mixVar (edge A₁ A₂ 0) μ (fun A => σ A ^ 2) :=
  pure_strict μ σ hσ hmono hne

/-! ## Theorem 2.7 -/

/-- **Theorem 2.7(1)**, fixed slopes: a constant depth shift `X ↦ X + c` and a constant surface-signal
rescaling `S ↦ c₀ S` (`c₀ > 0`) leave the detrended covariance and `r_P`, `r_S`, `r_G` unchanged. -/
theorem thm_2_7_1_fixed {n : ℕ} (DE B E0 c c0 : ℝ) (hc0 : 0 < c0) (E X S : Fin n → ℝ)
    (hS : ∀ i, 0 < S i) :
    let xs := fun i => detX DE E0 (E i) (X i)
    let ys := fun i => detLnS B E0 (E i) (S i)
    let xs' := fun i => detX DE E0 (E i) (X i + c)
    let ys' := fun i => detLnS B E0 (E i) (c0 * S i)
    avgRank xs' = avgRank xs ∧ avgRank ys' = avgRank ys ∧
      sCov xs' ys' = sCov xs ys ∧ pearson xs' ys' = pearson xs ys ∧
      spearman xs' ys' = spearman xs ys ∧ gideonHollister xs' ys' = gideonHollister xs ys :=
  thm_2_7_1_fixed_proved DE B E0 c c0 hc0 E X S hS

/-- **Theorem 2.7(1)**, sample OLS: an affine depth shift `a₀ + a₁ log₁₀(E/E₀)` and a power-law
rescaling `S ↦ c₀ (E/E₀)^α S` (`c₀ > 0`) leave both OLS residual vectors, hence their covariance and
`r_P`, `r_S`, `r_G`, unchanged. -/
theorem thm_2_7_1_ols {n : ℕ} (E0 a0 a1 c0 α : ℝ) (hE0 : 0 < E0) (hc0 : 0 < c0)
    (E X S : Fin n → ℝ) (hE : ∀ i, 0 < E i) (hS : ∀ i, 0 < S i) :
    let t := fun i => Real.logb 10 (E i)
    let rx := olsResid t X
    let ry := olsResid t fun i => Real.log (S i)
    let rx' := olsResid t fun i => X i + (a0 + a1 * Real.logb 10 (E i / E0))
    let ry' := olsResid t fun i => Real.log (c0 * (E i / E0) ^ α * S i)
    rx' = rx ∧ ry' = ry ∧ sCov rx' ry' = sCov rx ry ∧ pearson rx' ry' = pearson rx ry ∧
      spearman rx' ry' = spearman rx ry ∧ gideonHollister rx' ry' = gideonHollister rx ry :=
  thm_2_7_1_ols_proved E0 a0 a1 c0 α hE0 hc0 E X S hE hS

/-- **Theorem 2.7(2)**, law of total covariance (2.12) for the mixture `Σ_A w_A ν_A` of species laws
of `(X*, ln S*)`. -/
theorem thm_2_7_2_total {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : probability w)
    (ν : ι → Measure (ℝ × ℝ)) [∀ A, IsProbabilityMeasure (ν A)]
    (hX : ∀ A, MemLp Prod.fst 2 (ν A)) (hY : ∀ A, MemLp Prod.snd 2 (ν A)) :
    cov[Prod.fst, Prod.snd; mixLaw w ν] =
      ∑ A, w A * cov[Prod.fst, Prod.snd; ν A] +
        wCov w (fun A => ∫ z, z.1 ∂(ν A)) (fun A => ∫ z, z.2 ∂(ν A)) :=
  thm_2_7_2_total_proved w hw ν hX hY

/-- **Theorem 2.7(2)**, sign of the between-species term: if the species means of `X*` strictly
decrease and those of `ln S*` strictly increase with `ln A`, the between-species covariance is
strictly negative iff `Var_w(ln A) > 0`. -/
theorem thm_2_7_2_sign {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : probability w) (mass : ι → ℝ)
    (F G : ℝ → ℝ) (hF : StrictAntiOn F (Set.range fun A => Real.log (mass A)))
    (hG : StrictMonoOn G (Set.range fun A => Real.log (mass A))) :
    wCov w (fun A => F (Real.log (mass A))) (fun A => G (Real.log (mass A))) < 0 ↔
      0 < wCov w (fun A => Real.log (mass A)) (fun A => Real.log (mass A)) :=
  thm_2_7_2_sign_proved w hw mass F G hF hG

/-- **Theorem 2.7(2)**, certification: `r_P < 0` iff the total covariance is negative, and under
nonnegative within-species covariance a negative total covariance forces `Var_w(ln A) > 0`. -/
theorem thm_2_7_2_certify {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : probability w)
    (ν : ι → Measure (ℝ × ℝ)) [∀ A, IsProbabilityMeasure (ν A)]
    (hX : ∀ A, MemLp Prod.fst 2 (ν A)) (hY : ∀ A, MemLp Prod.snd 2 (ν A)) (mass : ι → ℝ)
    (F G : ℝ → ℝ) (hF : StrictAntiOn F (Set.range fun A => Real.log (mass A)))
    (hG : StrictMonoOn G (Set.range fun A => Real.log (mass A)))
    (hmX : ∀ A, ∫ z, z.1 ∂(ν A) = F (Real.log (mass A)))
    (hmS : ∀ A, ∫ z, z.2 ∂(ν A) = G (Real.log (mass A)))
    (hwithin : 0 ≤ ∑ A, w A * cov[Prod.fst, Prod.snd; ν A]) :
    (lawPearson (mixLaw w ν) < 0 ↔ cov[Prod.fst, Prod.snd; mixLaw w ν] < 0) ∧
      (cov[Prod.fst, Prod.snd; mixLaw w ν] < 0 →
        0 < wCov w (fun A => Real.log (mass A)) (fun A => Real.log (mass A))) :=
  thm_2_7_2_certify_proved w hw ν hX hY mass F G hF hG hmX hmS hwithin

/-- **Theorem 2.7(3)**: with reconstructed energy `E_rec = E_true e^{δ_E}`, fixed-slope detrending
adds `-(D_E/ln 10) δ_E` to `X*` and `-δ_E/B` to `ln S*`; if `δ_E` is independent of the true
detrended pair, the covariance gains exactly `D_E/(B ln 10) Var δ_E`, which is strictly positive when
`D_E, B > 0` and `Var δ_E > 0`. -/
theorem thm_2_7_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (DE B E0 : ℝ) (hE0 : 0 < E0) (Et X S δ : Ω → ℝ) (hEt : ∀ ω, 0 < Et ω)
    (hx : MemLp (fun ω => detX DE E0 (Et ω) (X ω)) 2 P)
    (hy : MemLp (fun ω => detLnS B E0 (Et ω) (S ω)) 2 P) (hδ : MemLp δ 2 P)
    (hxδ : (fun ω => detX DE E0 (Et ω) (X ω)) ⟂ᵢ[P] δ)
    (hyδ : (fun ω => detLnS B E0 (Et ω) (S ω)) ⟂ᵢ[P] δ) :
    (∀ ω, detX DE E0 (Et ω * Real.exp (δ ω)) (X ω) =
        detX DE E0 (Et ω) (X ω) - DE / Real.log 10 * δ ω) ∧
      (∀ ω, detLnS B E0 (Et ω * Real.exp (δ ω)) (S ω) = detLnS B E0 (Et ω) (S ω) - 1 / B * δ ω) ∧
      cov[fun ω => detX DE E0 (Et ω * Real.exp (δ ω)) (X ω),
          fun ω => detLnS B E0 (Et ω * Real.exp (δ ω)) (S ω); P] =
        cov[fun ω => detX DE E0 (Et ω) (X ω), fun ω => detLnS B E0 (Et ω) (S ω); P] +
          DE / (B * Real.log 10) * Var[δ; P] ∧
      (0 < DE → 0 < B → 0 < Var[δ; P] → 0 < DE / (B * Real.log 10) * Var[δ; P]) :=
  thm_2_7_3_proved DE B E0 hE0 Et X S δ hEt hx hy hδ hxδ hyδ

/-! ## Theorem 2.9 -/

section Cascade

variable {C M0 Nb Nν : Type*} [Fintype C] [Fintype M0] [Fintype Nb] [Fintype Nν]

/-- **Theorem 2.9(1)**: an entrywise nonnegative transport matrix or functional is a linear map that
sends `q ≥ 0` to nonnegative fluxes. -/
theorem thm_2_9_1 {R : Type*} (T : Matrix R C ℝ) (hT : ∀ i j, 0 ≤ T i j) (t : C → ℝ)
    (ht : ∀ j, 0 ≤ t j) :
    (∀ (q q' : C → ℝ) (a b : ℝ), T *ᵥ (a • q + b • q') = a • T *ᵥ q + b • T *ᵥ q') ∧
      (∀ q : C → ℝ, (∀ j, 0 ≤ q j) → ∀ i, 0 ≤ (T *ᵥ q) i) ∧
      (∀ (q q' : C → ℝ) (a b : ℝ), t ⬝ᵥ (a • q + b • q') = a * (t ⬝ᵥ q) + b * (t ⬝ᵥ q')) ∧
      ∀ q : C → ℝ, (∀ j, 0 ≤ q j) → 0 ≤ t ⬝ᵥ q :=
  thm_2_9_1_proved T hT t ht

/-- **Theorem 2.9(2)**: with positive post-evolution luminosity coefficients, `𝓕(τ)` is the solution
set of the stacked linear system, convex and compact; it is empty iff a Farkas certificate
`y ≥ 0, yᵀA = 0, yᵀb(τ) < 0` exists. -/
theorem thm_2_9_2 (D : CascadeData C M0 Nb Nν) (hlum : ∀ j, 0 < D.lumCoeff j) (τ : ℝ) :
    D.feas τ = {q | D.sysA *ᵥ q ≤ D.sysB τ} ∧ Convex ℝ (D.feas τ) ∧ IsCompact (D.feas τ) ∧
      (D.feas τ = ∅ ↔
        ∃ y : CascadeData.Row M0 Nb Nν → ℝ, 0 ≤ y ∧ y ᵥ* D.sysA = 0 ∧ y ⬝ᵥ D.sysB τ < 0) :=
  thm_2_9_2_proved D hlum τ

/-- **Theorem 2.9(2)**, `τ_min`: if some tolerance is feasible, the least feasible tolerance exists
and is the optimal value of the single linear program `min τ` over `tauLP`. -/
theorem thm_2_9_2_tmin (D : CascadeData C M0 Nb Nν) (hlum : ∀ j, 0 < D.lumCoeff j)
    (hne : D.tolSet.Nonempty) :
    ∃ τmin, IsLeast D.tolSet τmin ∧ IsLeast (Prod.snd '' D.tauLP) τmin :=
  thm_2_9_2_tmin_proved D hlum hne

/-- **Theorem 2.9(2)**, `τ_min` is well posed: with positive uncertainties and nonnegative caps, the
zero source is feasible for large `τ`, so some tolerance is feasible. -/
theorem thm_2_9_2_tol (D : CascadeData C M0 Nb Nν) (hσ : ∀ i, 0 < D.sigJ i)
    (hJ : ∀ j, 0 ≤ D.Jcap j) (hω : 0 ≤ D.omcap) (hL : 0 ≤ D.Lmax) :
    D.tolSet.Nonempty :=
  thm_2_9_2_tol_proved D hσ hJ hω hL

/-- **Theorem 2.9(3)** (domain guard and Charnes–Cooper): `𝓕(τ) \ {0}` is nonempty when `𝓕(τ)` is
and some `J_obs,i - τ σ_J,i > 0`; on it `0 < e_lumᵀΨq₀ ≤ L_max` and `s = (e_lumᵀΨq₀)⁻¹ ≥ 1/L_max`;
the substitution `(q̃, s) = (s q₀, s)` lands in the Charnes–Cooper program with the same objective
value; every point of that program has `s ≥ 1/L_max`; the two programs have the same values; and the
largest luminosity fraction is attained. -/
theorem thm_2_9_3 (D : CascadeData C M0 Nb Nν) (hlum : ∀ j, 0 < D.lumCoeff j) (hL : 0 < D.Lmax)
    (τ : ℝ) (eR : C → ℝ) :
    ((D.feas τ).Nonempty → (∃ i, 0 < D.Jobs i - τ * D.sigJ i) → (D.feas τ \ {0}).Nonempty) ∧
      (∀ q ∈ D.feas τ \ {0}, 0 < D.elum ⬝ᵥ (D.Psi *ᵥ q) ∧ D.elum ⬝ᵥ (D.Psi *ᵥ q) ≤ D.Lmax ∧
        1 / D.Lmax ≤ (D.elum ⬝ᵥ (D.Psi *ᵥ q))⁻¹) ∧
      (∀ q ∈ D.feas τ \ {0},
        ((D.elum ⬝ᵥ (D.Psi *ᵥ q))⁻¹ • q, (D.elum ⬝ᵥ (D.Psi *ᵥ q))⁻¹) ∈ D.ccLP τ ∧
          D.ccObj eR ((D.elum ⬝ᵥ (D.Psi *ᵥ q))⁻¹ • q, (D.elum ⬝ᵥ (D.Psi *ᵥ q))⁻¹) = D.lumFrac eR q) ∧
      (∀ z ∈ D.ccLP τ, 1 / D.Lmax ≤ z.2) ∧
      D.lumFrac eR '' (D.feas τ \ {0}) = D.ccObj eR '' D.ccLP τ ∧
      ((D.feas τ \ {0}).Nonempty →
        ∃ q ∈ D.feas τ \ {0}, IsGreatest (D.lumFrac eR '' (D.feas τ \ {0})) (D.lumFrac eR q)) :=
  thm_2_9_3_proved D hlum hL τ eR

/-! ## Theorem 2.10 -/

/-- **Theorem 2.10** (monotone conic contraction): with nonnegative transport, positive luminosity
coefficients, `τ ≥ 0`, positive open counts, nonnegative baseline ceilings and caps, and an
uncertainty that does not grow with effective counts nor shrink with the systematic floor: for
`x ≤ x'` in `[0,1]⁴` with `𝓕(x') \ {0} ≠ ∅` and positive normalizers, `𝓕(x') ⊆ 𝓕(x)` and
`D_cone(x') ≤ D_cone(x)`. -/
theorem thm_2_10 (P : CoDesign C M0 Nb Nν) (hT : ∀ i j, 0 ≤ P.base.Ttot i j)
    (hPsi : ∀ i j, 0 ≤ P.base.Psi i j) (hlum : ∀ j, 0 < P.base.lumCoeff j) (hτ : 0 ≤ P.τ)
    (hNopen : ∀ i, 0 < P.Nopen i) (hwbase : ∀ i, 0 ≤ P.wbase i) (hJcap0 : ∀ j, 0 ≤ P.Jcap0 j)
    (hsig : ∀ i N N' f f', 0 < N → N ≤ N' → f' ≤ f → P.sigOf i N' f' ≤ P.sigOf i N f)
    (x x' : Invest) (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) (hx' : ∀ k, x' k ∈ Set.Icc (0 : ℝ) 1)
    (hle : x ≤ x') (hne : (P.feas x' \ {0}).Nonempty) (hf0 : 0 < P.f193 0)
    (hJ1 : 0 < P.Jmax 0 P.nu1) (hJ03 : 0 < P.Jmax 0 P.nu03) :
    P.feas x' ⊆ P.feas x ∧ P.Dcone x' ≤ P.Dcone x :=
  thm_2_10_proved P hT hPsi hlum hτ hNopen hwbase hJcap0 hsig x x' hx hx' hle hne hf0 hJ1 hJ03

end Cascade

end AirShower
