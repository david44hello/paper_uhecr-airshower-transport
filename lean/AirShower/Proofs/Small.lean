-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AirShower.Defs.Mixture
public import AirShower.Defs.Histogram
public import AirShower.Defs.Cascade
public import AirShower.Proofs.Consequences
public import AirShower.Proofs.Histogram
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Small rows of Section 2: Theorems 2.4(2) zero width, 2.5(2) existence, 2.9(1), 2.9(2) tolerance

* `thm_2_4_2_zero_proved`: with a Dirac cascade term (`Var[Y] = 0`) the covariance vanishes and
  `Var[X + Y] = λ²`.
* `thm_2_5_2_exists_proved`: with every occupied bin positive under every species, the deviance is
  finite on the whole simplex and attains its minimum there (compactness + continuity).
* `thm_2_9_1_proved`: nonnegative transport matrices and functionals are linear and positive.
* `thm_2_9_2_tol_proved`: the zero source is feasible for a large enough tolerance.
-/

public section
noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace AirShower

open MeasureTheory ProbabilityTheory Matrix

/-! ## Theorem 2.4(2), zero cascade width -/

/-- A variable with zero variance has zero covariance with any variable. -/
theorem small_cov_of_var_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hy : MemLp Y 2 P) (hv : Var[Y; P] = 0) :
    cov[X, Y; P] = 0 := by
  have hae := ae_eq_integral_of_variance_eq_zero hy hv
  rw [covariance]
  have h0 : (fun ω => (X ω - P[X]) * (Y ω - P[Y])) =ᵐ[P] fun _ => (0 : ℝ) := by
    filter_upwards [hae] with ω hω
    rw [hω, sub_self, mul_zero]
  rw [integral_congr_ae h0]
  simp

theorem thm_2_4_2_zero_proved {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {l ρ : ℝ} (hl : 0 < l) (hρ : 0 ≤ ρ) (hx : HasLaw X (expMeasure l⁻¹) P)
    (hy : MemLp Y 2 P) (hv : Var[Y; P] = 0) :
    varianceFloor l 0 ρ = (1 - ρ ^ 2) * l ^ 2 ∧
      l ^ 2 + (ρ * l) ^ 2 - 2 * ρ * l * (ρ * l) = varianceFloor l 0 ρ ∧
      cov[X, Y; P] = 0 ∧ Var[X + Y; P] = l ^ 2 := by
  obtain ⟨hX, hvar⟩ := exp_variance hl hx
  have hc : cov[X, Y; P] = 0 := small_cov_of_var_zero hy hv
  refine ⟨floor_zero hl hρ, ?_, hc, ?_⟩
  · rw [floor_zero hl hρ]
    ring
  · rw [variance_add hX hy, hvar, hv, hc]
    ring

/-! ## Theorem 2.5(2), existence of the optimum -/

section Histogram

variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K]

/-- `(P w) k` as a simplex pairing. -/
theorem small_mulVec_apply (P : Matrix K S ℝ) (w : S → ℝ) (k : K) :
    (P *ᵥ w) k = ∑ A, w A * P k A := by
  simp only [mulVec, dotProduct]
  exact Finset.sum_congr rfl fun A _ => mul_comm _ _

/-- With positive occupied rows, every simplex point gives every occupied bin positive mass. -/
theorem small_occupied_pos {P : Matrix K S ℝ} {n : K → ℝ} (hP : ∀ k, 0 < n k → ∀ A, 0 < P k A)
    {w : S → ℝ} (hw : w ∈ stdSimplex ℝ S) {k : K} (hk : 0 < n k) : 0 < (P *ᵥ w) k := by
  rw [small_mulVec_apply]
  exact hist_simplex_pairing_pos hw (hP k hk)

/-- `w ↦ (P w) k` is continuous. -/
theorem small_continuous_mulVec_apply (P : Matrix K S ℝ) (k : K) :
    Continuous fun w : S → ℝ => (P *ᵥ w) k := by
  simp only [mulVec, dotProduct]
  fun_prop

/-- One bin's log term is continuous on the simplex (constant `0` on empty bins). -/
theorem small_logTerm_continuousOn {P : Matrix K S ℝ} {n : K → ℝ} {N : ℝ} (hN : 0 < N)
    (hn : ∀ k, 0 ≤ n k) (hP : ∀ k, 0 < n k → ∀ A, 0 < P k A) (k : K) :
    ContinuousOn (fun w : S → ℝ => n k * Real.log (n k / (N * (P *ᵥ w) k)))
      (stdSimplex ℝ S) := by
  rcases (hn k).eq_or_lt with h0 | hpos
  · simp only [← h0, zero_mul]
    exact continuousOn_const
  · have hc := small_continuous_mulVec_apply P k
    refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
    · refine continuousOn_const.div (continuousOn_const.mul hc.continuousOn) ?_
      intro w hw
      exact (mul_pos hN (small_occupied_pos hP hw hpos)).ne'
    · intro w hw
      exact (div_pos hpos (mul_pos hN (small_occupied_pos hP hw hpos))).ne'

/-- The deviance is continuous on the simplex when occupied rows are positive. -/
theorem small_deviance_continuousOn {P : Matrix K S ℝ} {n : K → ℝ} {N : ℝ} (hN : 0 < N)
    (hn : ∀ k, 0 ≤ n k) (hP : ∀ k, 0 < n k → ∀ A, 0 < P k A) :
    ContinuousOn (deviance P n N) (stdSimplex ℝ S) := by
  unfold deviance
  refine continuousOn_const.mul (continuousOn_finset_sum _ fun k _ => ?_)
  refine (small_logTerm_continuousOn hN hn hP k).sub ?_
  exact continuousOn_const.sub
    (continuousOn_const.mul (small_continuous_mulVec_apply P k).continuousOn)

theorem thm_2_5_2_exists_proved [Nonempty S] (P : Matrix K S ℝ) (n : K → ℝ) (N : ℝ) (hN : 0 < N)
    (hn : ∀ k, 0 ≤ n k) (hP : ∀ k, 0 < n k → ∀ A, 0 < P k A) :
    devDomain P n = stdSimplex ℝ S ∧
      ∃ w ∈ stdSimplex ℝ S, IsMinOn (deviance P n N) (stdSimplex ℝ S) w := by
  refine ⟨?_, ?_⟩
  · ext w
    exact ⟨fun h => h.1, fun hw => ⟨hw, fun k hk => small_occupied_pos hP hw hk⟩⟩
  · obtain ⟨A⟩ := ‹Nonempty S›
    exact (isCompact_stdSimplex ℝ S).exists_isMinOn ⟨_, single_mem_stdSimplex ℝ A⟩
      (small_deviance_continuousOn hN hn hP)

end Histogram

/-! ## Theorem 2.9(1) and 2.9(2), tolerance -/

section Cascade

variable {C M0 Nb Nν : Type*} [Fintype C] [Fintype M0] [Fintype Nb] [Fintype Nν]

theorem thm_2_9_1_proved {R : Type*} (T : Matrix R C ℝ) (hT : ∀ i j, 0 ≤ T i j) (t : C → ℝ)
    (ht : ∀ j, 0 ≤ t j) :
    (∀ (q q' : C → ℝ) (a b : ℝ), T *ᵥ (a • q + b • q') = a • T *ᵥ q + b • T *ᵥ q') ∧
      (∀ q : C → ℝ, (∀ j, 0 ≤ q j) → ∀ i, 0 ≤ (T *ᵥ q) i) ∧
      (∀ (q q' : C → ℝ) (a b : ℝ), t ⬝ᵥ (a • q + b • q') = a * (t ⬝ᵥ q) + b * (t ⬝ᵥ q')) ∧
      ∀ q : C → ℝ, (∀ j, 0 ≤ q j) → 0 ≤ t ⬝ᵥ q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q q' a b
    rw [mulVec_add, mulVec_smul, mulVec_smul]
  · intro q hq i
    simp only [mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hT i j) (hq j)
  · intro q q' a b
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  · intro q hq
    exact Finset.sum_nonneg fun j _ => mul_nonneg (ht j) (hq j)

/-- The zero source lies in `𝓕(τ)` whenever `|J_obs,i| ≤ τ σ_J,i` for all bins and caps are `≥ 0`. -/
theorem small_zero_mem_feas (D : CascadeData C M0 Nb Nν) {τ : ℝ}
    (hbox : ∀ i, |D.Jobs i| ≤ τ * D.sigJ i)
    (hJ : ∀ j, 0 ≤ D.Jcap j) (hω : 0 ≤ D.omcap) (hL : 0 ≤ D.Lmax) :
    (0 : M0 → ℝ) ∈ D.feas τ := by
  simp only [CascadeData.feas, Set.mem_setOf_eq, mulVec_zero, dotProduct_zero, Pi.zero_apply,
    zero_sub, abs_neg, mul_zero, le_refl, implies_true, true_and]
  exact ⟨hbox, hJ, hω, hL⟩

theorem thm_2_9_2_tol_proved (D : CascadeData C M0 Nb Nν) (hσ : ∀ i, 0 < D.sigJ i)
    (hJ : ∀ j, 0 ≤ D.Jcap j) (hω : 0 ≤ D.omcap) (hL : 0 ≤ D.Lmax) :
    D.tolSet.Nonempty := by
  set τ : ℝ := ∑ i, |D.Jobs i| / D.sigJ i with hτ
  have hterm : ∀ i, 0 ≤ |D.Jobs i| / D.sigJ i := fun i => div_nonneg (abs_nonneg _) (hσ i).le
  have hτ0 : 0 ≤ τ := Finset.sum_nonneg fun i _ => hterm i
  have hbox : ∀ i, |D.Jobs i| ≤ τ * D.sigJ i := by
    intro i
    have hle : |D.Jobs i| / D.sigJ i ≤ τ :=
      Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i)
    exact (div_le_iff₀ (hσ i)).mp hle
  exact ⟨τ, hτ0, 0, small_zero_mem_feas D hbox hJ hω hL⟩

end Cascade

end AirShower
