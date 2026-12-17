-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AirShower.Defs.Mixture
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

public section
noncomputable section
namespace AirShower


open MeasureTheory ProbabilityTheory Set

theorem exp_moments {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (∫ t : ℝ, t^n ∂expMeasure r) = (1/r)^n * (n.factorial : ℝ) := by
  change (∫ t : ℝ, t^n ∂volume.withDensity (exponentialPDF r)) = _
  have hm : Measurable (exponentialPDF r) := by
    unfold exponentialPDF
    fun_prop
  have hf : ∀ᵐ x : ℝ ∂volume, exponentialPDF r x < ⊤ :=
    ae_of_all _ fun x => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hm hf]
  have hfi : (fun x => (exponentialPDF r x).toReal • x ^ n) =
      (Ici 0).indicator (fun x => r * (x^n * Real.exp (-(r*x)))) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [indicator_of_mem (show x ∈ Ici (0:ℝ) from hx), exponentialPDF_of_nonneg hx,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      ring
    · rw [indicator_of_notMem (show x ∉ Ici (0:ℝ) from hx), exponentialPDF_of_neg (lt_of_not_ge hx)]
      simp
  rw [hfi, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show 0 < (n:ℝ) + 1 by positivity) hr
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial,
    Real.rpow_add_one (by positivity : (1:ℝ) / r ≠ 0)] at h
  rw [h]
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ}

theorem exp_variance {l : ℝ} (hl : 0 < l) (hx : HasLaw X (expMeasure l⁻¹) P) :
    MemLp X 2 P ∧ variance X P = l ^ 2 := by
  have hm (n : ℕ) : (∫ ω, X ω ^ n ∂P) = l ^ n * (n.factorial : ℝ) := by
    have h := hx.integral_comp (f := fun t : ℝ => t^n) (by fun_prop)
    simpa [Function.comp_def, exp_moments (inv_pos.mpr hl)] using h
  have h2 : (∫ ω, X ω ^ 2 ∂P) = 2 * l^2 := by
    rw [hm]
    norm_num [Nat.factorial]
    ring
  have h1 : (∫ ω, X ω ∂P) = l := by simpa using hm 1
  have hL : MemLp X 2 P := by
    apply (memLp_two_iff_integrable_sq hx.aemeasurable.aestronglyMeasurable).mpr
    by_contra h
    have hz := integral_undef h
    linarith only [h2, hz, sq_pos_of_pos hl]
  refine ⟨hL, ?_⟩
  rw [variance_eq_sub hL]
  change (∫ ω, X ω ^ 2 ∂P) - (∫ ω, X ω ∂P)^2 = _
  rw [h2, h1]
  ring

theorem floor_min {l s₀ ρ : ℝ} (hl : 0 < l) (h0 : 0 ≤ s₀) (hρ : 0 ≤ ρ) :
    IsLeast {v : ℝ | ∃ s c : ℝ, s₀ ≤ s ∧ |c| ≤ ρ * l * s ∧ v = l^2 + 2*c + s^2}
      (varianceFloor l s₀ ρ) := by
  constructor
  · let t := max s₀ (ρ * l)
    have hst : s₀ ≤ t := le_max_left _ _
    have ht := h0.trans hst
    refine ⟨t, -(ρ*l*t), hst, by rw [abs_neg, abs_of_nonneg (by positivity)], ?_⟩
    unfold t varianceFloor
    rcases le_total s₀ (ρ*l) with h | h
    · rw [max_eq_right h, max_eq_left (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left h, max_eq_right (sub_nonneg.mpr h)]
      ring
  · rintro _ ⟨s,c,hs,hc,rfl⟩
    have hneg := (abs_le.mp hc).1
    have hsq : max 0 (s₀ - ρ * l) ^ 2 ≤ (s - ρ*l)^2 := by
      rcases le_total s₀ (ρ*l) with hh | hh
      · rw [max_eq_left (sub_nonpos.mpr hh)]
        simpa using sq_nonneg (s - ρ*l)
      · rw [max_eq_right (sub_nonneg.mpr hh)]
        exact pow_le_pow_left₀ (sub_nonneg.mpr hh) (by linarith only [hs]) _
    unfold varianceFloor
    linarith only [hsq, hneg]

theorem atmosphere {l s s₀ ρ : ℝ} (hl : 0 < l) (h0 : 0 ≤ s₀) (hs : s₀ ≤ s)
    (hρ : 0 ≤ ρ) (hx : HasLaw X (expMeasure l⁻¹) P) (hy : MemLp Y 2 P)
    (hv : variance Y P = s^2) (hc : |covariance X Y P| ≤ ρ*l*s) :
    varianceFloor l s₀ ρ ≤ variance (X + Y) P := by
  obtain ⟨hX, hvar⟩ := exp_variance hl hx
  rw [variance_add hX hy, hvar, hv]
  exact (floor_min hl h0 hρ).2 ⟨s,covariance X Y P,hs,hc,rfl⟩

theorem atmosphere_dirac {l ρ : ℝ} (hl : 0 < l)
    (hx : HasLaw X (expMeasure l⁻¹) P) (hy : MemLp Y 2 P)
    (hv : variance Y P = 0) (hc : |covariance X Y P| ≤ ρ*l*0) :
    covariance X Y P = 0 ∧ variance (X + Y) P = l^2 := by
  obtain ⟨hX, hvar⟩ := exp_variance hl hx
  have h : covariance X Y P = 0 := by simpa using hc
  exact ⟨h, by rw [variance_add hX hy, hvar, hv, h]; ring⟩

theorem floor_pos {l s₀ ρ : ℝ} (hl : 0 < l) (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) :
    0 < varianceFloor l s₀ ρ := by
  have h1 : 0 < 1 - ρ^2 := by nlinarith [hρ.1, hρ.2]
  exact add_pos_of_pos_of_nonneg (mul_pos h1 (sq_pos_of_pos hl)) (sq_nonneg _)

theorem cross_section {m cross ρ cap : ℝ} (hm : 0 < m) (hc : 0 < cross)
    (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (hv : varianceFloor (m / cross) 0 ρ ≤ cap) :
    m * Real.sqrt (1-ρ^2) / Real.sqrt cap ≤ cross := by
  have hpos := (floor_pos (s₀ := 0) (div_pos hm hc) hρ).trans_le hv
  have h1 : 0 < 1 - ρ^2 := by nlinarith [hρ.1, hρ.2]
  have hb : (1 - ρ^2) * (m / cross)^2 ≤ cap :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans hv
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hb
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hpos)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt h1.le, Real.sq_sqrt hpos.le]
  linarith only [hb]

end AirShower
