-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AirShower.Proofs.Mixture
public import AirShower.Proofs.Atmosphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

public section
noncomputable section
namespace AirShower

open MeasureTheory ProbabilityTheory

/-- The minimizer of the covariance-relaxed scalar quadratic, with its value. -/
theorem floor_optimum {l s₀ ρ : ℝ} (hl : 0 < l) (h0 : 0 ≤ s₀) (hρ : 0 ≤ ρ) :
    let t := max s₀ (ρ * l)
    s₀ ≤ t ∧ l^2 + t^2 - 2*ρ*l*t = varianceFloor l s₀ ρ ∧
      IsLeast {v | ∃ s : ℝ, s₀ ≤ s ∧ v = l^2 + s^2 - 2*ρ*l*s} (varianceFloor l s₀ ρ) := by
  let t := max s₀ (ρ*l)
  have ht : s₀ ≤ t := le_max_left _ _
  have he : l^2 + t^2 - 2*ρ*l*t = varianceFloor l s₀ ρ := by
    unfold t varianceFloor
    rcases le_total s₀ (ρ*l) with h|h
    · rw [max_eq_right h, max_eq_left (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left h, max_eq_right (sub_nonneg.mpr h)]
      ring
  refine ⟨ht, he, ⟨t,ht,he.symm⟩, ?_⟩
  rintro _ ⟨s,hs,rfl⟩
  have h := h0.trans hs
  exact (floor_min hl h0 hρ).2
    ⟨s, -(ρ*l*s), hs, by rw [abs_neg, abs_of_nonneg (by positivity)], by ring⟩

theorem floor_zero {l ρ : ℝ} (hl : 0 < l) (hρ : 0 ≤ ρ) :
    varianceFloor l 0 ρ = (1-ρ^2) * l^2 := by
  rw [varianceFloor, max_eq_left (sub_nonpos.mpr (by positivity : 0 ≤ ρ*l))]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y E : Ω → ℝ}

/-- Only the first two moments enter the variance estimate. -/
theorem moment_floor {l s s₀ ρ : ℝ} (hl : 0 < l) (h0 : 0 ≤ s₀) (hs : s₀ ≤ s)
    (hρ : 0 ≤ ρ) (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (hvx : variance X P = l^2) (hvy : variance Y P = s^2)
    (hc : |covariance X Y P| ≤ ρ*l*s) :
    varianceFloor l s₀ ρ ≤ variance (X + Y) P := by
  rw [variance_add hx hy, hvx, hvy]
  exact (floor_min hl h0 hρ).2 ⟨s,covariance X Y P,hs,hc,rfl⟩

theorem conditional_ceiling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι) (μ v : ι → ℝ) {l s₀ ρ cap t : ℝ} (hl : 0 < l)
    (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (hp : varianceFloor l s₀ ρ ≤ v p)
    (hheavy : ∀ i, i ≠ p → 0 ≤ v i) (ht : t ∈ fractions p μ v cap) :
    t ≤ min 1 (cap / varianceFloor l s₀ ρ) := by
  obtain ⟨w,hw,rfl,hv⟩ := ht
  have h := proton_mem p hw
  apply le_min h.2
  rw [le_div_iff₀ (floor_pos hl hρ)]
  have hh := tier_two_floor μ v p hw hheavy
  linarith only [mul_le_mul_of_nonneg_left hp h.1, hh, hv]

omit [IsProbabilityMeasure P] in
/-- The two additive errors share the same energy error. -/
theorem energy_covariance (D B : ℝ) (he : MemLp E 2 P) :
    covariance (fun ω => (-D / Real.log 10) * E ω)
      (fun ω => (-1 / B) * E ω) P = D / (B * Real.log 10) * variance E P := by
  rw [covariance_const_mul_left, covariance_const_mul_right, covariance_self he.aemeasurable]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem energy_noise_pos {D B σ : ℝ} (hD : 0 < D) (hB : 0 < B) (hσ : 0 < σ) :
    0 < D / (B * Real.log 10) * σ^2 := by
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  positivity

/-- Independent energy error changes the full covariance by the error covariance. -/
theorem energy_noise (D B : ℝ) (hx : MemLp X 2 P) (hy : MemLp Y 2 P) (he : MemLp E 2 P)
    (hxE : IndepFun X E P) (hyE : IndepFun Y E P) :
    covariance (X + fun ω => (-D / Real.log 10) * E ω)
      (Y + fun ω => (-1 / B) * E ω) P =
    covariance X Y P + D / (B * Real.log 10) * variance E P := by
  have ha := he.const_mul (-D / Real.log 10)
  have hb := he.const_mul (-1 / B)
  rw [covariance_add_left hx ha (hy.add hb), covariance_add_right hx hy hb,
    covariance_add_right ha hy hb, energy_covariance D B he,
    covariance_const_mul_right, covariance_const_mul_left,
    hxE.covariance_eq_zero hx he, hyE.symm.covariance_eq_zero he hy]
  ring

end AirShower
