-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AirShower.Proofs.Consequences
public import AirShower.Defs.Hybrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

public section
noncomputable section
namespace AirShower

open MeasureTheory ProbabilityTheory

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

private theorem heavy_sq (p : ι) (σ : ι → ℝ) (hσ : ∀ A, 0 ≤ σ A) (i : ι) (hi : i ≠ p) :
    sigmaMin p σ ^ 2 ≤ σ i ^ 2 := by
  apply pow_le_pow_left₀
  · exact Finset.le_inf' _ _ (fun j _ => hσ j)
  · exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)

theorem thm_2_4_1_floor_proved (p : ι) (σ μ w : ι → ℝ) (hσ : ∀ A, 0 ≤ σ A) (hw : probability w) :
    w p * σ p ^ 2 + (1 - w p) * sigmaMin p σ ^ 2 ≤ mixVar w μ (fun A => σ A ^ 2) := by
  exact tier_two_floor μ (fun A => σ A ^ 2) p hw (heavy_sq p σ hσ)

theorem thm_2_4_1_ceiling_proved (p : ι) (σ : ι → ℝ) (hσ : ∀ A, 0 ≤ σ A) {Vobs : ℝ}
    (hgap : sigmaMin p σ ^ 2 < σ p ^ 2) (μ : ι → ℝ) {t : ℝ}
    (ht : t ∈ fractions p μ (fun A => σ A ^ 2) Vobs) :
    t ≤ min 1 ((Vobs - sigmaMin p σ ^ 2) / (σ p ^ 2 - sigmaMin p σ ^ 2)) := by
  exact tier_two_fraction μ _ (heavy_sq p σ hσ) hgap ht

theorem thm_2_4_1_equal_proved (p : ι) (σ : ι → ℝ) (hσ : ∀ A, 0 ≤ σ A) {Vobs : ℝ}
    (heq : σ p ^ 2 = sigmaMin p σ ^ 2) (hV : sigmaMin p σ ^ 2 ≤ Vobs) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ μ : ι → ℝ, t ∈ fractions p μ (fun A => σ A ^ 2) Vobs := by
  obtain ⟨i, hi, hv⟩ := Finset.exists_mem_eq_inf' (exists_heavy p) σ
  have hmin : sigmaMin p σ = σ i := hv
  rw [hmin] at heq hV
  have hwidth : σ p = σ i := (sq_eq_sq₀ (hσ p) (hσ i)).mp heq
  exact ⟨_, tier_two_equal (fun A => σ A ^ 2) (Finset.mem_erase.mp hi).1
    (congrArg (fun x : ℝ => x ^ 2) hwidth) hV ht⟩

theorem thm_2_4_1_empty_proved (p : ι) (σ : ι → ℝ) (hσ : ∀ A, 0 ≤ σ A) {Vobs : ℝ}
    (hV : Vobs < min (σ p ^ 2) (sigmaMin p σ ^ 2)) (μ : ι → ℝ) :
    fractions p μ (fun A => σ A ^ 2) Vobs = ∅ := by
  apply none_available
  intro i
  rcases eq_or_ne i p with rfl|hi
  · exact (lt_min_iff.mp hV).1
  · exact ((lt_min_iff.mp hV).2).trans_le (heavy_sq p σ hσ i hi)

end

theorem thm_2_7_3_proved {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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
      (0 < DE → 0 < B → 0 < Var[δ; P] → 0 < DE / (B * Real.log 10) * Var[δ; P]) := by
  have log_shift (ω : Ω) :
      Real.log (Et ω * Real.exp (δ ω) / E0) = Real.log (Et ω / E0) + δ ω := by
    rw [Real.log_div (mul_pos (hEt ω) (Real.exp_pos _)).ne' hE0.ne',
      Real.log_mul (hEt ω).ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div (hEt ω).ne' hE0.ne']
    ring
  have hxd (ω : Ω) : detX DE E0 (Et ω * Real.exp (δ ω)) (X ω) =
      detX DE E0 (Et ω) (X ω) - DE / Real.log 10 * δ ω := by
    unfold detX Real.logb
    rw [log_shift]
    ring
  have hyd (ω : Ω) : detLnS B E0 (Et ω * Real.exp (δ ω)) (S ω) =
      detLnS B E0 (Et ω) (S ω) - 1 / B * δ ω := by
    unfold detLnS
    rw [log_shift]
    ring
  refine ⟨hxd, hyd, ?_, ?_⟩
  · simp_rw [hxd, hyd]
    simpa only [Pi.add_def, neg_div, neg_mul, sub_eq_add_neg] using energy_noise DE B hx hy hδ hxδ hyδ
  · intro hD hB hv
    have ht : 0 < Real.log 10 := Real.log_pos (by norm_num)
    positivity

end AirShower
