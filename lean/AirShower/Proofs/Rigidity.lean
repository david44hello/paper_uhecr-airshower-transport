-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AirShower.Proofs.Cascade
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

public section
noncomputable section
namespace AirShower

open Matrix Set
variable {C M0 Nb Nν : Type*} [Fintype C] [Fintype M0] [Fintype Nb] [Fintype Nν]

namespace CascadeData

variable (D : CascadeData C M0 Nb Nν)
omit [Fintype Nb] [Fintype Nν]

theorem lum_pos (hlum : ∀ j, 0 < D.lumCoeff j) {τ : ℝ} {q : M0 → ℝ}
    (hq : q ∈ D.feas τ \ {0}) : 0 < D.elum ⬝ᵥ (D.Psi *ᵥ q) := by
  have hne : q ≠ 0 := hq.2
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  rw [dotProduct_mulVec]
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hlum k).le (hq.1.1 k))
    ⟨j, Finset.mem_univ j, mul_pos (hlum j) (lt_of_le_of_ne (hq.1.1 j) (Ne.symm hj))⟩

theorem scale_bound (hL : 0 < D.Lmax) {τ s : ℝ} {q : M0 → ℝ}
    (h : D.sysA *ᵥ q ≤ s • D.sysB τ) (he : D.elum ⬝ᵥ (D.Psi *ᵥ q) = 1) :
    1 / D.Lmax ≤ s := by
  have hlast := ((D.scaled_system τ q s).mp h).2.2.2.2.2.2
  exact (div_le_iff₀ hL).mpr (he.ge.trans hlast)

theorem normalize_source (hlum : ∀ j, 0 < D.lumCoeff j) (τ : ℝ) (eR : C → ℝ)
    (q : M0 → ℝ) (hq : q ∈ D.feas τ \ {0}) :
    ((D.elum ⬝ᵥ (D.Psi *ᵥ q))⁻¹ • q, (D.elum ⬝ᵥ (D.Psi *ᵥ q))⁻¹) ∈ D.ccLP τ ∧
      D.ccObj eR ((D.elum ⬝ᵥ (D.Psi *ᵥ q))⁻¹ • q, (D.elum ⬝ᵥ (D.Psi *ᵥ q))⁻¹) =
        D.lumFrac eR q := by
  have hp := D.lum_pos hlum hq
  have h : D.sysA *ᵥ q ≤ D.sysB τ := by
    change q ∈ {w | D.sysA *ᵥ w ≤ D.sysB τ}
    rw [← D.stacked]
    exact hq.1
  refine ⟨⟨(inv_pos.mpr hp).le, ?_, ?_⟩, ?_⟩
  · simp only [mulVec_smul]
    exact smul_le_smul_of_nonneg_left h (inv_pos.mpr hp).le
  · simp only [mulVec_smul, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hp.ne']
  · simp only [ccObj, lumFrac, mulVec_smul, dotProduct_smul, smul_eq_mul, div_eq_mul_inv]
    exact mul_comm _ _

theorem denormalize_source (hL : 0 < D.Lmax) (τ : ℝ) (eR : C → ℝ)
    (z : (M0 → ℝ) × ℝ) (hz : z ∈ D.ccLP τ) :
    z.2⁻¹ • z.1 ∈ D.feas τ \ {0} ∧ D.lumFrac eR (z.2⁻¹ • z.1) = D.ccObj eR z := by
  have hs := (one_div_pos.mpr hL).trans_le (D.scale_bound hL hz.2.1 hz.2.2)
  have hmass : D.elum ⬝ᵥ (D.Psi *ᵥ (z.2⁻¹ • z.1)) = z.2⁻¹ := by
    rw [mulVec_smul, dotProduct_smul, hz.2.2, smul_eq_mul, mul_one]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [D.stacked, Set.mem_ofPred, mulVec_smul]
    have h := smul_le_smul_of_nonneg_left hz.2.1 (inv_pos.mpr hs).le
    rwa [inv_smul_smul₀ hs.ne'] at h
  · intro hzero
    have hzq : z.2⁻¹ • z.1 = 0 := hzero
    rw [hzq, mulVec_zero, dotProduct_zero] at hmass
    exact (inv_pos.mpr hs).ne hmass
  · rw [lumFrac, hmass, mulVec_smul, dotProduct_smul, smul_eq_mul]
    exact mul_div_cancel_left₀ _ (inv_ne_zero hs.ne')

theorem fraction_image (hlum : ∀ j, 0 < D.lumCoeff j) (hL : 0 < D.Lmax)
    (τ : ℝ) (eR : C → ℝ) :
    D.lumFrac eR '' (D.feas τ \ {0}) = D.ccObj eR '' D.ccLP τ := by
  apply Set.Subset.antisymm
  · rintro _ ⟨q,hq,rfl⟩
    exact ⟨_, D.normalize_source hlum τ eR q hq⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨_, D.denormalize_source hL τ eR z hz⟩

/-- Project away the possibly unbounded scale before invoking compactness. -/
theorem compact_normalized [Fintype Nb] [Fintype Nν]
    (hlum : ∀ j, 0 < D.lumCoeff j) (hL : 0 < D.Lmax) (τ : ℝ) :
    IsCompact (Prod.fst '' D.ccLP τ) := by
  let B : Matrix (Row M0 Nb Nν) Unit ℝ := Matrix.of fun r _ => -D.sysB τ r
  have hB (s : Unit → ℝ) : B *ᵥ s = -(s () • D.sysB τ) := by
    funext r
    simp [B, mulVec, dotProduct, mul_comm]
  have hproj : Prod.fst '' D.ccLP τ =
      {q | D.elum ⬝ᵥ (D.Psi *ᵥ q) = 1} ∩ {q | ∃ s, B *ᵥ s ≤ -(D.sysA *ᵥ q)} := by
    ext q
    constructor
    · rintro ⟨⟨x,s⟩, ⟨_,h,he⟩, rfl⟩
      exact ⟨he, (fun _ => s), by rw [hB, neg_le_neg_iff]; exact h⟩
    · rintro ⟨he, s, h⟩
      rw [hB, neg_le_neg_iff] at h
      have hs := (one_div_pos.mpr hL).le.trans (D.scale_bound hL h he)
      exact ⟨(q,s ()), ⟨hs,h,he⟩, rfl⟩
  apply D.compact_lum_box hlum _ 1
  · rw [hproj]
    apply IsClosed.inter
    · exact isClosed_eq (continuous_const.dotProduct
        (continuous_const.matrix_mulVec continuous_id)) continuous_const
    · exact closed_rhs B _ (continuous_const.matrix_mulVec continuous_id).neg
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨((D.scaled_system τ z.1 z.2).mp hz.2.1).1,hz.2.2.le⟩

theorem compact_fractions [Fintype Nb] [Fintype Nν] (hlum : ∀ j, 0 < D.lumCoeff j)
    (hL : 0 < D.Lmax) (τ : ℝ) (eR : C → ℝ) :
    IsCompact (D.lumFrac eR '' (D.feas τ \ {0})) := by
  rw [D.fraction_image hlum hL τ eR]
  have hc : Continuous (fun q => eR ⬝ᵥ (D.Psi *ᵥ q)) :=
    continuous_const.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hi := (D.compact_normalized hlum hL τ).image hc
  rw [Set.image_image] at hi
  exact hi

end CascadeData

theorem thm_2_9_3_proved (D : CascadeData C M0 Nb Nν) (hlum : ∀ j, 0 < D.lumCoeff j) (hL : 0 < D.Lmax)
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
        ∃ q ∈ D.feas τ \ {0}, IsGreatest (D.lumFrac eR '' (D.feas τ \ {0})) (D.lumFrac eR q)) := by
  have hvalues := D.fraction_image hlum hL τ eR
  refine ⟨?_, ?_, D.normalize_source hlum τ eR,
    fun _ hz => D.scale_bound hL hz.2.1 hz.2.2, hvalues, ?_⟩
  · rintro ⟨q,hq⟩ ⟨i,hi⟩
    refine ⟨q,hq,?_⟩
    intro hz
    have heq : q = 0 := hz
    have hb := (abs_le.mp (hq.2.1 i)).1
    rw [heq, mulVec_zero, mulVec_zero, Pi.zero_apply] at hb
    linarith
  · intro q hq
    have hp := D.lum_pos hlum hq
    have hcap := hq.1.2.2.2.2.2
    exact ⟨hp, hcap, by simpa only [one_div] using one_div_le_one_div_of_le hp hcap⟩
  · intro hne
    have hk := D.compact_fractions hlum hL τ eR
    obtain ⟨r,hr⟩ := hk.exists_isGreatest (hne.image _)
    obtain ⟨q,hq,rfl⟩ := hr.1
    exact ⟨q,hq,hr⟩

end AirShower
