-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AirShower.Proofs.Rigidity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

public section
noncomputable section
namespace AirShower

open Matrix Set
variable {C M0 Nb Nν : Type*} [Fintype C] [Fintype M0] [Fintype Nb] [Fintype Nν]

namespace CoDesign

variable (P : CoDesign C M0 Nb Nν)
omit [Fintype C] [Fintype M0] [Fintype Nb] [Fintype Nν]

private theorem gain_order {x y k r : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hk : 0 ≤ k) (hr : r ∈ Icc (0:ℝ) 1) :
    let gain := fun t => 1 - r * (1 - (1 + k*t)^(-(1/2:ℝ)))
    0 ≤ gain y ∧ gain y ≤ gain x := by
  have hy := hx.trans hxy
  have hr0 := hr.1
  have hr1 := hr.2
  have hp : 0 ≤ r * (1 + k*y)^(-(1/2:ℝ)) := by positivity
  have hle := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + k*x)
    (show 1 + k*x ≤ 1 + k*y by linarith [mul_le_mul_of_nonneg_left hxy hk])
    (by norm_num : -(1/2:ℝ) ≤ 0)
  dsimp only
  constructor
  · linarith only [hr1,hp]
  · linarith only [mul_le_mul_of_nonneg_left hle hr0]

theorem wp_decreases (hbase : ∀ i, 0 ≤ P.wbase i) {x y : Invest}
    (hx : ∀ k, x k ∈ Icc (0:ℝ) 1) (hle : x ≤ y) (i : Nb) :
    P.wp y i ≤ P.wp x i := by
  have hf : 0 ≤ gFD (y 0) ∧ gFD (y 0) ≤ gFD (x 0) :=
    gain_order (hx 0).1 (hle 0) (by norm_num : (0:ℝ) ≤ 12)
      (by norm_num : (0.45:ℝ) ∈ Icc (0:ℝ) 1)
  have hm : 0 ≤ gMuon (y 1) ∧ gMuon (y 1) ≤ gMuon (x 1) :=
    gain_order (hx 1).1 (hle 1) (by norm_num : (0:ℝ) ≤ 10)
      (by norm_num : (0.40:ℝ) ∈ Icc (0:ℝ) 1)
  unfold wp
  split
  · exact le_rfl
  · apply mul_le_mul
    · apply mul_le_mul_of_nonneg_left _ (hbase i)
      split
      · exact hf.2
      · exact le_rfl
    · split
      · exact hm.2
      · exact le_rfl
    · split
      · exact hm.1
      · exact zero_le_one
    · apply mul_nonneg (hbase i)
      split
      · exact hf.1.trans hf.2
      · exact zero_le_one

theorem uncertainty_decreases (hN : ∀ i, 0 < P.Nopen i)
    (hsig : ∀ i N N' f f', 0 < N → N ≤ N' → f' ≤ f → P.sigOf i N' f' ≤ P.sigOf i N f)
    {x y : Invest} (hx : ∀ k, x k ∈ Icc (0:ℝ) 1) (hle : x ≤ y) (i : Nb) :
    (P.data y).sigJ i ≤ (P.data x).sigJ i := by
  have h0 := (hx 0).1
  have h1 := (hx 1).1
  have h2 := (hx 2).1
  apply hsig i
  · unfold Neff
    have hi := hN i
    split <;> positivity
  · unfold Neff
    split
    · apply mul_le_mul_of_nonneg_left _ (hN i).le
      linarith only [hle 0, hle 1]
    · apply mul_le_mul_of_nonneg_left _ (hN i).le
      linarith only [hle 2]
  · unfold sysFloor
    split
    · exact le_rfl
    · apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      apply Real.sqrt_le_sqrt
      linarith only [hle 2]

end CoDesign

theorem thm_2_10_proved (P : CoDesign C M0 Nb Nν) (hT : ∀ i j, 0 ≤ P.base.Ttot i j)
    (hPsi : ∀ i j, 0 ≤ P.base.Psi i j) (hlum : ∀ j, 0 < P.base.lumCoeff j) (hτ : 0 ≤ P.τ)
    (hNopen : ∀ i, 0 < P.Nopen i) (hwbase : ∀ i, 0 ≤ P.wbase i) (hJcap0 : ∀ j, 0 ≤ P.Jcap0 j)
    (hsig : ∀ i N N' f f', 0 < N → N ≤ N' → f' ≤ f → P.sigOf i N' f' ≤ P.sigOf i N f)
    (x x' : Invest) (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) (hx' : ∀ k, x' k ∈ Set.Icc (0 : ℝ) 1)
    (hle : x ≤ x') (hne : (P.feas x' \ {0}).Nonempty) (hf0 : 0 < P.f193 0)
    (hJ1 : 0 < P.Jmax 0 P.nu1) (hJ03 : 0 < P.Jmax 0 P.nu03) :
    P.feas x' ⊆ P.feas x ∧ P.Dcone x' ≤ P.Dcone x := by
  have hsub : P.feas x' ⊆ P.feas x := by
    intro q hq
    obtain ⟨hq0,hbox,hp,hnu,hg,hl⟩ := hq
    refine ⟨hq0, ?_, ?_, ?_, hg, hl⟩
    · intro i
      exact (hbox i).trans (mul_le_mul_of_nonneg_left
        (P.uncertainty_decreases hNopen hsig hx hle i) hτ)
    · intro i
      have hfull (j : C) : 0 ≤ (P.base.Psi *ᵥ q) j :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hPsi j k) (hq0 k)
      have hflux : 0 ≤ (P.base.Ttot *ᵥ (P.base.Psi *ᵥ q)) i :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hT i j) (hfull j)
      exact (hp i).trans (mul_le_mul_of_nonneg_right (P.wp_decreases hwbase hx hle i) hflux)
    · intro j
      have h3 := (hx 3).1
      have hrate : 1 + 18 * x 3 ≤ 1 + 18 * x' 3 := by linarith only [hle 3]
      have h3' := (hx' 3).1
      apply (hnu j).trans
      apply (div_le_div_iff₀ (by positivity : 0 < 1 + 18 * x' 3)
        (by positivity : 0 < 1 + 18 * x 3)).mpr
      exact mul_le_mul_of_nonneg_left hrate (hJcap0 j)
  obtain ⟨q,hq⟩ := hne
  have hl : 0 < P.base.Lmax :=
    ((P.data x').lum_pos hlum hq).trans_le hq.1.2.2.2.2.2
  have hf : P.f193 x' ≤ P.f193 x := by
    apply csSup_le_csSup
    · exact ((P.data x).compact_fractions hlum hl P.τ P.eR).bddAbove
    · exact (show (P.feas x' \ {0}).Nonempty from ⟨q,hq⟩).image _
    · rintro _ ⟨u,hu,rfl⟩
      exact ⟨u,⟨hsub hu.1,hu.2⟩,rfl⟩
  have hj (j : Nν) : P.Jmax x' j ≤ P.Jmax x j := by
    apply csSup_le_csSup
    · refine ⟨(P.data x).Jcap j, ?_⟩
      rintro _ ⟨w,hw,rfl⟩
      exact hw.2.2.2.1 j
    · exact (show (P.feas x').Nonempty from ⟨q,hq.1⟩).image _
    · rintro _ ⟨u,hu,rfl⟩
      exact ⟨u,hsub hu,rfl⟩
  refine ⟨hsub, ?_⟩
  unfold CoDesign.Dcone
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hf hf0.le) (by norm_num))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hj P.nu1) hJ1.le) (by norm_num)))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hj P.nu03) hJ03.le) (by norm_num))

end AirShower
