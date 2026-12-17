-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Elimination of finite systems of real inequalities

Eliminate one free variable by pairing every lower bound with every upper bound.
The nonnegative row combinations also transport infeasibility certificates back to
the original system.
-/

public section
noncomputable section
namespace AirShower

open Matrix

universe u v
variable {R : Type u} {J : Type v}

private theorem scalar_bounds [Fintype R] (a b : R → ℝ) (hz : ∀ i, a i = 0 → 0 ≤ b i)
    (hp : ∀ i j, a i < 0 → 0 < a j → 0 ≤ a j * b i + -a i * b j) :
    ∃ t : ℝ, t • a ≤ b := by
  classical
  let L := Finset.univ.filter (fun i => a i < 0)
  let U := Finset.univ.filter (fun i => 0 < a i)
  have hpair (i j : R) (hi : a i < 0) (hj : 0 < a j) : b i / a i ≤ b j / a j := by
    rw [le_div_iff₀ hj, div_mul_eq_mul_div, div_le_iff_of_neg hi]
    linarith only [hp i j hi hj]
  by_cases hL : L.Nonempty
  · obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image L (fun i => b i / a i) hL
    have hk' : a k < 0 := (Finset.mem_filter.mp hk).2
    refine ⟨b k / a k, fun j => ?_⟩
    change b k / a k * a j ≤ b j
    rcases lt_trichotomy (a j) 0 with hj|hj|hj
    · exact (div_le_iff_of_neg hj).mp (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
    · rw [hj, mul_zero]
      exact hz j hj
    · exact (le_div_iff₀ hj).mp (hpair k j hk' hj)
  have hn (i : R) : 0 ≤ a i := le_of_not_gt fun h =>
    hL ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  by_cases hU : U.Nonempty
  · obtain ⟨k,_,hmin⟩ := Finset.exists_min_image U (fun i => b i / a i) hU
    refine ⟨b k / a k, fun j => ?_⟩
    change b k / a k * a j ≤ b j
    rcases (hn j).eq_or_lt with hj|hj
    · rw [← hj, mul_zero]
      exact hz j hj.symm
    · exact (le_div_iff₀ hj).mp (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
  refine ⟨0, ?_⟩
  rw [zero_smul]
  exact fun i => hz i (le_antisymm (le_of_not_gt fun h =>
    hU ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩) (hn i))

private theorem eliminate_one [Fintype R] (a : R → ℝ) :
    ∃ W : Matrix (R ⊕ R × R) R ℝ, (∀ i j, 0 ≤ W i j) ∧ W *ᵥ a = 0 ∧
      ∀ b : R → ℝ, 0 ≤ W *ᵥ b → ∃ t : ℝ, t • a ≤ b := by
  classical
  let e := fun i : R => (Pi.single i (1:ℝ) : R → ℝ)
  let W : Matrix (R ⊕ R × R) R ℝ := Matrix.of <| Sum.elim
    (fun i => if a i = 0 then e i else 0)
    (fun z => if a z.1 < 0 ∧ 0 < a z.2 then a z.2 • e z.1 + (-a z.1) • e z.2 else 0)
  have he (i j : R) : 0 ≤ e i j := by simp [e, Pi.single_apply]; split <;> norm_num
  have hleft (b : R → ℝ) (i : R) : (W *ᵥ b) (Sum.inl i) = if a i = 0 then b i else 0 := by
    by_cases h : a i = 0 <;> simp [W, mulVec, e, h, single_dotProduct]
  have hright (b : R → ℝ) (i j : R) : (W *ᵥ b) (Sum.inr (i,j)) =
      if a i < 0 ∧ 0 < a j then a j * b i + -a i * b j else 0 := by
    simp only [W, mulVec, Matrix.of_apply, Sum.elim_inr]
    split
    · rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
      simp only [e, single_dotProduct, one_mul, smul_eq_mul]
    · exact zero_dotProduct _
  refine ⟨W, ?_, ?_, ?_⟩
  · rintro (i|⟨i,j⟩) k
    · simp only [W, Matrix.of_apply, Sum.elim_inl]
      split
      · exact he _ _
      · exact le_rfl
    · simp only [W, Matrix.of_apply, Sum.elim_inr]
      split
      · next h =>
        exact add_nonneg (mul_nonneg h.2.le (he i k))
          (mul_nonneg (neg_nonneg.mpr h.1.le) (he j k))
      · exact le_rfl
  · funext r
    rcases r with i|⟨i,j⟩
    · rw [hleft]
      split <;> simp_all only [Pi.zero_apply]
    · rw [hright]
      split
      · simp only [Pi.zero_apply]
        ring
      · rfl
  · intro b hb
    apply scalar_bounds a b
    · intro i hi
      simpa [hleft, hi] using hb (Sum.inl i)
    · intro i j hi hj
      simpa [hright, hi, hj] using hb (Sum.inr (i,j))

/-- Nonnegative row functionals detecting every linear obstruction are sufficient. -/
private theorem feasible_of_no_obstruction (s : Finset J) {I : Type u} [Fintype I]
    (A : J → I → ℝ) (b : I → ℝ)
    (h : ∀ y : I → ℝ, 0 ≤ y → (∀ j ∈ s, y ⬝ᵥ A j = 0) → 0 ≤ y ⬝ᵥ b) :
    ∃ x : J → ℝ, (∑ j ∈ s, x j • A j) ≤ b := by
  classical
  induction s using Finset.induction_on generalizing I with
  | empty =>
    refine ⟨0, ?_⟩
    rw [Finset.sum_empty]
    intro i
    have hone : 0 ≤ (Pi.single i (1:ℝ) : I → ℝ) := by
      intro k
      simp [Pi.single_apply]
      split <;> norm_num
    simpa only [Pi.zero_apply, single_dotProduct, one_mul] using h _ hone (by simp)
  | @insert j s hj ih =>
    obtain ⟨W,hW,hkill,hlift⟩ := eliminate_one (A j)
    have hind (y : I ⊕ I × I → ℝ) (hy : 0 ≤ y)
        (han : ∀ k ∈ s, y ⬝ᵥ W *ᵥ A k = 0) : 0 ≤ y ⬝ᵥ W *ᵥ b := by
      rw [dotProduct_mulVec]
      apply h
      · intro k
        exact Finset.sum_nonneg fun i _ => mul_nonneg (hy i) (hW i k)
      · intro k hk
        rw [← dotProduct_mulVec]
        rcases Finset.mem_insert.mp hk with rfl|hk'
        · rw [hkill, dotProduct_zero]
        · exact han k hk'
    obtain ⟨x,hx⟩ := ih (fun k => W *ᵥ A k) (W *ᵥ b) hind
    have hres : 0 ≤ W *ᵥ (b - ∑ k ∈ s, x k • A k) := by
      rw [mulVec_sub, sub_nonneg, mulVec_sum]
      simpa only [mulVec_smul] using hx
    obtain ⟨t,ht⟩ := hlift _ hres
    refine ⟨Function.update x j t, ?_⟩
    rw [Finset.sum_insert hj, Function.update_self]
    have hsum : ∑ k ∈ s, Function.update x j t k • A k = ∑ k ∈ s, x k • A k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Function.update_of_ne (show k ≠ j from fun he => hj (he ▸ hk))]
    rw [hsum]
    exact le_sub_iff_add_le.mp ht

theorem system_feasible [Fintype R] [Fintype J] (A : Matrix R J ℝ) (b : R → ℝ) :
    (∃ x, A *ᵥ x ≤ b) ↔ ∀ y : R → ℝ, 0 ≤ y → y ᵥ* A = 0 → 0 ≤ y ⬝ᵥ b := by
  constructor
  · rintro ⟨x,hx⟩ y hy he
    have hh : y ⬝ᵥ (A *ᵥ x) ≤ y ⬝ᵥ b :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hy i)
    rwa [dotProduct_mulVec, he, zero_dotProduct] at hh
  intro h
  have hf (y : R → ℝ) (hy : 0 ≤ y) (ha : ∀ j ∈ Finset.univ, y ⬝ᵥ Aᵀ j = 0) :
      0 ≤ y ⬝ᵥ b := h y hy (funext fun j => ha j (Finset.mem_univ _))
  obtain ⟨x,hx⟩ := feasible_of_no_obstruction Finset.univ Aᵀ b hf
  refine ⟨x, le_trans (le_of_eq ?_) hx⟩
  funext i
  simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, transpose_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem finite_farkas [Fintype R] [Fintype J] (A : Matrix R J ℝ) (b : R → ℝ) :
    {x | A *ᵥ x ≤ b} = ∅ ↔ ∃ y : R → ℝ, 0 ≤ y ∧ y ᵥ* A = 0 ∧ y ⬝ᵥ b < 0 := by
  rw [← Set.not_nonempty_iff_eq_empty]
  change (¬ ∃ x, A *ᵥ x ≤ b) ↔ _
  rw [system_feasible]
  push Not
  rfl

end AirShower
