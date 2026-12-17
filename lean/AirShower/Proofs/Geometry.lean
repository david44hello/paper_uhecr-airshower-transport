-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AirShower.Proofs.Mixture
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

public section
noncomputable section
namespace AirShower

open Matrix

variable {ι : Type*} [Fintype ι]

/-- Exact Taylor identity along an arbitrary line in weight space. -/
theorem directional_mix (μ v w d : ι → ℝ) (t : ℝ) :
    mixVar (fun i => w i + t * d i) μ v =
      mixVar w μ v + t * (avg d v + avg d (fun i => μ i^2) - 2 * avg w μ * avg d μ) -
      t^2 * (avg d μ)^2 := by
  have h (x : ι → ℝ) :
      avg (fun i => w i + t * d i) x = avg w x + t * avg d x := by
    simpa using avg_combine w d x 1 t
  simp only [mixVar, h]
  ring

/-- The negative of the Hessian is positive semidefinite. -/
theorem hessian_rank (μ : ι → ℝ) :
    (-((-2 : ℝ) • vecMulVec μ μ)).PosSemidef ∧
    ((-2 : ℝ) • vecMulVec μ μ).rank ≤ 1 ∧
    ∀ d : ι → ℝ, d ⬝ᵥ (((-2 : ℝ) • vecMulVec μ μ) *ᵥ d) = -2 * (avg d μ)^2 := by
  constructor
  · rw [neg_smul, neg_neg]
    have h : (vecMulVec μ μ).PosSemidef := by
      simpa using posSemidef_vecMulVec_self_star μ
    exact h.smul (show (0 : ℝ) ≤ 2 by norm_num)
  constructor
  · rw [← smul_vecMulVec]
    exact rank_vecMulVec_le _ _
  intro d
  rw [smul_mulVec, vecMulVec_mulVec, dotProduct_smul, dotProduct_smul, dotProduct_comm μ d]
  change -2 * (avg d μ * avg d μ) = _
  ring

theorem mixture_concave (μ v : ι → ℝ) :
    ConcaveOn ℝ {w | probability w} (fun w => mixVar w μ v) := by
  constructor
  · intro x hx y hy a b ha hb hab
    change probability x at hx
    change probability y at hy
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]
  · intro x _ y _ a b ha hb hab
    change a * mixVar x μ v + b * mixVar y μ v ≤ mixVar (fun i => a*x i + b*y i) μ v
    rw [curvature μ v x y a b hab]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))

theorem width_antitone (p : ι) (μ σ : ι → ℝ) (cap : ℝ) :
    AntitoneOn (fun e : ℝ => fractions p μ (fun i => ((1+e) * σ i)^2) cap)
      (Set.Ioi (-1)) := by
  intro e he f _ hef
  apply widen
  intro i
  rw [mul_pow, mul_pow]
  have he' : -1 < e := he
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith) (by linarith only [hef]) _) (sq_nonneg _)

theorem orthant_distance (Q : Matrix ι ι ℝ) (hQ : Q.PosSemidef)
    (s obs : ι → ℝ) (hs : ∀ i, 0 ≤ s i) {δ ε : ℝ} (hε : |ε| ≤ δ) :
    orthantDistSq Q s obs (-δ) ≤ orthantDistSq Q s obs ε := by
  let cost := fun z : ι → ℝ =>
    dotProduct (fun i => z i - obs i) (Q.mulVec (fun i => z i - obs i))
  apply csInf_le_csInf _ _ (orthant s hs cost hε)
  · refine ⟨0, ?_⟩
    rintro _ ⟨d,_,rfl⟩
    simpa [cost] using hQ.dotProduct_mulVec_nonneg
      (fun i => (1+ -δ) * s i + d i - obs i)
  · exact ⟨_, (fun _ => 0), fun _ => le_rfl, rfl⟩

/-- On the entire allowed interval, the upper exponent enlarges the feasible set. -/
theorem mass_family (p h : ι) (μ A : ι → ℝ) (hA : ∀ i, A i ∈ Set.Icc (1:ℝ) 56)
    {sp sf β γ : ℝ} (hf : 0 ≤ sf) (hp : sf ≤ sp) (hβ : 0 < β) (hγ : β ≤ γ)
    (cap : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let v := fun b i => massVar (sp^2) (sf^2) b (A i)
    (∀ i, v γ i ≤ v β i) ∧
    pairVar t (v γ p) (v γ h) (μ p) (μ h) ≤ pairVar t (v β p) (v β h) (μ p) (μ h) ∧
    fractions p μ (v β) cap ⊆ fractions p μ (v γ) cap := by
  have hi := fun i => massVar_decreasing (pow_le_pow_left₀ hf hp 2) (hA i) hβ hγ
  refine ⟨hi, ?_, widen μ _ hi p cap⟩
  unfold pairVar
  exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left (hi p) ht.1)
    (mul_le_mul_of_nonneg_left (hi h) (sub_nonneg.mpr ht.2))) _

theorem pure_strict [LinearOrder ι] (μ σ : ι → ℝ) (hσ : ∀ i, 0 ≤ σ i)
    (hmono : StrictMono σ ∨ StrictAnti σ) {p h : ι} (hne : p ≠ h) :
    mixVar (edge p h 1) μ (fun i => σ i ^ 2) ≠ mixVar (edge p h 0) μ (fun i => σ i ^ 2) := by
  have hi : σ p ≠ σ h := by
    rcases hmono with hm|hm
    · exact hm.injective.ne hne
    · exact hm.injective.ne hne
  apply pure_twins
  exact fun heq => hi ((sq_eq_sq₀ (hσ p) (hσ h)).mp heq)

end AirShower
