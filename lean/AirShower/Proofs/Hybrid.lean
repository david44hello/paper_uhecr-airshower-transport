-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AirShower.Defs.Hybrid
public import AirShower.Defs.Mixture
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Theorem 2.7(1)(2): hybrid fluorescence–surface statistics

Part (1): every sample statistic used (covariance, Pearson, Spearman, Gideon–Hollister) is unchanged
when a constant is added to either coordinate vector; fixed-slope detrending turns the depth shift and
the signal rescaling into such constants, and the OLS residuals absorb any affine function of
`log₁₀ E`. Part (2): law of total covariance for a finite mixture, the sign of the between-species
term, and the certification step (Cauchy–Schwarz for the mixture law).
-/

public section
noncomputable section

namespace AirShower

open MeasureTheory ProbabilityTheory

/-! ## Part (1): sample statistics under constant shifts -/

section Sample

variable {n : ℕ}

lemma sMean_add_const (x : Fin n → ℝ) (a : ℝ) (hn : n ≠ 0) :
    sMean (fun i => x i + a) = sMean x + a := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [sMean]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    add_div, mul_div_cancel_left₀ a hn']

lemma centred_add_const (x : Fin n → ℝ) (a : ℝ) (i : Fin n) :
    (x i + a) - sMean (fun j => x j + a) = x i - sMean x := by
  rw [sMean_add_const x a i.pos.ne']
  ring

lemma sCov_add_const (x y : Fin n → ℝ) (a b : ℝ) :
    sCov (fun i => x i + a) (fun i => y i + b) = sCov x y := by
  simp only [sCov]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [centred_add_const x a i, centred_add_const y b i]

lemma pearson_add_const (x y : Fin n → ℝ) (a b : ℝ) :
    pearson (fun i => x i + a) (fun i => y i + b) = pearson x y := by
  simp only [pearson, sCov_add_const]

lemma avgRank_add_const (x : Fin n → ℝ) (a : ℝ) :
    avgRank (fun i => x i + a) = avgRank x := by
  funext i
  simp only [avgRank, add_lt_add_iff_right, add_left_inj]

lemma spearman_add_const (x y : Fin n → ℝ) (a b : ℝ) :
    spearman (fun i => x i + a) (fun i => y i + b) = spearman x y := by
  simp only [spearman, avgRank_add_const]

lemma gideonHollister_add_const (x y : Fin n → ℝ) (a b : ℝ) :
    gideonHollister (fun i => x i + a) (fun i => y i + b) = gideonHollister x y := by
  simp only [gideonHollister, avgRank_add_const]

/-- All four statistics are invariant under adding constants to the two vectors. -/
lemma stats_add_const (x y : Fin n → ℝ) (a b : ℝ) :
    sCov (fun i => x i + a) (fun i => y i + b) = sCov x y ∧
      pearson (fun i => x i + a) (fun i => y i + b) = pearson x y ∧
      spearman (fun i => x i + a) (fun i => y i + b) = spearman x y ∧
      gideonHollister (fun i => x i + a) (fun i => y i + b) = gideonHollister x y :=
  ⟨sCov_add_const x y a b, pearson_add_const x y a b, spearman_add_const x y a b,
    gideonHollister_add_const x y a b⟩

/-! ### OLS residuals absorb affine functions of the regressor -/

lemma olsResid_eq (t y : Fin n → ℝ) (i : Fin n) :
    olsResid t y i = (y i - sMean y) - sCov t y / sCov t t * (t i - sMean t) := by
  simp only [olsResid]
  ring

lemma sMean_affine (t y : Fin n → ℝ) (a b : ℝ) (hn : n ≠ 0) :
    sMean (fun i => y i + a + b * t i) = sMean y + a + b * sMean t := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [sMean]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, add_div, add_div, mul_div_cancel_left₀ a hn',
    mul_div_assoc]

lemma centred_affine (t y : Fin n → ℝ) (a b : ℝ) (i : Fin n) :
    (y i + a + b * t i) - sMean (fun j => y j + a + b * t j) =
      (y i - sMean y) + b * (t i - sMean t) := by
  rw [sMean_affine t y a b i.pos.ne']
  ring

lemma sCov_affine (t y : Fin n → ℝ) (a b : ℝ) :
    sCov t (fun i => y i + a + b * t i) = sCov t y + b * sCov t t := by
  simp only [sCov]
  rw [← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [centred_affine t y a b i]
  ring

lemma centred_zero_of_sCov_self (t : Fin n → ℝ) (h : sCov t t = 0) (i : Fin n) :
    t i - sMean t = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  simp only [sCov, div_eq_zero_iff, hn, or_false] at h
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_self_nonneg (t j - sMean t))).mp h i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hi

lemma olsResid_affine (t y : Fin n → ℝ) (a b : ℝ) :
    olsResid t (fun i => y i + a + b * t i) = olsResid t y := by
  funext i
  rw [olsResid_eq, olsResid_eq, sCov_affine, centred_affine]
  by_cases h : sCov t t = 0
  · rw [centred_zero_of_sCov_self t h i]
    ring
  · rw [add_div, mul_div_cancel_right₀ b h]
    ring

end Sample

theorem thm_2_7_1_fixed_proved {n : ℕ} (DE B E0 c c0 : ℝ) (hc0 : 0 < c0) (E X S : Fin n → ℝ)
    (hS : ∀ i, 0 < S i) :
    let xs := fun i => detX DE E0 (E i) (X i)
    let ys := fun i => detLnS B E0 (E i) (S i)
    let xs' := fun i => detX DE E0 (E i) (X i + c)
    let ys' := fun i => detLnS B E0 (E i) (c0 * S i)
    avgRank xs' = avgRank xs ∧ avgRank ys' = avgRank ys ∧
      sCov xs' ys' = sCov xs ys ∧ pearson xs' ys' = pearson xs ys ∧
      spearman xs' ys' = spearman xs ys ∧ gideonHollister xs' ys' = gideonHollister xs ys := by
  intro xs ys xs' ys'
  have hx : xs' = fun i => xs i + c := by
    funext i
    simp only [xs', xs, detX]
    ring
  have hy : ys' = fun i => ys i + Real.log c0 := by
    funext i
    simp only [ys', ys, detLnS]
    rw [Real.log_mul hc0.ne' (hS i).ne']
    ring
  rw [hx, hy]
  exact ⟨avgRank_add_const xs c, avgRank_add_const ys (Real.log c0),
    stats_add_const xs ys c (Real.log c0)⟩

theorem thm_2_7_1_ols_proved {n : ℕ} (E0 a0 a1 c0 α : ℝ) (hE0 : 0 < E0) (hc0 : 0 < c0)
    (E X S : Fin n → ℝ) (hE : ∀ i, 0 < E i) (hS : ∀ i, 0 < S i) :
    let t := fun i => Real.logb 10 (E i)
    let rx := olsResid t X
    let ry := olsResid t fun i => Real.log (S i)
    let rx' := olsResid t fun i => X i + (a0 + a1 * Real.logb 10 (E i / E0))
    let ry' := olsResid t fun i => Real.log (c0 * (E i / E0) ^ α * S i)
    rx' = rx ∧ ry' = ry ∧ sCov rx' ry' = sCov rx ry ∧ pearson rx' ry' = pearson rx ry ∧
      spearman rx' ry' = spearman rx ry ∧ gideonHollister rx' ry' = gideonHollister rx ry := by
  intro t rx ry rx' ry'
  have h1 : rx' = rx := by
    have hfun : (fun i => X i + (a0 + a1 * Real.logb 10 (E i / E0))) =
        fun i => X i + (a0 - a1 * Real.logb 10 E0) + a1 * t i := by
      funext i
      simp only [t]
      rw [Real.logb_div (hE i).ne' hE0.ne']
      ring
    simp only [rx', rx]
    rw [hfun, olsResid_affine]
  have h2 : ry' = ry := by
    have h10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 10)).ne'
    have hfun : (fun i => Real.log (c0 * (E i / E0) ^ α * S i)) =
        fun i => Real.log (S i) + (Real.log c0 - α * Real.log E0) + (α * Real.log 10) * t i := by
      funext i
      simp only [t]
      have hq : 0 < E i / E0 := div_pos (hE i) hE0
      have hp : 0 < (E i / E0) ^ α := Real.rpow_pos_of_pos hq α
      rw [Real.log_mul (mul_pos hc0 hp).ne' (hS i).ne', Real.log_mul hc0.ne' hp.ne',
        Real.log_rpow hq, Real.log_div (hE i).ne' hE0.ne', Real.logb]
      have hcancel : Real.log 10 * (Real.log (E i) / Real.log 10) = Real.log (E i) :=
        mul_div_cancel₀ _ h10
      linear_combination (-α) * hcancel
    simp only [ry', ry]
    rw [hfun, olsResid_affine]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Part (2): finite mixtures of species laws -/

section Mixture

variable {ι : Type*} [Fintype ι]

lemma mixLaw_isProb (w : ι → ℝ) (hw : probability w) (ν : ι → Measure (ℝ × ℝ))
    [∀ A, IsProbabilityMeasure (ν A)] : IsProbabilityMeasure (mixLaw w ν) := by
  constructor
  simp only [mixLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun A _ => hw.1 A), hw.2, ENNReal.ofReal_one]

lemma memLp_mixLaw (w : ι → ℝ) (ν : ι → Measure (ℝ × ℝ)) {f : ℝ × ℝ → ℝ}
    (hf : ∀ A, MemLp f 2 (ν A)) : MemLp f 2 (mixLaw w ν) := by
  unfold mixLaw
  refine Finset.sum_induction _ (fun μ : Measure (ℝ × ℝ) => MemLp f 2 μ)
    (fun _ _ h1 h2 => h1.add_measure h2) memLp_measure_zero ?_
  intro A _
  exact (hf A).smul_measure ENNReal.ofReal_ne_top

lemma integral_mixLaw (w : ι → ℝ) (hw : probability w) (ν : ι → Measure (ℝ × ℝ))
    {f : ℝ × ℝ → ℝ} (hf : ∀ A, Integrable f (ν A)) :
    ∫ z, f z ∂(mixLaw w ν) = ∑ A, w A * ∫ z, f z ∂(ν A) := by
  unfold mixLaw
  rw [integral_finsetSum_measure (fun A _ => (hf A).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw.1 A), smul_eq_mul]

end Mixture

theorem thm_2_7_2_total_proved {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : probability w)
    (ν : ι → Measure (ℝ × ℝ)) [∀ A, IsProbabilityMeasure (ν A)]
    (hX : ∀ A, MemLp Prod.fst 2 (ν A)) (hY : ∀ A, MemLp Prod.snd 2 (ν A)) :
    cov[Prod.fst, Prod.snd; mixLaw w ν] =
      ∑ A, w A * cov[Prod.fst, Prod.snd; ν A] +
        wCov w (fun A => ∫ z, z.1 ∂(ν A)) (fun A => ∫ z, z.2 ∂(ν A)) := by
  have := mixLaw_isProb w hw ν
  have hcov := fun A => covariance_eq_sub (hX A) (hY A)
  rw [covariance_eq_sub (memLp_mixLaw w ν hX) (memLp_mixLaw w ν hY),
    integral_mixLaw w hw ν (fun A => (hX A).integrable_mul (hY A)),
    integral_mixLaw w hw ν (fun A => (hX A).integrable one_le_two),
    integral_mixLaw w hw ν (fun A => (hY A).integrable one_le_two)]
  simp only [hcov, wCov, mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
  ring

/-! ### Sign of the between-species covariance -/

section Sign

variable {ι : Type*} [Fintype ι]

lemma double_sum_eq (w f g : ι → ℝ) :
    ∑ a, ∑ b, w a * w b * ((f a - f b) * (g a - g b)) =
      2 * ((∑ a, w a) * (∑ a, w a * f a * g a) - (∑ a, w a * f a) * (∑ a, w a * g a)) := by
  have hQ : ∀ a b, w a * w b * ((f a - f b) * (g a - g b)) =
      (w a * (w b * f b * g b) - w a * f a * (w b * g b)) +
        (w b * (w a * f a * g a) - w b * f b * (w a * g a)) := by
    intro a b
    ring
  have hsym : ∑ a, ∑ b, (w b * (w a * f a * g a) - w b * f b * (w a * g a)) =
      ∑ a, ∑ b, (w a * (w b * f b * g b) - w a * f a * (w b * g b)) :=
    Finset.sum_comm
  have hprod : ∑ a, ∑ b, (w a * (w b * f b * g b) - w a * f a * (w b * g b)) =
      (∑ a, w a) * (∑ a, w a * f a * g a) - (∑ a, w a * f a) * (∑ a, w a * g a) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
  simp only [hQ, Finset.sum_add_distrib]
  rw [hsym, hprod]
  ring

lemma wCov_eq_half (w f g : ι → ℝ) (hw : probability w) :
    wCov w f g = (∑ a, ∑ b, w a * w b * ((f a - f b) * (g a - g b))) / 2 := by
  rw [double_sum_eq, hw.2, wCov]
  ring

lemma pair_prod_neg_iff {s : Set ℝ} {F G : ℝ → ℝ} (hF : StrictAntiOn F s)
    (hG : StrictMonoOn G s) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    (F x - F y) * (G x - G y) ≤ 0 ∧ ((F x - F y) * (G x - G y) < 0 ↔ x ≠ y) := by
  rcases lt_trichotomy x y with h | h | h
  · have h1 : F y < F x := hF hx hy h
    have h2 : G x < G y := hG hx hy h
    have hneg : (F x - F y) * (G x - G y) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    exact ⟨hneg.le, ⟨fun _ => h.ne, fun _ => hneg⟩⟩
  · subst h
    simp
  · have h1 : F x < F y := hF hy hx h
    have h2 : G y < G x := hG hy hx h
    have hneg : (F x - F y) * (G x - G y) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    exact ⟨hneg.le, ⟨fun _ => h.ne', fun _ => hneg⟩⟩

lemma double_sum_pos_iff {r : ι → ι → ℝ} (hr : ∀ a b, 0 ≤ r a b) :
    0 < ∑ a, ∑ b, r a b ↔ ∃ a b, 0 < r a b := by
  rw [Finset.sum_pos_iff_of_nonneg (fun a _ => Finset.sum_nonneg fun b _ => hr a b)]
  simp only [Finset.mem_univ, true_and]
  refine exists_congr fun a => ?_
  rw [Finset.sum_pos_iff_of_nonneg (fun b _ => hr a b)]
  simp only [Finset.mem_univ, true_and]

/-- Sign of `Cov_w(F ∘ ℓ, G ∘ ℓ)` for `F` strictly decreasing and `G` strictly increasing. -/
lemma wCov_sign (w : ι → ℝ) (hw : probability w) (ℓ : ι → ℝ) (F G : ℝ → ℝ)
    (hF : StrictAntiOn F (Set.range ℓ)) (hG : StrictMonoOn G (Set.range ℓ)) :
    wCov w (fun A => F (ℓ A)) (fun A => G (ℓ A)) < 0 ↔ 0 < wCov w ℓ ℓ := by
  rw [wCov_eq_half _ _ _ hw, wCov_eq_half _ _ _ hw, div_lt_iff₀ two_pos, lt_div_iff₀ two_pos]
  simp only [zero_mul]
  have hpair : ∀ a b, (F (ℓ a) - F (ℓ b)) * (G (ℓ a) - G (ℓ b)) ≤ 0 ∧
      ((F (ℓ a) - F (ℓ b)) * (G (ℓ a) - G (ℓ b)) < 0 ↔ ℓ a ≠ ℓ b) :=
    fun a b => pair_prod_neg_iff hF hG ⟨a, rfl⟩ ⟨b, rfl⟩
  have hww : ∀ a b, 0 ≤ w a * w b := fun a b => mul_nonneg (hw.1 a) (hw.1 b)
  have hp : ∀ a b, 0 ≤ -(w a * w b * ((F (ℓ a) - F (ℓ b)) * (G (ℓ a) - G (ℓ b)))) :=
    fun a b => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hww a b) (hpair a b).1)
  have hq : ∀ a b, 0 ≤ w a * w b * ((ℓ a - ℓ b) * (ℓ a - ℓ b)) :=
    fun a b => mul_nonneg (hww a b) (mul_self_nonneg _)
  have hiff : ∀ a b, 0 < -(w a * w b * ((F (ℓ a) - F (ℓ b)) * (G (ℓ a) - G (ℓ b)))) ↔
      0 < w a * w b * ((ℓ a - ℓ b) * (ℓ a - ℓ b)) := by
    intro a b
    rcases (hww a b).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · rw [neg_pos]
      have e1 : w a * w b * ((F (ℓ a) - F (ℓ b)) * (G (ℓ a) - G (ℓ b))) < 0 ↔
          (F (ℓ a) - F (ℓ b)) * (G (ℓ a) - G (ℓ b)) < 0 :=
        ⟨fun h => lt_of_not_ge fun hc => absurd h (not_lt.mpr (mul_nonneg hpos.le hc)),
          fun h => mul_neg_of_pos_of_neg hpos h⟩
      have e2 : 0 < w a * w b * ((ℓ a - ℓ b) * (ℓ a - ℓ b)) ↔ 0 < (ℓ a - ℓ b) * (ℓ a - ℓ b) :=
        ⟨fun h => lt_of_not_ge fun hc =>
            absurd h (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hpos.le hc)),
          fun h => mul_pos hpos h⟩
      rw [e1, e2, (hpair a b).2, mul_self_pos, sub_ne_zero]
  rw [← neg_pos, ← Finset.sum_neg_distrib]
  simp only [← Finset.sum_neg_distrib]
  rw [double_sum_pos_iff hp, double_sum_pos_iff hq]
  exact exists_congr fun a => exists_congr fun b => hiff a b

end Sign

theorem thm_2_7_2_sign_proved {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : probability w)
    (mass : ι → ℝ) (F G : ℝ → ℝ) (hF : StrictAntiOn F (Set.range fun A => Real.log (mass A)))
    (hG : StrictMonoOn G (Set.range fun A => Real.log (mass A))) :
    wCov w (fun A => F (Real.log (mass A))) (fun A => G (Real.log (mass A))) < 0 ↔
      0 < wCov w (fun A => Real.log (mass A)) (fun A => Real.log (mass A)) :=
  wCov_sign w hw (fun A => Real.log (mass A)) F G hF hG

/-! ### Certification via Cauchy–Schwarz -/

lemma cov_sq_le_var_mul_var {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] ^ 2 ≤ Var[X; μ] * Var[Y; μ] := by
  have h : ∀ t : ℝ, 0 ≤ Var[X; μ] * (t * t) + 2 * cov[X, Y; μ] * t + Var[Y; μ] := by
    intro t
    have hv := variance_nonneg (t • X + Y) μ
    rw [variance_add (hX.const_smul t) hY, variance_smul, covariance_smul_left] at hv
    nlinarith [hv]
  have hd := discrim_le_zero h
  rw [discrim] at hd
  nlinarith [hd]

theorem thm_2_7_2_certify_proved {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : probability w)
    (ν : ι → Measure (ℝ × ℝ)) [∀ A, IsProbabilityMeasure (ν A)]
    (hX : ∀ A, MemLp Prod.fst 2 (ν A)) (hY : ∀ A, MemLp Prod.snd 2 (ν A)) (mass : ι → ℝ)
    (F G : ℝ → ℝ) (hF : StrictAntiOn F (Set.range fun A => Real.log (mass A)))
    (hG : StrictMonoOn G (Set.range fun A => Real.log (mass A)))
    (hmX : ∀ A, ∫ z, z.1 ∂(ν A) = F (Real.log (mass A)))
    (hmS : ∀ A, ∫ z, z.2 ∂(ν A) = G (Real.log (mass A)))
    (hwithin : 0 ≤ ∑ A, w A * cov[Prod.fst, Prod.snd; ν A]) :
    (lawPearson (mixLaw w ν) < 0 ↔ cov[Prod.fst, Prod.snd; mixLaw w ν] < 0) ∧
      (cov[Prod.fst, Prod.snd; mixLaw w ν] < 0 →
        0 < wCov w (fun A => Real.log (mass A)) (fun A => Real.log (mass A))) := by
  have := mixLaw_isProb w hw ν
  have hXm := memLp_mixLaw w ν hX
  have hYm := memLp_mixLaw w ν hY
  refine ⟨?_, ?_⟩
  · unfold lawPearson
    constructor
    · intro h
      by_contra hc
      exact absurd h (not_lt.mpr (div_nonneg (not_lt.mp hc) (Real.sqrt_nonneg _)))
    · intro h
      have hcs := cov_sq_le_var_mul_var hXm hYm
      have hpos : 0 < Var[Prod.fst; mixLaw w ν] * Var[Prod.snd; mixLaw w ν] := by
        nlinarith [mul_pos_of_neg_of_neg h h]
      exact div_neg_of_neg_of_pos h (Real.sqrt_pos.mpr hpos)
  · intro h
    rw [thm_2_7_2_total_proved w hw ν hX hY] at h
    have hm1 : (fun A => ∫ z, z.1 ∂(ν A)) = fun A => F (Real.log (mass A)) := funext hmX
    have hm2 : (fun A => ∫ z, z.2 ∂(ν A)) = fun A => G (Real.log (mass A)) := funext hmS
    rw [hm1, hm2] at h
    have hneg : wCov w (fun A => F (Real.log (mass A))) (fun A => G (Real.log (mass A))) < 0 := by
      linarith
    exact (wCov_sign w hw (fun A => Real.log (mass A)) F G hF hG).mp hneg

end AirShower
