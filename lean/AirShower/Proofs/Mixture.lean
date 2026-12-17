-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AirShower.Defs.Mixture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

public section
noncomputable section
namespace AirShower


/-- The half-denominator strictly exceeds the quadratic coefficient. -/
private theorem root_margin {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hgap : a + c < b) :
    let s := Real.sqrt (b^2 - 4 * a * c)
    s^2 = b^2 - 4 * a * c ∧ 2 * a < b + s ∧ 2 * c < b + s := by
  have hdiff : (b - 2 * a)^2 ≤ b^2 - 4 * a * c := by
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr hgap.le)]
  have hs := Real.sqrt_le_sqrt hdiff
  rw [Real.sqrt_sq_eq_abs] at hs
  refine ⟨Real.sq_sqrt ((sq_nonneg _).trans hdiff), ?_, ?_⟩
  · rcases ha.eq_or_lt with hz | hp
    · linarith [Real.sqrt_nonneg (b^2 - 4 * a * c)]
    · have hlt : (b - 2 * a)^2 < b^2 - 4 * a * c := by
        nlinarith only [mul_pos hp (sub_pos.mpr hgap)]
      have hstrict := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
      rw [Real.sqrt_sq_eq_abs] at hstrict
      linarith only [neg_le_abs (b - 2 * a), hstrict]
  · linarith only [le_abs_self (b - 2 * a), hs, hgap]

/-- Rationalized smaller root, also valid when the quadratic term vanishes. -/
theorem rationalized_interval {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hgap : a + c < b) :
    let e := 2 * c / (b + Real.sqrt (b^2 - 4 * a * c))
    e ∈ Set.Ico (0 : ℝ) 1 ∧ b * e - a * e^2 = c ∧
    ∀ t : ℝ, t ≤ 1 → (b * t - a * t^2 ≤ c ↔ t ≤ e) := by
  obtain ⟨hs, hsa, hsc⟩ := root_margin ha hc hgap
  let d := b + Real.sqrt (b^2 - 4 * a * c)
  let e := 2 * c / d
  have hd : 0 < d := by unfold d; linarith
  have he : e * d = 2 * c := div_mul_cancel₀ _ hd.ne'
  have hquad : d^2 - 2 * b * d = -(4 * a * c) := by
    unfold d
    nlinarith only [hs]
  have hb : 2 * (b - a * e) = d := by
    apply mul_right_cancel₀ hd.ne'
    linarith only [hquad, congrArg (fun u : ℝ => a * u) he]
  have hroot : b * e - a * e^2 = c := by
    linarith only [he, congrArg (fun u : ℝ => e * u) hb]
  refine ⟨⟨div_nonneg (by positivity) hd.le, (div_lt_one hd).mpr hsc⟩, hroot, ?_⟩
  intro t ht
  have hpos : 0 < d - 2 * a * t := by
    have ha' : 2 * a < d := hsa
    nlinarith only [ha', mul_le_mul_of_nonneg_left ht ha]
  change _ ↔ t ≤ e
  conv_rhs => rw [← mul_le_mul_iff_of_pos_right hpos]
  have hdiff : (t - e) * (d - 2 * a * t) = 2 * (b * t - a * t^2 - c) := by
    linarith only [he, congrArg (fun u : ℝ => t * u) hb]
  constructor <;> intro h <;> linarith only [hdiff, h]

/-- Continuity and value at zero mean separation. -/
theorem endpoint_at_zero {p h v : ℝ} (hp : h < p) :
    let f := fun x : ℝ =>
      2 * (v - h) / (p - h + x^2 + Real.sqrt ((p - h + x^2)^2 - 4 * x^2 * (v - h)))
    ContinuousAt f 0 ∧ f 0 = (v - h) / (p - h) := by
  have hh : 0 < p - h := sub_pos.mpr hp
  dsimp only
  constructor
  · apply ContinuousAt.div
    · exact continuousAt_const
    · fun_prop
    · positivity
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      add_zero, sub_zero, Real.sqrt_sq hh.le]
    field_simp
    ring

variable {ι : Type*} [Fintype ι]

variable {w : ι → ℝ} (μ v : ι → ℝ)

theorem avg_add_const (hw : probability w) (c : ℝ) :
    avg w (fun i => μ i + c) = avg w μ + c := by
  simp only [avg, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw.2, one_mul]

theorem centered_expand (hw : probability w) (c : ℝ) :
    avg w (fun i => v i + (μ i - c)^2) = mixVar w μ v + (avg w μ - c)^2 := by
  have key : ∀ i, w i * (v i + (μ i - c)^2) =
      w i * v i + w i * μ i ^ 2 - w i * μ i * (2*c) + w i * c^2 :=
    fun i => by ring
  simp only [mixVar, avg, key, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hw.2]
  ring

theorem common_shift (hw : probability w) (c : ℝ) :
    mixVar w (fun i => μ i + c) v = mixVar w μ v := by
  have hh := centered_expand (fun i => μ i + c) v hw c
  simp only [avg_add_const μ hw, add_sub_cancel_right] at hh
  linarith only [hh, centered_expand μ v hw 0, show avg w (fun i => v i + (μ i - 0)^2) =
    avg w (fun i => v i + μ i ^ 2) by simp]

theorem avg_combine (u z x : ι → ℝ) (s t : ℝ) :
    avg (fun i => s * u i + t * z i) x = s * avg u x + t * avg z x := by
  simp only [avg, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem curvature (u z : ι → ℝ) (s t : ℝ) (hst : s+t=1) :
    mixVar (fun i => s * u i + t * z i) μ v =
      s * mixVar u μ v + t * mixVar z μ v + s*t*(avg u μ - avg z μ)^2 := by
  simp only [mixVar, avg_combine]
  rw [show s = 1 - t by linarith]
  ring

variable [DecidableEq ι]

theorem avg_edge (p h : ι) (t : ℝ) (x : ι → ℝ) :
    avg (edge p h t) x = t * x p + (1-t) * x h := by
  simp [avg, edge, add_mul, ite_mul, Finset.sum_add_distrib]

theorem edge_probability (p h : ι) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    probability (edge p h t) := by
  constructor
  · intro i
    have h0 := ht.1
    have h1 := sub_nonneg.mpr ht.2
    unfold edge
    split_ifs <;> positivity
  · simp [edge, Finset.sum_add_distrib]

theorem edge_variance (p h : ι) (t : ℝ) :
    mixVar (edge p h t) μ v = pairVar t (v p) (v h) (μ p) (μ h) := by
  simp only [mixVar, avg_edge, pairVar]
  ring

theorem heavy_sum (p : ι) (hw : probability w) :
    ∑ i ∈ Finset.univ.erase p, w i = 1 - w p := by
  have h := Finset.sum_erase_add Finset.univ w (Finset.mem_univ p)
  rw [hw.2] at h
  linarith

/-- Compare each two-species variance at the common centre of the entire mixture. -/
theorem min_heavy (p h : ι) (hw : probability w) (hp : w p < 1)
    (hmin : ∀ i, i ≠ p →
      pairVar (w p) (v p) (v h) (μ p) (μ h) ≤ pairVar (w p) (v p) (v i) (μ p) (μ i)) :
    pairVar (w p) (v p) (v h) (μ p) (μ h) ≤ mixVar w μ v := by
  let f := fun i => v i + (μ i - avg w μ)^2
  let k := pairVar (w p) (v p) (v h) (μ p) (μ h)
  have hh : ∀ i, i ≠ p → k ≤ w p * f p + (1 - w p) * f i := by
    intro i hi
    apply (hmin i hi).trans
    unfold f pairVar
    linarith only [sq_nonneg (w p * μ p + (1 - w p) * μ i - avg w μ)]
  have hi : ∑ i ∈ Finset.univ.erase p, w i * (k - w p * f p) ≤
      ∑ i ∈ Finset.univ.erase p, w i * f i * (1 - w p) := by
    apply Finset.sum_le_sum
    intro i hmem
    rw [mul_assoc, mul_comm (f i)]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr
      (hh i (Finset.mem_erase.mp hmem).1)) (hw.1 i)
  rw [← Finset.sum_mul, ← Finset.sum_mul, heavy_sum p hw, mul_comm] at hi
  have hj := (mul_le_mul_iff_of_pos_right (sub_pos.mpr hp)).mp hi
  have he : avg w f = mixVar w μ v := by
    simpa [f] using centered_expand μ v hw (avg w μ)
  unfold avg at he
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p)] at he
  change k ≤ _
  linarith only [hj, he]

theorem proton_mem (p : ι) (hw : probability w) : w p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hw.1 p, sub_nonneg.mp ((heavy_sum p hw) ▸
    (Finset.sum_nonneg (s := Finset.univ.erase p) (f := w) (fun i _ => hw.1 i)))⟩

theorem projection (p : ι) (hw : probability w) :
    w p * v p ≤ mixVar w μ v - ∑ i ∈ Finset.univ.erase p, w i * v i := by
  have h := centered_expand μ v hw (avg w μ)
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  have hh : avg w v ≤ mixVar w μ v := by
    rw [← h]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (hw.1 i)
  unfold avg at hh
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p)] at hh
  linarith only [hh]

theorem tier_two_floor (p : ι) (hw : probability w) {l : ℝ}
    (hl : ∀ i, i ≠ p → l ≤ v i) :
    w p * v p + (1 - w p) * l ≤ mixVar w μ v := by
  have h : (1 - w p) * l ≤ ∑ i ∈ Finset.univ.erase p, w i * v i := by
    rw [← heavy_sum p hw, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hl i (Finset.mem_erase.mp hi).1) (hw.1 i)
  linarith only [h, projection μ v p hw]

variable [Nontrivial ι]

theorem exists_heavy (p : ι) : (Finset.univ.erase p).Nonempty := by
  obtain ⟨i, hi⟩ := exists_ne p
  exact ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩

theorem choose_heavy (p : ι) (hw : probability w) :
    ∃ h, h ≠ p ∧ pairVar (w p) (v p) (v h) (μ p) (μ h) ≤ mixVar w μ v := by
  obtain ⟨h, hh, hmin⟩ := Finset.exists_min_image _
    (fun i => pairVar (w p) (v p) (v i) (μ p) (μ i)) (exists_heavy p)
  refine ⟨h, (Finset.mem_erase.mp hh).1, ?_⟩
  rcases (proton_mem p hw).2.eq_or_lt with hp | hp
  · obtain ⟨j, _, hj⟩ := Finset.exists_min_image _ v (exists_heavy p)
    have hlow := tier_two_floor μ v p hw (l := v j)
      (fun i hi => hj i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩))
    simpa [pairVar, hp] using hlow
  · exact min_heavy μ v p h hw hp fun i hi =>
      hmin i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)

theorem attained_min (p : ι) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ h, h ≠ p ∧
      IsLeast {a | ∃ w, probability w ∧ w p = t ∧ mixVar w μ v = a}
        (pairVar t (v p) (v h) (μ p) (μ h)) ∧
      ∀ i, i ≠ p → pairVar t (v p) (v h) (μ p) (μ h) ≤ pairVar t (v p) (v i) (μ p) (μ i) := by
  obtain ⟨h, hh, hmin⟩ := Finset.exists_min_image _
    (fun i => pairVar t (v p) (v i) (μ p) (μ i)) (exists_heavy p)
  have hne := (Finset.mem_erase.mp hh).1
  have hbest := fun i (hi : i ≠ p) => hmin i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
  refine ⟨h, hne, ⟨⟨edge p h t, edge_probability p h ht, ?_, edge_variance μ v p h t⟩, ?_⟩, hbest⟩
  · simp [edge, Ne.symm hne]
  · rintro _ ⟨w, hw, rfl, rfl⟩
    obtain ⟨i, hi, hv⟩ := choose_heavy μ v p hw
    exact (hbest i hi).trans hv

theorem edge_interval {a b x y cap : ℝ} (hb : b ≤ cap) (ha : cap < a) :
    endpoint a b x y cap ∈ Set.Ico (0 : ℝ) 1 ∧
    pairVar (endpoint a b x y cap) a b x y = cap ∧
    ∀ t : ℝ, t ≤ 1 → (pairVar t a b x y ≤ cap ↔ t ≤ endpoint a b x y cap) := by
  obtain ⟨he, hv, hi⟩ := rationalized_interval (b := a - b + (x-y)^2)
    (sq_nonneg (x-y)) (sub_nonneg.mpr hb) (by linarith)
  refine ⟨he, ?_, ?_⟩
  · unfold endpoint pairVar
    linarith only [hv]
  · intro t ht
    unfold endpoint
    rw [← hi t ht]
    unfold pairVar
    constructor <;> intro h <;> linarith only [h]

theorem binary_possible (p : ι) (cap t : ℝ) :
    t ∈ fractions p μ v cap ↔ t ∈ Set.Icc (0:ℝ) 1 ∧
      ∃ h, h ≠ p ∧ pairVar t (v p) (v h) (μ p) (μ h) ≤ cap := by
  constructor
  · rintro ⟨w, hw, rfl, hle⟩
    obtain ⟨h, hh, hv⟩ := choose_heavy μ v p hw
    exact ⟨proton_mem p hw, h, hh, hv.trans hle⟩
  · rintro ⟨ht,h,hh,hv⟩
    exact ⟨edge p h t, edge_probability p h ht, by simp [edge, Ne.symm hh],
      (edge_variance μ v p h t).le.trans hv⟩

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
theorem heavy_feasible {p : ι} {cap t : ℝ} (hp : cap < v p)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (h : ι)
    (hv : pairVar t (v p) (v h) (μ p) (μ h) ≤ cap) : v h ≤ cap := by
  by_contra! hbad
  have hright := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hbad.le)
  have hsq := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (μ p - μ h))
  unfold pairVar at hv
  rcases ht.1.eq_or_lt with hz|ht'
  · subst t
    simp only [zero_mul, one_mul, sub_zero, zero_add, add_zero] at hv
    exact hbad.not_ge hv
  · linarith only [hv, hright, hsq, mul_pos ht' (sub_pos.mpr hp)]

theorem exact_max {M : Type*} [Fintype M] (modelMean modelVar : M → ι → ℝ)
    (p : ι) (cap : ℝ) (hp : ∀ m, cap < modelVar m p)
    (hex : ∃ m h, h ≠ p ∧ modelVar m h ≤ cap) :
    ∃ m h, h ≠ p ∧ modelVar m h ≤ cap ∧
      IsGreatest {t | ∃ k, t ∈ fractions p (modelMean k) (modelVar k) cap}
        (endpoint (modelVar m p) (modelVar m h) (modelMean m p) (modelMean m h) cap) ∧
      ∀ k j, j ≠ p → modelVar k j ≤ cap →
        endpoint (modelVar k p) (modelVar k j) (modelMean k p) (modelMean k j) cap ≤
        endpoint (modelVar m p) (modelVar m h) (modelMean m p) (modelMean m h) cap := by
  classical
  let q := fun z : M × ι => endpoint (modelVar z.1 p) (modelVar z.1 z.2)
    (modelMean z.1 p) (modelMean z.1 z.2) cap
  let S := Finset.univ.filter (fun z : M × ι => z.2 ≠ p ∧ modelVar z.1 z.2 ≤ cap)
  have hmem (m : M) (i : ι) : (m,i) ∈ S ↔ i ≠ p ∧ modelVar m i ≤ cap := by simp [S]
  have hne : S.Nonempty := by
    obtain ⟨m,i,h⟩ := hex
    exact ⟨(m,i), (hmem m i).mpr h⟩
  obtain ⟨⟨m,i⟩,hmi,hmax⟩ := Finset.exists_max_image S q hne
  obtain ⟨hne', hvi⟩ := (hmem m i).mp hmi
  obtain ⟨he,hval,_⟩ := edge_interval (x := modelMean m p) (y := modelMean m i) hvi (hp m)
  refine ⟨m,i,hne',hvi,⟨⟨m, (binary_possible _ _ _ _ _).mpr
    ⟨⟨he.1, he.2.le⟩,i,hne',hval.le⟩⟩,?_⟩,
    fun k j hj hjv => hmax (k,j) ((hmem k j).mpr ⟨hj,hjv⟩)⟩
  rintro t ⟨k, ht⟩
  obtain ⟨ht',j,hj,hv⟩ := (binary_possible _ _ _ _ _).mp ht
  have hjv := heavy_feasible (modelMean k) (modelVar k) (hp k) ht' j hv
  apply le_trans _ (hmax (k,j) ((hmem k j).mpr ⟨hj,hjv⟩))
  exact ((edge_interval hjv (hp k)).2.2 t ht'.2).mp hv

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] (μ v : ι → ℝ)

theorem pure_available {p : ι} {cap : ℝ} (hp : v p ≤ cap) :
    IsGreatest (fractions p μ v cap) 1 := by
  obtain ⟨h,hh⟩ := exists_ne p
  refine ⟨(binary_possible _ _ _ _ _).mpr ⟨⟨zero_le_one, le_rfl⟩, h, hh, ?_⟩, ?_⟩
  · simpa [pairVar] using hp
  · intro t ht
    exact ((binary_possible _ _ _ _ _).mp ht).1.2

theorem none_available (p : ι) {cap : ℝ} (hall : ∀ j, cap < v j) :
    fractions p μ v cap = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨ht', h, _, hv⟩ := (binary_possible _ _ _ _ _).mp ht
  exact (hall h).not_ge (heavy_feasible μ v (hall p) ht' h hv)

omit [Nontrivial ι] in
theorem tier_two_fraction {p : ι} {l cap : ℝ} (hl : ∀ i, i ≠ p → l ≤ v i) (hp : l < v p)
    {t : ℝ} (ht : t ∈ fractions p μ v cap) :
    t ≤ min 1 ((cap - l) / (v p - l)) := by
  obtain ⟨w, hw, rfl, hv⟩ := ht
  apply le_min (proton_mem p hw).2
  rw [le_div_iff₀ (sub_pos.mpr hp)]
  linarith only [hv, tier_two_floor μ v p hw hl]

omit [Nontrivial ι] in
theorem tier_two_equal {p h : ι} (hne : h ≠ p) {cap : ℝ} (hvp : v p = v h)
    (hcap : v h ≤ cap) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    t ∈ fractions p (fun _ => 0) v cap := by
  refine ⟨edge p h t, edge_probability p h ht, by simp [edge,Ne.symm hne], ?_⟩
  rw [edge_variance, hvp]
  unfold pairVar
  linarith

omit [DecidableEq ι] [Nontrivial ι] in
theorem twins {u z : ι → ℝ} (hz : probability z) (hmeans : avg u μ ≠ avg z μ)
    (hv : mixVar u μ v ≠ mixVar z μ v) :
    let shift := avg u μ - avg z μ
    shift ≠ 0 ∧ avg z (fun i => μ i + shift) = avg u μ ∧
      mixVar u μ v ≠ mixVar z (fun i => μ i + shift) v := by
  dsimp only
  rw [avg_add_const μ hz, common_shift μ v hz]
  exact ⟨sub_ne_zero.mpr hmeans, by ring, hv⟩

omit [Nontrivial ι] in
theorem pure_twins (p h : ι) (hv : v p ≠ v h) :
    mixVar (edge p h 1) μ v ≠ mixVar (edge p h 0) μ v := by
  simpa [edge_variance, pairVar] using hv

omit [DecidableEq ι] [Nontrivial ι] in
theorem widen {u : ι → ℝ} (hu : ∀ i, u i ≤ v i) (p : ι) (cap : ℝ) :
    fractions p μ v cap ⊆ fractions p μ u cap := by
  rintro _ ⟨w,hw,rfl,hv⟩
  have h : avg w u ≤ avg w v :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (hw.1 i)
  refine ⟨w,hw,rfl,?_⟩
  unfold mixVar at hv ⊢
  linarith only [h,hv]

omit [DecidableEq ι] [Nontrivial ι] in
theorem stretch (p : ι) (cap δ ε : ℝ) (hε : |ε| ≤ δ) (hδ : δ < 1) :
    fractions p μ (fun i => ((1+ε) * v i)^2) cap ⊆
      fractions p μ (fun i => ((1+ -δ) * v i)^2) cap := by
  apply widen
  intro i
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith)
    (by linarith [(abs_le.mp hε).1]) _) (sq_nonneg _)

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
theorem orthant (σ : ι → ℝ) (hσ : ∀ i, 0 ≤ σ i) (cost : (ι → ℝ) → ℝ)
    {δ ε : ℝ} (hε : |ε| ≤ δ) :
    {r | ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ cost (fun i => (1+ε) * σ i + d i) = r} ⊆
    {r | ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ cost (fun i => (1+ -δ) * σ i + d i) = r} := by
  rintro _ ⟨d, hd, rfl⟩
  refine ⟨fun i => d i + (δ + ε) * σ i, fun i => add_nonneg (hd i)
    (mul_nonneg (by linarith [(abs_le.mp hε).1]) (hσ i)), ?_⟩
  congr 1
  funext i
  ring

end

theorem massVar_decreasing {vp vf β γ A : ℝ} (hp : vf ≤ vp)
    (hA : A ∈ Set.Icc (1:ℝ) 56) (hβ : 0 < β) (hγ : β ≤ γ) :
    massVar vp vf γ A ≤ massVar vp vf β A := by
  have h56 : 0 < Real.log 56 := Real.log_pos (by norm_num)
  have ha := Real.log_nonneg hA.1
  have hb := Real.log_le_log (zero_lt_one.trans_le hA.1) hA.2
  have hx := sub_nonneg.mpr ((div_le_one h56).mpr hb)
  have hy := sub_le_self (1:ℝ) (div_nonneg ha h56.le)
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge_of_imp hx hy hγ
      (fun _ hz => False.elim ((hβ.trans_le hγ).ne' hz))) (sub_nonneg.mpr hp)) _

end AirShower
