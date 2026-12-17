-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AirShower.Defs.Cascade
public import AirShower.Proofs.Elimination
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

public section
noncomputable section
namespace AirShower

open Matrix Set
variable {C M0 Nb Nν : Type*} [Fintype C] [Fintype M0] [Fintype Nb] [Fintype Nν]



/-- All feasible right-hand sides of a fixed finite linear system form a closed set. -/
theorem closed_rhs {R J X : Type*} [Fintype R] [Fintype J] [TopologicalSpace X]
    (A : Matrix R J ℝ) (b : X → R → ℝ) (hb : Continuous b) :
    IsClosed {z | ∃ x, A *ᵥ x ≤ b z} := by
  simp only [system_feasible, Set.ofPred_forall]
  apply isClosed_iInter
  intro y
  apply isClosed_iInter
  intro _
  apply isClosed_iInter
  intro _
  exact isClosed_le continuous_const (continuous_const.dotProduct hb)

namespace CascadeData

variable (D : CascadeData C M0 Nb Nν)
omit [Fintype Nb] [Fintype Nν]

/-- Evaluate the seven groups of rows before specializing the scale to one. -/
theorem scaled_system (τ : ℝ) (q : M0 → ℝ) (s : ℝ) :
    D.sysA *ᵥ q ≤ s • D.sysB τ ↔
      (∀ j, 0 ≤ q j) ∧
      (∀ i, (D.Ttot *ᵥ (D.Psi *ᵥ q)) i ≤ s * (D.Jobs i + τ * D.sigJ i)) ∧
      (∀ i, -(D.Ttot *ᵥ (D.Psi *ᵥ q)) i ≤ s * (-D.Jobs i + τ * D.sigJ i)) ∧
      (∀ i, (D.Tp *ᵥ (D.Psi *ᵥ q)) i ≤ D.wpmax i * (D.Ttot *ᵥ (D.Psi *ᵥ q)) i) ∧
      (∀ j, (D.Tnu *ᵥ (D.Psi *ᵥ q)) j ≤ s * D.Jcap j) ∧
      D.tgam ⬝ᵥ (D.Psi *ᵥ q) ≤ s * D.omcap ∧
      D.elum ⬝ᵥ (D.Psi *ᵥ q) ≤ s * D.Lmax := by
  classical
  simp only [Pi.le_def, Sum.forall, sysA, sysB, sysB0, sysBτ, mulVec, of_apply,
    Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, Pi.add_apply, smul_eq_mul, neg_dotProduct,
    single_dotProduct, one_mul, sub_dotProduct, smul_dotProduct, mul_zero, add_zero,
    neg_nonpos, sub_nonpos, dotProduct_mulVec, forall_const]
  rfl

theorem stacked (τ : ℝ) :
    D.feas τ = {q | D.sysA *ᵥ q ≤ D.sysB τ} := by
  ext q
  have hh := D.scaled_system τ q 1
  simp only [one_smul, one_mul] at hh
  rw [Set.mem_ofPred, hh]
  simp only [feas, Set.mem_ofPred, abs_le, forall_and]
  have hp (a b c : ℝ) : -c ≤ a - b ↔ -a ≤ -b + c := by constructor <;> intro h <;> linarith
  have hq (a b c : ℝ) : a - b ≤ c ↔ a ≤ b + c := by constructor <;> intro h <;> linarith
  simp only [hp, hq]
  tauto

theorem compact_lum_box (hlum : ∀ j, 0 < D.lumCoeff j)
    (S : Set (M0 → ℝ)) (L : ℝ) (hS : IsClosed S)
    (hq : ∀ q ∈ S, 0 ≤ q ∧ D.elum ⬝ᵥ (D.Psi *ᵥ q) ≤ L) : IsCompact S := by
  apply (isCompact_Icc (a := (0 : M0 → ℝ)) (b := fun j => L / D.lumCoeff j)).of_isClosed_subset hS
  intro q h
  obtain ⟨hn,hb⟩ := hq q h
  refine ⟨hn, fun j => ?_⟩
  rw [le_div_iff₀ (hlum j), mul_comm]
  rw [dotProduct_mulVec] at hb
  apply le_trans _ hb
  exact Finset.single_le_sum (f := fun k => D.lumCoeff k * q k)
    (fun k _ => mul_nonneg (hlum k).le (hn k)) (Finset.mem_univ _)

theorem compact_feas (hlum : ∀ j, 0 < D.lumCoeff j) (τ : ℝ) : IsCompact (D.feas τ) := by
  apply D.compact_lum_box hlum _ D.Lmax
  · rw [D.stacked]
    exact isClosed_le (continuous_const.matrix_mulVec continuous_id) continuous_const
  · exact fun q hq => ⟨hq.1, hq.2.2.2.2.2⟩

theorem convex_feas (τ : ℝ) : Convex ℝ (D.feas τ) := by
  rw [D.stacked]
  intro x hx y hy a b ha hb hab
  change D.sysA *ᵥ (a • x + b • y) ≤ D.sysB τ
  rw [mulVec_add, mulVec_smul, mulVec_smul]
  apply le_trans (add_le_add (smul_le_smul_of_nonneg_left hx ha)
    (smul_le_smul_of_nonneg_left hy hb))
  rw [← add_smul, hab, one_smul]

end CascadeData

theorem thm_2_9_2_proved (D : CascadeData C M0 Nb Nν) (hlum : ∀ j, 0 < D.lumCoeff j) (τ : ℝ) :
    D.feas τ = {q | D.sysA *ᵥ q ≤ D.sysB τ} ∧ Convex ℝ (D.feas τ) ∧ IsCompact (D.feas τ) ∧
      (D.feas τ = ∅ ↔
        ∃ y : CascadeData.Row M0 Nb Nν → ℝ, 0 ≤ y ∧ y ᵥ* D.sysA = 0 ∧ y ⬝ᵥ D.sysB τ < 0) := by
  refine ⟨D.stacked τ, D.convex_feas τ, D.compact_feas hlum τ, ?_⟩
  rw [D.stacked, finite_farkas]

theorem thm_2_9_2_tmin_proved (D : CascadeData C M0 Nb Nν) (hlum : ∀ j, 0 < D.lumCoeff j)
    (hne : D.tolSet.Nonempty) :
    ∃ τmin, IsLeast D.tolSet τmin ∧ IsLeast (Prod.snd '' D.tauLP) τmin := by
  have heq (t : ℝ) := (thm_2_9_2_proved D hlum t).1
  have hset : D.tolSet = Ici 0 ∩ {t | ∃ q, D.sysA *ᵥ q ≤ D.sysB t} := by
    ext t
    simp only [CascadeData.tolSet, heq, Set.Nonempty, mem_inter_iff, mem_Ici, mem_ofPred]
  have hclosed : IsClosed D.tolSet := by
    rw [hset]
    apply isClosed_Ici.inter
    apply closed_rhs D.sysA D.sysB
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hb : BddBelow D.tolSet := ⟨0,fun _ h => h.1⟩
  have hleast : IsLeast D.tolSet (sInf D.tolSet) :=
    ⟨hclosed.csInf_mem hne hb, fun _ h => csInf_le hb h⟩
  have hproj : Prod.snd '' D.tauLP = D.tolSet := by
    rw [hset]
    ext t
    constructor
    · rintro ⟨⟨q,t⟩,⟨ht,hq⟩,rfl⟩
      refine ⟨ht,q,fun r => ?_⟩
      exact sub_le_iff_le_add.mp (hq r)
    · rintro ⟨ht,q,hq⟩
      exact ⟨(q,t), ⟨ht, fun r => sub_le_iff_le_add.mpr (hq r)⟩, rfl⟩
  exact ⟨_, hleast, hproj.symm ▸ hleast⟩

end AirShower
