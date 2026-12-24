import Submission.P4D.Port436
import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

noncomputable section

/-! An explicit parameter-only horn deformation, spatially cut off by an
actual Urysohn function. The parameter simplex is the native StdSimplex, not
a new abstract carrier with a retraction certificate. Positive dimensions are
handled explicitly; the zero-simplex horn is empty. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle
namespace HornSpatial

open Set Topology Finset Convexity
open scoped ContinuousMap BigOperators

/-- The native standard n-simplex, with its native topology and weights. -/
abbrev Simplex (n : ℕ) := StdSimplex ℝ (Fin (n+1))

/-- The kth geometric horn consists of all faces except the kth face. -/
def horn {n : ℕ} (k : Fin (n+1)) : Set (Simplex n) :=
  {p | ∃ j, j ≠ k ∧ p.weights j = 0}

/-- The geometric horn is an actual closed subset of the native simplex. -/
theorem isClosed_horn {n : ℕ} (k : Fin (n+1)) : IsClosed (horn k) := by
  classical
  have h : horn k = ⋃ j : {j : Fin (n+1) // j ≠ k}, {p | p.weights j = 0} := by
    ext p
    simp only [horn, mem_ofPred_eq, mem_iUnion, Subtype.exists, exists_prop]
  rw [h]
  exact isClosed_iUnion_of_finite (fun j ↦ isClosed_eq (StdSimplex.continuous_weights_apply ℝ j.val) continuous_const)

/-- In dimension zero there is no nonmissing face. -/
theorem zero_horn_eq_empty (k : Fin 1) : horn k = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro p ⟨j, hj, _⟩
  exact hj (Fin.ext (by omega))

private theorem other_nonempty {n : ℕ} (k : Fin (n+2)) :
    (Finset.univ.erase k).Nonempty := by
  obtain ⟨j, hj⟩ := exists_ne k
  exact ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩⟩

/-- Least barycentric weight among the nonmissing-face coordinates. -/
def leastOther {n : ℕ} (k : Fin (n+2)) (p : Simplex (n+1)) : ℝ :=
  (Finset.univ.erase k).inf' (other_nonempty k) (fun j ↦ p.weights j)

private theorem leastOther_nonneg {n : ℕ} (k : Fin (n+2)) (p : Simplex (n+1)) :
    0 ≤ leastOther k p :=
  Finset.le_inf' _ _ (fun j _ ↦ p.weights_nonneg j)

private theorem leastOther_le {n : ℕ} (k : Fin (n+2)) (p : Simplex (n+1))
    (j : Fin (n+2)) (hj : j ≠ k) : leastOther k p ≤ p.weights j :=
  Finset.inf'_le _ (mem_erase.mpr ⟨hj, mem_univ _⟩)

private theorem continuous_leastOther {n : ℕ} (k : Fin (n+2)) :
    Continuous (leastOther k) :=
  Continuous.finset_inf'_apply _ (fun j _ ↦ StdSimplex.continuous_weights_apply ℝ j)

private theorem leastOther_eq_zero {n : ℕ} (k : Fin (n+2))
    {p : Simplex (n+1)} (hp : p ∈ horn k) : leastOther k p = 0 := by
  obtain ⟨j, hj, hz⟩ := hp
  exact le_antisymm (hz ▸ leastOther_le k p j hj) (leastOther_nonneg k p)

private def flowWeights {n : ℕ} (k : Fin (n+2)) (s : unitInterval)
    (p : Simplex (n+1)) (j : Fin (n+2)) : ℝ :=
  p.weights j - (s : ℝ) * leastOther k p +
    if j = k then (n+2 : ℕ) * ((s : ℝ) * leastOther k p) else 0

private theorem flowWeights_nonneg {n : ℕ} (k : Fin (n+2)) (s : unitInterval)
    (p : Simplex (n+1)) (j : Fin (n+2)) : 0 ≤ flowWeights k s p j := by
  have hm := leastOther_nonneg k p
  have hs0 := unitInterval.nonneg s
  have hs1 := unitInterval.le_one s
  have hum : 0 ≤ (s : ℝ) * leastOther k p := mul_nonneg hs0 hm
  have hcount : (1 : ℝ) ≤ (n+2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n+2)
  by_cases hj : j=k
  · simp only [flowWeights, ite_eq_left hj]
    have hp0 := p.weights_nonneg j
    nlinarith
  · simp only [flowWeights, ite_eq_right hj, add_zero]
    exact sub_nonneg.mpr ((mul_le_of_le_one_left hm hs1).trans (leastOther_le k p j hj))

private theorem sum_flowWeights {n : ℕ} (k : Fin (n+2)) (s : unitInterval)
    (p : Simplex (n+1)) : ∑ j, flowWeights k s p j = 1 := by
  classical
  simp only [flowWeights, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    p.total_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Explicit continuous strong deformation of the native positive-dimensional
simplex onto its kth horn, by subtracting the least non-k weight. -/
def deformation {n : ℕ} (k : Fin (n+2)) :
    C(unitInterval × Simplex (n+1), Simplex (n+1)) := by
  let f : unitInterval × Simplex (n+1) → Simplex (n+1) := fun q ↦
    { weights := Finsupp.equivFunOnFinite.symm (flowWeights k q.1 q.2)
      nonneg := fun j ↦ by simpa using flowWeights_nonneg k q.1 q.2 j
      total := by simpa [Finsupp.sum_fintype] using sum_flowWeights k q.1 q.2 }
  refine ⟨f, ?_⟩
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+2))).continuous_iff]
  apply continuous_pi
  intro j
  change Continuous (fun q : unitInterval × Simplex (n+1) ↦ flowWeights k q.1 q.2 j)
  unfold flowWeights
  have hp : Continuous (fun q : unitInterval × Simplex (n+1) ↦ q.2.weights j) :=
    (StdSimplex.continuous_weights_apply ℝ j).comp continuous_snd
  have hm : Continuous (fun q : unitInterval × Simplex (n+1) ↦
      (q.1 : ℝ) * leastOther k q.2) :=
    (continuous_subtype_val.comp continuous_fst).mul
    ((continuous_leastOther k).comp continuous_snd)
  exact (hp.sub hm).add (by split_ifs <;> fun_prop)

@[simp] theorem deformation_weights {n : ℕ} (k : Fin (n+2))
    (s : unitInterval) (p : Simplex (n+1)) (j : Fin (n+2)) :
    (deformation k (s,p)).weights j = p.weights j - (s : ℝ) * leastOther k p +
      if j = k then (n+2 : ℕ) * ((s : ℝ) * leastOther k p) else 0 := rfl

@[simp] theorem deformation_zero {n : ℕ} (k : Fin (n+2)) (p : Simplex (n+1)) :
    deformation k (0,p) = p := by
  ext j
  simp only [deformation_weights]
  norm_num

/-- Every horn point is fixed at every deformation time. -/
theorem deformation_fixed {n : ℕ} (k : Fin (n+2)) (s : unitInterval)
    {p : Simplex (n+1)} (hp : p ∈ horn k) : deformation k (s,p) = p := by
  ext j
  rw [deformation_weights]
  simp only [leastOther_eq_zero k hp, mul_zero, sub_zero]
  split_ifs <;> simp

/-- At time one an actual non-k coordinate vanishes. -/
theorem deformation_one_mem_horn {n : ℕ} (k : Fin (n+2)) (p : Simplex (n+1)) :
    deformation k (1,p) ∈ horn k := by
  obtain ⟨j, hj, hm⟩ := Finset.exists_mem_eq_inf' (other_nonempty k) (fun i ↦ p.weights i)
  have hjk : j ≠ k := (mem_erase.mp hj).1
  refine ⟨j, hjk, ?_⟩
  rw [deformation_weights]
  change p.weights j - (1 : ℝ) * leastOther k p +
    (if j = k then (n+2 : ℕ) * ((1 : ℝ) * leastOther k p) else 0) = 0
  simp only [ite_eq_right hjk, add_zero, one_mul]
  exact sub_eq_zero.mpr hm.symm

/-- Genuine horn/spatial-neighbourhood deformation. A closed spatial set C
and open U containing it produce a smaller closed neighbourhood closure V.
The whole spatial coordinate remains unchanged; the endpoint enters the union
(horn × M) ∪ (simplex × U), and both required fixed sets are retained. -/
theorem exists_horn_spatial_deformation {n : ℕ} (k : Fin (n+2))
    {M : Type*} [TopologicalSpace M] [NormalSpace M]
    (C U : Set M) (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ (V : Set M) (D : C(unitInterval × (Simplex (n+1) × M), Simplex (n+1) × M)),
      IsOpen V ∧ C ⊆ V ∧ closure V ⊆ U ∧
      (∀ p x, D (0,(p,x)) = (p,x)) ∧
      (∀ s p x, (D (s,(p,x))).2 = x) ∧
      (∀ p x, D (1,(p,x)) ∈ (horn k ×ˢ univ) ∪ (univ ×ˢ U)) ∧
      (∀ s p x, p ∈ horn k → D (s,(p,x)) = (p,x)) ∧
      ∀ s p x, x ∈ closure V → D (s,(p,x)) = (p,x) := by
  obtain ⟨V, hV, hCV, hVU⟩ := normal_exists_closure_subset hC hU hCU
  obtain ⟨f, hf0, hf1, hf⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_closure hU.isClosed_compl
    (disjoint_left.mpr fun x hx hn ↦ hn (hVU hx))
  let kap : C(M, unitInterval) := ⟨fun x ↦ ⟨f x, hf x⟩, f.continuous.subtype_mk _⟩
  let time : unitInterval × (Simplex (n+1) × M) → unitInterval :=
    fun q ↦ ⟨(q.1 : ℝ) * (kap q.2.2 : ℝ),
      mul_nonneg q.1.property.1 (kap q.2.2).property.1,
      (mul_le_mul_of_nonneg_left (kap q.2.2).property.2 q.1.property.1).trans
        (by simpa only [mul_one] using q.1.property.2)⟩
  have htime : Continuous time :=
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (kap.continuous.comp
        (continuous_snd.comp continuous_snd)))).subtype_mk _
  let D : C(unitInterval × (Simplex (n+1) × M), Simplex (n+1) × M) :=
    ⟨fun q ↦ (deformation k (time q,q.2.1),q.2.2),
      ((deformation k).continuous.comp
        (htime.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)⟩
  refine ⟨V, D, hV, hCV, hVU, ?_, ?_, ?_, ?_, ?_⟩
  · intro p x
    have ht : time (0,(p,x)) = 0 := Subtype.ext (by simp [time])
    change (deformation k (time (0,(p,x)),p),x) = (p,x)
    rw [ht,deformation_zero]
  · intro s p x
    rfl
  · intro p x
    by_cases hx : x ∈ U
    · exact Or.inr ⟨mem_univ _,hx⟩
    · have ht : time (1,(p,x)) = 1 := Subtype.ext (by
        change (1 : ℝ) * f x = 1
        have hh : f x = 1 := hf1 hx
        rw [hh, one_mul])
      left
      refine ⟨?_,mem_univ _⟩
      change deformation k (time (1,(p,x)),p) ∈ horn k
      rw [ht]
      exact deformation_one_mem_horn k p
  · intro s p x hp
    change (deformation k (time (s,(p,x)),p),x) = (p,x)
    rw [deformation_fixed k _ hp]
  · intro s p x hx
    have ht : time (s,(p,x)) = 0 := Subtype.ext (by
      change (s : ℝ) * f x = 0
      have hh : f x = 0 := hf0 hx
      rw [hh, mul_zero])
    change (deformation k (time (s,(p,x)),p),x) = (p,x)
    rw [ht,deformation_zero]

/-- The closed-cover version actually needed for pasting original horn and
spatial representatives: the endpoint lies in a larger closed spatial region F,
while the smaller closed neighbourhood closure V is fixed. No claim that all
of the larger closed union is fixed is made. -/
theorem exists_closed_horn_spatial_deformation {n : ℕ} (k : Fin (n+2))
    {M : Type*} [TopologicalSpace M] [NormalSpace M]
    (C U : Set M) (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ (V F : Set M)
      (D : C(unitInterval × (Simplex (n+1) × M), Simplex (n+1) × M)),
      IsOpen V ∧ C ⊆ V ∧ IsClosed F ∧ closure V ⊆ interior F ∧ F ⊆ U ∧
      IsClosed ((horn k ×ˢ (univ : Set M)) ∪ (univ ×ˢ F)) ∧
      (∀ p x, D (0,(p,x)) = (p,x)) ∧
      (∀ s p x, (D (s,(p,x))).2 = x) ∧
      (∀ p x, D (1,(p,x)) ∈ (horn k ×ˢ univ) ∪ (univ ×ˢ F)) ∧
      (∀ s p x, p ∈ horn k → D (s,(p,x)) = (p,x)) ∧
      ∀ s p x, x ∈ closure V → D (s,(p,x)) = (p,x) := by
  obtain ⟨W, hW, hCW, hWU⟩ := normal_exists_closure_subset hC hU hCU
  obtain ⟨V, D, hV, hCV, hVW, hzero, hphysical, hlast, hhorn, hfixed⟩ :=
    exists_horn_spatial_deformation k C W hC hW hCW
  refine ⟨V, closure W, D, hV, hCV, isClosed_closure,
    hVW.trans (interior_maximal subset_closure hW), hWU,
    ((isClosed_horn k).prod isClosed_univ).union (isClosed_univ.prod isClosed_closure),
    hzero, hphysical, ?_, hhorn, hfixed⟩
  intro p x
  rcases hlast p x with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.1, subset_closure h.2⟩

/-- A nonvacuous four-dimensional spatial instance: the closed unit ball lies
in a smaller fixed neighbourhood inside the open radius-two ball, whereas an
interior interval-simplex point outside that spatial ball really moves. -/
theorem exists_fourdimensional_model :
    ∃ (V : Set (Fin 4 → ℝ))
      (D : C(unitInterval × (Simplex 1 × (Fin 4 → ℝ)), Simplex 1 × (Fin 4 → ℝ))),
      IsOpen V ∧ Metric.closedBall 0 1 ⊆ V ∧ closure V ⊆ Metric.ball 0 2 ∧
      (∀ s p x, x ∈ Metric.closedBall 0 1 → D (s,(p,x)) = (p,x)) ∧
      ∃ p : Simplex 1, p ∉ horn (0 : Fin 2) ∧
        D (1,(p,(fun _ ↦ 3))) ≠ (p,(fun _ ↦ 3)) := by
  have hsub : Metric.closedBall (0 : Fin 4 → ℝ) 1 ⊆ Metric.ball 0 2 := by
    intro x hx
    rw [Metric.mem_closedBall] at hx
    rw [Metric.mem_ball]
    exact hx.trans_lt (by norm_num)
  obtain ⟨V, F, D, hV, hCV, _, hVF, hFU, _, _, _, hlast, _, hfix⟩ :=
    exists_closed_horn_spatial_deformation (0 : Fin 2)
      (Metric.closedBall (0 : Fin 4 → ℝ) 1) (Metric.ball 0 2)
      Metric.isClosed_closedBall Metric.isOpen_ball hsub
  let p : Simplex 1 :=
    { weights := Finsupp.equivFunOnFinite.symm (fun _ ↦ (1/2 : ℝ))
      nonneg := fun _ ↦ by norm_num
      total := by simp [Finsupp.sum_fintype] }
  have hp : p ∉ horn (0 : Fin 2) := by
    rintro ⟨j, _, hj⟩
    change (1/2 : ℝ) = 0 at hj
    norm_num at hj
  have hout : (fun _ : Fin 4 ↦ (3 : ℝ)) ∉ Metric.ball 0 2 := by
    intro hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h := norm_le_pi_norm (fun _ : Fin 4 ↦ (3 : ℝ)) (0 : Fin 4)
    norm_num only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h
    linarith
  refine ⟨V, D, hV, hCV, hVF.trans (interior_subset.trans hFU), ?_, p, hp, ?_⟩
  · intro s q x hx
    exact hfix s q x (subset_closure (hCV hx))
  · intro heq
    have h := hlast p (fun _ ↦ 3)
    rw [heq] at h
    rcases h with h | h
    · exact hp h.1
    · exact hout (hFU h.2)

end HornSpatial
end PunctureSmoothing.Microbundle
