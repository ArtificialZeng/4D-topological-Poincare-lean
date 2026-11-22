import B7PositiveFaceReads
import Mathlib.Topology.CompactOpen

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval Function DifferentialGeometry.Topology
open scoped ContinuousMap
namespace Poincare4D.B7PositiveFaceCover
open B7PositiveRoot

def blend (u t v : I) : I :=
  ⟨(1-(u : ℝ))*(t : ℝ)+(u : ℝ)*(v : ℝ), by
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr u.2.2) t.2.1) (mul_nonneg u.2.1 v.2.1), by
    nlinarith [mul_nonneg (sub_nonneg.mpr u.2.2) (sub_nonneg.mpr t.2.2),
      mul_nonneg u.2.1 (sub_nonneg.mpr v.2.2)]⟩

theorem continuous_blend : Continuous (fun p : I × (I × I) => blend p.1 p.2.1 p.2.2) := by
  apply Continuous.subtype_mk
  fun_prop

@[simp] theorem blend_zero (t v : I) : blend 0 t v = t := by
  apply Subtype.ext
  change (1-(0 : ℝ))*(t : ℝ)+0*(v : ℝ) = _
  ring

@[simp] theorem blend_one (t v : I) : blend 1 t v = v := by
  apply Subtype.ext
  change (1-(1 : ℝ))*(t : ℝ)+1*(v : ℝ) = _
  ring

@[simp] theorem blend_same (u t : I) : blend u t t = t := by
  apply Subtype.ext
  change (1-(u : ℝ))*(t : ℝ)+(u : ℝ)*(t : ℝ) = _
  ring

theorem blend_le (u t v : I) {x : ℝ} (ht : (t : ℝ) ≤ x) (hv : (v : ℝ) ≤ x) :
    (blend u t v : ℝ) ≤ x := by
  have hu := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr u.2.2)
  have hu' := mul_le_mul_of_nonneg_left hv u.2.1
  change (1-(u : ℝ))*(t : ℝ)+(u : ℝ)*(v : ℝ) ≤ x
  linarith only [hu,hu']

theorem le_blend (u t v : I) {x : ℝ} (ht : x ≤ (t : ℝ)) (hv : x ≤ (v : ℝ)) :
    x ≤ (blend u t v : ℝ) := by
  have hu := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr u.2.2)
  have hu' := mul_le_mul_of_nonneg_left hv u.2.1
  change x ≤ (1-(u : ℝ))*(t : ℝ)+(u : ℝ)*(v : ℝ)
  linarith only [hu,hu']

def tailTarget (t : I) : I :=
  ⟨max 0 (min 1 (5*(t : ℝ)-2)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem continuous_tailTarget : Continuous tailTarget := by
  apply Continuous.subtype_mk
  fun_prop

theorem tailTarget_left {t : I} (ht : (t : ℝ) ≤ 2/5) : tailTarget t = 0 := by
  apply Subtype.ext
  change max 0 (min 1 (5*(t : ℝ)-2)) = 0
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem tailTarget_right {t : I} (ht : 3/5 ≤ (t : ℝ)) : tailTarget t = 1 := by
  apply Subtype.ext
  change max 0 (min 1 (5*(t : ℝ)-2)) = 1
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

def tailMove (u t : I) : I := blend u t (tailTarget t)

theorem continuous_tailMove : Continuous (fun p : I × I => tailMove p.1 p.2) :=
  continuous_blend.comp (continuous_fst.prodMk
    (continuous_snd.prodMk (continuous_tailTarget.comp continuous_snd)))

theorem tailMove_end (u : I) (e : Bool) : tailMove u (endTime e) = endTime e := by
  cases e
  · change blend u 0 (tailTarget 0) = 0
    rw [tailTarget_left (show (0 : ℝ) ≤ 2/5 by norm_num), blend_same]
  · change blend u 1 (tailTarget 1) = 1
    rw [tailTarget_right (show (3/5 : ℝ) ≤ 1 by norm_num), blend_same]

theorem tailMove_mem (u : I) {t : I} (h : t ∈ tails) : tailMove u t ∈ tails := by
  rcases h with hl | hr
  · left
    have hn : (blend u t 0 : ℝ) ≤ (t : ℝ) := blend_le _ _ _ le_rfl t.2.1
    unfold tailMove
    rw [tailTarget_left hl.le]
    exact hn.trans_lt hl
  · right
    have hn : (t : ℝ) ≤ (blend u t 1 : ℝ) := le_blend _ _ _ le_rfl t.2.2
    unfold tailMove
    rw [tailTarget_right hr.le]
    exact hr.trans_le hn

theorem tailMove_one_end (e : Bool) {t : I} (h : t ∈ overlapBand e) :
    tailMove 1 t = endTime e := by
  unfold tailMove
  rw [blend_one]
  cases e
  · exact tailTarget_left (show (t : ℝ) < 2/5 from h.2).le
  · exact tailTarget_right (show (3/5 : ℝ) < (t : ℝ) from h.1).le

variable {n : ℕ} (s : Fin n → Bool) (k : Fin n)

def cellMove (u : I) (c : BoundaryCells n) : BoundaryCells n :=
  ⟨c.1,(c.2.1,if c.1 = k then tailMove u c.2.2 else c.2.2)⟩

private theorem cellMove_attach (u : I) (a : BoundaryTrace n) :
    cellMove k u (attachCell s a) = attachCell s a := by
  change @Sigma.mk (Fin n) (fun _ => TorusCylinder) a.1.1 ((cylinderEnd (s a.1.1) a.1.2 a.2).1,
    if a.1.1 = k then tailMove u (cylinderEnd (s a.1.1) a.1.2 a.2).2
    else (cylinderEnd (s a.1.1) a.1.2 a.2).2) = _
  apply congrArg (Sigma.mk a.1.1)
  refine Prod.ext rfl ?_
  change (if a.1.1 = k then tailMove u (cylinderEnd (s a.1.1) a.1.2 a.2).2
    else (cylinderEnd (s a.1.1) a.1.2 a.2).2) = (cylinderEnd (s a.1.1) a.1.2 a.2).2
  rw [cylinderEnd_time]
  split
  · exact tailMove_end u a.1.2
  · rfl

private theorem continuous_cellMove :
    Continuous (fun p : BoundaryCells n × I => cellMove k p.2 p.1) := by
  let h : BoundaryCells n × I ≃ₜ (Σ _ : Fin n, TorusCylinder × I) :=
    Homeomorph.sigmaProdDistrib
  let f := fun p : Σ _ : Fin n, TorusCylinder × I => cellMove k p.2.2 ⟨p.1,p.2.1⟩
  have hf : Continuous f := by
    apply continuous_sigma
    intro j
    have hj : Continuous (@Sigma.mk (Fin n) (fun _ => TorusCylinder) j) := continuous_sigmaMk
    by_cases he : j = k
    · have hm := continuous_tailMove.comp (continuous_snd.prodMk
        (continuous_snd.comp (continuous_fst : Continuous (Prod.fst : TorusCylinder × I → TorusCylinder))))
      change Continuous (fun a : TorusCylinder × I => cellMove k a.2 ⟨j,a.1⟩)
      simp only [cellMove, ite_eq_left he]
      exact hj.comp ((continuous_fst.comp continuous_fst).prodMk hm)
    · change Continuous (fun a : TorusCylinder × I => cellMove k a.2 ⟨j,a.1⟩)
      simp only [cellMove, ite_eq_right he]
      exact hj.comp (continuous_fst : Continuous (Prod.fst : TorusCylinder × I → TorusCylinder))
  exact hf.comp h.continuous

private def pushSum (u : I) : Representatives n → X s :=
  Sum.elim (fun c => cell s (cellMove k u c)) (outside s)

private theorem pushSum_rel (u : I) (a b : Representatives n)
    (h : adjunctionRel (attachCell s) attachOutside a b) : pushSum s k u a = pushSum s k u b := by
  obtain ⟨p, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
  · change cell s (cellMove k u (attachCell s p)) = outside s (attachOutside p)
    rw [cellMove_attach]
    exact adjunction_coherence _ _ p
  · change outside s (attachOutside p) = cell s (cellMove k u (attachCell s p))
    rw [cellMove_attach]
    exact (adjunction_coherence _ _ p).symm

def push (u : I) : X s → X s := Quot.lift (pushSum s k u) (pushSum_rel s k u)

theorem push_outside (u : I) (p : OutsideRim n) : push s k u (outside s p) = outside s p := rfl

theorem push_cell (u : I) (c : BoundaryCells n) :
    push s k u (cell s c) = cell s (cellMove k u c) := rfl

theorem push_selected (u : I) (p : TorusPhases) (t : I) :
    push s k u (atCylinder s k (p,t)) = atCylinder s k (p,tailMove u t) := by
  change cell s (cellMove k u ⟨k,(p,t)⟩) = _
  simp [cellMove,atCylinder]

theorem continuous_push : Continuous (fun p : I × X s => push s k p.1 p.2) := by
  have hc : Continuous (fun p : BoundaryCells n × I => cell s (cellMove k p.2 p.1)) :=
    (continuous_adjunctionCell _ _).comp (continuous_cellMove k)
  have ho : Continuous (fun p : OutsideRim n × I => outside s p.1) :=
    (continuous_adjunctionLower _ _).comp continuous_fst
  have h : Continuous (fun p : (BoundaryCells n × I) ⊕ (OutsideRim n × I) =>
      Sum.elim (fun q : BoundaryCells n × I => cell s (cellMove k q.2 q.1))
        (fun q : OutsideRim n × I => outside s q.1) p) :=
    continuous_sum_dom.mpr ⟨hc,ho⟩
  have hq : Continuous (fun p : Representatives n × I => push s k p.2 (quotient s p.1)) := by
    let e : Representatives n × I ≃ₜ (BoundaryCells n × I) ⊕ (OutsideRim n × I) :=
      Homeomorph.sumProdDistrib
    convert h.comp e.continuous using 1
    ext ⟨p,u⟩
    cases p <;> rfl
  have hu : Continuous (fun p : X s × I => push s k p.2 p.1) :=
    (isQuotientMap_adjunctionMk (attachCell s) attachOutside).continuous_lift_prod_left
      (g := fun p : X s × I => push s k p.2 p.1) hq
  exact hu.comp continuous_swap

theorem push_zero (x : X s) : push s k 0 x = x := by
  refine Quot.induction_on x ?_
  intro c
  cases c with
  | inl c =>
    change push s k 0 (cell s c) = cell s c
    rw [push_cell]
    simp [cellMove,tailMove]
  | inr p => rfl

def UCore : Set (X s) := range (outside s) ∪ cell s '' {c | c.1 ≠ k}

theorem UCore_subset : UCore s k ⊆ U s k := by
  rintro _ (⟨p,rfl⟩ | ⟨c,hc,rfl⟩)
  · exact outside_mem_U s k p
  · exact Or.inl hc

theorem push_fixed (u : I) {x : X s} (hx : x ∈ UCore s k) : push s k u x = x := by
  rcases hx with ⟨p,rfl⟩ | ⟨c,hc,rfl⟩
  · rfl
  · rw [push_cell]
    change c.1 ≠ k at hc
    simp [cellMove,hc]

theorem push_mem_U (u : I) {x : X s} (hx : x ∈ U s k) : push s k u x ∈ U s k := by
  revert hx
  refine Quot.induction_on x ?_
  intro c
  cases c with
  | inl c =>
    change UCell k c → UCell k (cellMove k u c)
    rintro (hj | ht)
    · exact Or.inl hj
    · by_cases hj : c.1 = k
      · exact Or.inr (by simpa [cellMove,hj] using tailMove_mem u ht)
      · exact Or.inl hj
  | inr p => exact fun _ => outside_mem_U s k p

theorem push_one_mem_UCore {x : X s} (hx : x ∈ U s k) : push s k 1 x ∈ UCore s k := by
  revert hx
  refine Quot.induction_on x ?_
  intro c
  cases c with
  | inl c =>
    change UCell k c → push s k 1 (cell s c) ∈ UCore s k
    intro h
    rcases c with ⟨j,p,t⟩
    by_cases hj : j = k
    · subst j
      change push s k 1 (atCylinder s k (p,t)) ∈ UCore s k
      rw [push_selected]
      have ht : t ∈ tails := h.resolve_left (not_not_intro rfl)
      have hend : ∃ e, tailMove 1 t = endTime e := by
        rcases ht with hl | hr
        · exact ⟨false, (blend_one ..).trans (tailTarget_left hl.le)⟩
        · exact ⟨true, (blend_one ..).trans (tailTarget_right hr.le)⟩
      obtain ⟨e,he⟩ := hend
      have hp : (p,tailMove 1 t) ∈ range (cylinderEnd (s k) e) := by
        rw [range_cylinderEnd]
        exact he
      obtain ⟨q,hq⟩ := hp
      rw [← hq,atCylinder_end]
      exact Or.inl (mem_range_self _)
    · have hh : cell s ⟨j,(p,t)⟩ ∈ UCore s k := Or.inr ⟨⟨j,p,t⟩,hj,rfl⟩
      rw [push_fixed s k 1 hh]
      exact hh
  | inr p => exact fun _ => Or.inl (mem_range_self p)

def UMotion : C(I × ↥(U s k),↥(U s k)) :=
  ⟨fun p => ⟨push s k p.1 p.2.val, push_mem_U s k p.1 p.2.2⟩,
    ((continuous_push s k).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

theorem UMotion_zero (x : ↥(U s k)) : UMotion s k (0,x) = x :=
  Subtype.ext (push_zero s k x.val)

theorem UMotion_one (x : ↥(U s k)) : (UMotion s k (1,x)).val ∈ UCore s k :=
  push_one_mem_UCore s k x.2

theorem UMotion_fixed (u : I) (x : ↥(U s k)) (hx : x.val ∈ UCore s k) :
    UMotion s k (u,x) = x :=
  Subtype.ext (push_fixed s k u hx)

theorem push_one_overlap (e : Bool) (p : RimPort) (t : ↥(overlapBand e)) :
    push s k 1 (overlapRead s k e (p,t)).val = outside s (attachOutside ⟨(k,e),p⟩) := by
  rw [overlapRead_apply,push_selected,tailMove_one_end e t.2]
  have h : (portPhases (s k) e p,endTime e) = cylinderEnd (s k) e p :=
    Prod.ext rfl (cylinderEnd_time (s k) e p).symm
  rw [h,atCylinder_end]

def midpoint : I := ⟨1/2,by norm_num,by norm_num⟩

theorem midpoint_mem : midpoint ∈ middle := by
  change (1/5 : ℝ) < 1/2 ∧ (1/2 : ℝ) < 4/5
  norm_num

theorem blend_midpoint_mem (u : I) (t : ↥middle) : blend u t.val midpoint ∈ middle := by
  have hl := lt_min t.2.1 midpoint_mem.1
  have hr := max_lt t.2.2 midpoint_mem.2
  exact ⟨hl.trans_le (le_blend _ _ _ (min_le_left _ _) (min_le_right _ _)),
    (blend_le _ _ _ (le_max_left _ _) (le_max_right _ _)).trans_lt hr⟩

def VCore : Set (X s) := range (fun p : TorusPhases => atCylinder s k (p,midpoint))

private def VMove (u : I) (q : TorusPhases × ↥middle) : TorusPhases × ↥middle :=
  (q.1,⟨blend u q.2.val midpoint,blend_midpoint_mem u q.2⟩)

private theorem continuous_VMove : Continuous (fun p : I × (TorusPhases × ↥middle) => VMove p.1 p.2) :=
  (continuous_fst.comp continuous_snd).prodMk
    ((continuous_blend.comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).prodMk continuous_const))).subtype_mk _)

def VMotion : C(I × ↥(V s k),↥(V s k)) :=
  ⟨fun p => VRead s k (VMove p.1 ((VRead s k).symm p.2)),
    (VRead s k).continuous.comp (continuous_VMove.comp
      (continuous_fst.prodMk ((VRead s k).symm.continuous.comp continuous_snd)))⟩

theorem VMotion_zero (x : ↥(V s k)) : VMotion s k (0,x) = x := by
  obtain ⟨⟨p,t⟩,rfl⟩ := (VRead s k).surjective x
  change VRead s k (VMove 0 ((VRead s k).symm (VRead s k (p,t)))) = _
  rw [Homeomorph.symm_apply_apply]
  simp [VMove]

theorem VMotion_one (x : ↥(V s k)) : (VMotion s k (1,x)).val ∈ VCore s k := by
  let q := (VRead s k).symm x
  refine ⟨q.1,?_⟩
  change atCylinder s k (q.1,midpoint) = (VRead s k (VMove 1 q)).val
  rw [VRead,readBand_apply]
  simp [VMove]

theorem VMotion_fixed (u : I) (x : ↥(V s k)) (hx : x.val ∈ VCore s k) :
    VMotion s k (u,x) = x := by
  obtain ⟨p,hp⟩ := hx
  have he : VRead s k (p,⟨midpoint,midpoint_mem⟩) = x := Subtype.ext hp
  rw [← he]
  change VRead s k (VMove u ((VRead s k).symm (VRead s k (p,⟨midpoint,midpoint_mem⟩)))) = _
  rw [Homeomorph.symm_apply_apply]
  simp [VMove]

end Poincare4D.B7PositiveFaceCover
