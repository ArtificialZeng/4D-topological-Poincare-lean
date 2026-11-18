import ActualFirstSuccessorStar

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv

variable {W G : Type} [TopologicalSpace W] [TopologicalSpace G]
  {i j : C(W,G)}

private def fast (t : I) : I := ⟨min (2*(t:ℝ)) 1,le_min (mul_nonneg (by norm_num) t.2.1) zero_le_one,min_le_right _ _⟩

private theorem continuous_fast : Continuous fast :=
  Continuous.subtype_mk (by fun_prop) _

private theorem fast_zero : fast 0 = 0 := Subtype.ext (by change min (2*0:ℝ) 1 = 0; norm_num)
private theorem fast_one : fast 1 = 1 := Subtype.ext (by change min (2*1:ℝ) 1 = 1; norm_num)

theorem starWedgeCollapse_move_cylinder (H : i.Homotopy j) (w : W) (t : I) :
    starWedgeCollapse j
      (HomotopicChildAttachment.spanEquiv H (ContinuousMap.const W ())
        (cell i (ContinuousMap.const W ()) (mappingCylinderProduct i (w,t)))) =
      wedgeGraph j (H (fast t,w)) := by
  let f := ContinuousMap.const W ()
  change starWedgeCollapse j (DoubleCylinderHomotopyEquiv.flip f j
    (HomotopicParentAttachment.map f H (cell f i (mappingCylinderProduct f (w,unitInterval.symm t))))) = _
  rw [HomotopicParentAttachment.map_product,Homotopy.trans_apply]
  split_ifs with h
  · have ht : 1 ≤ 2*(t:ℝ) := by
      change 1-(t:ℝ) ≤ 1/2 at h
      linarith
    have he : fast t = 1 := Subtype.ext (min_eq_right ht)
    rw [he,H.apply_one]
    exact (adjunction_coherence j (fun _ => ()) w).symm
  · have ht : 2*(t:ℝ) ≤ 1 := by
      change ¬ 1-(t:ℝ) ≤ 1/2 at h
      have := lt_of_not_ge h
      linarith
    let r : I := ⟨2*(unitInterval.symm t:ℝ)-1,by
      change 0 ≤ 2*(1-(t:ℝ))-1
      linarith,by
      change 2*(1-(t:ℝ))-1 ≤ 1
      linarith [t.2.1]⟩
    change wedgeGraph j (H (unitInterval.symm r,w)) = _
    have ht' : unitInterval.symm r = fast t := by
      apply Subtype.ext
      change 1-(2*(1-(t:ℝ))-1) = min (2*(t:ℝ)) 1
      rw [min_eq_left ht]
      ring
    rw [ht']

/-- The map of wedges specified by a particular extension of the given
basepoint tracks is a homotopy equivalence. The proof compares that exact
map with the change of marking in a double mapping cylinder. -/
theorem wedgeMove_equiv (hi : GraphTipHEP i) (hj : GraphTipHEP j) (H : i.Homotopy j)
    (E : C(I × G,BasedGraphWedge j)) (h₀ : ∀ x, E (0,x) = wedgeGraph j x)
    (hE : ∀ t w, E (t,i w) = wedgeGraph j (H (t,w))) :
    ∃ e : BasedGraphWedge i ≃ₕ BasedGraphWedge j,
      e (wedgePoint i) = wedgePoint j ∧ ∀ x, e (wedgeGraph i x) = E (1,x) := by
  let f := ContinuousMap.const W ()
  let E₁ : C(G,BasedGraphWedge j) := E.comp ⟨fun x => (1,x),continuous_const.prodMk continuous_id⟩
  have hm (w : W) : E₁ (i w) = wedgePoint j := by
    change E (1,i w) = _
    rw [hE,H.apply_one]
    exact adjunction_coherence j (fun _ => ()) w
  let e₀ : C(BasedGraphWedge i,BasedGraphWedge j) :=
    ⟨Quot.lift (Sum.elim E₁ (ContinuousMap.const Unit (wedgePoint j))) (by
      rintro _ _ ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact hm a
      · exact (hm a).symm),
      continuous_adjunction_lift _ _ _ (E₁.continuous.sumElim continuous_const)⟩
  let Pc : C(I × (W × I),BasedGraphWedge j) := (wedgeGraph j).comp (H.toContinuousMap.comp
    ⟨fun p => (fast (attachedIntervalTime p.1 p.2.2),p.2.1),
      (continuous_fast.comp (continuous_attachedIntervalTime.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).prodMk
          (continuous_fst.comp continuous_snd)⟩)
  let Pg : C(I × G,BasedGraphWedge j) :=
    E.comp ⟨fun p => (fast p.1,p.2),(continuous_fast.comp continuous_fst).prodMk continuous_snd⟩
  let Mc := ParametricAdjunction.desc (fun w : W => (w,(0:I))) i Pc Pg (fun u w => by
    change wedgeGraph j (H (fast (attachedIntervalTime u 0),w)) = E (fast u,i w)
    have he : attachedIntervalTime u 0 = u := Subtype.ext (by
      change (1-(u:ℝ)) * 0 + u = (u:ℝ)
      ring)
    rw [he,hE])
  let M := ParametricAdjunction.desc (freeEnd i) f Mc
    (ContinuousMap.const _ (wedgePoint j)) (fun u w => by
      change wedgeGraph j (H (fast (attachedIntervalTime u 1),w)) = wedgePoint j
      rw [attachedIntervalTime_tip,fast_one,H.apply_one]
      exact adjunction_coherence j (fun _ => ()) w)
  obtain ⟨a,ha⟩ := starWedgeCollapse_equiv i hi
  obtain ⟨b,hb⟩ := starWedgeCollapse_equiv j hj
  let c := (HomotopicChildAttachment.spanEquiv H f).trans b
  have hc : c.toFun.Homotopic (e₀.comp a.toFun) := by
    rw [ha]
    have hcb : c.toFun = (starWedgeCollapse j).comp (HomotopicChildAttachment.spanEquiv H f).toFun := by
      change b.toFun.comp _ = _
      rw [hb]
    rw [hcb]
    refine ⟨⟨M,?_,?_⟩⟩
    · intro x
      induction x using Quot.ind with
      | mk x =>
        rcases x with x | x
        · induction x using Quot.ind with
          | mk x =>
            rcases x with ⟨w,t⟩ | x
            · change wedgeGraph j (H (fast (attachedIntervalTime 0 t),w)) =
                starWedgeCollapse j (HomotopicChildAttachment.spanEquiv H f
                  (cell i f (mappingCylinderProduct i (w,t))))
              rw [attachedIntervalTime_zero,starWedgeCollapse_move_cylinder]
            · change E (fast 0,x) = _
              rw [fast_zero,h₀]
              rfl
        · cases x
          rfl
    · intro x
      induction x using Quot.ind with
      | mk x =>
        rcases x with x | x
        · induction x using Quot.ind with
          | mk x =>
            rcases x with ⟨w,t⟩ | x
            · change wedgeGraph j (H (fast (attachedIntervalTime 1 t),w)) = wedgePoint j
              rw [attachedIntervalTime_one,fast_one,H.apply_one]
              exact adjunction_coherence j (fun _ => ()) w
            · change E (fast 1,x) = E (1,x)
              rw [fast_one]
        · cases x
          rfl
  let d := a.symm.trans c
  have hd : d.toFun.Homotopic e₀ := by
    exact (Homotopic.comp hc (Homotopic.refl a.invFun)).trans
      (Homotopic.comp (Homotopic.refl e₀) a.right_inv)
  let e : BasedGraphWedge i ≃ₕ BasedGraphWedge j :=
    ⟨e₀,d.invFun,
      (Homotopic.comp (Homotopic.refl d.invFun) hd.symm).trans d.left_inv,
      (Homotopic.comp hd.symm (Homotopic.refl d.invFun)).trans d.right_inv⟩
  exact ⟨e,rfl,fun _ => rfl⟩

end Poincare4D.ActualMitosis
