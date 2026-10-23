import GlobalPortRayGeometry
import ExteriorPortRays

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualGlobalPortRay
open Set Metric Topology Function ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualKinkyBlockMappingCylinder ActualStageSpineRelativeCollapse
open ActualMultiportAnnularNext ActualMultiportAnnularProof ActualOriginalPortRay
open PortPositiveRetimingNext (PosTime)
open PortPositiveRetimingProof (toUnit)
open ActualExteriorPortRaysProof
variable {n : ℕ} (sign : Fin n → Bool) (W R : Fin n → ℝ)
variable (hscope : ∀ k, univ ×ˢ closedBall (0:Plane) (W k) ⊆ originalOpenCoordinates sign k)
variable (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k)

theorem cut_cases (b : Cut sign) : b.val ∈ exterior sign W R hscope ∨
    ∃ (k : Fin n) (p : loopCircle × (NormalDirection × unitInterval)),
      annularBase sign W R hscope hr hRW k p = b := by
  have hb : b.val ∈ cut sign := b.property
  rw [cut_eq sign W R hscope hr hRW] at hb
  rcases hb with he | ha
  · exact Or.inl he
  · obtain ⟨k,hk⟩ := mem_iUnion.mp ha
    obtain ⟨p,hp⟩ := annularBase_exists sign W R hscope hr hRW k b hk
    exact Or.inr ⟨k,p,hp⟩

theorem globalRay_away (b : Cut sign) (t : PosTime) :
    globalRay sign W R hscope hr hRW (b,toUnit t) ∉ ActualMultiportCoreNDR.allPortSpine sign := by
  rcases cut_cases sign W R hscope hr hRW b with hb | ⟨k,⟨z,q,u⟩,rfl⟩
  · rw [globalRay_exterior sign W R hscope hr hRW b hb]
    exact exterior_avoids sign W R hr hRW hscope b.val hb t
  · rw [globalRay_param]
    exact portRay_positive_avoids_all sign k (W k) (R k) (hscope k)
      ((ExplicitFiniteGeneratorTubes.radius_pos sign k).trans (hr k)) (hRW k) (hr k) z q u (toUnit t) t.property.1

theorem globalRay_cover (x : Block sign) (hx : x ∉ ActualMultiportCoreNDR.allPortSpine sign) :
    ∃ (b : Cut sign) (t : PosTime), globalRay sign W R hscope hr hRW (b,toUnit t)=x := by
  rcases cover_off_spine sign W R hr hRW hscope x hx with ⟨b,hb,t,he⟩ | ⟨k,⟨z,q,u,t⟩,he⟩
  · have hc : b ∈ cut sign := by
      rw [cut_eq sign W R hscope hr hRW]
      exact Or.inl hb
    refine ⟨⟨b,hc⟩,t,?_⟩
    rw [globalRay_exterior sign W R hscope hr hRW _ hb]
    exact he
  · refine ⟨annularBase sign W R hscope hr hRW k (z,(q,u)),t,?_⟩
    rw [globalRay_param]
    exact he

theorem globalRay_negative (b : Cut sign) (hb : b.val.val ∈ negativeFace sign) (t : unitInterval) :
    globalRay sign W R hscope hr hRW (b,t)=blockRay sign (b.val,t) :=
  globalRay_exterior sign W R hscope hr hRW b (negative_mem_exterior sign W R hscope b.val hb) t

theorem exterior_param_eq (b : Cut sign) (hb : b.val ∈ exterior sign W R hscope)
    (s : PosTime) (k : Fin n) (z : loopCircle) (q : NormalDirection) (u : unitInterval) (t : PosTime)
    (he : globalRay sign W R hscope hr hRW (b,toUnit s) =
      globalRay sign W R hscope hr hRW (annularBase sign W R hscope hr hRW k (z,(q,u)),toUnit t)) :
    (b,s) = (annularBase sign W R hscope hr hRW k (z,(q,u)),t) := by
  rw [globalRay_exterior sign W R hscope hr hRW b hb,globalRay_param] at he
  obtain ⟨hu,hst,hbase⟩ := exterior_collision sign W R hr hRW hscope b.val hb s k z q u t he
  subst u
  exact Prod.ext (Subtype.ext (hbase.trans (annularBase_outer sign W R hscope hr hRW k z q).symm)) hst

theorem globalRay_positive_injective :
    Injective (fun p : Cut sign × PosTime => globalRay sign W R hscope hr hRW (p.1,toUnit p.2)) := by
  rintro ⟨b,s⟩ ⟨c,t⟩ he
  change globalRay sign W R hscope hr hRW (b,toUnit s) =
    globalRay sign W R hscope hr hRW (c,toUnit t) at he
  rcases cut_cases sign W R hscope hr hRW b with hb | ⟨k,⟨z,q,u⟩,rfl⟩
  · rcases cut_cases sign W R hscope hr hRW c with hc | ⟨l,⟨z',q',u'⟩,rfl⟩
    · rw [globalRay_exterior sign W R hscope hr hRW b hb,globalRay_exterior sign W R hscope hr hRW c hc] at he
      have hi : (b.val,s) = (c.val,t) :=
        @positiveRay_injective n sign (b.val,s) (c.val,t) he
      have hbc := congrArg Prod.fst hi
      have hst := congrArg Prod.snd hi
      exact Prod.ext (Subtype.ext hbc) hst
    · exact exterior_param_eq sign W R hscope hr hRW b hb s l z' q' u' t he
  · rcases cut_cases sign W R hscope hr hRW c with hc | ⟨l,⟨z',q',u'⟩,rfl⟩
    · exact (exterior_param_eq sign W R hscope hr hRW c hc t k z q u s he.symm).symm
    · rw [globalRay_param,globalRay_param] at he
      by_cases hkl : k=l
      · subst l
        have hi : (z,(q,(u,s))) = (z',(q',(u',t))) :=
          @positivePortRay_injective n sign k (W k) (R k) (hscope k)
            ((ExplicitFiniteGeneratorTubes.radius_pos sign k).trans (hr k)) (hRW k) (hr k)
            (z,(q,(u,s))) (z',(q',(u',t))) he
        have hz : z = z' := congrArg Prod.fst hi
        have hq : q = q' := congrArg (fun p : PositiveCoordinates => p.2.1) hi
        have hu : u = u' := congrArg (fun p : PositiveCoordinates => p.2.2.1) hi
        have ht : s = t := congrArg (fun p : PositiveCoordinates => p.2.2.2) hi
        subst z'
        subst q'
        subst u'
        subst t
        rfl
      · exact False.elim (positivePortRay_ne_other sign k (W k) (R k) (hscope k)
          ((ExplicitFiniteGeneratorTubes.radius_pos sign k).trans (hr k)) (hRW k) (hr k)
          hkl (W l) (R l) (hscope l) ((ExplicitFiniteGeneratorTubes.radius_pos sign l).trans (hr l))
          (hRW l) (hr l) (z,(q,(u,s))) (z',(q',(u',t))) he)

/-- Complete frozen original ALL-PORT block target; no successful geometric input. -/
def expandedRayData : ExpandedRayData sign W R hscope hr hRW where
  ray := globalRay sign W R hscope hr hRW
  on_exterior := globalRay_exterior sign W R hscope hr hRW
  on_annulus := globalRay_param sign W R hscope hr hRW
  zero := globalRay_zero sign W R hscope hr hRW
  one := globalRay_one sign W R hscope hr hRW
  positive_injective := globalRay_positive_injective sign W R hscope hr hRW
  positive_away := globalRay_away sign W R hscope hr hRW
  positive_cover := globalRay_cover sign W R hscope hr hRW
  negative_unchanged := globalRay_negative sign W R hscope hr hRW

theorem globalPortRayTarget_holds : globalPortRayTarget :=
  fun _n sign W R hscope hr hRW => ⟨expandedRayData sign W R hscope hr hRW⟩

#print axioms globalPortRayTarget_holds
end Poincare4D.ActualGlobalPortRay
