import GlobalPortRayPositive
import GlobalPortCylinderRaw

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualGlobalPortRay
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualStageSpineRelativeCollapse
open ActualMultiportCoreNDR (allPortSpine)
open PortPositiveRetimingNext (PosTime)
open PortPositiveRetimingProof (toUnit)
variable {n : ℕ} (sign : Fin n → Bool) (W R : Fin n → ℝ)
variable (hscope : ∀ k, univ ×ˢ closedBall (0:Plane) (W k) ⊆ originalOpenCoordinates sign k)
variable (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k)

theorem globalRay_time_zero_of_core (b : Cut sign) (t : I) (c : allPortSpine sign)
    (h : globalRay sign W R hscope hr hRW (b,t) = c.val) : t=0 := by
  by_contra ht
  have hpos : 0 < (t:ℝ) := lt_of_le_of_ne t.property.1 (fun he => ht (Subtype.ext he.symm))
  let s : PosTime := ⟨t.val,hpos,t.property.2⟩
  have hs : toUnit s = t := rfl
  have ha := globalRay_away sign W R hscope hr hRW b s
  rw [hs,h] at ha
  exact ha c.property

theorem globalRay_injOn_positive :
    InjOn (globalRay sign W R hscope hr hRW) {p | p.2 ≠ 0} := by
  rintro ⟨a,s⟩ hs ⟨b,t⟩ ht he
  have hsp : 0 < (s:ℝ) := lt_of_le_of_ne s.property.1 (fun h => hs (Subtype.ext h.symm))
  have htp : 0 < (t:ℝ) := lt_of_le_of_ne t.property.1 (fun h => ht (Subtype.ext h.symm))
  let sp : PosTime := ⟨s.val,hsp,s.property.2⟩
  let tp : PosTime := ⟨t.val,htp,t.property.2⟩
  have hp : (a,sp) = (b,tp) :=
    @globalRay_positive_injective n sign W R hscope hr hRW (a,sp) (b,tp) he
  have hab : a = b := congrArg (fun p : Cut sign × PosTime => p.1) hp
  have hst : s = t := Subtype.ext (congrArg (fun p : Cut sign × PosTime => p.2.val) hp)
  exact Prod.ext hab hst

theorem globalRealization_injective : Injective (globalRealization sign W R hscope hr hRW) := by
  intro x y he
  obtain ⟨x,rfl⟩ := Quot.exists_rep x
  obtain ⟨y,rfl⟩ := Quot.exists_rep y
  rcases x with x | x <;> rcases y with y | y
  · change globalRay sign W R hscope hr hRW x = globalRay sign W R hscope hr hRW y at he
    rcases x with ⟨a,s⟩
    rcases y with ⟨b,t⟩
    by_cases hs : s=0
    · subst s
      have ht : t=0 := globalRay_time_zero_of_core sign W R hscope hr hRW b t
        (globalProjection sign W R hscope hr hRW a) he.symm
      subst t
      change mappingCylinderProduct (globalProjection sign W R hscope hr hRW) (a,0) =
        mappingCylinderProduct (globalProjection sign W R hscope hr hRW) (b,0)
      rw [mappingCylinder_seam,mappingCylinder_seam]
      exact congrArg (mappingCylinderOriginal (globalProjection sign W R hscope hr hRW)) (Subtype.ext he)
    · have ht : t≠0 := by
        intro ht
        subst t
        exact hs (globalRay_time_zero_of_core sign W R hscope hr hRW a s
          (globalProjection sign W R hscope hr hRW b) he)
      exact congrArg (mappingCylinderProduct (globalProjection sign W R hscope hr hRW))
        (globalRay_injOn_positive sign W R hscope hr hRW hs ht he)
  · change globalRay sign W R hscope hr hRW x = y.val at he
    have ht := globalRay_time_zero_of_core sign W R hscope hr hRW x.1 x.2 y he
    apply (mappingCylinder_product_eq_original_iff (globalProjection sign W R hscope hr hRW) x y).mpr
    refine ⟨ht,Subtype.ext ?_⟩
    have hx : x=(x.1,0) := Prod.ext rfl ht
    rw [hx] at he
    exact he
  · change x.val = globalRay sign W R hscope hr hRW y at he
    have ht := globalRay_time_zero_of_core sign W R hscope hr hRW y.1 y.2 x he.symm
    symm
    apply (mappingCylinder_product_eq_original_iff (globalProjection sign W R hscope hr hRW) y x).mpr
    refine ⟨ht,Subtype.ext ?_⟩
    have hy : y=(y.1,0) := Prod.ext rfl ht
    rw [hy] at he
    exact he.symm
  · change x.val = y.val at he
    exact congrArg (mappingCylinderOriginal (globalProjection sign W R hscope hr hRW)) (Subtype.ext he)

theorem globalRealization_surjective : Surjective (globalRealization sign W R hscope hr hRW) := by
  intro x
  by_cases hx : x ∈ allPortSpine sign
  · exact ⟨mappingCylinderOriginal (globalProjection sign W R hscope hr hRW) ⟨x,hx⟩,rfl⟩
  · obtain ⟨b,t,he⟩ := globalRay_cover sign W R hscope hr hRW x hx
    exact ⟨mappingCylinderProduct (globalProjection sign W R hscope hr hRW) (b,toUnit t),he⟩

instance compactGlobalCylinder : CompactSpace (MappingCylinder (globalProjection sign W R hscope hr hRW)) :=
  (isQuotientMap_adjunctionMk (fun a : Cut sign => (a,(0:I)))
    (globalProjection sign W R hscope hr hRW)).surjective.compactSpace (continuous_adjunctionMk _ _)

/-- The literal original all-port ray realization is a homeomorphism. -/
def globalHomeomorph : MappingCylinder (globalProjection sign W R hscope hr hRW) ≃ₜ Block sign :=
  (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨(globalRealization sign W R hscope hr hRW).continuous,
      (globalRealization sign W R hscope hr hRW).continuous.isClosedMap,
      globalRealization_injective sign W R hscope hr hRW,
      globalRealization_surjective sign W R hscope hr hRW⟩).homeomorph

theorem globalHomeomorph_apply (x) :
    globalHomeomorph sign W R hscope hr hRW x = globalRealization sign W R hscope hr hRW x := rfl

theorem blockCylinderHomeomorphismTarget_holds : blockCylinderHomeomorphismTarget := by
  intro n sign W R hscope hr hRW
  refine ⟨globalHomeomorph sign W R hscope hr hRW,fun _ => rfl,fun _ => rfl,?_⟩
  exact globalRay_one sign W R hscope hr hRW

#print axioms blockCylinderHomeomorphismTarget_holds
end Poincare4D.ActualGlobalPortRay
