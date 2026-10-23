import GlobalPortRayGlue

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualGlobalPortRay
open Set Metric Topology Function ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualKinkyBlockMappingCylinder ActualStageSpineRelativeCollapse
open ActualMultiportAnnularNext ActualMultiportAnnularProof ActualOriginalPortRay ActualAttachingCoreNDR
open ActualMultiportCoreNDR (allPortSpine)
variable {n : ℕ} (sign : Fin n → Bool)

instance compactCut : CompactSpace (Cut sign) := by
  obtain ⟨W,R,hr,hRW,hscope⟩ := admissible_radii sign
  exact isCompact_iff_compactSpace.mp (isClosed_cut sign W R hscope hr hRW).isCompact

theorem allPortSpine_eq_union : allPortSpine sign = range (FiniteKinkCore.coreDisk sign) ∪
    ⋃ k : Fin n, range (fun p : loopCircle × unitInterval => blockRay sign
      (originalPositiveTube sign k (p.1,ExplicitFiniteGeneratorTubes.center sign k),p.2)) := by
  ext x
  constructor
  · rintro (hc | ⟨k,z,t,he⟩)
    · exact Or.inl hc
    · exact Or.inr (mem_iUnion.mpr ⟨k,(z,t),he⟩)
  · rintro (hc | hp)
    · exact Or.inl hc
    · obtain ⟨k,⟨z,t⟩,he⟩ := mem_iUnion.mp hp
      exact Or.inr ⟨k,z,t,he⟩

theorem isCompact_allPortSpine : IsCompact (allPortSpine sign) := by
  rw [allPortSpine_eq_union]
  refine (isCompact_range (FiniteKinkCore.coreDisk sign).continuous).union (isCompact_iUnion fun k => ?_)
  apply isCompact_range
  apply (blockRay sign).continuous.comp
  exact ((originalPositiveTube sign k).continuous.comp (continuous_fst.prodMk continuous_const)).prodMk continuous_snd

instance compactExpandedSpine : CompactSpace (allPortSpine sign) :=
  isCompact_iff_compactSpace.mp (isCompact_allPortSpine sign)

variable (W R : Fin n → ℝ)
variable (hscope : ∀ k, univ ×ˢ closedBall (0:Plane) (W k) ⊆ originalOpenCoordinates sign k)
variable (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k)

theorem annularBase_exists (k : Fin n) (b : Cut sign) (hb : b.val ∈ annulus sign W R hscope k) :
    ∃ p : loopCircle × (NormalDirection × unitInterval), annularBase sign W R hscope hr hRW k p=b := by
  obtain ⟨p,hp⟩ := (annulusHomeomorph sign W R hscope hr hRW k).surjective ⟨b.val,hb⟩
  have hv := congrArg Subtype.val hp
  exact ⟨p,Subtype.ext hv⟩

theorem annularBase_outer (k : Fin n) (z : loopCircle) (q : NormalDirection) :
    (annularBase sign W R hscope hr hRW k (z,(q,1))).val =
      widePositiveChart sign k (W k) (hscope k)
        (z,normalPoint (W k) (R k) ((ExplicitFiniteGeneratorTubes.radius_pos sign k).trans (hr k)) (hRW k) q 1) := by
  have he := portRay_one sign k (W k) (R k) (hscope k)
    ((ExplicitFiniteGeneratorTubes.radius_pos sign k).trans (hr k)) (hRW k) (hr k) z q 1
  rw [portRay_outer,coordinateRay_one] at he
  exact Subtype.ext he.symm

def globalProjection : C(Cut sign,allPortSpine sign) where
  toFun b := ⟨globalRay sign W R hscope hr hRW (b,0),globalRay_zero sign W R hscope hr hRW b⟩
  continuous_toFun := ((globalRay sign W R hscope hr hRW).continuous.comp
    (continuous_id.prodMk continuous_const)).subtype_mk _

/-- The glued cylinder maps to the original Block and is pointwise the identity
on the literal expanded spine. Bijectivity is proved separately, not assumed. -/
def globalRealization : C(MappingCylinder (globalProjection sign W R hscope hr hRW),Block sign) :=
  mappingCylinderDesc (globalProjection sign W R hscope hr hRW) (globalRay sign W R hscope hr hRW)
    ⟨Subtype.val,continuous_subtype_val⟩ (fun _ => rfl)

@[simp] theorem globalRealization_product (p : Cut sign × unitInterval) :
    globalRealization sign W R hscope hr hRW
      (mappingCylinderProduct (globalProjection sign W R hscope hr hRW) p) =
      globalRay sign W R hscope hr hRW p := rfl

@[simp] theorem globalRealization_core (p : allPortSpine sign) :
    globalRealization sign W R hscope hr hRW
      (mappingCylinderOriginal (globalProjection sign W R hscope hr hRW) p) = p.val := rfl

#print axioms globalProjection
end Poincare4D.ActualGlobalPortRay
