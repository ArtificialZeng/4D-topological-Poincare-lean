import SourceCoreReadGeometry
import ClosedDiskRadial
import TargetReadLocalizer
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeHomeomorphism

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace ContinuousMap CategoryTheory
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualOriginalTwoCoreRelativeRead
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ActualOriginalTwoHandleCollapse

def sourceOrigin : ClosedCell 2 := closedCore readOrigin

theorem sourcePuncturedDisk_eq_compl_sourceOrigin :
    sourcePuncturedDisk=({sourceOrigin}ᶜ : Set (ClosedCell 2)) := by
  apply Set.ext
  intro x
  change x.val≠0 ↔ x≠sourceOrigin
  constructor
  · intro hn hx
    exact hn (congrArg Subtype.val hx)
  · intro hn hx
    exact hn (Subtype.ext hx)

/-- The genuine entire open interior of the SAME closed source disk. -/
def sourceInterior : Set (ClosedCell 2) := {u | ‖u.val‖<1}

theorem sourceInterior_isOpen : IsOpen sourceInterior :=
  isOpen_lt continuous_subtype_val.norm continuous_const

def openCoreSourceHomeomorph : OpenCore ≃ₜ sourceInterior where
  toFun u := ⟨closedCore u,by
    change ‖u.val‖<1
    simpa only [Metric.mem_ball,dist_zero_right] using u.property⟩
  invFun u := ⟨u.val.val,by
    have hu : ‖u.val.val‖<1 := u.property
    simpa only [OpenCore,Metric.mem_ball,dist_zero_right] using hu⟩
  left_inv u := by apply Subtype.ext; rfl
  right_inv u := by apply Subtype.ext; apply Subtype.ext; rfl
  continuous_toFun := by unfold closedCore; fun_prop
  continuous_invFun := by fun_prop

def sourceInteriorInclusion : C(OpenCore,ClosedCell 2) :=
  ⟨closedCore,continuous_subtype_val.subtype_mk _⟩

theorem sourceInteriorInclusion_isOpenEmbedding : IsOpenEmbedding sourceInteriorInclusion :=
  sourceInterior_isOpen.isOpenEmbedding_subtypeVal.comp openCoreSourceHomeomorph.isOpenEmbedding

def targetFiniteInclusion : C(OpenCore,OnePoint OpenCore) :=
  ⟨OnePoint.some,OnePoint.continuous_coe⟩

private theorem openEmbedding_punctured_bijective
    {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T1Space B]
    (n : ℕ) (f : C(A,B)) (hf : IsOpenEmbedding f) (x : A) :
    Bijective (integralRelativeHomologyMap n f
      (show MapsTo f ({x}ᶜ : Set A) ({f x}ᶜ : Set B) from
        fun _ hy h=>hy (hf.injective h))) := by
  let e : A ≃ₜ range f := hf.isEmbedding.toHomeomorph
  let E := integralLocalHomologyHomeomorphIso n e x
  let N := integralLocalHomologyNeighborhoodIso n (f x) (range f) hf.isOpen_range ⟨x,rfl⟩
  have hcomp : N.hom.hom.comp E.hom.hom=
      integralRelativeHomologyMap n f
        (show MapsTo f ({x}ᶜ : Set A) ({f x}ᶜ : Set B) from
          fun _ hy h=>hy (hf.injective h)) := by
    change (integralRelativeHomologyMap n (singularSubspaceInclusion (range f))
      (neighborhoodPointComplement_mapsTo (f x) (range f) ⟨x,rfl⟩)).comp
      (integralRelativeHomologyMap n (⟨e,e.continuous⟩ : C(A,range f))
        (show MapsTo e ({x}ᶜ : Set A) ({e x}ᶜ : Set (range f)) from
          fun _ hy=>e.injective.ne hy))=_
    rw [←integralRelativeHomologyMap_comp]
    rfl
  rw [←hcomp]
  exact N.toLinearEquiv.bijective.comp E.toLinearEquiv.bijective

theorem sourceInteriorInclusion_puncture_maps :
    MapsTo sourceInteriorInclusion ({readOrigin}ᶜ : Set OpenCore) sourcePuncturedDisk := by
  intro u hu hz
  exact hu (Subtype.ext hz)

theorem targetFiniteInclusion_puncture_maps :
    MapsTo targetFiniteInclusion ({readOrigin}ᶜ : Set OpenCore) targetPunctured := by
  intro u hu hz
  exact hu (OnePoint.coe_injective hz)

theorem sourceInteriorInclusion_local_bijective :
    Bijective (integralRelativeHomologyMap 2 sourceInteriorInclusion
      sourceInteriorInclusion_puncture_maps) := by
  have aux (K : Set (ClosedCell 2)) (hK : K=({sourceOrigin}ᶜ : Set (ClosedCell 2)))
      (hm : MapsTo sourceInteriorInclusion ({readOrigin}ᶜ : Set OpenCore) K) :
      Bijective (integralRelativeHomologyMap 2 sourceInteriorInclusion hm) := by
    subst K
    exact openEmbedding_punctured_bijective 2 sourceInteriorInclusion
      sourceInteriorInclusion_isOpenEmbedding readOrigin
  exact aux sourcePuncturedDisk sourcePuncturedDisk_eq_compl_sourceOrigin
    sourceInteriorInclusion_puncture_maps

theorem targetFiniteInclusion_local_bijective :
    Bijective (integralRelativeHomologyMap 2 targetFiniteInclusion
      targetFiniteInclusion_puncture_maps) :=
  openEmbedding_punctured_bijective 2 targetFiniteInclusion OnePoint.isOpenEmbedding_coe readOrigin

section Chart
variable {H X : Type} [TopologicalSpace H] [TopologicalSpace X] [T2Space X]
  [ChartedSpace H X] {I : ModelWithCorners ℝ (MorseModel 5) H} {g : X → ℝ} {c : ℝ}

/-- The complete actual finite fibre supplies puncture preservation; no
successful local-homology assertion is an input. -/
theorem sourceRead_puncture_maps (D : MorseChart 5 2 (by decide) c I g) (hg : Continuous g) :
    MapsTo (sourceCoreRead D hg) sourcePuncturedDisk targetPunctured := by
  intro x hx hq
  have hm : x∈sourceCoreRead D hg ⁻¹' {(readOrigin : OnePoint OpenCore)} := hq
  rw [sourceCoreRead_finite_fibre D hg readOrigin] at hm
  have he : x=closedCore readOrigin := hm
  exact hx (congrArg Subtype.val he)

/-- The SAME original source read, now as a map of its actual punctured pairs. -/
def localSourceRead (D : MorseChart 5 2 (by decide) c I g) (hg : Continuous g) :
    integralRelativeHomology 2 sourcePuncturedDisk →ₗ[ℤ]
      integralRelativeHomology 2 targetPunctured :=
  integralRelativeHomologyMap 2 (sourceCoreRead D hg) (sourceRead_puncture_maps D hg)

/-- Exact full finite-chart identity for the SAME q, not an unrelated model map. -/
theorem sourceCoreRead_comp_interior (D : MorseChart 5 2 (by decide) c I g)
    (hg : Continuous g) :
    (sourceCoreRead D hg).comp sourceInteriorInclusion=targetFiniteInclusion := by
  apply ContinuousMap.ext
  intro u
  exact sourceCoreRead_interior D hg u

/-- Neighborhood excision at the actual origins and the actual full finite
chart prove the original local read bijective. No basis or quotient success input. -/
theorem localSourceRead_bijective (D : MorseChart 5 2 (by decide) c I g)
    (hg : Continuous g) : Bijective (localSourceRead D hg) := by
  let F := integralRelativeHomologyMap 2 sourceInteriorInclusion sourceInteriorInclusion_puncture_maps
  let G := integralRelativeHomologyMap 2 targetFiniteInclusion targetFiniteInclusion_puncture_maps
  have hf : Bijective F := sourceInteriorInclusion_local_bijective
  have hg' : Bijective G := targetFiniteInclusion_local_bijective
  have hcomp : (localSourceRead D hg).comp F=G := by
    unfold localSourceRead F G
    rw [←integralRelativeHomologyMap_comp]
    simp only [sourceCoreRead_comp_interior]
  have hbi : Bijective ((localSourceRead D hg).comp F) := by rw [hcomp]; exact hg'
  constructor
  · intro a b hab
    obtain ⟨x,rfl⟩ := hf.surjective a
    obtain ⟨y,rfl⟩ := hf.surjective b
    exact congrArg F (hbi.injective hab)
  · intro b
    obtain ⟨x,hx⟩ := hbi.surjective b
    exact ⟨F x,hx⟩

end Chart
end Poincare4D.ActualOriginalTwoCoreRelativeRead

#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceOrigin
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.sourcePuncturedDisk_eq_compl_sourceOrigin
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceInterior
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceInterior_isOpen
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.openCoreSourceHomeomorph
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceInteriorInclusion
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceInteriorInclusion_isOpenEmbedding
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.targetFiniteInclusion
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceInteriorInclusion_puncture_maps
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.targetFiniteInclusion_puncture_maps
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceInteriorInclusion_local_bijective
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.targetFiniteInclusion_local_bijective
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceRead_puncture_maps
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.localSourceRead
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceCoreRead_comp_interior
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.localSourceRead_bijective
