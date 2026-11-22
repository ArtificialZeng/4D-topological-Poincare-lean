import H3OriginalMixedSphereTransport
import RelativeReplacementComposition

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary)
open Poincare4D.ManifoldRelativeImmersion
open Poincare4D.ActualFixedSheetTransverseStep
open Poincare4D.ActualSmoothMorseNormalProducts (cellBoundary3Sphere)
open Poincare4D.ActualImmersionSelfPairs
open Poincare4D.ActualFiniteTripleExclusion (selfTriples)
open Poincare4D.ActualNativeWhitneyInteriorSelfTrans (native_selfTransverse_open_inclusion_iff)
open Poincare4D.ActualCrossFiniteOpenControls (finiteFixedSheetsFiniteOpenControlsTarget_holds)
open Poincare4D.Section10Skeleton (Sphere2)

namespace Poincare4D.H3.OriginalImmersedLens

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- One genuine mixed replacement against the two original native spheres.
A compact control set avoids both fixed images. Composition is performed
inside the actual ambient interior. -/
theorem two_sphere_mixed_after_interior_replacement
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (sheet : Bool → Sphere2 → X) (hSheet : ∀ b, ContMDiff SphereModel JFour ∞ (sheet b))
    (hSheetI : ∀ b y, JFour.IsInteriorPoint (sheet b y))
    {δ γ : ℂ → X} (hδ : Continuous δ) (hγ : ContMDiff IPlane JFour ∞ γ)
    (hI : ∀ z, JFour.IsInteriorPoint (γ z))
    {S C U U₀ A : Set ℂ} (hS : IsCompact S) (hC : IsCompact C) (hCS : C ⊆ S)
    (hCU : C ⊆ U) (hU : IsOpen U) (hU₀ : U ⊆ U₀) (hA : IsCompact A)
    (hRank : ∀ z ∈ S, Injective (mfderiv IPlane JFour γ z))
    (hTrans : NativeSelfTransverse γ S) (hNone : selfTriples γ S = ∅)
    (hAvoid : ∀ x ∈ A, ∀ b y, γ x ≠ sheet b y)
    (hIncoming : InteriorReplacement δ γ U₀) :
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z, JFour.IsInteriorPoint (β z)) ∧
      (∀ z ∈ S, Injective (mfderiv IPlane JFour β z)) ∧
      NativeSelfTransverse β S ∧ selfTriples β S = ∅ ∧
      EqOn β γ Uᶜ ∧ InteriorReplacement δ β U₀ ∧
      (∀ x ∈ A, ∀ b y, β x ≠ sheet b y) ∧
      (∀ b, (∀ x ∈ C, ∀ y : Sphere2, ∀ h : sheet b y = β x,
        IsCompl (mfderiv IPlane JFour β x).range
          (((tangentTransport h).toContinuousLinearMap.comp
            (mfderiv SphereModel JFour (sheet b) y)).range)) ∧
        {p : ℂ × Sphere2 | p.1 ∈ C ∧ β p.1 = sheet b p.2}.Finite) := by
  obtain ⟨J,hJ,hJU,hGerm,L,hEnds,hInterior,hFix⟩ := hIncoming
  let Ω : Opens X := ⟨{x | JFour.IsInteriorPoint x},JFour.isOpen_interior (n:=∞) (by simp)⟩
  let inc : Ω → X := Subtype.val
  let f : ℂ → Ω := fun z => ⟨γ z,hI z⟩
  let s : Bool → Sphere2 → Ω := fun b y => ⟨sheet b y,hSheetI b y⟩
  let g : Bool → CellBoundary 3 → Ω := fun b => s b ∘ cellBoundary3Sphere
  have hi : ContMDiff JFour JFour ∞ inc := contMDiff_subtype_val (U := Ω)
  have hiInv : IsLocalDiffeomorph JFour JFour ∞ inc :=
    DifferentialGeometry.isLocalDiffeomorph_subtype_val Ω
  have hf : ContMDiff IPlane JFour ∞ f := fun z =>
    (ContMDiffAt.subtypeVal_comp_iff Ω f z).mp hγ.contMDiffAt
  have hs (b : Bool) : ContMDiff SphereModel JFour ∞ (s b) := fun y =>
    (ContMDiffAt.subtypeVal_comp_iff Ω (s b) y).mp (hSheet b).contMDiffAt
  have hg (b : Bool) : ContMDiff SphereModel JFour ∞ (g b) :=
    (hs b).comp original_cellBoundary3Sphere_smooth
  have hfRank (z : ℂ) (hz : z ∈ S) : Injective (mfderiv IPlane JFour f z) := by
    have hr := hRank z hz
    change Injective (mfderiv IPlane JFour (inc ∘ f) z) at hr
    rw [mfderiv_comp z (hi.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))] at hr
    intro v w he
    exact hr (congrArg (mfderiv JFour JFour inc (f z)) he)
  have hfInterior (z : ℂ) : JFour.IsInteriorPoint (f z) :=
    JFour.isInteriorPoint_iff_isInteriorPoint_val.mpr (f z).property
  have hfTrans := (native_selfTransverse_open_inclusion_iff Ω f hf S).mp hTrans
  have hTriples (e : ℂ → Ω) : selfTriples (inc ∘ e) S = selfTriples e S := by
    ext p
    simp [selfTriples,inc]
  have hfNone : selfTriples f S = ∅ := (hTriples f).symm.trans hNone
  let D : Set Ω := (range (s false) ∪ range (s true))ᶜ
  have hD : IsOpen D := ((isCompact_range (hs false).continuous).union
    (isCompact_range (hs true).continuous)).isClosed.isOpen_compl
  have hfAvoid : MapsTo f A D := by
    intro z hz
    rintro (⟨y,hy⟩ | ⟨y,hy⟩)
    · exact hAvoid z hz false y (congrArg inc hy).symm
    · exact hAvoid z hz true y (congrArg inc hy).symm
  obtain ⟨v,hv,hvRank,_,hvTrans,hvNone,_,hvRep,hvMix,hvAvoid⟩ :=
    finiteFixedSheetsFiniteOpenControlsTarget_holds Ω Bool Unit g f hg hf S C U ∅
      (fun _ => A) (fun _ => D) hS hC hCS hCU hU isCompact_empty (empty_subset _)
      hfRank (fun z _ => hfInterior z) hfTrans hfNone (by simp)
      (fun _ => hA) (fun _ => hD) (fun _ => hfAvoid)
  have hδI (z : ℂ) : JFour.IsInteriorPoint (δ z) :=
    (hEnds z).1 ▸ hInterior (0,z)
  let f₀ : ℂ → Ω := fun z => ⟨δ z,hδI z⟩
  let L₀ : C(unitInterval × ℂ,Ω) :=
    ⟨fun p => ⟨L p,hInterior p⟩,L.continuous.subtype_mk _⟩
  have hf₀ : Continuous f₀ := hδ.subtype_mk _
  have hFirst : RelativeReplacement f₀ f U₀ := by
    refine ⟨hf.continuous,J,hJ,hJU,?_,L₀,?_,?_⟩
    · intro z hz
      filter_upwards [hGerm z hz] with w hw
      exact Subtype.ext hw
    · intro z
      exact ⟨Subtype.ext (hEnds z).1,Subtype.ext (hEnds z).2⟩
    · intro t z hz
      exact Subtype.ext (hFix t z hz)
  have hJoined := relativeReplacement_trans hf₀ hFirst (relativeReplacement_mono hvRep hU₀)
  rw [union_self] at hJoined
  obtain ⟨_,M,hM,hMU,hMGerm,G,hGEnds,hGFix⟩ := hJoined
  let β := inc ∘ v
  have hβ := hi.comp hv
  have hβRank (z : ℂ) (hz : z ∈ S) : Injective (mfderiv IPlane JFour β z) := by
    rw [mfderiv_comp z (hi.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))]
    exact (hiInv.isInvertible_mfderiv (by simp) (v z)).injective.comp (hvRank z hz)
  let G₁ : C(unitInterval × ℂ,X) := (⟨inc,continuous_subtype_val⟩ : C(Ω,X)).comp G
  refine ⟨β,hβ,(fun z => (v z).property),hβRank,
    (native_selfTransverse_open_inclusion_iff Ω v hv S).mpr hvTrans,(hTriples v).trans hvNone,?_,
    ⟨M,hM,hMU,?_,G₁,?_,?_,?_⟩,?_,?_⟩
  · intro z hz
    obtain ⟨_,_,_,_,_,F,hFe,hFfix⟩ := hvRep
    exact congrArg inc (((hFe z).2).symm.trans (hFfix 1 z hz))
  · intro z hz
    filter_upwards [hMGerm z hz] with w hw
    exact congrArg inc hw
  · intro z
    exact ⟨congrArg inc (hGEnds z).1,congrArg inc (hGEnds z).2⟩
  · intro p
    exact (G p).property
  · intro t z hz
    exact congrArg inc (hGFix t z hz)
  · intro z hz b y he
    have hs' : s b y = v z := Subtype.ext he.symm
    have hd := hvAvoid () hz
    cases b
    · exact hd (Or.inl ⟨y,hs'⟩)
    · exact hd (Or.inr ⟨y,hs'⟩)
  · intro b
    refine ⟨fun x hx y he => original_sphere_mixed_complementary Ω v (s b)
      hv (hs b) (hvMix b) hx y he,?_⟩
    have hF := finite_original_mixed_coincidences v (g b) hv (hg b) C hC (hvMix b)
    apply (hF.image (fun p => (p.1,cellBoundary3Sphere p.2))).subset
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    refine ⟨(x,cellBoundary3Sphere.symm y),⟨hx,?_⟩,
      Prod.ext rfl (cellBoundary3Sphere.apply_symm_apply y)⟩
    change v x = s b (cellBoundary3Sphere (cellBoundary3Sphere.symm y))
    rw [cellBoundary3Sphere.apply_symm_apply]
    exact Subtype.ext hy

end Poincare4D.H3.OriginalImmersedLens
