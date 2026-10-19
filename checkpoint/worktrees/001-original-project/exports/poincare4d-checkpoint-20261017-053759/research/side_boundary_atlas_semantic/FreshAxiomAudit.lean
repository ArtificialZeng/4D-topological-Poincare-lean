import Poincare4D.LocalPlumbingBoundary
import Poincare4D.GlobalPlumbingBoundarySeam
import Poincare4D.BoundaryOutsideFlowbox
import Poincare4D.GlobalPlumbingInwardHeight
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A complete three-dimensional atlas on the actual side boundary, away
from the retained compact outer collar.  The charts are actual lateral,
outside and two seam charts, with arbitrary angular centres.  No boundary
manifold or coverage by the generator's neighbourhood is assumed. -/

noncomputable section

open Set Metric Topology
open Poincare4D.GlobalSelfPlumbing

namespace Poincare4D.CompactPlumbingAtlas

open GlobalPlumbingBoundaryDefs GlobalPlumbingInwardHeight

abbrev Side (negative : Bool) := sideBoundary negative
abbrev Model := ℝ × (ℝ × ℝ)
abbrev E3 := EuclideanSpace ℝ (Fin 3)

def sideInclusion (negative : Bool) : Side negative → BoundarySpace negative :=
  fun p => ⟨p.1, p.2.1⟩

theorem isOpenEmbedding_sideInclusion (negative : Bool) :
    IsOpenEmbedding (sideInclusion negative) := by
  have ho : IsOpen (Subtype.val ⁻¹'
      (range (GlobalPlumbingCollar.collar negative))ᶜ : Set (BoundarySpace negative)) :=
    (GlobalPlumbingCollar.isClosedEmbedding_collar negative).isClosed_range.isOpen_compl.preimage
      continuous_subtype_val
  have he : IsEmbedding (sideInclusion negative) :=
    IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsEmbedding.subtypeVal
  refine ⟨he, ?_⟩
  have hr : range (sideInclusion negative) =
      Subtype.val ⁻¹' (range (GlobalPlumbingCollar.collar negative))ᶜ := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      exact q.2.2
    · intro hp
      exact ⟨⟨p.1,p.2,hp⟩,rfl⟩
  exact hr ▸ ho

private theorem realization_injective (negative : Bool) :
    Function.Injective (KinkyPlumbing.closedRealization negative
      (by norm_num : normalRadius ≤ portRadius)) :=
  Subtype.val_injective.comp
    (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num)).injective

theorem localBoundary_region_or_port (negative : Bool) (p : LocalPatch negative)
    (hp : p ∈ localBoundary negative) :
    p ∈ LocalPlumbingBoundary.localWindow negative ∨
      ∃ b : Bool, ∃ a : Torus, ‖(a.2 : Plane)‖ = normalRadius ∧
        localPorts negative (b,a) = p := by
  let v := KinkyPlumbing.closedRealization negative
    (by norm_num : normalRadius ≤ portRadius) p
  have hv : v ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius :=
    (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num) p).2
  have hn := (LocalPlumbingBoundary.localBoundary_iff_norms_ge negative p).mp hp
  change normalRadius ≤ ‖v.1‖ ∧ normalRadius ≤ ‖v.2‖ at hn
  have hbounds : ‖v.1‖ ≤ portRadius ∧ ‖v.2‖ ≤ portRadius := by
    rcases hv with h | h
    · exact ⟨h.1,h.2.trans (by norm_num)⟩
    · exact ⟨h.1.trans (by norm_num),h.2⟩
  by_cases h1 : ‖v.1‖ < portRadius
  · by_cases h2 : ‖v.2‖ < portRadius
    · exact Or.inl ⟨h1,h2⟩
    · right
      have he2 : ‖v.2‖ = portRadius := le_antisymm hbounds.2 (le_of_not_gt h2)
      have he1 : ‖v.1‖ = normalRadius := by
        rcases hv with h | h
        · have : portRadius ≤ normalRadius := he2 ▸ h.2
          norm_num [portRadius,normalRadius] at this
        · exact le_antisymm h.1 hn.1
      let a : Torus :=
        (⟨KinkyPlumbing.planeTwist negative v.2,mem_sphere_zero_iff_norm.mpr (by simpa using he2)⟩,
         ⟨KinkyPlumbing.planeTwist negative v.1,mem_closedBall_zero_iff.mpr (by simpa using he1.le)⟩)
      refine ⟨true,a,by simpa [a] using he1,?_⟩
      apply realization_injective negative
      change KinkyPlumbing.signedSwap negative
        (KinkyPlumbing.planeTwist negative v.2,KinkyPlumbing.planeTwist negative v.1) = v
      simp
  · right
    have he1 : ‖v.1‖ = portRadius := le_antisymm hbounds.1 (le_of_not_gt h1)
    have he2 : ‖v.2‖ = normalRadius := by
      rcases hv with h | h
      · exact le_antisymm h.2 hn.2
      · have : portRadius ≤ normalRadius := he1 ▸ h.1
        norm_num [portRadius,normalRadius] at this
    let a : Torus :=
      (⟨v.1,mem_sphere_zero_iff_norm.mpr he1⟩,
       ⟨v.2,mem_closedBall_zero_iff.mpr he2.le⟩)
    refine ⟨false,a,he2,?_⟩
    apply realization_injective negative
    rfl

def outsideSideBase : Set Plane :=
  {z | ‖z‖ < 2 ∧ portRadius < dist z 1 ∧ portRadius < dist z (-1)}

theorem isOpen_outsideSideBase : IsOpen outsideSideBase :=
  (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)))

theorem outsideSideBase_subset : outsideSideBase ⊆ BoundaryOutsideFlowbox.baseSet :=
  fun _ h => ⟨h.1.trans (by norm_num),h.2⟩

theorem outsideSide_region_or_port (negative : Bool) (p : Outside)
    (hp : outsideInclusion negative p ∈ sideBoundary negative) :
    (p.1 : Plane) ∈ outsideSideBase ∧ ‖(p.2 : Plane)‖ = normalRadius ∨
      ∃ b : Bool, ∃ a : Torus, ‖(a.2 : Plane)‖ = normalRadius ∧
        outsidePort b a = p := by
  have hbase : ‖(p.1 : Plane)‖ < 2 := lt_of_not_ge
    (fun h => hp.2 ((outside_mem_collar_iff negative p).mpr h))
  have hb := (outsideInclusion_mem_iff negative p).mp hp.1
  have hn : ‖(p.2 : Plane)‖ = normalRadius := by
    apply le_antisymm (mem_closedBall_zero_iff.mp p.2.2)
    exact le_of_not_gt (fun h => hb ⟨hbase.trans (by norm_num),h⟩)
  have hd (b : Bool) : portRadius ≤ dist (p.1 : Plane) (GlobalSelfPlumbing.center b) := by
    by_contra h
    have hlt := lt_of_not_ge h
    apply p.1.2.2
    cases b
    · exact Or.inl (by simpa [GlobalSelfPlumbing.center] using hlt)
    · exact Or.inr (by simpa [GlobalSelfPlumbing.center] using hlt)
  by_cases h1 : portRadius < dist (p.1 : Plane) 1
  · by_cases h2 : portRadius < dist (p.1 : Plane) (-1)
    · exact Or.inl ⟨⟨hbase,h1,h2⟩,hn⟩
    · right
      have he : dist (p.1 : Plane) (-1) = portRadius :=
        le_antisymm (le_of_not_gt h2) (by simpa [GlobalSelfPlumbing.center] using hd true)
      let a : Torus := (⟨(p.1 : Plane)-GlobalSelfPlumbing.center true,mem_sphere_zero_iff_norm.mpr
        (by simpa [dist_eq_norm,GlobalSelfPlumbing.center] using he)⟩,p.2)
      refine ⟨true,a,hn,?_⟩
      apply Prod.ext
      · apply Subtype.ext
        simp [outsidePort,a]
      · rfl
  · right
    have he : dist (p.1 : Plane) 1 = portRadius :=
      le_antisymm (le_of_not_gt h1) (by simpa [GlobalSelfPlumbing.center] using hd false)
    let a : Torus := (⟨(p.1 : Plane)-GlobalSelfPlumbing.center false,mem_sphere_zero_iff_norm.mpr
      (by simpa [dist_eq_norm,GlobalSelfPlumbing.center] using he)⟩,p.2)
    refine ⟨false,a,hn,?_⟩
    apply Prod.ext
    · apply Subtype.ext
      simp [outsidePort,a]
    · rfl

theorem sideBoundary_covered (negative : Bool) (x : Side negative) :
    sideInclusion negative x ∈ range (LocalPlumbingBoundary.boundaryChart negative) ∪
      range (BoundaryOutsideFlowbox.boundaryChart negative) ∪
      ⋃ b : Bool,range (GlobalPlumbingBoundarySeam.boundarySeamChart negative b) := by
  obtain ⟨q,hq⟩ := (isQuotientMap_boundaryMk negative).surjective (sideInclusion negative x)
  cases q with
  | inl q =>
    have he : localInclusion negative q.1 = x.1 := congrArg Subtype.val hq
    rcases localBoundary_region_or_port negative q.1 q.2 with hw | ⟨b,a,ha,hp⟩
    · left; left
      rw [LocalPlumbingBoundary.range_boundaryChart]
      exact ⟨q.1,hw,he⟩
    · right
      apply mem_iUnion.mpr
      refine ⟨b,?_⟩
      obtain ⟨p,hp'⟩ := GlobalPlumbingBoundarySeam.localPort_mem_range_boundarySeamMap
        negative b a ha (sideInclusion negative x) (he.symm.trans (congrArg _ hp.symm))
      exact ⟨GlobalPlumbingBoundarySeam.sourceHomeomorph p,hp'⟩
  | inr q =>
    have he : outsideInclusion negative q.1 = x.1 := congrArg Subtype.val hq
    have hs : outsideInclusion negative q.1 ∈ sideBoundary negative := he ▸ x.2
    rcases outsideSide_region_or_port negative q.1 hs with ⟨hw,hn⟩ | ⟨b,a,ha,hp⟩
    · left; right
      rw [BoundaryOutsideFlowbox.range_boundaryChart]
      exact ⟨q.1,outsideSideBase_subset hw,he⟩
    · right
      apply mem_iUnion.mpr
      refine ⟨b,?_⟩
      obtain ⟨p,hp'⟩ := GlobalPlumbingBoundarySeam.outsidePort_mem_range_boundarySeamMap
        negative b a ha (sideInclusion negative x) (he.symm.trans (congrArg _ hp.symm))
      exact ⟨GlobalPlumbingBoundarySeam.sourceHomeomorph p,hp'⟩

theorem phaseWindow_covers (p : BoundaryPhaseCoordinates.Phase) :
    ∃ c : ℝ,BoundaryPhaseCoordinates.phaseWindow c BoundaryPhaseCoordinates.zeroAngle = p := by
  refine ⟨Complex.arg (p : ℂ),?_⟩
  apply BoundaryPhaseCoordinates.phaseCircleHomeomorph.injective
  change Circle.exp (Complex.arg (p : ℂ) + 0) = _
  simpa using Circle.exp_arg (BoundaryPhaseCoordinates.phaseCircleHomeomorph p)

theorem radiusWindow_covers (r : ℝ) (hr : 0 < r) (p : sphere (0 : Plane) r) :
    ∃ c : ℝ,BoundaryPhaseCoordinates.radiusWindow r hr c
      BoundaryPhaseCoordinates.zeroAngle = p := by
  obtain ⟨c,hc⟩ := phaseWindow_covers ((BoundaryPhaseCoordinates.sphereScale r hr).symm p)
  exact ⟨c,congrArg (BoundaryPhaseCoordinates.sphereScale r hr) hc |>.trans
    ((BoundaryPhaseCoordinates.sphereScale r hr).apply_symm_apply p)⟩

def complexModel : Model ≃ₜ Plane × ℝ :=
  (Homeomorph.prodAssoc ℝ ℝ ℝ).symm.trans
    (Complex.equivRealProdCLM.toHomeomorph.symm.prodCongr (Homeomorph.refl ℝ))

def localSource : Set Model :=
  Ioo (-(portRadius-normalRadius)) (portRadius-normalRadius) ×ˢ
    (Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi)

theorem isOpen_localSource : IsOpen localSource := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

def localSourceHomeomorph : localSource ≃ₜ
    Ioo (-(portRadius-normalRadius)) (portRadius-normalRadius) ×
      BoundaryPhaseCoordinates.AngleWindow × BoundaryPhaseCoordinates.AngleWindow :=
  (Homeomorph.Set.prod _ _).trans
    ((Homeomorph.refl _).prodCongr (Homeomorph.Set.prod _ _))

def localParam (c d : ℝ) : localSource → LocalPlumbingBoundary.Source normalRadius portRadius :=
  Prod.map id (BoundaryPhaseCoordinates.phaseWindowPair c d) ∘ localSourceHomeomorph

theorem isOpenEmbedding_localParam (c d : ℝ) : IsOpenEmbedding (localParam c d) :=
  ((Homeomorph.refl _).isOpenEmbedding.prodMap
    (BoundaryPhaseCoordinates.isOpenEmbedding_phaseWindowPair c d)).comp
      localSourceHomeomorph.isOpenEmbedding

def planarSource (U : Set Plane) : Set Model :=
  complexModel ⁻¹' (U ×ˢ Ioo (-Real.pi) Real.pi)

theorem isOpen_planarSource {U : Set Plane} (hU : IsOpen U) : IsOpen (planarSource U) :=
  (hU.prod isOpen_Ioo).preimage complexModel.continuous

def planarSourceHomeomorph (U : Set Plane) : planarSource U ≃ₜ
    U × BoundaryPhaseCoordinates.AngleWindow :=
  (complexModel.sets rfl).trans (Homeomorph.Set.prod _ _)

def outsideParam (c : ℝ) : planarSource outsideSideBase → BoundaryOutsideFlowbox.Source :=
  Prod.map (Set.inclusion outsideSideBase_subset)
    (BoundaryPhaseCoordinates.radiusWindow normalRadius (by norm_num) c) ∘
      planarSourceHomeomorph outsideSideBase

theorem isOpenEmbedding_outsideParam (c : ℝ) : IsOpenEmbedding (outsideParam c) := by
  have hi : IsOpenEmbedding (Set.inclusion outsideSideBase_subset) :=
    .of_comp _ BoundaryOutsideFlowbox.isOpen_baseSet.isOpenEmbedding_subtypeVal
      isOpen_outsideSideBase.isOpenEmbedding_subtypeVal
  exact (hi.prodMap (BoundaryPhaseCoordinates.isOpenEmbedding_radiusWindow
    normalRadius (by norm_num) c)).comp (planarSourceHomeomorph outsideSideBase).isOpenEmbedding

def seamParam (c : ℝ) : planarSource GlobalPlumbingBoundarySeam.baseAnnulus →
    GlobalPlumbingBoundarySeam.baseAnnulus × sphere (0 : Plane) normalRadius :=
  Prod.map id (BoundaryPhaseCoordinates.radiusWindow normalRadius (by norm_num) c) ∘
    planarSourceHomeomorph GlobalPlumbingBoundarySeam.baseAnnulus

theorem isOpenEmbedding_seamParam (c : ℝ) : IsOpenEmbedding (seamParam c) :=
  ((Homeomorph.refl _).isOpenEmbedding.prodMap
    (BoundaryPhaseCoordinates.isOpenEmbedding_radiusWindow normalRadius (by norm_num) c)).comp
      (planarSourceHomeomorph GlobalPlumbingBoundarySeam.baseAnnulus).isOpenEmbedding

theorem localChart_mem_side (negative : Bool)
    (p : LocalPlumbingBoundary.Source normalRadius portRadius) :
    (LocalPlumbingBoundary.boundaryChart negative p : Space negative) ∈ sideBoundary negative :=
  ⟨(LocalPlumbingBoundary.boundaryChart negative p).2,local_not_mem_collar negative _⟩

theorem outsideChart_mem_side (negative : Bool) (c : ℝ)
    (p : planarSource outsideSideBase) :
    (BoundaryOutsideFlowbox.boundaryChart negative (outsideParam c p) : Space negative) ∈
      sideBoundary negative := by
  refine ⟨(BoundaryOutsideFlowbox.boundaryChart negative (outsideParam c p)).2,?_⟩
  change outsideInclusion negative (BoundaryOutsideFlowbox.outsideLift (outsideParam c p)) ∉ _
  rw [outside_mem_collar_iff]
  exact not_le_of_gt ((planarSourceHomeomorph outsideSideBase p).1.2.1)

theorem seamChart_mem_side (negative b : Bool)
    (p : GlobalPlumbingBoundarySeam.baseAnnulus × sphere (0 : Plane) normalRadius) :
    (GlobalPlumbingBoundarySeam.boundarySeamChart negative b p : Space negative) ∈
      sideBoundary negative := by
  refine ⟨(GlobalPlumbingBoundarySeam.boundarySeamChart negative b p).2,?_⟩
  let q := GlobalPlumbingBoundarySeam.sourceHomeomorph.symm p
  change GlobalPlumbingBoundarySeam.seamMap negative b q ∉ _
  by_cases hl : q ∈ GlobalPlumbingBoundarySeam.lowPiece
  · rw [GlobalPlumbingBoundarySeam.seamMap_low negative b ⟨q,hl⟩]
    exact local_not_mem_collar negative _
  · rw [GlobalPlumbingBoundarySeam.seamMap_high negative b
      ⟨q,GlobalPlumbingBoundarySeam.not_low_mem_high hl⟩]
    change outsideInclusion negative (GlobalPlumbingBoundarySeam.highOutside b _) ∉ _
    rw [outside_mem_collar_iff]
    have hu := norm_add_le (GlobalSelfPlumbing.center b) (q : KinkyPlumbing.Ambient).1
    rw [norm_center] at hu
    have hq := q.2.2.1
    change ¬ 2 ≤ ‖GlobalSelfPlumbing.center b + (q : KinkyPlumbing.Ambient).1‖
    norm_num [portRadius,GlobalPlumbingBoundarySeam.width] at hq
    linarith

inductive ChartIndex where
  | localPiece (firstAngle secondAngle : ℝ)
  | outside (normalAngle : ℝ)
  | seam (side : Bool) (normalAngle : ℝ)

def sourceSet : ChartIndex → Set Model
  | .localPiece _ _ => localSource
  | .outside _ => planarSource outsideSideBase
  | .seam _ _ => planarSource GlobalPlumbingBoundarySeam.baseAnnulus

theorem isOpen_sourceSet (i : ChartIndex) : IsOpen (sourceSet i) := by
  cases i with
  | localPiece _ _ => exact isOpen_localSource
  | outside _ => exact isOpen_planarSource isOpen_outsideSideBase
  | seam _ _ => exact isOpen_planarSource GlobalPlumbingBoundarySeam.isOpen_baseAnnulus

def boundaryChartMap (negative : Bool) : (i : ChartIndex) → sourceSet i → BoundarySpace negative
  | .localPiece c d => LocalPlumbingBoundary.boundaryChart negative ∘ localParam c d
  | .outside c => BoundaryOutsideFlowbox.boundaryChart negative ∘ outsideParam c
  | .seam b c => GlobalPlumbingBoundarySeam.boundarySeamChart negative b ∘ seamParam c

theorem isOpenEmbedding_boundaryChartMap (negative : Bool) (i : ChartIndex) :
    IsOpenEmbedding (boundaryChartMap negative i) := by
  cases i with
  | localPiece c d =>
    exact (LocalPlumbingBoundary.isOpenEmbedding_boundaryChart negative).comp
      (isOpenEmbedding_localParam c d)
  | outside c =>
    exact (BoundaryOutsideFlowbox.isOpenEmbedding_boundaryChart negative).comp
      (isOpenEmbedding_outsideParam c)
  | seam b c =>
    exact (GlobalPlumbingBoundarySeam.isOpenEmbedding_boundarySeamChart negative b).comp
      (isOpenEmbedding_seamParam c)

theorem boundaryChartMap_mem_side (negative : Bool) (i : ChartIndex) (p : sourceSet i) :
    (boundaryChartMap negative i p : Space negative) ∈ sideBoundary negative := by
  cases i with
  | localPiece c d => exact localChart_mem_side negative _
  | outside c => exact outsideChart_mem_side negative c p
  | seam b c => exact seamChart_mem_side negative b _

def chartMap (negative : Bool) (i : ChartIndex) : sourceSet i → Side negative :=
  fun p => ⟨boundaryChartMap negative i p,boundaryChartMap_mem_side negative i p⟩

theorem isOpenEmbedding_chartMap (negative : Bool) (i : ChartIndex) :
    IsOpenEmbedding (chartMap negative i) :=
  .of_comp _ (isOpenEmbedding_sideInclusion negative) (isOpenEmbedding_boundaryChartMap negative i)

theorem exists_chartMap (negative : Bool) (x : Side negative) :
    ∃ i : ChartIndex,x ∈ range (chartMap negative i) := by
  rcases sideBoundary_covered negative x with (h | h) | h
  · obtain ⟨p,hp⟩ := h
    obtain ⟨c,hc⟩ := phaseWindow_covers p.2.1
    obtain ⟨d,hd⟩ := phaseWindow_covers p.2.2
    let q := localSourceHomeomorph.symm
      (p.1,BoundaryPhaseCoordinates.zeroAngle,BoundaryPhaseCoordinates.zeroAngle)
    have hq : localParam c d q = p := by
      simp only [localParam,Function.comp_apply,q,Homeomorph.apply_symm_apply,
        Prod.map_apply,BoundaryPhaseCoordinates.phaseWindowPair,hc,hd,id_eq]
    refine ⟨.localPiece c d,q,?_⟩
    apply Subtype.ext
    change (LocalPlumbingBoundary.boundaryChart negative (localParam c d q) : Space negative) = x.1
    exact congrArg (fun y : BoundarySpace negative => (y : Space negative))
      ((congrArg (LocalPlumbingBoundary.boundaryChart negative) hq).trans hp)
  · obtain ⟨p,hp⟩ := h
    have he : outsideInclusion negative (BoundaryOutsideFlowbox.outsideLift p) = x.1 :=
      congrArg (fun y : BoundarySpace negative => (y : Space negative)) hp
    have hs : outsideInclusion negative (BoundaryOutsideFlowbox.outsideLift p) ∈
        sideBoundary negative := he.symm ▸ x.2
    have hbase : ‖(p.1 : Plane)‖ < 2 := lt_of_not_ge
      (fun h => hs.2 ((outside_mem_collar_iff negative _).mpr h))
    let z : outsideSideBase := ⟨p.1,hbase,p.1.2.2⟩
    obtain ⟨c,hc⟩ := radiusWindow_covers normalRadius (by norm_num) p.2
    let q := (planarSourceHomeomorph outsideSideBase).symm
      (z,BoundaryPhaseCoordinates.zeroAngle)
    have hq : outsideParam c q = p := by
      change Prod.map _ _ ((planarSourceHomeomorph outsideSideBase)
        ((planarSourceHomeomorph outsideSideBase).symm _)) = p
      rw [Homeomorph.apply_symm_apply]
      exact Prod.ext (Subtype.ext rfl) hc
    refine ⟨.outside c,q,?_⟩
    apply Subtype.ext
    change (BoundaryOutsideFlowbox.boundaryChart negative (outsideParam c q) : Space negative) = x.1
    exact congrArg (fun y : BoundarySpace negative => (y : Space negative))
      ((congrArg (BoundaryOutsideFlowbox.boundaryChart negative) hq).trans hp)
  · obtain ⟨b,p,hp⟩ := mem_iUnion.mp h
    obtain ⟨c,hc⟩ := radiusWindow_covers normalRadius (by norm_num) p.2
    let q := (planarSourceHomeomorph GlobalPlumbingBoundarySeam.baseAnnulus).symm
      (p.1,BoundaryPhaseCoordinates.zeroAngle)
    have hq : seamParam c q = p := by
      change Prod.map _ _ ((planarSourceHomeomorph GlobalPlumbingBoundarySeam.baseAnnulus)
        ((planarSourceHomeomorph GlobalPlumbingBoundarySeam.baseAnnulus).symm _)) = p
      rw [Homeomorph.apply_symm_apply]
      exact Prod.ext rfl hc
    refine ⟨.seam b c,q,?_⟩
    apply Subtype.ext
    change (GlobalPlumbingBoundarySeam.boundarySeamChart negative b (seamParam c q) : Space negative) = x.1
    exact congrArg (fun y : BoundarySpace negative => (y : Space negative))
      ((congrArg (GlobalPlumbingBoundarySeam.boundarySeamChart negative b) hq).trans hp)

theorem sourceSet_nonempty (i : ChartIndex) : Nonempty (sourceSet i) := by
  cases i with
  | localPiece _ _ =>
    exact ⟨localSourceHomeomorph.symm
      (⟨0,by norm_num [normalRadius,portRadius]⟩,
        BoundaryPhaseCoordinates.zeroAngle,BoundaryPhaseCoordinates.zeroAngle)⟩
  | outside _ =>
    exact ⟨(planarSourceHomeomorph outsideSideBase).symm
      (⟨0,by norm_num [outsideSideBase,portRadius]⟩,BoundaryPhaseCoordinates.zeroAngle)⟩
  | seam _ _ =>
    exact ⟨(planarSourceHomeomorph GlobalPlumbingBoundarySeam.baseAnnulus).symm
      (⟨(portRadius : Plane),by
        norm_num [GlobalPlumbingBoundarySeam.baseAnnulus,GlobalPlumbingBoundarySeam.width,
          portRadius]⟩,BoundaryPhaseCoordinates.zeroAngle)⟩

def modelEquiv : Model ≃L[ℝ] E3 :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Model,Module.finrank_prod])

def coordinateMap (i : ChartIndex) : sourceSet i → E3 := modelEquiv ∘ Subtype.val

theorem isOpenEmbedding_coordinateMap (i : ChartIndex) : IsOpenEmbedding (coordinateMap i) :=
  modelEquiv.toHomeomorph.isOpenEmbedding.comp (isOpen_sourceSet i).isOpenEmbedding_subtypeVal

def sourceCoordinateChart (i : ChartIndex) : OpenPartialHomeomorph (sourceSet i) E3 := by
  let := sourceSet_nonempty i
  exact (isOpenEmbedding_coordinateMap i).toOpenPartialHomeomorph (coordinateMap i)

theorem sourceCoordinateChart_source (i : ChartIndex) :
    (sourceCoordinateChart i).source = univ := by
  let := sourceSet_nonempty i
  exact (isOpenEmbedding_coordinateMap i).toOpenPartialHomeomorph_source (coordinateMap i)

def atlasChart (negative : Bool) (i : ChartIndex) : OpenPartialHomeomorph (Side negative) E3 :=
  (sourceCoordinateChart i).lift_openEmbedding (isOpenEmbedding_chartMap negative i)

theorem atlasChart_source (negative : Bool) (i : ChartIndex) :
    (atlasChart negative i).source = range (chartMap negative i) := by
  rw [atlasChart,OpenPartialHomeomorph.lift_openEmbedding_source,
    sourceCoordinateChart_source,image_univ]

theorem exists_atlasChart (negative : Bool) (x : Side negative) :
    ∃ i : ChartIndex,x ∈ (atlasChart negative i).source := by
  simpa only [atlasChart_source] using exists_chartMap negative x

/-- The actual whole side boundary, in its inherited subspace topology,
has a three-dimensional real atlas.  The retained outer collar is excluded. -/
@[instance_reducible]
def chartedSpaceSide (negative : Bool) : ChartedSpace E3 (Side negative) where
  atlas := range (atlasChart negative)
  chartAt x := atlasChart negative (Classical.choose (exists_atlasChart negative x))
  mem_chart_source x := Classical.choose_spec (exists_atlasChart negative x)
  chart_mem_atlas _ := mem_range_self _

/-- A chart in the direction needed by the actual inward product collar. -/
theorem exists_euclidean_chart (negative : Bool) (x : Side negative) :
    ∃ U : Set E3,IsOpen U ∧ ∃ f : U → Side negative,IsOpenEmbedding f ∧ x ∈ range f := by
  obtain ⟨i,p,hp⟩ := exists_chartMap negative x
  let U := modelEquiv.symm ⁻¹' sourceSet i
  let h : U ≃ₜ sourceSet i := modelEquiv.symm.toHomeomorph.sets rfl
  refine ⟨U,(isOpen_sourceSet i).preimage modelEquiv.symm.continuous,
    chartMap negative i ∘ h,(isOpenEmbedding_chartMap negative i).comp h.isOpenEmbedding,?_⟩
  exact ⟨h.symm p,by simpa only [Function.comp_apply,Homeomorph.apply_symm_apply] using hp⟩

end Poincare4D.CompactPlumbingAtlas

#print axioms Poincare4D.CompactPlumbingAtlas.Side
#print axioms Poincare4D.CompactPlumbingAtlas.Model
#print axioms Poincare4D.CompactPlumbingAtlas.E3
#print axioms Poincare4D.CompactPlumbingAtlas.sideInclusion
#print axioms Poincare4D.CompactPlumbingAtlas.isOpenEmbedding_sideInclusion
#print axioms Poincare4D.CompactPlumbingAtlas.localBoundary_region_or_port
#print axioms Poincare4D.CompactPlumbingAtlas.outsideSideBase
#print axioms Poincare4D.CompactPlumbingAtlas.isOpen_outsideSideBase
#print axioms Poincare4D.CompactPlumbingAtlas.outsideSideBase_subset
#print axioms Poincare4D.CompactPlumbingAtlas.outsideSide_region_or_port
#print axioms Poincare4D.CompactPlumbingAtlas.sideBoundary_covered
#print axioms Poincare4D.CompactPlumbingAtlas.phaseWindow_covers
#print axioms Poincare4D.CompactPlumbingAtlas.radiusWindow_covers
#print axioms Poincare4D.CompactPlumbingAtlas.complexModel
#print axioms Poincare4D.CompactPlumbingAtlas.localSource
#print axioms Poincare4D.CompactPlumbingAtlas.isOpen_localSource
#print axioms Poincare4D.CompactPlumbingAtlas.localSourceHomeomorph
#print axioms Poincare4D.CompactPlumbingAtlas.localParam
#print axioms Poincare4D.CompactPlumbingAtlas.isOpenEmbedding_localParam
#print axioms Poincare4D.CompactPlumbingAtlas.planarSource
#print axioms Poincare4D.CompactPlumbingAtlas.isOpen_planarSource
#print axioms Poincare4D.CompactPlumbingAtlas.planarSourceHomeomorph
#print axioms Poincare4D.CompactPlumbingAtlas.outsideParam
#print axioms Poincare4D.CompactPlumbingAtlas.isOpenEmbedding_outsideParam
#print axioms Poincare4D.CompactPlumbingAtlas.seamParam
#print axioms Poincare4D.CompactPlumbingAtlas.isOpenEmbedding_seamParam
#print axioms Poincare4D.CompactPlumbingAtlas.localChart_mem_side
#print axioms Poincare4D.CompactPlumbingAtlas.outsideChart_mem_side
#print axioms Poincare4D.CompactPlumbingAtlas.seamChart_mem_side
#print axioms Poincare4D.CompactPlumbingAtlas.ChartIndex
#print axioms Poincare4D.CompactPlumbingAtlas.sourceSet
#print axioms Poincare4D.CompactPlumbingAtlas.isOpen_sourceSet
#print axioms Poincare4D.CompactPlumbingAtlas.boundaryChartMap
#print axioms Poincare4D.CompactPlumbingAtlas.isOpenEmbedding_boundaryChartMap
#print axioms Poincare4D.CompactPlumbingAtlas.boundaryChartMap_mem_side
#print axioms Poincare4D.CompactPlumbingAtlas.chartMap
#print axioms Poincare4D.CompactPlumbingAtlas.isOpenEmbedding_chartMap
#print axioms Poincare4D.CompactPlumbingAtlas.exists_chartMap
#print axioms Poincare4D.CompactPlumbingAtlas.sourceSet_nonempty
#print axioms Poincare4D.CompactPlumbingAtlas.modelEquiv
#print axioms Poincare4D.CompactPlumbingAtlas.coordinateMap
#print axioms Poincare4D.CompactPlumbingAtlas.isOpenEmbedding_coordinateMap
#print axioms Poincare4D.CompactPlumbingAtlas.sourceCoordinateChart
#print axioms Poincare4D.CompactPlumbingAtlas.sourceCoordinateChart_source
#print axioms Poincare4D.CompactPlumbingAtlas.atlasChart
#print axioms Poincare4D.CompactPlumbingAtlas.atlasChart_source
#print axioms Poincare4D.CompactPlumbingAtlas.exists_atlasChart
#print axioms Poincare4D.CompactPlumbingAtlas.chartedSpaceSide
#print axioms Poincare4D.CompactPlumbingAtlas.exists_euclidean_chart
