import I3CAmbientField
import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport

noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Function Topology TopologicalSpace Bundle
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I3MarkedAmbient
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
open I3RelativeNormal
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

abbrev productModel := (𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

def capInProduct (w : W U) : P × ℝ := (haPi U w,haHeight U w)

theorem capInProduct_embedding : IsEmbedding (capInProduct (U := U)) := by
  exact ((IsEmbedding.id (X := P)).prodMap
    (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : unitInterval → ℝ))).comp
    IsEmbedding.subtypeVal

theorem capInProduct_smooth : ContMDiff nativeModel productModel ∞ (capInProduct (U := U)) :=
  haPi_smooth.prodMk haHeight_smooth

theorem capInProduct_rank (y : W U) :
    Injective (mfderiv nativeModel productModel capInProduct y) := by
  have hc := mfderiv_prodMk
    ((haPi_smooth (U := U)).mdifferentiableAt (by simp) (x := y))
    ((haHeight_smooth (U := U)).mdifferentiableAt (by simp) (x := y))
  change (mfderiv nativeModel productModel capInProduct y : NativeVector →L[ℝ] Euclidean4 × ℝ) = _ at hc
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have he : (mfderiv nativeModel productModel capInProduct y : NativeVector →L[ℝ] Euclidean4 × ℝ) v = 0 := hv
  have hn : (mfderiv nativeModel 𝓘(ℝ,Euclidean4) (haPi U) y v,
      mfderiv nativeModel 𝓘(ℝ) (haHeight U) y v) = ((0,0) : Euclidean4 × ℝ) :=
    (congrArg (fun D : NativeVector →L[ℝ] Euclidean4 × ℝ => D v) hc).symm.trans he
  exact ha_tangent_eq_zero y v (congrArg Prod.fst hn) (congrArg Prod.snd hn)

variable {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T}
  {E : FullLowerEmbedding D} {K : FullUpperEmbedding T}

def doubledRead (E : FullLowerEmbedding D) (K : FullUpperEmbedding T) : Circle → P × ℝ :=
  capInProduct ∘ diskBoundaryRead E K

/-- The same original normal field, pushed through the original
height and base coordinates, extends to the two-sided product. -/
theorem original_marked_product_extension (S : OriginalMarkedNormalField E K) :
    ∃ Y : ∀ y : P × ℝ, TangentSpace productModel y,
      ContMDiff productModel productModel.tangent ∞
        (fun y => (⟨y,Y y⟩ : TangentBundle productModel (P × ℝ))) ∧
      IsCompact (tsupport Y) ∧
      ∀ z : Circle, Y (doubledRead E K z) =
        mfderiv nativeModel productModel capInProduct (diskBoundaryRead E K z) (S.field z).2 := by
  let c := doubledRead E K
  let A := tangentMap nativeModel productModel (capInProduct (U := U)) ∘ S.field
  have hc : ContMDiff (𝓡 1) productModel ∞ c := capInProduct_smooth.comp (diskBoundaryRead_smooth E K)
  have hS : ContMDiff (𝓡 1) productModel.tangent ∞ A :=
    (capInProduct_smooth.contMDiff_tangentMap (m := ∞) (by simp)).comp S.smooth
  have hbase (z : Circle) : (A z).1 = c z := congrArg capInProduct (S.base z)
  have hP : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ markedPhase :=
    markedCircleParam.contMDiff.comp AddCircle.contMDiff_coe
  have hOpen : IsOpenMap markedPhase := markedCircleParam.toHomeomorph.isOpenMap.comp circleParam_open
  have hOnto : Surjective markedPhase := markedCircleParam.surjective.comp QuotientAddGroup.mk_surjective
  have hC : IsCompact (range c) := isCompact_range hc.continuous
  have hEmb : IsEmbedding c := capInProduct_embedding.comp (diskBoundaryRead_embedding E K)
  have hEq : diskBoundaryRead E K ∘ markedPhase = actualAngular E K := by
    funext t
    unfold diskBoundaryRead markedPhase
    rw [Function.comp_apply,Function.comp_apply,markedCircleParam.symm_apply_apply]
    rfl
  have hInj (t : ℝ) : Injective (mfderiv 𝓘(ℝ) productModel (c ∘ markedPhase) t) := by
    have hd := mfderiv_comp t (capInProduct_smooth.mdifferentiableAt (by simp)
      (x := actualAngular E K t)) ((angular_smooth E K).mdifferentiableAt (by simp))
    have he : c ∘ markedPhase = capInProduct ∘ actualAngular E K := by
      change (capInProduct ∘ diskBoundaryRead E K) ∘ markedPhase = _
      rw [Function.comp_assoc,hEq]
    rw [he,hd]
    exact (capInProduct_rank _).comp (angular_derivative_injective E K t)
  obtain ⟨Y,C,hY,hC',_,hY0,hEq'⟩ := finite_ambient_field_extension hC
    (fun z => (A z).2) isOpen_univ (subset_univ _) (by
      intro z
      obtain ⟨t,rfl⟩ := hOnto z
      obtain ⟨Z⟩ := local_ambient_lift_of_parameter hc hEmb hP hOpen A hS hbase t (hInj t)
      exact ⟨Z.region,Z.field,Z.region_open,Z.center_mem,Z.smooth,Z.on_trace⟩)
  have hSupp : tsupport Y ⊆ C :=
    closure_minimal (fun y hy => by
      by_contra h
      exact hy (hY0 y h)) hC'.isClosed
  refine ⟨Y,hY,hC'.of_isClosed_subset isClosed_closure hSupp,?_⟩
  intro z
  have he := hEq' z
  let B' (w : W U) : Euclidean4 × ℝ := mfderiv nativeModel productModel capInProduct w (S.field z).2
  exact he.trans (congrArg B' (S.base z))

end Poincare4D.H1.Handle.I3MarkedAmbient
