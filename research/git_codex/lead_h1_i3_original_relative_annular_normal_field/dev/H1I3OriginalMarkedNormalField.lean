import H1I3OriginalAngularNormalField
import H1I3PeriodicNormalFieldDescent

noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3RelativeNormal
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T}
  (E : FullLowerEmbedding D) (K : FullUpperEmbedding T)

def markedPhase (t : ℝ) : Circle := markedCircleParam (circleParam t)

private theorem markedPhase_smooth : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ markedPhase :=
  markedCircleParam.contMDiff.comp AddCircle.contMDiff_coe

private theorem markedPhase_derivative_surjective (t : ℝ) :
    Surjective (mfderiv 𝓘(ℝ) (𝓡 1) markedPhase t) := by
  let d := markedCircleParam
  let z := d (circleParam t)
  have he : (d : Circle1 → Circle) ∘ d.symm = id := funext d.apply_symm_apply
  have hd := mfderiv_comp z (d.contMDiff.mdifferentiableAt (by simp) (x := d.symm z))
    (d.symm.contMDiff.mdifferentiableAt (by simp) (x := z))
  rw [he,mfderiv_id] at hd
  have hS : Surjective (mfderiv 𝓘(ℝ) (𝓡 1) d (circleParam t)) := by
    have hRight : RightInverse (mfderiv (𝓡 1) 𝓘(ℝ) d.symm z)
        (mfderiv 𝓘(ℝ) (𝓡 1) d (d.symm z)) := fun u => (congrArg (fun A => A u) hd).symm
    have he' : d.symm z = circleParam t := d.symm_apply_apply _
    exact he' ▸ hRight.surjective
  have hd' : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) circleParam t :=
    AddCircle.contMDiff_coe.mdifferentiableAt (by simp)
  change Surjective (mfderiv 𝓘(ℝ) (𝓡 1) ((d : Circle1 → Circle) ∘ circleParam) t)
  rw [mfderiv_comp t (d.contMDiff.mdifferentiableAt (by simp)) hd']
  exact hS.comp (AddCircle.bijective_mfderiv_coe t).surjective

/-- A smooth, nowhere tangent lift of a section of the normal quotient
along the exact old disk boundary, retaining both original signed radial jets. -/
structure OriginalMarkedNormalField where
  field : Circle → TangentBundle nativeModel (W U)
  base : ∀ z, (field z).1 = diskBoundaryRead E K z
  smooth : ContMDiff (𝓡 1) nativeModel.tangent ∞ field
  normal : ∀ z : Circle, (field z).2 ∉
    LinearMap.range (mfderiv (𝓡 1) nativeModel (diskBoundaryRead E K) z).toLinearMap
  inward : ∀ z : Circle, diskBoundaryRead E K z ∈ sideSet U s →
    mfderiv nativeModel 𝓘(ℝ) (sideDepth U s) (diskBoundaryRead E K z) (field z).2 = 1
  left_jet : ∃ δ > 0, ∀ t ∈ Ioo (-δ) δ, (field (markedPhase t)).2 = leftAngularRadial T t
  right_jet : ∃ δ > 0, ∀ t ∈ Ioo (1/2-δ) (1/2+δ),
    (field (markedPhase t)).2 = rightAngularRadial T t

theorem original_marked_normal_field :
    Nonempty (OriginalMarkedNormalField E K) := by
  obtain ⟨δ,hδ,hδsmall,v,hv,hn,hd,hl,hr,hm⟩ := original_angular_normal_field E K
  let F (t : ℝ) : TangentBundle nativeModel (W U) := ⟨actualAngular E K t,v t⟩
  have hF (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : F (t+1) = F t := by
    apply Bundle.TotalSpace.ext (angularRead_periodic E.improved.lower K.upper t)
    exact heq_of_eq (hm t ht)
  obtain ⟨g,hg,hge⟩ := smooth_circle_descent_of_matching_turn F hδ (hδsmall.trans (by norm_num)) hv hF
  let J := g ∘ markedCircleParam.symm
  have hJ (t : ℝ) (ht : t ∈ Ioo (-δ) (1+δ)) : J (markedPhase t) = F t := by
    change g (markedCircleParam.symm (markedCircleParam (circleParam t))) = F t
    rw [markedCircleParam.symm_apply_apply]
    exact hge ht
  have repr (z : Circle) : ∃ t ∈ Ico (0:ℝ) 1, markedPhase t = z := by
    let t := AddCircle.equivIco 1 0 (markedCircleParam.symm z)
    refine ⟨t.val,?_,?_⟩
    · simpa only [zero_add] using t.property
    · have ht : circleParam t.val = markedCircleParam.symm z := AddCircle.coe_equivIco
      exact (congrArg markedCircleParam ht).trans (markedCircleParam.apply_symm_apply z)
  have hwindow (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : t ∈ Ioo (-δ) (1+δ) :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hbase (t : ℝ) : diskBoundaryRead E K (markedPhase t) = actualAngular E K t := by
    unfold diskBoundaryRead markedPhase
    rw [Function.comp_apply,markedCircleParam.symm_apply_apply]
    rfl
  refine ⟨⟨J,?_,hg.comp markedCircleParam.symm.contMDiff,?_,?_,?_,?_⟩⟩
  · intro z
    obtain ⟨t,ht,rfl⟩ := repr z
    exact (congrArg (fun w : TangentBundle nativeModel (W U) => w.1)
      (hJ t (hwindow t ht))).trans (hbase t).symm
  · intro z
    obtain ⟨t,ht,rfl⟩ := repr z
    intro he
    obtain ⟨w,hw⟩ := he
    obtain ⟨u,hu⟩ := markedPhase_derivative_surjective t w
    have htD := mfderiv_comp t ((diskBoundaryRead_smooth E K).mdifferentiableAt (by simp))
      (markedPhase_smooth.mdifferentiableAt (by simp))
    have hd : diskBoundaryRead E K ∘ markedPhase = actualAngular E K := funext hbase
    rw [hd] at htD
    have hEq := congrArg (fun A : ℝ →L[ℝ] NativeVector => A u) htD
    have he' : (J (markedPhase t)).2 = v t :=
      congrArg (fun z : TangentBundle nativeModel (W U) => (z.2 : NativeVector)) (hJ t (hwindow t ht))
    apply hn t (Ico_subset_Icc_self ht)
    refine ⟨u,hEq.trans ?_⟩
    exact (congrArg (fun x => (mfderiv (𝓡 1) nativeModel (diskBoundaryRead E K) (markedPhase t)) x) hu).trans
      (hw.trans he')
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := repr z
    have he : (J (markedPhase t)).2 = v t :=
      congrArg (fun z : TangentBundle nativeModel (W U) => (z.2 : NativeVector)) (hJ t (hwindow t ht))
    have hs : actualAngular E K t ∈ sideSet U s := hbase t ▸ hz
    have hD : angularDepthDerivative E K t (v t) = 1 := by
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · have htv : t ∈ Ioo (-δ) δ := by rw [← h0]; exact ⟨by linarith, hδ⟩
        rw [hl htv]
        exact (left_angular_normal_jet E K).2 t (by rw [← h0]; constructor <;> linarith [T.ε_pos])
      have htR : 1/2 ≤ t := by
        by_contra h
        have hi := lower_angular_interior E K ⟨h0,lt_of_not_ge h⟩
        change actualAngular E K t ∈ nativeModel.interior (W U) at hi
        rw [← physical_interior_native] at hi
        exact (Set.disjoint_left.mp (interiorStratum_disjoint_side s)) hi hs
      exact hd t ⟨htR,ht.2.le⟩
    rw [he]
    exact (hbase t).symm ▸ hD
  · refine ⟨δ,hδ,?_⟩
    intro t ht
    exact (congrArg (fun z : TangentBundle nativeModel (W U) => (z.2 : NativeVector))
      (hJ t ⟨ht.1,by linarith [ht.2]⟩)).trans (hl ht)
  · refine ⟨δ,hδ,?_⟩
    intro t ht
    exact (congrArg (fun z : TangentBundle nativeModel (W U) => (z.2 : NativeVector))
      (hJ t ⟨by linarith [ht.1],by linarith [ht.2]⟩)).trans (hr ht)

end Poincare4D.H1.Handle.I3RelativeNormal
