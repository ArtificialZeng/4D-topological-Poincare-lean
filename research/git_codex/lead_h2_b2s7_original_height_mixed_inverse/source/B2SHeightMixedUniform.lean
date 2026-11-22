import B2SHeightMixedControl

noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap UpperTransverse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
  {X : OneCrossing C} (B : OriginalCommonRegularTube X)

open scoped BigOperators

/-- One constant and one open neighborhood suffice for every point of
a closed central band under the pointwise original span hypothesis. -/
theorem exists_uniform_perp_control {a b : ℝ} (hband : Icc a b ⊆ Ioo B.cp B.cq)
    (hspan : ∀ s ∈ Icc a b, transportedKernelSpan B (commonCenter B s)) :
    ∃ (O : Set (W U)) (K : ℝ), IsOpen O ∧ 0 < K ∧
      commonCenter B '' Icc a b ⊆ O ∧ O ⊆ B.domain ∧
      (∀ y ∈ O, commonCenter B (S.f y) ∈ O) ∧
      (∀ y ∈ O, PerpControlled B K y ∧ ((heightMixed B y).2 = 0 ↔ y ∈ range X.gamma)) := by
  let A := commonCenter B '' Icc a b
  have hA : IsCompact A := isCompact_Icc.image (commonCenter_continuous B)
  have hloc (x : W U) : x ∈ A → ∃ (O : Set (W U)) (K : ℝ), IsOpen O ∧ x ∈ O ∧
      O ⊆ B.domain ∧ 0 < K ∧ (∀ y ∈ O, commonCenter B (S.f y) ∈ O) ∧
      (∀ y ∈ O, PerpControlled B K y ∧ ((heightMixed B y).2 = 0 ↔ y ∈ range X.gamma)) := by
    rintro ⟨s,hs,rfl⟩
    obtain ⟨I,O,K,hO,hx,ht,hK,hctr,hc⟩ := exists_heightMixed_neighborhood B (B.center s (hband hs))
      (commonCenter_on_orbit B s) (hspan s hs)
    exact ⟨O,K,hO,hx,ht.trans I.source_in_tube,hK,hctr,hc⟩
  have hchoose (x : W U) : ∃ (O : Set (W U)) (K : ℝ), x ∈ A → IsOpen O ∧ x ∈ O ∧
      O ⊆ B.domain ∧ 0 < K ∧ (∀ y ∈ O, commonCenter B (S.f y) ∈ O) ∧
      (∀ y ∈ O, PerpControlled B K y ∧ ((heightMixed B y).2 = 0 ↔ y ∈ range X.gamma)) := by
    by_cases hx : x ∈ A
    · obtain ⟨O,K,h⟩ := hloc x hx
      exact ⟨O,K,fun _ => h⟩
    · exact ⟨∅,1,fun hy => (hx hy).elim⟩
  choose O K hOK using hchoose
  have hn (x : W U) (hx : x ∈ A) : O x ∈ 𝓝 x := (hOK x hx).1.mem_nhds (hOK x hx).2.1
  obtain ⟨F,hFA,hcover⟩ := hA.elim_nhds_subcover O hn
  let V := ⋃ x ∈ F, O x
  let K₀ : ℝ := (∑ x ∈ F, K x) + 1
  have hK0 (x : W U) (hx : x ∈ F) : 0 ≤ K x := (hOK x (hFA x hx)).2.2.2.1.le
  have hH : 0 < K₀ := by
    have hs := Finset.sum_nonneg (fun x hx => hK0 x hx)
    dsimp [K₀]
    linarith
  refine ⟨V,K₀,isOpen_iUnion fun x => isOpen_iUnion fun hx => (hOK x (hFA x hx)).1,
    hH,hcover,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp hy
    exact (hOK x (hFA x hx)).2.2.1 hxy
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨x,hx,(hOK x (hFA x hx)).2.2.2.2.1 y hxy⟩
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp hy
    have hs : K x ≤ ∑ y ∈ F, K y := Finset.single_le_sum (fun y hy => hK0 y hy) hx
    have hs' : K x ≤ K₀ := by dsimp [K₀]; linarith
    have hm := mul_le_mul_of_nonneg_right hs' (norm_nonneg ((heightMixed B y).2))
    obtain ⟨hp,hmixed⟩ := (hOK x (hFA x hx)).2.2.2.2.2 y hxy
    exact ⟨⟨hp.1.trans hm,hp.2.trans hm⟩,hmixed⟩

/-- The uniform neighborhood admits a relatively compact original
section patch with the same fixed-time height transport throughout
the closed band. -/
theorem exists_uniform_flow_patch {a b : ℝ} {O : Set (W U)} (hO : IsOpen O)
    (hcover : commonCenter B '' Icc a b ⊆ O) :
    ∃ V : Set (W U), IsOpen V ∧ X.gamma B.lower.sectionData.τ ∈ V ∧
      IsCompact (closure V) ∧ closure V ⊆ B.V ∧
      ∀ y ∈ closure V, ∀ s ∈ Icc a b, commonRegularMove C B.cp s y ∈ O := by
  let x := X.gamma B.lower.sectionData.τ
  let F := fun z : ℝ × W U => commonRegularMove C B.cp z.1 z.2
  have hF : Continuous F :=
    (originalFlow_joint_continuous C).comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  have hprod : Icc a b ×ˢ ({x} : Set (W U)) ⊆ F ⁻¹' O := by
    rintro ⟨s,y⟩ ⟨hs,hy⟩
    obtain rfl := mem_singleton_iff.mp hy
    exact hcover (mem_image_of_mem (commonCenter B) hs)
  obtain ⟨J,N,_,hN,hJ,hxN,hJN⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton (hO.preimage hF) hprod
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) :=
    nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  have h₀ : ({x} : Set (W U)) ⊆ N ∩ B.V :=
    singleton_subset_iff.mpr ⟨hxN (mem_singleton x),B.orbit_in_V⟩
  obtain ⟨V,hV,hxV,hcl,hcomp⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton (hN.inter B.open_V) h₀
  refine ⟨V,hV,hxV (mem_singleton x),hcomp,fun _ hy => (hcl hy).2,?_⟩
  intro y hy s hs
  change (s,y) ∈ F ⁻¹' O
  exact hJN ⟨hJ hs,(hcl hy).1⟩

end Poincare4D.B2S
