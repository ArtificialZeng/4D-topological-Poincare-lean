import B2CRebuildLocal
import B2CStandaloneStatementsR3b
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z}


/-- Height input for the relative seed. Inside the working compact set the
gradient and the normalized Morse charts are constructed below. -/
structure B2CBandedSeedHeightR3b (A : AdmissibleInputR3 D) where
  f : W U → ℝ
  smooth : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f
  range : ∀ x ∈ Z.carrier, f x ∈ Icc 0 1
  K : Set (W U)
  compact : IsCompact K
  clear : K ⊆ interior Z.carrier \ closure D.N
  physical : ∀ x ∈ K, nativeModel.IsInteriorPoint x
  eq_off : EqOn f D.base Kᶜ
  descent_off : ∀ x ∈ Z.carrier, x ∉ K → dfV fiveModel D.base D.Vref x < 0
  finite : {x | x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel f x}.Finite
  critical_in : ∀ x ∈ Z.carrier, IsCriticalPointAt nativeModel f x → x ∈ K
  nondegenerate : ∀ x ∈ Z.carrier, IsCriticalPointAt nativeModel f x →
    IsNondegenerateCriticalPointAt nativeModel f x
  middle : ∀ x ∈ Z.carrier, IsCriticalPointAt nativeModel f x → f x ∈ Ioo A.δ (1-A.δ)

/-- A finite relative Morse height of the admitted band yields the full
state, by compactly supported descent and normal-chart gluing. -/
theorem b2s1R3b_of_banded_seed_height [SigmaCompactSpace (W U)]
    {A₀ : AdmissibleInputR3 D} (M : B2CBandedSeedHeightR3b A₀) : B2S1R3b A₀ := by
  let CritF : Set (W U) := {x | x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel M.f x}
  have hCritF : CritF ⊆ M.K := fun x hx => M.critical_in x hx.1 hx.2
  let G : Set (W U) := (interior Z.carrier \ closure D.N) ∩ nativeModel.interior (W U)
  have hG : IsOpen G := (isOpen_interior.sdiff isClosed_closure).inter
    (nativeModel.isOpen_interior (n := ∞) (by simp))
  have hKG : M.K ⊆ G := fun x hx => ⟨M.clear hx,M.physical x hx⟩
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) :=
    nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  obtain ⟨A,hAo,hKA,hAG,hAc⟩ := exists_open_between_and_isCompact_closure
    M.compact hG hKG
  obtain ⟨R,hR,hRdisj⟩ := M.finite.t2_separation
  let Q := ↥(CritF)
  let : Finite Q := M.finite.to_subtype
  let N (z : Q) := R z.val ∩ A
  have hNopen (z : Q) : IsOpen (N z) := (hR z.val).2.inter hAo
  have hNmem (z : Q) : z.val ∈ N z := ⟨(hR z.val).1,hKA (hCritF z.property)⟩
  have hNdisj {z w : Q} (h : z ≠ w) : Disjoint (N z) (N w) :=
    (hRdisj z.property w.property (Subtype.val_injective.ne h)).mono inter_subset_left inter_subset_left
  have hmodels (z : Q) : Nonempty (B2CRebuildModel M.f z.val (N z)) :=
    exists_rebuild_model M.smooth (M.physical _ (hCritF z.property))
      (M.nondegenerate _ z.property.1 z.property.2) (hNopen z) (hNmem z)
  let B (z : Q) := Classical.choice (hmodels z)
  let C : Set (W U) := ⋃ z : Q, (B z).core
  have hCcompact : IsCompact C := isCompact_iUnion (fun z => (B z).core_compact)
  have hCsub : C ⊆ A := by
    intro x hx
    obtain ⟨z,h⟩ := mem_iUnion.mp hx
    exact ((B z).modelRoom_in ((B z).core_in_modelRoom h)).2
  have hCritC : CritF ⊆ C :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,(B ⟨x,hx⟩).center_in_core⟩
  let L (x : W U) : TangentSpace fiveModel x →L[ℝ] ℝ :=
    mfderiv fiveModel 𝓘(ℝ,ℝ) M.f x
  let Fset (x : W U) : Set (TangentSpace fiveModel x) :=
    {v | (x ∉ A → v = D.Vref x) ∧
      (∀ z : Q, x ∈ (B z).core → v = (B z).field x) ∧
      (x ∈ Z.carrier → ¬ IsCriticalPointAt nativeModel M.f x → L x v < 0)}
  have hConvex (x : W U) : Convex ℝ (Fset x) := by
    intro v hv w hw a b ha hb hab
    refine ⟨fun hx => ?_,fun z hz => ?_,fun hx hc => ?_⟩
    · rw [hv.1 hx,hw.1 hx,← add_smul,hab,one_smul]
    · rw [hv.2.1 z hz,hw.2.1 z hz,← add_smul,hab,one_smul]
    · have hv' := hv.2.2 hx hc
      have hw' := hw.2.2 hx hc
      change L x (a • v + b • w) < 0
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      by_cases hh : a = 0
      · have hb' : 0 < b := by linarith
        rw [hh,zero_mul,zero_add]
        exact mul_neg_of_pos_of_neg hb' hw'
      · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (lt_of_le_of_ne ha (Ne.symm hh)) hv')
          (mul_nonpos_of_nonneg_of_nonpos hb hw'.le)
  have hgFive : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ M.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr M.smooth
  have hloc : ∀ x : W U, ∃ O ∈ 𝓝 x, ∃ V : (y : W U) → TangentSpace fiveModel y,
      ContMDiffOn fiveModel fiveModel.tangent ∞
        (fun y => (⟨y,V y⟩ : TangentBundle fiveModel (W U))) O ∧ ∀ y ∈ O, V y ∈ Fset y := by
    intro x
    by_cases hAx : x ∈ A
    · by_cases hCx : x ∈ C
      · obtain ⟨z,hz⟩ := mem_iUnion.mp hCx
        let E := (B z).modelRoom
        refine ⟨E,(B z).modelRoom_open.mem_nhds ((B z).core_in_modelRoom hz),
          (B z).field,(B z).field_smooth.contMDiffOn,?_⟩
        intro y hy
        have hyN := (B z).modelRoom_in hy
        refine ⟨fun h => (h hyN.2).elim,fun w hw => ?_,fun _ hc => ?_⟩
        · by_cases he : w = z
          · subst w; rfl
          · exact (disjoint_left.mp (hNdisj he)
              ((B w).modelRoom_in ((B w).core_in_modelRoom hw)) hyN).elim
        · exact (B z).field_descent hgFive hy hc z.property.2
      · have hOpen : IsOpen (A \ C) := hAo.sdiff hCcompact.isClosed
        have hreg : ¬ IsCriticalPointAt nativeModel M.f x := fun h =>
          hCx (hCritC ⟨interior_subset (hAG (subset_closure hAx)).1.1,h⟩)
        obtain ⟨E,V,hE,hxE,hV,hRate⟩ :=
          exists_local_rebuild_descent M.smooth (hAG (subset_closure hAx)).2 hreg
        refine ⟨E ∩ (A \ C),(hE.inter hOpen).mem_nhds ⟨hxE,hAx,hCx⟩,
          V,hV.mono inter_subset_left,?_⟩
        intro y hy
        exact ⟨fun h => (h hy.2.1).elim,
          fun z hz => (hy.2.2 (mem_iUnion.mpr ⟨z,hz⟩)).elim,
          fun _ _ => hRate y hy.1⟩
    · have hOff : IsOpen (M.K ∪ C)ᶜ := (M.compact.union hCcompact).isClosed.isOpen_compl
      have hxOff : x ∈ (M.K ∪ C)ᶜ :=
        fun h => hAx (h.elim (fun hk => hKA hk) (fun hc => hCsub hc))
      refine ⟨_,hOff.mem_nhds hxOff,D.Vref,D.Vref_smooth.contMDiffOn,?_⟩
      intro y hy
      have hyK : y ∉ M.K := fun h => hy (Or.inl h)
      refine ⟨fun _ => rfl,fun z hz => (hy (Or.inr (mem_iUnion.mpr ⟨z,hz⟩))).elim,
        fun hyZ hyreg => ?_⟩
      have hge : M.f =ᶠ[𝓝 y] D.base :=
        eventuallyEq_of_mem (M.compact.isClosed.isOpen_compl.mem_nhds hyK) M.eq_off
      unfold L
      rw [hge.mfderiv_eq]
      exact M.descent_off y hyZ hyK
  obtain ⟨V,hV⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    fiveModel (fun x : W U => TangentSpace fiveModel x) Fset hConvex hloc
  let K := closure A
  have hKI : InteriorSupport Z D K := ⟨hAc,fun x hx =>
    ⟨(hAG hx).1.1,fun h => (hAG hx).1.2 (subset_closure h)⟩⟩
  have hFoff : EqOn M.f D.base Kᶜ := fun x hx =>
    M.eq_off (fun hk => hx (subset_closure (hKA hk)))
  have hVoff (x : W U) (hx : x ∉ K) : V x = D.Vref x :=
    (hV x).1 (fun h => hx (subset_closure h))
  let chart (x : W U) (hx : x ∈ Z.carrier) (hc : IsCriticalPointAt nativeModel M.f x) :=
    (B ⟨x,⟨hx,hc⟩⟩).chart
  let T : MorseState D := {
    f := M.f
    smooth := M.smooth
    fixed := fun x hx => hFoff (fun h => (hKI.2 h).2 hx)
    range := M.range
    critical := M.finite
    nondegenerate := M.nondegenerate
    critical_interior := fun x hx hc => ⟨(M.clear (M.critical_in x hx hc)).1,
      fun h => (M.clear (M.critical_in x hx hc)).2 (subset_closure h)⟩
    support := ⟨K,hKI,hFoff⟩
    V := V
    V_smooth := V.contMDiff
    V_fixed := fun x hx => hVoff x (fun h => (hKI.2 h).2 hx)
    negative := fun x hx hc => (hV x).2.2 hx hc
    chart := chart
    model := by
      intro x hx hc y hy
      let z : Q := ⟨x,⟨hx,hc⟩⟩
      let d := B z
      have hcore : d.chart.χ y ∈ d.core :=
        mem_image_of_mem _ (by rw [mem_closedBall,dist_zero_right]; exact hy.le)
      have hEq := (hV (d.chart.χ y)).2.1 z hcore
      change mfderiv fiveModel 𝓘(ℝ,E5) d.chart.χ.symm (d.chart.χ y)
        (V (d.chart.χ y)) = ModelField.modelField d.chart.k d.chart.r₀ y
      rw [hEq]
      exact d.model_exact hy
    joint_support := ⟨K,hKI,hFoff,hVoff⟩ }
  exact ⟨⟨T,fun x hx => M.middle x hx.1 hx.2⟩⟩

end Poincare4D.B2S.StandaloneR3b
