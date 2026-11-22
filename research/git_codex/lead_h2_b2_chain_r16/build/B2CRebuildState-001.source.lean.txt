import B2CRebuildLocal
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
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

/-- A new height on the same carrier with an actual compact change support. -/
structure B2CPhysicalHeightUpdate (S : MorseState D) where
  f : W U → ℝ
  smooth : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f
  nondegenerate : ∀ x ∈ Z.carrier, IsCriticalPointAt nativeModel f x →
    IsNondegenerateCriticalPointAt nativeModel f x
  range : ∀ x ∈ Z.carrier, f x ∈ Icc 0 1
  K : Set (W U)
  compact : IsCompact K
  clear : K ⊆ interior Z.carrier \ closure D.N
  physical : ∀ x ∈ K, nativeModel.IsInteriorPoint x
  eq_off : EqOn f S.f Kᶜ
  crit : ∀ x, IsCriticalPointAt nativeModel f x ↔ IsCriticalPointAt nativeModel S.f x

/-- Rebuild the complete state on an admitted native height move. A smooth
convex partition fixes the old field outside one compact allowed set and
keeps the exact normalized model on every selected critical core. -/
theorem rebuild_physical_height_state [SigmaCompactSpace (W U)]
    (hA : AdmissibleInput Z D) {S : MorseState D}
    (M : B2CPhysicalHeightUpdate S)
    (hPhys : ∀ x ∈ Crit S, nativeModel.IsInteriorPoint x) :
    ∃ T : MorseState D, Changes S T ∧ T.f = M.f := by
  let G : Set (W U) := (interior Z.carrier \ closure D.N) ∩ nativeModel.interior (W U)
  have hG : IsOpen G := (isOpen_interior.sdiff isClosed_closure).inter
    (nativeModel.isOpen_interior (n := ∞) (by simp))
  have hCclear := critical_disjoint_closed_collarR2 hA S
  have hKG : M.K ∪ Crit S ⊆ G := by
    rintro x (hx | hx)
    · exact ⟨M.clear hx,M.physical x hx⟩
    · exact ⟨⟨(S.critical_interior x hx.1 hx.2).1,
        fun h => disjoint_left.mp hCclear hx h⟩,hPhys x hx⟩
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) :=
    nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  obtain ⟨A,hAo,hKA,hAG,hAc⟩ := exists_open_between_and_isCompact_closure
    (M.compact.union S.critical.isCompact) hG hKG
  obtain ⟨R,hR,hRdisj⟩ := S.critical.t2_separation
  let Q := ↥(Crit S)
  let : Finite Q := S.critical.to_subtype
  let N (z : Q) := R z.val ∩ A
  have hNopen (z : Q) : IsOpen (N z) := (hR z.val).2.inter hAo
  have hNmem (z : Q) : z.val ∈ N z := ⟨(hR z.val).1,hKA (Or.inr z.property)⟩
  have hNdisj {z w : Q} (h : z ≠ w) : Disjoint (N z) (N w) :=
    (hRdisj z.property w.property (Subtype.val_injective.ne h)).mono inter_subset_left inter_subset_left
  have hmodels (z : Q) : Nonempty (B2CRebuildModel M.f z.val (N z)) :=
    exists_rebuild_model M.smooth (hPhys _ z.property)
      (M.nondegenerate _ z.property.1 ((M.crit _).mpr z.property.2)) (hNopen z) (hNmem z)
  let B (z : Q) := Classical.choice (hmodels z)
  let C : Set (W U) := ⋃ z : Q, (B z).core
  have hCcompact : IsCompact C := isCompact_iUnion (fun z => (B z).core_compact)
  have hCsub : C ⊆ A := by
    intro x hx
    obtain ⟨z,h⟩ := mem_iUnion.mp hx
    exact ((B z).modelRoom_in ((B z).core_in_modelRoom h)).2
  have hCritC : Crit S ⊆ C :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,(B ⟨x,hx⟩).center_in_core⟩
  let L (x : W U) : TangentSpace fiveModel x →L[ℝ] ℝ :=
    mfderiv fiveModel 𝓘(ℝ,ℝ) M.f x
  let Fset (x : W U) : Set (TangentSpace fiveModel x) :=
    {v | (x ∉ A → v = S.V x) ∧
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
        · exact (B z).field_descent hgFive hy hc ((M.crit _).mpr z.property.2)
      · have hOpen : IsOpen (A \ C) := hAo.sdiff hCcompact.isClosed
        have hreg : ¬ IsCriticalPointAt nativeModel M.f x := fun h =>
          hCx (hCritC ⟨interior_subset (hAG (subset_closure hAx)).1.1,(M.crit x).mp h⟩)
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
        fun h => hAx (h.elim (fun hk => hKA (Or.inl hk)) (fun hc => hCsub hc))
      refine ⟨_,hOff.mem_nhds hxOff,S.V,S.V_smooth.contMDiffOn,?_⟩
      intro y hy
      have hyK : y ∉ M.K := fun h => hy (Or.inl h)
      refine ⟨fun _ => rfl,fun z hz => (hy (Or.inr (mem_iUnion.mpr ⟨z,hz⟩))).elim,
        fun hyZ hyreg => ?_⟩
      have hge : M.f =ᶠ[𝓝 y] S.f :=
        eventuallyEq_of_mem (M.compact.isClosed.isOpen_compl.mem_nhds hyK) M.eq_off
      have hold : ¬ IsCriticalPointAt nativeModel S.f y := fun h => hyreg ((M.crit y).mpr h)
      unfold L
      rw [hge.mfderiv_eq]
      exact S.negative y hyZ hold
  obtain ⟨V,hV⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    fiveModel (fun x : W U => TangentSpace fiveModel x) Fset hConvex hloc
  let K := closure A
  have hKI : InteriorSupport Z D K := ⟨hAc,fun x hx =>
    ⟨(hAG hx).1.1,fun h => (hAG hx).1.2 (subset_closure h)⟩⟩
  have hFoff : EqOn M.f S.f Kᶜ := fun x hx =>
    M.eq_off (fun hk => hx (subset_closure (hKA (Or.inl hk))))
  have hVoff (x : W U) (hx : x ∉ K) : V x = S.V x :=
    (hV x).1 (fun h => hx (subset_closure h))
  have hMcrit :
      {x | x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel M.f x} = Crit S := by
    ext x
    exact and_congr_right (fun _ => M.crit x)
  let chart (x : W U) (hx : x ∈ Z.carrier) (hc : IsCriticalPointAt nativeModel M.f x) :=
    (B ⟨x,⟨hx,(M.crit x).mp hc⟩⟩).chart
  let T : MorseState D := {
    f := M.f
    smooth := M.smooth
    fixed := fun x hx => (hFoff (fun h => (hKI.2 h).2 hx)).trans (S.fixed hx)
    range := M.range
    critical := hMcrit.symm ▸ S.critical
    nondegenerate := M.nondegenerate
    critical_interior := fun x hx hc => S.critical_interior x hx ((M.crit x).mp hc)
    support := by
      obtain ⟨K',hK',hK'f⟩ := S.support
      refine ⟨K ∪ K',⟨hKI.1.union hK'.1,union_subset hKI.2 hK'.2⟩,?_⟩
      intro x hx
      exact (hFoff (fun h => hx (Or.inl h))).trans (hK'f (fun h => hx (Or.inr h)))
    V := V
    V_smooth := V.contMDiff
    V_fixed := fun x hx => (hVoff x (fun h => (hKI.2 h).2 hx)).trans (S.V_fixed x hx)
    negative := fun x hx hc => (hV x).2.2 hx hc
    chart := chart
    model := by
      intro x hx hc y hy
      let z : Q := ⟨x,⟨hx,(M.crit x).mp hc⟩⟩
      let d := B z
      have hcore : d.chart.χ y ∈ d.core :=
        mem_image_of_mem _ (by rw [mem_closedBall,dist_zero_right]; exact hy.le)
      have hEq := (hV (d.chart.χ y)).2.1 z hcore
      change mfderiv fiveModel 𝓘(ℝ,E5) d.chart.χ.symm (d.chart.χ y)
        (V (d.chart.χ y)) = ModelField.modelField d.chart.k d.chart.r₀ y
      rw [hEq]
      exact d.model_exact hy
    joint_support := by
      obtain ⟨K',hK',hK'f,hK'V⟩ := S.joint_support
      refine ⟨K ∪ K',⟨hKI.1.union hK'.1,union_subset hKI.2 hK'.2⟩,?_,?_⟩
      · intro x hx
        exact (hFoff (fun h => hx (Or.inl h))).trans (hK'f (fun h => hx (Or.inr h)))
      · intro x hx
        exact (hVoff x (fun h => hx (Or.inl h))).trans (hK'V x (fun h => hx (Or.inr h))) }
  exact ⟨T,⟨K,hKI,hFoff,hVoff⟩,rfl⟩

/-- Apply the same reconstruction to the exact height returned by a native
swap, keeping its actual support. -/
theorem rebuild_native_move_state [SigmaCompactSpace (W U)]
    (hA : AdmissibleInput Z D) {S : MorseState D} {p q : W U}
    (M : B2CNativeHeightMove S p q)
    (hKC : ∀ x ∈ M.K, nativeModel.IsInteriorPoint x)
    (hPhys : ∀ x ∈ Crit S, nativeModel.IsInteriorPoint x) :
    ∃ T : MorseState D, Changes S T ∧ T.f = M.f :=
  rebuild_physical_height_state hA
    ⟨M.f,M.smooth,fun x _ => M.nondegenerate x,M.range,M.K,M.compact,M.clear,hKC,M.eq_off,M.crit⟩
    hPhys

end Poincare4D.B2S
