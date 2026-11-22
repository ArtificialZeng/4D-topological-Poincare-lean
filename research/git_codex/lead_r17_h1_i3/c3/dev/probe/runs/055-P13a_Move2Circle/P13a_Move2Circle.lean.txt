import I3WShiftedDisk
import I3WContourObstacles
import I3WCoreRetract
import I5XCollarInteriorPush

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3W

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PlanarJordan Schoenflies
open NativeComparisonTransport I3C I3U I3V I5X

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Move 2 attaching circle avoiding all surviving contours, plus trace & core-side tracks -/

/-- Build the Move 2 embedded frontier circle `G : I5PeriodicEmbeddedRead r.neat B` avoiding
all surviving contours on `f_j` (`j ≠ C.i`) and `f '' (cutDisk \ F '' ball c R)`, together with
a trace homotopy from `f ∘ F|_{cutCircle}` to `G` and a null-homotopy of `G` in `coreSideClosed`. -/
theorem move2_avoiding_circle {B X : Set (W U)} {N : NeatFrontier U X} {n : ℕ}
    (S : ExchangeState B n N) (hB : IsOpen B) (hFX : frontier X ⊆ B)
    (C : BoundaryCutR2 S.geometry) (M : HalfExchange B N)
    (hFlat : M.site.disk = (S.geometry.boundary C.i).upper '' Icc C.a C.d)
    (hClB : closure M.window ⊆ B)
    (hOther : ∀ j, j ≠ C.i → Disjoint ((S.geometry.disk j).read '' cutDisk) (closure M.window))
    (r : M.Result) (F : Disk 2 ≃ₜ Disk 2)
    (hFC : F '' cutCircle = range C.edge ∪ range C.curved)
    (hFD : F '' cutDisk = C.carrier)
    {c : Disk 2} {R : ℝ}
    (hSurvFr : (S.geometry.disk C.i).read '' (cutDisk \ F '' ball c R) ∩ frontier r.tail =
      (S.geometry.disk C.i).read '' (diskFrontierPreimage N (S.geometry.disk C.i).read \ range C.curved)) :
    ∃ G : I5PeriodicEmbeddedRead r.neat B,
      (∀ j, j ≠ C.i → Disjoint (range (Subtype.val ∘ G.read)) ((S.geometry.disk j).read '' cutDisk)) ∧
      Disjoint (range (Subtype.val ∘ G.read)) ((S.geometry.disk C.i).read '' (cutDisk \ F '' ball c R)) ∧
      (∃ H_toG : C(unitInterval × CollarSphere, W U),
        (∀ q, H_toG (0, q) = (S.geometry.disk C.i).read (F q.val)) ∧
        (∀ q, H_toG (1, q) = G.germ.read q.val) ∧
        (∀ p, H_toG p ∈ trace M.mode X r.tail ∩ B)) ∧
      (∃ (p₀ : W U) (H_null : C(unitInterval × CollarSphere, W U)),
        (∀ q, H_null (0, q) = G.germ.read q.val) ∧
        (∀ q, H_null (1, q) = p₀) ∧
        (∀ p, H_null p ∈ coreSideClosed r.tail M.mode ∩ B)) := by
  classical
  let f := (S.geometry.disk C.i).read
  obtain ⟨ρ, H_tr, hTr0, hTr1, hρTr, hρB, hTrB⟩ := half_coreSideClosed_retract M r hFX hClB
  have hCarrSide := boundaryCutR2_carrier_side C M hFlat
  have hMode : M.mode = .attach ∨ M.mode = .subtract := by
    match M.mode with | .attach => exact Or.inl rfl | .subtract => exact Or.inr rfl
  have hCarrInCore : ∀ z ∈ cutDisk, f (F z) ∈ coreSideClosed X M.mode := fun z hz => by
    have hFz : F z ∈ C.carrier := hFD ▸ ⟨z, hz, rfl⟩
    rcases hMode with hm | hm
    · simpa only [coreSideClosed, hm] using (hCarrSide.2 hm).1 ⟨F z, hFz, rfl⟩
    · simpa only [coreSideClosed, hm] using (hCarrSide.1 hm).1 ⟨F z, hFz, rfl⟩
  have hCircInTrace : ∀ q : CollarSphere, f (F q.val) ∈ trace M.mode X r.tail := fun q => by
    have hFq : F q.val ∈ range C.edge ∪ range C.curved := hFC ▸ ⟨q.val, q.property, rfl⟩
    rcases hFq with ⟨v, hv⟩ | ⟨s, hs⟩
    · have hMD : f (F q.val) ∈ M.site.disk := by
        rw [hFlat]; exact ⟨v.val, v.property, (C.edge_read v).symm.trans (congrArg f hv)⟩
      rcases hMode with hm | hm
      · have hInR : f (F q.val) ∈ r.tail :=
          interior_subset ((by simpa only [hm, CoreDone] using r.core_done 0 : M.site.disk ⊆ interior r.tail) hMD)
        have hNotX : f (F q.val) ∉ interior X := by
          simpa only [coreSideClosed, hm, mem_compl_iff] using hCarrInCore q.val (sphere_subset_closedBall q.property)
        simpa only [trace, hm, mem_diff] using And.intro hInR hNotX
      · have hInX : f (F q.val) ∈ X := by
          simpa only [coreSideClosed, hm] using hCarrInCore q.val (sphere_subset_closedBall q.property)
        have hNotR : f (F q.val) ∉ interior r.tail := fun hI =>
          (disjoint_left.mp (by simpa only [hm, CoreDone] using r.core_done 0) hMD) (interior_subset hI)
        simpa only [trace, hm, mem_diff] using And.intro hInX hNotR
    · have hFrX : f (F q.val) ∈ frontier X := by
        rw [neat_frontier_eq N]; exact hs ▸ (C.curved_level s).2
      rcases hMode with hm | hm
      · have hInR : f (F q.val) ∈ r.tail :=
          (by simpa only [hm, Nested] using r.nested : X ⊆ r.tail) ((neat_isClosed N).frontier_subset hFrX)
        simpa only [trace, hm, mem_diff] using And.intro hInR hFrX.2
      · have hNotR : f (F q.val) ∉ interior r.tail := fun hI =>
          hFrX.2 (interior_mono (by simpa only [hm, Nested] using r.nested) hI)
        simpa only [trace, hm, mem_diff] using And.intro ((neat_isClosed N).frontier_subset hFrX) hNotR
  let bCirc : C(CollarSphere, trace M.mode X r.tail) :=
    ⟨fun q => ⟨f (F q.val), hCircInTrace q⟩,
     ((S.geometry.disk C.i).smooth.continuousOn.comp_continuous (F.continuous.comp continuous_subtype_val)
       (fun q => C.carrier_in (hFD ▸ ⟨q.val, sphere_subset_closedBall q.property, rfl⟩))).subtype_mk _⟩
  let γ₀ : C(CollarCircle, frontier r.tail) :=
    ⟨fun q => ⟨(H_tr (1, bCirc (collarCircleToSphere q))).val, hTr1 _⟩,
     (continuous_subtype_val.comp (H_tr.continuous.comp
       (continuous_const.prodMk (bCirc.continuous.comp collarCircleToSphere.continuous)))).subtype_mk _⟩
  obtain ⟨γ₁, H_push, hPushB, hγ₁Int⟩ := frontier_push_compact_in_band r.neat hB γ₀ (fun _ => hTrB _)
  have hγ₁Comp : IsCompact (range (fun q : CollarCircle => (γ₁ q).val)) :=
    isCompact_range (continuous_subtype_val.comp γ₁.continuous)
  have hγ₁Sub : range (fun q : CollarCircle => (γ₁ q).val) ⊆ B ∩ interiorStratum U := by
    rintro _ ⟨q, rfl⟩
    exact ⟨by simpa only [H_push.apply_one] using hPushB (1, q), hγ₁Int q⟩
  let _ : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Euclidean4 P
  let _ : LocallyCompactSpace (W U) := (CappedBoundary.cappedOpen U).isOpen.locallyCompactSpace
  obtain ⟨O_box, hOBox, hγ₁O, hClBoxSub, hClBoxComp⟩ :=
    exists_open_between_and_isCompact_closure hγ₁Comp (hB.inter DGP.interior_open) hγ₁Sub
  obtain ⟨k, others, hOthersS, hOthersP, hOthersCov⟩ :=
    cover_surviving_contours_in_compact_interior S C hClBoxComp (hClBoxSub.trans inter_subset_right)
  obtain ⟨G0, hG0Disj, H_sm, hSmO⟩ := embedded_circle_avoiding_with_track r.neat hOBox γ₁
    (fun q => ⟨hγ₁O (mem_range_self q), hγ₁Int q⟩) others hOthersS hOthersP
  let G : I5PeriodicEmbeddedRead r.neat B :=
    { G0 with band := fun t => (hClBoxSub (subset_closure (G0.band t))).1 }
  have hGRangeIn : range (Subtype.val ∘ G.read) ⊆ frontier r.tail ∩ closure O_box := by
    rintro _ ⟨t, rfl⟩
    exact ⟨by rw [neat_frontier_eq r.neat]; exact G.level t, subset_closure (G0.band t)⟩
  have hGMissObs : ∀ x ∈ range (Subtype.val ∘ G.read), x ∉ ⋃ r, Subtype.val '' range (others r) := by
    rintro _ ⟨t, rfl⟩ hx
    obtain ⟨r, ⟨y, hy, hEq⟩⟩ := mem_iUnion.mp hx
    exact disjoint_left.mp (hG0Disj r) (mem_range_self t) (Subtype.ext hEq.symm ▸ hy)
  have hDisjOther (j : Fin S.geometry.presentation.count) (hj : j ≠ C.i) :
      Disjoint (range (Subtype.val ∘ G.read)) ((S.geometry.disk j).read '' cutDisk) := by
    rw [disjoint_left]
    rintro x hxG ⟨z, hzD, rfl⟩
    have hFrR : (S.geometry.disk j).read z ∈ frontier r.tail := (hGRangeIn hxG).1
    have hPreEq := (disk_survives_off_exchange (L := r.neat) r.outside (S.geometry.disk j) (hOther j hj)).1
    have hzL : z ∈ diskFrontierPreimage N (S.geometry.disk j).read := by
      rw [← hPreEq, diskFrontierPreimage_eq]; exact ⟨hzD, hFrR⟩
    have hInObs : (S.geometry.disk j).read z ∈
        ((⋃ k : {k : Fin S.geometry.presentation.count // k ≠ C.i},
          (S.geometry.disk k.val).read '' diskFrontierPreimage N (S.geometry.disk k.val).read) ∪
          ((S.geometry.disk C.i).read ''
            (diskFrontierPreimage N (S.geometry.disk C.i).read \ range C.curved))) ∩ closure O_box :=
      ⟨Or.inl (mem_iUnion.mpr ⟨⟨j, hj⟩, ⟨z, hzL, rfl⟩⟩), (hGRangeIn hxG).2⟩
    exact hGMissObs _ hxG (hOthersCov hInObs)
  have hDisjSelf :
      Disjoint (range (Subtype.val ∘ G.read)) ((S.geometry.disk C.i).read '' (cutDisk \ F '' ball c R)) := by
    rw [disjoint_left]
    intro x hxG hxCut
    have hInFr : x ∈ (S.geometry.disk C.i).read '' (cutDisk \ F '' ball c R) ∩ frontier r.tail :=
      ⟨hxCut, (hGRangeIn hxG).1⟩
    rw [hSurvFr] at hInFr
    exact hGMissObs x hxG (hOthersCov ⟨Or.inr hInFr, (hGRangeIn hxG).2⟩)
  -- Build `H_toG` in `trace ∩ B` and `H_null` in `coreSideClosed ∩ B`.
  let H_front : γ₀.Homotopy G0.germ.frontierRead := H_push.trans H_sm
  have hHfrontB (p : unitInterval × CollarCircle) : (H_front p).val ∈ B := by
    rw [ContinuousMap.Homotopy.trans_apply]; split_ifs
    · exact hPushB _
    · exact (hClBoxSub (subset_closure (hSmO _))).1
  have hFrInTr : frontier r.tail ⊆ trace M.mode X r.tail := by
    have ⟨hS, _, _, _, _⟩ := half_trace_setRetract_to_frontier M r; exact hS
  let gTr : C(CollarSphere, W U) := ⟨fun q => f (F q.val),
    (S.geometry.disk C.i).smooth.continuousOn.comp_continuous (F.continuous.comp continuous_subtype_val)
      (fun q => C.carrier_in (hFD ▸ ⟨q.val, sphere_subset_closedBall q.property, rfl⟩))⟩
  let gMid : C(CollarSphere, W U) := ⟨fun q => (H_tr (1, bCirc q)).val,
    continuous_subtype_val.comp (H_tr.continuous.comp (continuous_const.prodMk bCirc.continuous))⟩
  let gEnd : C(CollarSphere, W U) := ⟨fun q => G.germ.read q.val,
    (continuous_subtype_val.comp (G0.germ.frontierRead.continuous.comp collarCircleToSphere.symm.continuous)).congr fun q => by
      change G0.germ.read (collarCircleToSphere (collarCircleToSphere.symm q)).val = G.germ.read q.val
      rw [collarCircleToSphere.apply_symm_apply]; rfl⟩
  let H1 : gTr.Homotopy gMid :=
    { toFun := fun p => (H_tr (p.1, bCirc p.2)).val
      continuous_toFun := continuous_subtype_val.comp (H_tr.continuous.comp (continuous_fst.prodMk (bCirc.continuous.comp continuous_snd)))
      map_zero_left := fun q => congrArg Subtype.val (hTr0 (bCirc q))
      map_one_left := fun _ => rfl }
  let H2 : gMid.Homotopy gEnd :=
    { toFun := fun p => (H_front (p.1, collarCircleToSphere.symm p.2)).val
      continuous_toFun := continuous_subtype_val.comp (H_front.continuous.comp
        (continuous_fst.prodMk (collarCircleToSphere.symm.continuous.comp continuous_snd)))
      map_zero_left := fun q => by
        change (H_front (0, collarCircleToSphere.symm q)).val = (H_tr (1, bCirc q)).val
        rw [H_front.apply_zero]
        change (H_tr (1, bCirc (collarCircleToSphere (collarCircleToSphere.symm q)))).val = _
        rw [collarCircleToSphere.apply_symm_apply]
      map_one_left := fun q => by
        change (H_front (1, collarCircleToSphere.symm q)).val = G.germ.read q.val
        rw [H_front.apply_one]
        change G0.germ.read (collarCircleToSphere (collarCircleToSphere.symm q)).val = _
        rw [collarCircleToSphere.apply_symm_apply]; rfl }
  let H_toG := H1.trans H2
  have hHtoGMem (p : unitInterval × CollarSphere) : H_toG p ∈ trace M.mode X r.tail ∩ B := by
    rw [ContinuousMap.Homotopy.trans_apply]; split_ifs
    · exact ⟨(H_tr _).property, hTrB _⟩
    · exact ⟨hFrInTr (H_front _).property, hHfrontB _⟩
  have hDisk (p : unitInterval × CollarSphere) : (1 - (p.1 : ℝ)) • p.2.val ∈ cutDisk := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr p.1.property.2),
      mem_sphere_zero_iff_norm.mp p.2.property, mul_one]; linarith [p.1.property.1]
  let p₀ : W U := (ρ ⟨f (F 0), hCarrInCore 0 (mem_closedBall_self zero_le_one)⟩).val
  let Hrad : gMid.Homotopy (ContinuousMap.const CollarSphere p₀) :=
    { toFun := fun p => (ρ ⟨f (F ((1 - (p.1 : ℝ)) • p.2.val)), hCarrInCore _ (hDisk p)⟩).val
      continuous_toFun := by
        have hzC : Continuous (fun p : unitInterval × CollarSphere => (1 - (p.1 : ℝ)) • p.2.val) := by
          fun_prop
        have hfC : Continuous (fun p : unitInterval × CollarSphere => f (F ((1 - (p.1 : ℝ)) • p.2.val))) :=
          (S.geometry.disk C.i).smooth.continuousOn.comp_continuous (F.continuous.comp hzC)
            (fun p => C.carrier_in (hFD ▸ ⟨_, hDisk p, rfl⟩))
        exact continuous_subtype_val.comp (ρ.continuous.comp (hfC.subtype_mk _))
      map_zero_left := fun q => by
        have h1 : (1 - ((0 : unitInterval) : ℝ)) • q.val = q.val := by
          change (1 - (0 : ℝ)) • q.val = q.val; rw [sub_zero, one_smul]
        have hEq : (⟨f (F ((1 - ((0 : unitInterval) : ℝ)) • q.val)), hCarrInCore _ (hDisk (0, q))⟩ : coreSideClosed X M.mode) =
            ⟨(bCirc q).val, trace_subset_coreSideClosed r (bCirc q).property⟩ := by
          apply Subtype.ext; change f (F ((1 - ((0 : unitInterval) : ℝ)) • q.val)) = f (F q.val); rw [h1]
        change (ρ ⟨f (F ((1 - ((0 : unitInterval) : ℝ)) • q.val)), hCarrInCore _ (hDisk (0, q))⟩).val = _
        rw [hEq]; exact hρTr (bCirc q)
      map_one_left := fun q => by
        have h1 : (1 - ((1 : unitInterval) : ℝ)) • q.val = 0 := by
          change (1 - (1 : ℝ)) • q.val = 0; rw [sub_self, zero_smul]
        have hEq : (⟨f (F ((1 - ((1 : unitInterval) : ℝ)) • q.val)), hCarrInCore _ (hDisk (1, q))⟩ : coreSideClosed X M.mode) =
            ⟨f (F 0), hCarrInCore 0 (mem_closedBall_self zero_le_one)⟩ := by
          apply Subtype.ext; change f (F ((1 - ((1 : unitInterval) : ℝ)) • q.val)) = f (F 0); rw [h1]
        change (ρ ⟨f (F ((1 - ((1 : unitInterval) : ℝ)) • q.val)), hCarrInCore _ (hDisk (1, q))⟩).val = p₀
        rw [hEq] }
  let H_null := H2.symm.trans Hrad
  have hHnullMem (p : unitInterval × CollarSphere) : H_null p ∈ coreSideClosed r.tail M.mode ∩ B := by
    rw [ContinuousMap.Homotopy.trans_apply]; split_ifs
    · exact ⟨frontier_subset_coreSideClosed r.neat M.mode (H_front _).property, hHfrontB _⟩
    · refine ⟨(ρ _).property, hρB _ ?_⟩
      exact (S.geometry.disk C.i).band (C.carrier_in (hFD ▸ ⟨_, hDisk _, rfl⟩))
  exact ⟨G, hDisjOther, hDisjSelf,
    ⟨H_toG.toContinuousMap, H_toG.apply_zero, H_toG.apply_one, hHtoGMem⟩,
    ⟨p₀, H_null.toContinuousMap, H_null.apply_zero, H_null.apply_one, hHnullMem⟩⟩

end Poincare4D.H1.Handle.I3W
