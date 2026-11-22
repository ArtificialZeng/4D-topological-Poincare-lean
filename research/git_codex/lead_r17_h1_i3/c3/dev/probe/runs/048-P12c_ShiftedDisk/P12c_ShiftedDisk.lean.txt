import I3WSharpMove1
import I3WShiftArith

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3W

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PlanarJordan Schoenflies
open NativeComparisonTransport I3C I3U I3V I3DiskSource I3AttachingCircle I5X

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Shifted Schoenflies patch disk and collar homotopy after Move 1 -/

theorem half_result_shifted_patch {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCutR2 E) (M : HalfExchange B N)
    (W_car : Set (Disk 2)) (hFlat : M.site.disk = (E.boundary C.i).upper '' Icc C.a C.d)
    (hRest : Disjoint ((E.disk C.i).read '' (diskFrontierPreimage N (E.disk C.i).read \ range C.curved))
      (closure M.window))
    (hOpp : ∀ z ∈ (W_car ∩ cutDisk) \ C.carrier, (E.disk C.i).read z ∈ oppSide X M.mode)
    (hFar : Disjoint ((E.disk C.i).read '' (cutDisk \ W_car)) (closure M.window))
    (hWOpen : IsOpen W_car) (hCarrW : C.carrier ⊆ W_car)
    (r : M.Result) (F : Disk 2 ≃ₜ Disk 2)
    (hFC : F '' cutCircle = range C.edge ∪ range C.curved)
    (hFB : F '' cutBall = Schoenflies.inside (range C.edge ∪ range C.curved))
    (hFD : F '' cutDisk = C.carrier)
    (hUp : F '' {z | z ∈ cutCircle ∧ 0 ≤ z.ofLp 1} = range C.edge)
    (hLo : F '' {z | z ∈ cutCircle ∧ z.ofLp 1 ≤ 0} = range C.curved) :
    ∃ (c : Disk 2) (R : ℝ), 0 < R ∧
      F '' closedBall c R ⊆ cutBall ∧
      (E.disk C.i).read '' (C.carrier \ F '' ball c R) ⊆ oppSide r.tail M.mode ∧
      (E.disk C.i).read '' (F '' sphere c R) ⊆ oppSide r.tail M.mode ∧
      (E.disk C.i).read '' (cutDisk \ F '' ball c R) ∩ frontier r.tail =
        (E.disk C.i).read '' (diskFrontierPreimage N (E.disk C.i).read \ range C.curved) ∧
      ∃ H : C(unitInterval × CollarSphere, W U),
        (∀ q, H (0, q) = (E.disk C.i).read (F (c + R • q.val))) ∧
        (∀ q, H (1, q) = (E.disk C.i).read (F q.val)) ∧
        (∀ p, H p ∈ (oppSide r.tail M.mode ∪ frontier X) ∩ B) := by
  let f := (E.disk C.i).read
  let Vopp := oppSide r.tail M.mode
  have hVoppOpen : IsOpen Vopp := isOpen_oppSide r.neat M.mode
  have hEdgeVopp : f '' range C.edge ⊆ Vopp := by
    have hEq : f '' range C.edge = M.site.disk := by
      rw [hFlat]; ext x; constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v.val, v.property, (C.edge_read v).symm⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨C.edge ⟨t, ht⟩, mem_range_self _, C.edge_read ⟨t, ht⟩⟩
    exact hEq ▸ core_done_in_oppSide r 0
  have hInsideBall : Schoenflies.inside (range C.edge ∪ range C.curved) ⊆ cutBall := by
    have hOpenIn : IsOpen (Schoenflies.inside (range C.edge ∪ range C.curved)) := by
      rw [← hFB]; exact F.isOpenMap _ isOpen_ball
    have : Schoenflies.inside (range C.edge ∪ range C.curved) ⊆ interior cutDisk :=
      interior_maximal ((C.inside_in_carrier.trans interior_subset).trans C.carrier_in) hOpenIn
    rwa [interior_closedBall (0 : Disk 2) one_ne_zero] at this
  have hPreOpen : IsOpen {w : Disk 2 | F w ∈ cutDisk → f (F w) ∈ Vopp} := by
    have hCl : IsClosed {w : Disk 2 | F w ∈ cutDisk ∧ f (F w) ∉ Vopp} := by
      let _ : CompactSpace cutDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Disk 2) 1)
      let g : cutDisk → W U := fun z => f z.val
      have hg : Continuous g := continuousOn_iff_continuous_domRestrict.mp (E.disk C.i).smooth.continuousOn
      have hK : IsClosed (cutDisk ∩ f ⁻¹' Voppᶜ) := by
        have hEq : cutDisk ∩ f ⁻¹' Voppᶜ = Subtype.val '' (g ⁻¹' Voppᶜ) := by
          ext z; exact ⟨fun ⟨hd, hv⟩ => ⟨⟨z, hd⟩, hv, rfl⟩, fun ⟨w, hw, he⟩ => he ▸ ⟨w.property, hw⟩⟩
        rw [hEq]; exact ((hVoppOpen.isClosed_compl.preimage hg).isCompact.image continuous_subtype_val).isClosed
      exact hK.preimage F.continuous
    simpa only [← isClosed_compl_iff, compl_setOf, not_imp] using hCl
  let Utop := {w : Disk 2 | F w ∈ cutDisk → f (F w) ∈ Vopp}
  have hSUpSub : {w : Disk 2 | w ∈ cutCircle ∧ 0 ≤ w.ofLp 1} ⊆ Utop := fun w hw _ =>
    hEdgeVopp ⟨F w, hUp ▸ ⟨w, hw, rfl⟩, rfl⟩
  have hSUpComp : IsCompact {w : Disk 2 | w ∈ cutCircle ∧ 0 ≤ w.ofLp 1} :=
    (isCompact_sphere (0 : Disk 2) 1).inter_right
      (isClosed_Ici.preimage ((EuclideanSpace.proj (1 : Fin 2)).continuous))
  obtain ⟨δ₁, hδ₁pos, hδ₁sub⟩ := hSUpComp.exists_thickening_subset_open hPreOpen hSUpSub
  let y₀ : ℝ := -min (1 / 8) (δ₁ / 4)
  have hy₀neg : y₀ < 0 := by dsimp [y₀]; have := lt_min (by norm_num : (0 : ℝ) < 1 / 8) (by linarith : 0 < δ₁ / 4); linarith
  have hy₀gt : -1 / 8 ≤ y₀ := by dsimp [y₀]; linarith [min_le_left (1 / 8 : ℝ) (δ₁ / 4)]
  have h2yLe : -2 * y₀ ≤ δ₁ / 2 := by dsimp [y₀]; linarith [min_le_right (1 / 8 : ℝ) (δ₁ / 4)]
  have hBandSub : {w : Disk 2 | w ∈ cutCircle ∧ 2 * y₀ ≤ w.ofLp 1} ⊆ Utop := by
    intro w ⟨hwS, hwy⟩
    by_cases h0 : 0 ≤ w.ofLp 1
    · exact hSUpSub ⟨hwS, h0⟩
    · obtain ⟨u, huS, hu0, hDist⟩ := unit_circle_upper_band_dist hδ₁pos hy₀gt h2yLe hwS hwy h0
      exact hδ₁sub (Metric.mem_thickening_iff.mpr ⟨u, ⟨huS, hu0⟩, hDist⟩)
  have hBandComp : IsCompact {w : Disk 2 | w ∈ cutCircle ∧ 2 * y₀ ≤ w.ofLp 1} :=
    (isCompact_sphere (0 : Disk 2) 1).inter_right
      (isClosed_Ici.preimage ((EuclideanSpace.proj (1 : Fin 2)).continuous))
  obtain ⟨η₂, hη₂pos, hη₂sub⟩ := hBandComp.exists_thickening_subset_open hPreOpen hBandSub
  let Klow : Set (Disk 2) := {w : Disk 2 | w ∈ cutDisk ∧ w.ofLp 1 ≤ y₀ / 2}
  have hKlowComp : IsCompact Klow :=
    (isCompact_closedBall (0 : Disk 2) 1).inter_right
      (isClosed_Iic.preimage ((EuclideanSpace.proj (1 : Fin 2)).continuous))
  have hKlowSub : Klow ⊆ F ⁻¹' (cutBall ∩ W_car) := by
    intro w ⟨hwD, hwy⟩
    have hFwC : F w ∈ C.carrier := hFD ▸ ⟨w, hwD, rfl⟩
    refine ⟨?_, hCarrW hFwC⟩
    by_cases hFwB : F w ∈ cutBall
    · exact hFwB
    · have hFwS : F w ∈ cutCircle := mem_sphere_zero_iff_norm.mpr
        (le_antisymm (mem_closedBall_zero_iff.mp (C.carrier_in hFwC))
          (le_of_not_gt fun h => hFwB (mem_ball_zero_iff.mpr h)))
      obtain ⟨_, _, _, _, hTrace⟩ := C.other_side
      have hFwE : F w ∈ range C.edge := hTrace ▸ (show F w ∈ C.carrier ∩ cutCircle from ⟨hFwC, hFwS⟩)
      obtain ⟨u, ⟨_, hu0⟩, huEq⟩ := hUp.symm ▸ hFwE
      have := F.injective huEq; rw [← this] at hwy; linarith
  obtain ⟨η₁, hη₁pos, hη₁sub⟩ :=
    hKlowComp.exists_thickening_subset_open ((isOpen_ball.inter hWOpen).preimage F.continuous) hKlowSub
  let η : ℝ := min η₁ η₂
  let a : ℝ := min (-y₀ / 4) (min (η / 8) (1 / 16))
  have hapos : 0 < a := lt_min (by linarith) (lt_min (by linarith [lt_min hη₁pos hη₂pos]) (by norm_num))
  have ha1 : a ≤ -y₀ / 4 := min_le_left _ _
  have ha2₁ : a ≤ η₁ / 8 := (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith [min_le_left η₁ η₂]))
  have ha2₂ : a ≤ η₂ / 8 := (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith [min_le_right η₁ η₂]))
  have ha4 : a ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
  let c : Disk 2 := shiftCenter a
  let R : ℝ := shiftRadius a y₀
  have hRB := shiftRadius_bounds hy₀gt hy₀neg hapos ha1 ha4
  have hc1 : c.ofLp 1 = -a := by simp only [c, shiftCenter, WithLp.ofLp_toLp]; norm_num
  have hInKlowThick (w : Disk 2) (hwc : ‖w - c‖ ≤ R) (hwy : w.ofLp 1 ≤ y₀) :
      w ∈ thickening η₁ Klow := by
    rw [Metric.mem_thickening_iff]
    refine ⟨w - c, ⟨mem_closedBall_zero_iff.mpr (hwc.trans hRB.2.1.le), ?_⟩, ?_⟩
    · rw [PiLp.sub_apply, hc1]; linarith only [hwy, ha1, hy₀neg]
    · rw [dist_eq_norm, sub_sub_cancel, shiftCenter_norm hapos]; linarith only [hη₁pos, ha2₁]
  have hDSubBall : F '' closedBall c R ⊆ cutBall := by
    rintro _ ⟨w, hw, rfl⟩
    have hwc : ‖w - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hw
    by_cases hwy : y₀ < w.ofLp 1
    · exact hInsideBall (hFB ▸ ⟨w, mem_ball_zero_iff.mpr (shift_ball_upper_lt_one hy₀gt hapos ha4 hwc hwy), rfl⟩)
    · exact (hη₁sub (hInKlowThick w hwc (le_of_not_gt hwy))).1
  have hCarrOut : f '' (C.carrier \ F '' ball c R) ⊆ Vopp := by
    rintro _ ⟨z, ⟨hzC, hwNotB⟩, rfl⟩
    obtain ⟨w, hwD, rfl⟩ := (hFD ▸ hzC : z ∈ F '' cutDisk)
    have hwc : R ≤ ‖w - c‖ := by
      by_contra hlt; exact hwNotB ⟨w, by simpa [mem_ball, dist_eq_norm] using lt_of_not_ge hlt, rfl⟩
    obtain ⟨u, huS, huY, hDist⟩ := shift_out_ball_near_upper_arc hy₀gt hy₀neg hapos ha1 ha2₂ ha4 hwD hwc
    exact hη₂sub (Metric.mem_thickening_iff.mpr ⟨u, ⟨huS, huY⟩, hDist⟩) (C.carrier_in (hFD ▸ ⟨w, hwD, rfl⟩))
  have hSphereVopp : f '' (F '' sphere c R) ⊆ Vopp := by
    rintro _ ⟨_, ⟨w, hwS, rfl⟩, rfl⟩
    have hwc : ‖w - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hwS
    by_cases hwy : y₀ < w.ofLp 1
    · have hwlt := shift_ball_upper_lt_one hy₀gt hapos ha4 hwc.le hwy
      have hwNotB : F w ∉ F '' ball c R := fun ⟨v, hv, hFv⟩ =>
        (mem_ball.mp (F.injective hFv ▸ hv)).ne (mem_sphere.mp hwS)
      exact hCarrOut ⟨F w, ⟨hFD ▸ ⟨w, ball_subset_closedBall (mem_ball_zero_iff.mpr hwlt), rfl⟩, hwNotB⟩, rfl⟩
    · push_neg at hwy
      have hBW := hη₁sub (hInKlowThick w hwc.le hwy)
      by_cases hwy2 : 2 * y₀ < w.ofLp 1
      · obtain ⟨u, huS, huY, hDist⟩ := shift_sphere_mid_near_upper_arc hy₀gt hy₀neg hapos ha1 ha2₂ ha4 hwc hwy hwy2
        exact hη₂sub (Metric.mem_thickening_iff.mpr ⟨u, ⟨huS, huY⟩, hDist⟩) (ball_subset_closedBall hBW.1)
      · have hwGt1 := shift_sphere_lower_gt_one hy₀gt hy₀neg hapos ha4 hwc (le_of_not_gt hwy2)
        have hNotC : F w ∉ C.carrier := fun h => by
          obtain ⟨v, hv, hFv⟩ := hFD.symm ▸ h
          exact (not_le_of_gt hwGt1) (mem_closedBall_zero_iff.mp (F.injective hFv ▸ hv))
        exact oppSide_mono_of_nested r.nested (hOpp (F w) ⟨⟨hBW.2, ball_subset_closedBall hBW.1⟩, hNotC⟩)
  have hSurvFr : f '' (cutDisk \ F '' ball c R) ∩ frontier r.tail =
      f '' (diskFrontierPreimage N f \ range C.curved) := by
    ext x; constructor
    · rintro ⟨⟨z, ⟨hzD, hzNotU⟩, rfl⟩, hFrR⟩
      have hzNotC : z ∉ C.carrier := fun hzC =>
        disjoint_left.mp (oppSide_disjoint_frontier r.neat M.mode) (hCarrOut ⟨z, ⟨hzC, hzNotU⟩, rfl⟩) hFrR
      have hzNotWin : f z ∉ closure M.window := fun hWin => by
        have hzW : z ∈ W_car := by by_contra h; exact disjoint_left.mp hFar ⟨z, ⟨hzD, h⟩, rfl⟩ hWin
        exact disjoint_left.mp (oppSide_disjoint_frontier r.neat M.mode)
          (oppSide_mono_of_nested r.nested (hOpp z ⟨⟨hzW, hzD⟩, hzNotC⟩)) hFrR
      have hFrX : f z ∈ frontier X := (frontier_eq_off_exchange_closure r.outside _ hzNotWin).mpr hFrR
      have hzL : z ∈ diskFrontierPreimage N f := ⟨hzD, (neat_frontier_eq N).subset hFrX⟩
      refine ⟨z, ⟨hzL, fun hzCu => hzNotC ?_⟩, rfl⟩
      exact hFD ▸ image_mono sphere_subset_closedBall (hFC.symm ▸ Or.inr hzCu)
    · rintro ⟨z, ⟨hzL, hzNotCu⟩, rfl⟩
      have hzNotWin : f z ∉ closure M.window := fun hWin =>
        disjoint_left.mp hRest ⟨z, ⟨hzL, hzNotCu⟩, rfl⟩ hWin
      have hFrX : f z ∈ frontier X := by rw [neat_frontier_eq N]; exact hzL.2
      have hFrR : f z ∈ frontier r.tail := (frontier_eq_off_exchange_closure r.outside _ hzNotWin).mp hFrX
      refine ⟨⟨z, ⟨hzL.1, fun hzU => ?_⟩, rfl⟩, hFrR⟩
      obtain ⟨w, hwB, rfl⟩ := hzU
      have hwc : ‖w - c‖ ≤ R := by simpa [dist_eq_norm] using (mem_ball.mp hwB).le
      by_cases hwy : y₀ < w.ofLp 1
      · exact C.inside_clear (F w) (hFB ▸ ⟨w, mem_ball_zero_iff.mpr (shift_ball_upper_lt_one hy₀gt hapos ha4 hwc hwy), rfl⟩) hzL.2
      · have hBW := hη₁sub (hInKlowThick w hwc (le_of_not_gt hwy))
        by_cases hC : F w ∈ C.carrier
        · exact hzNotCu (C.carrier_inter_level ▸ (show F w ∈ C.carrier ∩ diskFrontierPreimage N f from ⟨hC, hzL⟩))
        · exact disjoint_left.mp (oppSide_disjoint_frontier r.neat M.mode)
            (oppSide_mono_of_nested r.nested (hOpp (F w) ⟨⟨hBW.2, hzL.1⟩, hC⟩)) hFrR
  let pFun (p : unitInterval × CollarSphere) : Disk 2 :=
    (1 - (p.1 : ℝ)) • (c + R • p.2.val) + (p.1 : ℝ) • p.2.val
  have hpCont : Continuous pFun := by
    have htC : Continuous (fun p : unitInterval × CollarSphere => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hqC : Continuous (fun p : unitInterval × CollarSphere => p.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub htC).smul (continuous_const.add (continuous_const.smul hqC))).add (htC.smul hqC)
  have hpInDisk (p : unitInterval × CollarSphere) : F (pFun p) ∈ cutDisk ∧
      f (F (pFun p)) ∈ oppSide r.tail M.mode ∪ frontier X := by
    have hHB := shift_homotopy_bounds hy₀gt hy₀neg hapos ha1 ha4 p.1 p.2.property
    by_cases hqy : 2 * y₀ ≤ p.2.val.ofLp 1
    · have hInCut : F (pFun p) ∈ cutDisk := by
        by_cases hqy2 : y₀ / 2 ≤ p.2.val.ofLp 1
        · have hpD : pFun p ∈ cutDisk :=
            (convex_closedBall (0 : Disk 2) 1) (mem_closedBall_zero_iff.mpr (hHB.2.1 hqy2))
              (sphere_subset_closedBall p.2.property) (sub_nonneg.mpr p.1.property.2) p.1.property.1 (by ring)
          exact C.carrier_in (hFD ▸ ⟨pFun p, hpD, rfl⟩)
        · exact ball_subset_closedBall (hη₁sub (Metric.mem_thickening_iff.mpr
            ⟨p.2.val, ⟨sphere_subset_closedBall p.2.property, le_of_not_ge hqy2⟩, lt_of_le_of_lt hHB.1 (by linarith only [hη₁pos, ha2₁])⟩)).1
      exact ⟨hInCut, Or.inl (hη₂sub (Metric.mem_thickening_iff.mpr
        ⟨p.2.val, ⟨p.2.property, hqy⟩, lt_of_le_of_lt hHB.1 (by linarith only [hη₂pos, ha2₂])⟩) hInCut)⟩
    · push_neg at hqy
      have hBW := hη₁sub (Metric.mem_thickening_iff.mpr
        ⟨p.2.val, ⟨sphere_subset_closedBall p.2.property, by linarith only [hqy, hy₀neg]⟩, lt_of_le_of_lt hHB.1 (by linarith only [hη₁pos, ha2₁])⟩)
      refine ⟨ball_subset_closedBall hBW.1, ?_⟩
      by_cases ht1 : (p.1 : ℝ) = 1
      · right
        have hpEq : pFun p = p.2.val := by
          dsimp only [pFun]; rw [ht1, sub_self, zero_smul, one_smul, zero_add]
        rw [hpEq]
        obtain ⟨s, hs⟩ := (hLo ▸ ⟨p.2.val, ⟨p.2.property, by linarith only [hqy, hy₀neg]⟩, rfl⟩ : F p.2.val ∈ range C.curved)
        rw [← hs, neat_frontier_eq N]; exact (C.curved_level s).2
      · left
        have hNormGt := hHB.2.2 hqy (lt_of_le_of_ne p.1.property.2 ht1)
        have hNotC : F (pFun p) ∉ C.carrier := fun h => by
          obtain ⟨v, hv, hFv⟩ := hFD.symm ▸ h
          have hpMem : pFun p ∈ cutDisk := F.injective hFv ▸ hv
          exact (not_le_of_gt hNormGt) (mem_closedBall_zero_iff.mp hpMem)
        exact oppSide_mono_of_nested r.nested (hOpp (F (pFun p)) ⟨⟨hBW.2, ball_subset_closedBall hBW.1⟩, hNotC⟩)
  let H : C(unitInterval × CollarSphere, W U) :=
    ⟨fun p => f (F (pFun p)),
      (E.disk C.i).smooth.continuousOn.comp_continuous (F.continuous.comp hpCont) (fun p => (hpInDisk p).1)⟩
  exact ⟨c, R, by linarith only [hRB.1], hDSubBall, hCarrOut, hSphereVopp, hSurvFr, H,
    fun q => congrArg (fun z => f (F z)) (by
      change (1 - (0 : ℝ)) • (c + R • q.val) + (0 : ℝ) • q.val = c + R • q.val
      rw [sub_zero, one_smul, zero_smul, add_zero]),
    fun q => congrArg (fun z => f (F z)) (by
      change (1 - (1 : ℝ)) • (c + R • q.val) + (1 : ℝ) • q.val = q.val
      rw [sub_self, zero_smul, one_smul, zero_add]),
    fun p => ⟨(hpInDisk p).2, (E.disk C.i).band (hpInDisk p).1⟩⟩

end Poincare4D.H1.Handle.I3W
