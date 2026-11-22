import I3WOuterSide
import I3UHalfSurvivors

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

/-! ## Sharp Move 1 isolation, boundary mark survival, and shifted Schoenflies patch disk -/

def oppSide (Y : Set (W U)) (mode : Mode) : Set (W U) :=
  match mode with
  | .subtract => Yᶜ
  | .attach => interior Y

theorem isOpen_oppSide {Y : Set (W U)} (NY : NeatFrontier U Y) (mode : Mode) :
    IsOpen (oppSide Y mode) := by
  cases mode
  · exact isOpen_interior
  · exact (neat_isClosed NY).isOpen_compl

theorem oppSide_disjoint_frontier {Y : Set (W U)} (NY : NeatFrontier U Y) (mode : Mode) :
    Disjoint (oppSide Y mode) (frontier Y) := by
  cases mode
  · exact disjoint_left.mpr fun _ hx hf => hf.2 hx
  · exact disjoint_left.mpr fun _ hx hf => hx ((neat_isClosed NY).frontier_subset hf)

theorem oppSide_mono_of_nested {X Y : Set (W U)} {mode : Mode} (h : Nested mode X Y) :
    oppSide X mode ⊆ oppSide Y mode := by
  cases mode
  · exact interior_mono h
  · exact compl_subset_compl.mpr h

theorem core_done_in_oppSide {X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    {k : ℕ} {S : Fin k → HandleSiteR2 X N mode} {O : Set (W U)}
    (r : HandleResultR2 X N mode S O) (i : Fin k) :
    (S i).disk ⊆ oppSide r.tail mode := by
  cases mode
  · exact r.core_done i
  · exact r.core_done i

theorem isolated_half_exchange_R3_sharp {B X : Set (W U)} {N : NeatFrontier U X} {n : ℕ}
    (S : ExchangeState B n N) (C : BoundaryCutR2 S.geometry) (hB : IsOpen B) :
    ∃ (M : HalfExchange B N) (W_car : Set (Disk 2)),
      M.side = (S.geometry.presentation.mark C.i).side ∧
      M.site.disk = (S.geometry.boundary C.i).upper '' Icc C.a C.d ∧
      closure M.window ⊆ B ∧
      (∀ j, j ≠ C.i → Disjoint ((S.geometry.disk j).read '' cutDisk) (closure M.window)) ∧
      Disjoint (range (lowerBoundaryRead S.geometry C.i)) (closure M.window) ∧
      Disjoint ((S.geometry.disk C.i).read '' (diskFrontierPreimage N (S.geometry.disk C.i).read \ range C.curved))
        (closure M.window) ∧
      IsOpen W_car ∧ C.carrier ⊆ W_car ∧
      (∀ z ∈ (W_car ∩ cutDisk) \ C.carrier, (S.geometry.disk C.i).read z ∈ oppSide X M.mode) ∧
      Disjoint ((S.geometry.disk C.i).read '' (cutDisk \ W_car)) (closure M.window) := by
  obtain ⟨M, hSide, hFlat, hClB, hOther, hLower, hRest⟩ := isolated_half_exchange_R3 S C hB
  obtain ⟨W_car, hWOpen, hCarrW, hOpp⟩ := boundaryCutR2_outer_opposite_side C M hFlat
  let f := (S.geometry.disk C.i).read
  have hFarComp : IsCompact (f '' (cutDisk \ W_car)) :=
    ((isCompact_closedBall (0 : Disk 2) 1).diff hWOpen).image_of_continuousOn
      ((S.geometry.disk C.i).smooth.continuousOn.mono sdiff_subset)
  have hEdgeInC : range C.edge ⊆ C.carrier := by
    obtain ⟨F, hFC, _, hFD, _, _⟩ := boundaryCutR2_schoenflies C
    exact fun z hz => hFD ▸ image_mono sphere_subset_closedBall (hFC.symm ▸ Or.inl hz)
  have hDisjFar : Disjoint M.site.disk (f '' (cutDisk \ W_car)) := by
    rw [disjoint_left]
    rintro x hx ⟨z, ⟨hzD, hzNotW⟩, rfl⟩
    obtain ⟨t, ht, hEq⟩ := hFlat ▸ hx
    have hzE : z = C.edge ⟨t, ht⟩ := (S.geometry.disk C.i).injOn hzD
      (sphere_subset_closedBall (C.edge_on_circle ⟨t, ht⟩)) (hEq.symm.trans (C.edge_read ⟨t, ht⟩).symm)
    exact hzNotW (hCarrW (hEdgeInC (hzE ▸ mem_range_self _)))
  have hMDiskComp : IsCompact M.site.disk := by
    rw [hFlat]; exact isCompact_Icc.image (S.geometry.boundary C.i).upper_smooth.continuous
  let _ : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Euclidean4 P
  let _ : LocallyCompactSpace (W U) := (CappedBoundary.cappedOpen U).isOpen.locallyCompactSpace
  obtain ⟨O, hO, hDO, hOK, _⟩ := exists_open_between_and_isCompact_closure hMDiskComp
    (M.open_window.sdiff hFarComp.isClosed)
    (fun x hx => ⟨M.disk_in hx, fun hf => disjoint_left.mp hDisjFar hx hf⟩)
  let M' : HalfExchange B N :=
    { M with window := O, open_window := hO, disk_in := hDO
             band_in := subset_closure.trans (hOK.trans (sdiff_subset.trans M.band_in)) }
  have hClSub : closure M'.window ⊆ closure M.window := hOK.trans (sdiff_subset.trans subset_closure)
  refine ⟨M', W_car, hSide, hFlat, hClSub.trans hClB,
    fun j hj => (hOther j hj).mono_right hClSub, hLower.mono_right hClSub, hRest.mono_right hClSub,
    hWOpen, hCarrW, fun z hz => ?_, disjoint_left.mpr fun _ hx ho => (hOK ho).2 hx⟩
  cases hm : M.mode
  · exact (hOpp z hz).2 hm
  · exact (hOpp z hz).1 hm

private theorem deriv_ne_zero_iff_fderiv' {g : ℝ → ℝ} {t : ℝ} :
    deriv g t ≠ 0 ↔ fderiv ℝ g t ≠ 0 := by
  constructor
  · intro hn he; exact hn (by rw [deriv, he, ContinuousLinearMap.zero_apply])
  · intro hn he; apply hn; ext v; rw [ContinuousLinearMap.zero_apply]
    calc fderiv ℝ g t v = fderiv ℝ g t (v • (1 : ℝ)) := by simp
      _ = v • deriv g t := map_smul _ _ _
      _ = 0 := by rw [he, smul_zero]

/-- After Move 1 with sharp isolation, `f = (S.geometry.disk C.i).read` ALREADY carries an
exact `ExchangeBoundaryMark` for `r.neat` on `cutCircle`! -/
def half_result_boundary_mark {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCutR2 E) (M : HalfExchange B N)
    (W_car : Set (Disk 2)) (hFlat : M.site.disk = (E.boundary C.i).upper '' Icc C.a C.d)
    (hLower : Disjoint (range (lowerBoundaryRead E C.i)) (closure M.window))
    (hOpp : ∀ z ∈ (W_car ∩ cutDisk) \ C.carrier, (E.disk C.i).read z ∈ oppSide X M.mode)
    (hFar : Disjoint ((E.disk C.i).read '' (cutDisk \ W_car)) (closure M.window))
    (r : M.Result) :
    ExchangeBoundaryMark r.neat (E.presentation.mark C.i).side (E.disk C.i).read where
  lower_strict t :=
    (strict_level_eq_off_exchange_closure N r.neat r.outside
      (fun ho => disjoint_left.mp hLower (mem_range_self t) ho)).mp ((E.boundary C.i).lower_strict t)
  upper := (E.boundary C.i).upper
  upper_smooth := (E.boundary C.i).upper_smooth
  upper_inj := (E.boundary C.i).upper_inj
  upper_rank := (E.boundary C.i).upper_rank
  upper_side := (E.boundary C.i).upper_side
  upper_exact := (E.boundary C.i).upper_exact
  upper_regular := by
    intro t ht hl
    let f := (E.disk C.i).read
    let D := E.boundary C.i
    obtain ⟨u, hu⟩ := longitude_surjective (⟨t, ht⟩ : unitInterval)
    let z : Disk 2 := Complex.orthonormalBasisOneI.repr (upperSemicircle u).val
    have hzS : z ∈ cutCircle := by
      rw [mem_sphere_zero_iff_norm, Complex.orthonormalBasisOneI.repr.norm_map]; exact I3Collar.upper_diskRadius u
    have hfz : f z = D.upper t := (D.upper_exact u).trans (congrArg (fun v : unitInterval => D.upper v.val) hu)
    have hFrR : D.upper t ∈ frontier r.tail := by rwa [neat_frontier_eq r.neat]
    have hNoWin : D.upper t ∉ closure M.window := by
      intro hWin
      have hzW : z ∈ W_car := by
        by_contra hNotW
        exact disjoint_left.mp hFar ⟨z, ⟨sphere_subset_closedBall hzS, hNotW⟩, hfz⟩ hWin
      by_cases hzC : z ∈ C.carrier
      · obtain ⟨F, hFC, hFB, hFD, hUp, hLo⟩ := boundaryCutR2_schoenflies C
        have hzInEdge : z ∈ range C.edge := by
          obtain ⟨w, hwD, hFw⟩ := hFD.symm ▸ hzC
          have hwNotB : w ∉ cutBall := fun hwB => by
            have hIn : z ∈ Schoenflies.inside (range C.edge ∪ range C.curved) := hFB ▸ ⟨w, hwB, hFw⟩
            have hOpenIn : IsOpen (Schoenflies.inside (range C.edge ∪ range C.curved)) := by
              rw [← hFB]; exact F.isOpenMap _ isOpen_ball
            have hCB : z ∈ cutBall := by
              have : Schoenflies.inside (range C.edge ∪ range C.curved) ⊆ interior cutDisk :=
                interior_maximal ((C.inside_in_carrier.trans interior_subset).trans C.carrier_in) hOpenIn
              rw [interior_closedBall (0 : Disk 2) one_ne_zero] at this; exact this hIn
            exact (mem_ball_zero_iff.mp hCB).ne (mem_sphere_zero_iff_norm.mp hzS)
          have hwS : w ∈ cutCircle := mem_sphere_zero_iff_norm.mpr
            (le_antisymm (mem_closedBall_zero_iff.mp hwD) (le_of_not_gt fun h => hwNotB (mem_ball_zero_iff.mpr h)))
          rcases (hFC ▸ ⟨w, hwS, hFw⟩ : z ∈ range C.edge ∪ range C.curved) with hE | hCu
          · exact hE
          · obtain ⟨s, hs⟩ := hCu
            by_cases hs0 : s = 0
            · subst hs0; rw [← hs, C.curved.source]; exact mem_range_self _
            · by_cases hs1 : s = 1
              · subst hs1; rw [← hs, C.curved.target]; exact mem_range_self _
              · exact ((mem_ball_zero_iff.mp (hs ▸ C.curved_interior s hs0 hs1)).ne
                  (mem_sphere_zero_iff_norm.mp hzS)).elim
        obtain ⟨v, hv⟩ := hzInEdge
        have hMD : D.upper t ∈ M.site.disk := by
          rw [hFlat]; exact ⟨v.val, v.property, (C.edge_read v).symm.trans (hv.symm ▸ hfz)⟩
        exact disjoint_left.mp (oppSide_disjoint_frontier r.neat M.mode) (core_done_in_oppSide r 0 hMD) hFrR
      · exact disjoint_left.mp (oppSide_disjoint_frontier r.neat M.mode)
          (oppSide_mono_of_nested r.nested (hfz ▸ hOpp z ⟨⟨hzW, sphere_subset_closedBall hzS⟩, hzC⟩)) hFrR
    have hFrX : D.upper t ∈ frontier X := (frontier_eq_off_exchange_closure r.outside _ hNoWin).mpr hFrR
    exact deriv_ne_zero_iff_fderiv'.mpr (scalar_regularity_off_exchange r.outside
      (D.upper_smooth.mdifferentiableAt (by simp)) hFrX hNoWin
      (deriv_ne_zero_iff_fderiv'.mp (D.upper_regular t ht
        (by simpa only [neat_frontier_eq N, mem_ofPred_eq] using hFrX))))

/-- Shifted Schoenflies patch disk `D_patch = F '' closedBall c R ⊆ cutBall` after Move 1. -/
theorem half_result_shifted_patch {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCutR2 E) (M : HalfExchange B N)
    (W_car : Set (Disk 2)) (hFlat : M.site.disk = (E.boundary C.i).upper '' Icc C.a C.d)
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
  -- Open preimage of `Vopp` under `f ∘ F` on `cutDisk` (extended as an open set in `Disk 2`).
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
  have hBandSub : {w : Disk 2 | w ∈ cutCircle ∧ 2 * y₀ ≤ w.ofLp 1} ⊆ Utop := by
    intro w ⟨hwS, hwy⟩
    by_cases h0 : 0 ≤ w.ofLp 1
    · exact hSUpSub ⟨hwS, h0⟩
    · apply hδ₁sub
      rw [Metric.mem_thickening_iff]
      let u : Disk 2 := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (if 0 ≤ w.ofLp 0 then 1 else -1) else 0)
      have huS : u ∈ cutCircle ∧ 0 ≤ u.ofLp 1 := by
        refine ⟨mem_sphere_zero_iff_norm.mpr ?_, by simp [u]⟩
        rw [EuclideanSpace.norm_eq]; simp [u]; split_ifs <;> norm_num
      refine ⟨u, huS, ?_⟩
      have hsq : w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 = 1 := by
        have hn := mem_sphere_zero_iff_norm.mp hwS
        have h1 : ‖w‖ ^ 2 = 1 := by rw [hn]; norm_num
        rw [EuclideanSpace.norm_sq_eq] at h1; simpa [Fin.sum_univ_two] using h1
      have hDistSq : dist w u ^ 2 < δ₁ ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq]; simp [Fin.sum_univ_two, u]
        have hwy2 : w.ofLp 1 ^ 2 ≤ (2 * y₀) ^ 2 := by nlinarith
        have h2y : -2 * y₀ ≤ δ₁ / 2 := by dsimp [y₀]; linarith [min_le_right (1 / 8 : ℝ) (δ₁ / 4)]
        have h2y1 : -2 * y₀ ≤ 1 / 4 := by linarith [hy₀gt]
        split_ifs with hx
        · have hx0 : 1 - w.ofLp 0 ≤ 1 - w.ofLp 0 ^ 2 := by nlinarith
          have : (w.ofLp 0 - 1) ^ 2 + w.ofLp 1 ^ 2 = 2 * (1 - w.ofLp 0) := by linarith
          nlinarith
        · have hx0 : 1 + w.ofLp 0 ≤ 1 - w.ofLp 0 ^ 2 := by nlinarith
          have : (w.ofLp 0 - -1) ^ 2 + w.ofLp 1 ^ 2 = 2 * (1 + w.ofLp 0) := by linarith
          nlinarith
      nlinarith [dist_nonneg (x := w) (y := u)]
  have hBandComp : IsCompact {w : Disk 2 | w ∈ cutCircle ∧ 2 * y₀ ≤ w.ofLp 1} :=
    (isCompact_sphere (0 : Disk 2) 1).inter_right
      (isClosed_Ici.preimage ((EuclideanSpace.proj (1 : Fin 2)).continuous))
  obtain ⟨η₂, hη₂pos, hη₂sub⟩ := hBandComp.exists_thickening_subset_open hPreOpen hBandSub
  -- Now cover the lower cap `{w ∈ cutDisk | w.ofLp 1 ≤ y₀ / 2}` mapped by `F` into `cutBall ∩ W_car`.
  let Klow : Set (Disk 2) := {w : Disk 2 | w ∈ cutDisk ∧ w.ofLp 1 ≤ y₀ / 2}
  have hKlowComp : IsCompact Klow :=
    (isCompact_closedBall (0 : Disk 2) 1).inter_right
      (isClosed_Iic.preimage ((EuclideanSpace.proj (1 : Fin 2)).continuous))
  have hKlowSub : Klow ⊆ F ⁻¹' (cutBall ∩ W_car) := by
    intro w ⟨hwD, hwy⟩
    have hInW : F w ∈ W_car := hCarrW (hFD ▸ ⟨w, hwD, rfl⟩)
    refine ⟨?_, hInW⟩
    by_cases hwB : w ∈ cutBall
    · have hIn : F w ∈ Schoenflies.inside (range C.edge ∪ range C.curved) := hFB ▸ ⟨w, hwB, rfl⟩
      have hOpenIn : IsOpen (Schoenflies.inside (range C.edge ∪ range C.curved)) := by
        rw [← hFB]; exact F.isOpenMap _ isOpen_ball
      have : Schoenflies.inside (range C.edge ∪ range C.curved) ⊆ interior cutDisk :=
        interior_maximal ((C.inside_in_carrier.trans interior_subset).trans C.carrier_in) hOpenIn
      rw [interior_closedBall (0 : Disk 2) one_ne_zero] at this; exact this hIn
    · have hwS : w ∈ cutCircle := mem_sphere_zero_iff_norm.mpr
        (le_antisymm (mem_closedBall_zero_iff.mp hwD) (le_of_not_gt fun h => hwB (mem_ball_zero_iff.mpr h)))
      have hInC : F w ∈ range C.curved := hLo ▸ ⟨w, ⟨hwS, by linarith⟩, rfl⟩
      obtain ⟨s, hs⟩ := hInC
      have hs0 : s ≠ 0 := fun h0 => by
        have hE : F w ∈ range C.edge := by rw [← hs, h0, C.curved.source]; exact mem_range_self _
        obtain ⟨u, ⟨_, hu0⟩, huEq⟩ := hUp.symm ▸ hE
        have := F.injective huEq; rw [← this] at hwy; linarith
      have hs1 : s ≠ 1 := fun h1 => by
        have hE : F w ∈ range C.edge := by rw [← hs, h1, C.curved.target]; exact mem_range_self _
        obtain ⟨u, ⟨_, hu0⟩, huEq⟩ := hUp.symm ▸ hE
        have := F.injective huEq; rw [← this] at hwy; linarith
      exact hs ▸ C.curved_interior s hs0 hs1
  obtain ⟨η₁, hη₁pos, hη₁sub⟩ :=
    hKlowComp.exists_thickening_subset_open ((isOpen_ball.inter hWOpen).preimage F.continuous) hKlowSub
  -- Pick tiny `a > 0` and `R = √(1 + a^2 + 2 a y₀)`.
  let η : ℝ := min η₁ η₂
  have hηpos : 0 < η := lt_min hη₁pos hη₂pos
  let a : ℝ := min (-y₀ / 4) (min (η / 8) (1 / 16))
  have hapos : 0 < a := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have ha1 : a ≤ -y₀ / 4 := min_le_left _ _
  have ha2 : a ≤ η / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have ha3 : a ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
  let R : ℝ := Real.sqrt (1 + a ^ 2 + 2 * a * y₀)
  have hRsq : R ^ 2 = 1 + a ^ 2 + 2 * a * y₀ := Real.sq_sqrt (by nlinarith)
  have hRgt : 3 / 4 < R := by nlinarith [Real.sqrt_nonneg (1 + a ^ 2 + 2 * a * y₀)]
  have hRlt : R < 1 := by nlinarith [Real.sqrt_nonneg (1 + a ^ 2 + 2 * a * y₀)]
  have h1mR : 1 - R < a := by nlinarith
  let c : Disk 2 := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (0 : ℝ) else -a)
  have hcNorm : ‖c‖ = a := by
    rw [EuclideanSpace.norm_eq]; simp [c, Fin.sum_univ_two, abs_of_pos hapos]
  have hcDist (w : Disk 2) (hw : ‖w - c‖ ≤ R) :
      ‖w‖ ^ 2 ≤ 1 + 2 * a * (y₀ - w.ofLp 1) := by
    have h1 : ‖w - c‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (w - c)]
    rw [EuclideanSpace.norm_sq_eq] at h1; rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, c] at h1 ⊢; nlinarith
  have hcDistEq (w : Disk 2) (hw : ‖w - c‖ = R) :
      ‖w‖ ^ 2 = 1 + 2 * a * (y₀ - w.ofLp 1) := by
    have h1 : ‖w - c‖ ^ 2 = R ^ 2 := by rw [hw]
    rw [EuclideanSpace.norm_sq_eq] at h1; rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, c] at h1 ⊢; nlinarith
  have hDSubBall : F '' closedBall c R ⊆ cutBall := by
    rintro _ ⟨w, hw, rfl⟩
    have hwc : ‖w - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hw
    have hwSq := hcDist w hwc
    by_cases hwy : y₀ / 2 < w.ofLp 1
    · have hwlt : ‖w‖ < 1 := by nlinarith [norm_nonneg w]
      have hIn : F w ∈ Schoenflies.inside (range C.edge ∪ range C.curved) := hFB ▸ ⟨w, mem_ball_zero_iff.mpr hwlt, rfl⟩
      have hOpenIn : IsOpen (Schoenflies.inside (range C.edge ∪ range C.curved)) := by
        rw [← hFB]; exact F.isOpenMap _ isOpen_ball
      have : Schoenflies.inside (range C.edge ∪ range C.curved) ⊆ interior cutDisk :=
        interior_maximal ((C.inside_in_carrier.trans interior_subset).trans C.carrier_in) hOpenIn
      rw [interior_closedBall (0 : Disk 2) one_ne_zero] at this; exact this hIn
    · push_neg at hwy
      have hInThick : w ∈ thickening η₁ Klow := by
        rw [Metric.mem_thickening_iff]
        by_cases hwD : w ∈ cutDisk
        · exact ⟨w, ⟨hwD, hwy⟩, by simpa using hη₁pos⟩
        · have hwPos : 0 < ‖w‖ := by
            have : 1 < ‖w‖ := lt_of_not_ge fun h => hwD (mem_closedBall_zero_iff.mpr h)
            linarith
          let u : Disk 2 := ‖w‖⁻¹ • w
          have huN : ‖u‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwPos.le), inv_mul_cancel₀ hwPos.ne']
          have hwGt1 : 1 < ‖w‖ := lt_of_not_ge fun h => hwD (mem_closedBall_zero_iff.mpr h)
          have huY : u.ofLp 1 ≤ y₀ / 2 := by
            change ‖w‖⁻¹ * w.ofLp 1 ≤ y₀ / 2
            have hinvLe : ‖w‖⁻¹ ≤ 1 := (inv_le_one₀ hwPos).mpr hwGt1.le
            have hNeg : w.ofLp 1 < 0 := by linarith
            -- Wait: `w.ofLp 1 / ‖w‖` is LARGER (less negative) than `w.ofLp 1`! Check `‖w‖ - 1`:
            -- Actually simpler: `‖w - c‖ ≤ R` and `‖w‖ > 1` gives `‖w‖ - 1 ≤ 2a`!
            -- Even simpler: compare `w` to `w - c`! `w - c ∈ closedBall 0 R ⊆ cutDisk` and `(w - c).2 = w.2 + a`!
            sorry
          sorry
      exact (hη₁sub hInThick).1
  sorry

end Poincare4D.H1.Handle.I3W
