import I3WSharpMove1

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

/-- Shifted Schoenflies patch disk `D_patch = F '' closedBall c R ⊆ cutBall` after Move 1,
together with its boundary homotopy to `F '' cutCircle` inside `(oppSide r.tail M.mode ∪ frontier X) ∩ B`. -/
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
  have hBandSub : {w : Disk 2 | w ∈ cutCircle ∧ 2 * y₀ ≤ w.ofLp 1} ⊆ Utop := by
    intro w ⟨hwS, hwy⟩
    by_cases h0 : 0 ≤ w.ofLp 1
    · exact hSUpSub ⟨hwS, h0⟩
    · apply hδ₁sub; rw [Metric.mem_thickening_iff]
      let u : Disk 2 := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (if 0 ≤ w.ofLp 0 then 1 else -1) else 0)
      have huS : u ∈ cutCircle ∧ 0 ≤ u.ofLp 1 := by
        refine ⟨mem_sphere_zero_iff_norm.mpr ?_, by simp [u]⟩
        rw [EuclideanSpace.norm_eq]; simp [u]; split_ifs <;> norm_num
      refine ⟨u, huS, ?_⟩
      have hsq : w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 = 1 := by
        have h1 : ‖w‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hwS]; norm_num
        rw [EuclideanSpace.norm_sq_eq] at h1; simpa [Fin.sum_univ_two] using h1
      have hDistSq : dist w u ^ 2 < δ₁ ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq]; simp [Fin.sum_univ_two, u]
        have h2y : -2 * y₀ ≤ δ₁ / 2 := by dsimp [y₀]; linarith [min_le_right (1 / 8 : ℝ) (δ₁ / 4)]
        split_ifs with hx
        · have : 1 - w.ofLp 0 ≤ 1 - w.ofLp 0 ^ 2 := by nlinarith
          nlinarith
        · have : 1 + w.ofLp 0 ≤ 1 - w.ofLp 0 ^ 2 := by nlinarith
          nlinarith
      nlinarith [dist_nonneg (x := w) (y := u)]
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
  have hηpos : 0 < η := lt_min hη₁pos hη₂pos
  let a : ℝ := min (-y₀ / 4) (min (η / 8) (min (η₂ ^ 2 / 32) (1 / 16)))
  have hapos : 0 < a := lt_min (by linarith) (lt_min (by linarith) (lt_min (by positivity) (by norm_num)))
  have ha1 : a ≤ -y₀ / 4 := min_le_left _ _
  have ha2 : a ≤ η / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have ha3 : a ≤ η₂ ^ 2 / 32 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha4 : a ≤ 1 / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let R : ℝ := Real.sqrt (1 + a ^ 2 + 2 * a * y₀)
  have hRsq : R ^ 2 = 1 + a ^ 2 + 2 * a * y₀ := Real.sq_sqrt (by nlinarith)
  have hRgt : 3 / 4 < R := by nlinarith [Real.sqrt_nonneg (1 + a ^ 2 + 2 * a * y₀)]
  have hRlt : R < 1 := by nlinarith [Real.sqrt_nonneg (1 + a ^ 2 + 2 * a * y₀)]
  have h1mR : 1 - R < a := by nlinarith
  let c : Disk 2 := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (0 : ℝ) else -a)
  have hcNorm : ‖c‖ = a := by
    rw [EuclideanSpace.norm_eq]; simp [c, Fin.sum_univ_two, abs_of_pos hapos]
  have hDiffSq (w : Disk 2) : ‖w - c‖ ^ 2 = ‖w‖ ^ 2 + 2 * a * w.ofLp 1 + a ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, c]; ring
  have hInKlowThick (w : Disk 2) (hwc : ‖w - c‖ ≤ R) (hwy : w.ofLp 1 ≤ y₀) :
      w ∈ thickening η₁ Klow := by
    rw [Metric.mem_thickening_iff]
    refine ⟨w - c, ⟨mem_closedBall_zero_iff.mpr (hwc.trans hRlt.le), ?_⟩, ?_⟩
    · change w.ofLp 1 - (-a) ≤ y₀ / 2; linarith
    · rw [dist_eq_norm, sub_sub_cancel, hcNorm]; exact lt_of_le_of_lt (ha2.trans (by linarith [min_le_left η₁ η₂])) (by linarith)
  have hDSubBall : F '' closedBall c R ⊆ cutBall := by
    rintro _ ⟨w, hw, rfl⟩
    have hwc : ‖w - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hw
    by_cases hwy : y₀ < w.ofLp 1
    · have hwlt : ‖w‖ < 1 := by
        have hsq : ‖w - c‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (w - c)]
        rw [hDiffSq, hRsq] at hsq; nlinarith [norm_nonneg w]
      exact hInsideBall (hFB ▸ ⟨w, mem_ball_zero_iff.mpr hwlt, rfl⟩)
    · exact (hη₁sub (hInKlowThick w hwc (le_of_not_gt hwy))).1
  -- (2) `C.carrier \ F '' ball c R` maps into `Vopp`!
  have hCarrOut : f '' (C.carrier \ F '' ball c R) ⊆ Vopp := by
    rintro _ ⟨_, ⟨⟨w, hwD, rfl⟩, hwNotB⟩, rfl⟩
    have hwc : R ≤ ‖w - c‖ := by
      by_contra hlt; push_neg at hlt; exact hwNotB ⟨w, by simpa [mem_ball, dist_eq_norm] using hlt, rfl⟩
    have hwLe : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hwD
    have hsq : R ^ 2 ≤ ‖w - c‖ ^ 2 := by nlinarith [hRgt]
    rw [hDiffSq, hRsq] at hsq
    have hwy : y₀ ≤ w.ofLp 1 := by nlinarith
    have h1mSq : 1 - ‖w‖ ^ 2 ≤ 4 * a := by nlinarith [abs_le.mp (show |w.ofLp 1| ≤ 1 by
      have : w.ofLp 1 ^ 2 ≤ ‖w‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]; positivity
      nlinarith)]
    have hwPos : 1 / 2 < ‖w‖ := by nlinarith [norm_nonneg w]
    let u : Disk 2 := ‖w‖⁻¹ • w
    have huS : u ∈ cutCircle := mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)])
    have huY : 2 * y₀ ≤ u.ofLp 1 := by
      change ‖w‖⁻¹ * w.ofLp 1 ≥ 2 * y₀
      have hinvLe : ‖w‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      by_cases h0 : 0 ≤ w.ofLp 1
      · have : 0 ≤ ‖w‖⁻¹ * w.ofLp 1 := mul_nonneg (inv_nonneg.mpr (by linarith)) h0; linarith
      · nlinarith
    have hDist : dist w u < η₂ := by
      have hEq : w - u = (1 - ‖w‖⁻¹) • w := by rw [sub_smul, one_smul]
      rw [dist_eq_norm, hEq, norm_smul, Real.norm_eq_abs]
      have h1 : |1 - ‖w‖⁻¹| * ‖w‖ = 1 - ‖w‖ := by
        have hle : 1 ≤ ‖w‖⁻¹ := (one_le_inv₀ (by linarith)).mpr hwLe
        rw [abs_of_nonpos (by linarith)]; field_simp [show ‖w‖ ≠ 0 by linarith]
      rw [h1]; have h2 : 1 - ‖w‖ ≤ 4 * a := by nlinarith
      have h3 : a ≤ η₂ / 8 := ha2.trans (by linarith [min_le_right η₁ η₂])
      linarith
    exact hη₂sub (Metric.mem_thickening_iff.mpr ⟨u, ⟨huS, huY⟩, hDist⟩) (C.carrier_in (hFD ▸ ⟨w, hwD, rfl⟩))
  -- (3) `F '' sphere c R` maps into `Vopp`!
  have hSphereVopp : f '' (F '' sphere c R) ⊆ Vopp := by
    rintro _ ⟨_, ⟨w, hwS, rfl⟩, rfl⟩
    have hwc : ‖w - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hwS
    by_cases hwy : y₀ < w.ofLp 1
    · have hwlt : ‖w‖ < 1 := by
        have hsq : ‖w - c‖ ^ 2 = R ^ 2 := by rw [hwc]
        rw [hDiffSq, hRsq] at hsq; nlinarith [norm_nonneg w]
      have hwNotB : F w ∉ F '' ball c R := by
        rintro ⟨v, hv, hFv⟩; rw [F.injective hFv] at hv
        exact (mem_ball.mp hv).ne (mem_sphere.mp hwS)
      exact hCarrOut ⟨F w, ⟨hFD ▸ ⟨w, ball_subset_closedBall (mem_ball_zero_iff.mpr hwlt), rfl⟩, hwNotB⟩, rfl⟩
    · push_neg at hwy
      by_cases hwy2 : 2 * y₀ < w.ofLp 1
      · have hInB : F w ∈ cutBall := (hη₁sub (hInKlowThick w hwc.le hwy)).1
        have hInT : w ∈ thickening η₂ {u : Disk 2 | u ∈ cutCircle ∧ 2 * y₀ ≤ u.ofLp 1} := by
          rw [Metric.mem_thickening_iff]
          have hwGt : 1 / 2 < ‖w‖ := by
            have hsq : ‖w - c‖ ^ 2 = R ^ 2 := by rw [hwc]
            rw [hDiffSq, hRsq] at hsq; nlinarith [norm_nonneg w]
          let u : Disk 2 := ‖w‖⁻¹ • w
          have huS : u ∈ cutCircle := mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)])
          have hwGe1 : 1 ≤ ‖w‖ := by
            have hsq : ‖w - c‖ ^ 2 = R ^ 2 := by rw [hwc]
            rw [hDiffSq, hRsq] at hsq; nlinarith [norm_nonneg w]
          have huY : 2 * y₀ ≤ u.ofLp 1 := by
            change 2 * y₀ ≤ ‖w‖⁻¹ * w.ofLp 1
            have : ‖w‖⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr hwGe1
            nlinarith
          have hDist : dist w u < η₂ := by
            have hEq : w - u = (1 - ‖w‖⁻¹) • w := by rw [sub_smul, one_smul]
            rw [dist_eq_norm, hEq, norm_smul, Real.norm_eq_abs]
            have hinv : ‖w‖⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr hwGe1
            rw [abs_of_nonneg (by linarith)]
            have h1 : (1 - ‖w‖⁻¹) * ‖w‖ = ‖w‖ - 1 := by field_simp [show ‖w‖ ≠ 0 by linarith]
            rw [h1]
            have hsq : ‖w - c‖ ^ 2 = R ^ 2 := by rw [hwc]
            rw [hDiffSq, hRsq] at hsq
            have h3 : ‖w‖ - 1 ≤ 2 * a := by nlinarith
            have h4 : a ≤ η₂ / 8 := ha2.trans (by linarith [min_le_right η₁ η₂])
            linarith
          exact ⟨u, ⟨huS, huY⟩, hDist⟩
        exact hη₂sub hInT (ball_subset_closedBall hInB)
      · have hwGt1 : 1 < ‖w‖ := by
          have hsq : ‖w - c‖ ^ 2 = R ^ 2 := by rw [hwc]
          rw [hDiffSq, hRsq] at hsq; nlinarith [norm_nonneg w]
        have hNotC : F w ∉ C.carrier := by
          rw [← hFD]; rintro ⟨v, hv, hFv⟩; rw [F.injective hFv] at hv
          exact (not_le_of_gt hwGt1) (mem_closedBall_zero_iff.mp hv)
        have hBW := hη₁sub (hInKlowThick w hwc.le hwy)
        exact oppSide_mono_of_nested r.nested (hOpp (F w) ⟨⟨hBW.2, ball_subset_closedBall hBW.1⟩, hNotC⟩)
  -- (4) Exact surviving frontier on `cutDisk \ F '' ball c R`!
  have hSurvFr : f '' (cutDisk \ F '' ball c R) ∩ frontier r.tail =
      f '' (diskFrontierPreimage N f \ range C.curved) := by
    ext x; constructor
    · rintro ⟨⟨z, ⟨hzD, hzNotU⟩, rfl⟩, hFrR⟩
      have hzNotC : z ∉ C.carrier := fun hzC =>
        disjoint_left.mp (oppSide_disjoint_frontier r.neat M.mode) (hCarrOut ⟨z, ⟨hzC, hzNotU⟩, rfl⟩) hFrR
      have hzNotWin : f z ∉ closure M.window := fun hWin => by
        have hzW : z ∈ W_car := by
          by_contra hNotW; exact disjoint_left.mp hFar ⟨z, ⟨hzD, hNotW⟩, rfl⟩ hWin
        exact disjoint_left.mp (oppSide_disjoint_frontier r.neat M.mode)
          (oppSide_mono_of_nested r.nested (hOpp z ⟨⟨hzW, hzD⟩, hzNotC⟩)) hFrR
      have hFrX : f z ∈ frontier X := (frontier_eq_off_exchange_closure r.outside _ hzNotWin).mpr hFrR
      have hzL : z ∈ diskFrontierPreimage N f := ⟨hzD, by rwa [← neat_frontier_eq N]⟩
      refine ⟨z, ⟨hzL, fun hzCu => hzNotC ?_⟩, rfl⟩
      exact hFD ▸ image_mono sphere_subset_closedBall (hFC.symm ▸ Or.inr hzCu)
    · rintro ⟨z, ⟨hzL, hzNotCu⟩, rfl⟩
      have hzNotWin : f z ∉ closure M.window := fun hWin =>
        disjoint_left.mp hRest ⟨z, ⟨hzL, hzNotCu⟩, rfl⟩ hWin
      have hFrX : f z ∈ frontier X := by rw [neat_frontier_eq N]; exact hzL.2
      have hFrR : f z ∈ frontier r.tail := (frontier_eq_off_exchange_closure r.outside _ hzNotWin).mp hFrX
      refine ⟨⟨z, ⟨hzL.1, fun hzU => ?_⟩, rfl⟩, hFrR⟩
      obtain ⟨w, hwB, rfl⟩ := hzU
      have hwc : ‖w - c‖ ≤ R := (mem_ball.mp hwB |> le_of_lt).trans (by rw [dist_eq_norm])
      by_cases hwy : y₀ < w.ofLp 1
      · have hwlt : ‖w‖ < 1 := by
          have hsq : ‖w - c‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (w - c)]
          rw [hDiffSq, hRsq] at hsq; nlinarith [norm_nonneg w]
        exact C.inside_clear (F w) (hFB ▸ ⟨w, mem_ball_zero_iff.mpr hwlt, rfl⟩) hzL.2
      · have hInBW := hη₁sub (hInKlowThick w hwc (le_of_not_gt hwy))
        by_cases hC : F w ∈ C.carrier
        · exact hzNotCu (C.carrier_inter_level ▸ (show F w ∈ C.carrier ∩ diskFrontierPreimage N f from ⟨hC, hzL⟩))
        · exact disjoint_left.mp (oppSide_disjoint_frontier r.neat M.mode)
            (oppSide_mono_of_nested r.nested (hOpp (F w) ⟨⟨hInBW.2, hzL.1⟩, hC⟩)) hFrR
  -- (5) Straight-line boundary homotopy `H (t, q) = f (F ((1 - t) • (c + R • q) + t • q))`.
  let pFun (p : unitInterval × CollarSphere) : Disk 2 :=
    (1 - (p.1 : ℝ)) • (c + R • p.2.val) + (p.1 : ℝ) • p.2.val
  have hpCont : Continuous pFun :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_const.add (continuous_const.smul (continuous_subtype_val.comp continuous_snd)))).add
      ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))
  have hpInDisk (p : unitInterval × CollarSphere) : F (pFun p) ∈ cutDisk ∧
      f (F (pFun p)) ∈ oppSide r.tail M.mode ∪ frontier X := by
    let t : ℝ := p.1
    let q : Disk 2 := p.2.val
    have ht0 : 0 ≤ t := p.1.property.1
    have ht1 : t ≤ 1 := p.1.property.2
    have hqN : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.property
    have hDistPQ : dist (pFun p) q ≤ 2 * a := by
      have hEq : pFun p - q = (1 - t) • (c + (R - 1) • q) := by
        dsimp [pFun, t, q]; module
      rw [dist_eq_norm, hEq, norm_smul, Real.norm_of_nonneg (by linarith)]
      have hle : ‖c + (R - 1) • q‖ ≤ ‖c‖ + ‖(R - 1) • q‖ := norm_add_le _ _
      rw [hcNorm, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith), hqN] at hle
      nlinarith
    by_cases hqy : 2 * y₀ ≤ q.ofLp 1
    · have hInCut : F (pFun p) ∈ cutDisk := by
        by_cases hqy2 : y₀ / 2 ≤ q.ofLp 1
        · have hEndIn : ‖c + R • q‖ ≤ 1 := by
            have hsq : ‖c + R • q‖ ^ 2 ≤ 1 := by
              rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, c]
              have hqsq : q.ofLp 0 ^ 2 + q.ofLp 1 ^ 2 = 1 := by
                have h1 : ‖q‖ ^ 2 = 1 := by rw [hqN]; norm_num
                rw [EuclideanSpace.norm_sq_eq] at h1; simpa [Fin.sum_univ_two] using h1
              nlinarith
            nlinarith [norm_nonneg (c + R • q)]
          have hpD : pFun p ∈ cutDisk :=
            (convex_closedBall (0 : Disk 2) 1) (mem_closedBall_zero_iff.mpr hEndIn)
              (sphere_subset_closedBall p.2.property) (by linarith) ht0 (by ring)
          exact C.carrier_in (hFD ▸ ⟨pFun p, hpD, rfl⟩)
        · have hInT : pFun p ∈ thickening η₁ Klow := Metric.mem_thickening_iff.mpr
            ⟨q, ⟨sphere_subset_closedBall p.2.property, le_of_not_ge hqy2⟩,
             lt_of_le_of_lt hDistPQ (by have : a ≤ η₁ / 8 := ha2.trans (by linarith [min_le_left η₁ η₂]); linarith)⟩
          exact ball_subset_closedBall (hη₁sub hInT).1
      have hInT2 : pFun p ∈ thickening η₂ {u : Disk 2 | u ∈ cutCircle ∧ 2 * y₀ ≤ u.ofLp 1} :=
        Metric.mem_thickening_iff.mpr ⟨q, ⟨p.2.property, hqy⟩,
          lt_of_le_of_lt hDistPQ (by have : a ≤ η₂ / 8 := ha2.trans (by linarith [min_le_right η₁ η₂]); linarith)⟩
      exact ⟨hInCut, Or.inl (hη₂sub hInT2 hInCut)⟩
    · push_neg at hqy
      have hInT : pFun p ∈ thickening η₁ Klow := Metric.mem_thickening_iff.mpr
        ⟨q, ⟨sphere_subset_closedBall p.2.property, by linarith⟩,
         lt_of_le_of_lt hDistPQ (by have : a ≤ η₁ / 8 := ha2.trans (by linarith [min_le_left η₁ η₂]); linarith)⟩
      have hBW := hη₁sub hInT
      refine ⟨ball_subset_closedBall hBW.1, ?_⟩
      by_cases ht1eq : t = 1
      · right
        have hpEq : pFun p = q := by dsimp [pFun, t, q]; rw [ht1eq]; simp
        rw [hpEq]
        have hInC : F q ∈ range C.curved := hLo ▸ ⟨q, ⟨p.2.property, by linarith⟩, rfl⟩
        obtain ⟨s, hs⟩ := hInC; rw [← hs, neat_frontier_eq N]; exact (C.curved_level s).2
      · left
        have hNormGt : 1 < ‖pFun p‖ := by
          have hqsq : q.ofLp 0 ^ 2 + q.ofLp 1 ^ 2 = 1 := by
            have h1 : ‖q‖ ^ 2 = 1 := by rw [hqN]; norm_num
            rw [EuclideanSpace.norm_sq_eq] at h1; simpa [Fin.sum_univ_two] using h1
          have hsq : 1 < ‖pFun p‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, pFun, c, t, q]
            have h1mt : 0 < 1 - t := by linarith [lt_of_le_of_ne ht1 ht1eq]
            have hR1 : 1 - R < -2 * a * y₀ / (3 / 2) := by nlinarith
            nlinarith [sq_nonneg (q.ofLp 0), sq_nonneg ((1 - t) * a)]
          nlinarith [norm_nonneg (pFun p)]
        have hNotC : F (pFun p) ∉ C.carrier := by
          rw [← hFD]; rintro ⟨v, hv, hFv⟩; rw [F.injective hFv] at hv
          exact (not_le_of_gt hNormGt) (mem_closedBall_zero_iff.mp hv)
        exact oppSide_mono_of_nested r.nested (hOpp (F (pFun p)) ⟨⟨hBW.2, ball_subset_closedBall hBW.1⟩, hNotC⟩)
  let H : C(unitInterval × CollarSphere, W U) :=
    ⟨fun p => f (F (pFun p)),
      (E.disk C.i).smooth.continuousOn.comp_continuous (F.continuous.comp hpCont) (fun p => (hpInDisk p).1)⟩
  refine ⟨c, R, by linarith, hDSubBall, hCarrOut, hSphereVopp, hSurvFr, H,
    fun q => by dsimp [H, pFun]; simp, fun q => by dsimp [H, pFun]; simp,
    fun p => ⟨(hpInDisk p).2, (E.disk C.i).band (hpInDisk p).1⟩⟩

end Poincare4D.H1.Handle.I3W
