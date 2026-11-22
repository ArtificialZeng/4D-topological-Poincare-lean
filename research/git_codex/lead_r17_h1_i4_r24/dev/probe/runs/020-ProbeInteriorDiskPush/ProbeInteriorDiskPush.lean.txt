import I4UStage1R24
import I4SInteriorPush
import I5XCollarInteriorPush

/-!
# Pushing Frontier-Only Disks into `B ∩ interiorStratum U` (`I4UInteriorDiskPush`)

Proves UNCONDITIONALLY (zero open hypotheses, standard axioms only):
`frontier_disk_push_into_interiorStratum`: ANY continuous frontier-only 2-disk
`f : C(UnitDisk, Y)` staying inside an open band `B` (possibly touching `V_bottom ∪ V_top`)
can be replaced by a frontier-only 2-disk `f' : C(UnitDisk, Y)` staying strictly inside
`B ∩ interiorStratum U` while representing the EXACT SAME relative homology class in
`H₂(Y, ∂⁻_n Y; ℤ)`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical unitInterval

namespace Poincare4D.H1.Handle.I4U
open Poincare4D.H1 Poincare4D.H1.Handle I4C I4S I5X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private lemma height_mem_interiorStratum_iff (w : W U) :
    w ∈ interiorStratum U ↔ 0 < (w.val.2 : ℝ) ∧ (w.val.2 : ℝ) < 1 := by
  constructor
  · intro hw
    refine ⟨lt_of_le_of_ne w.val.2.property.1 ?_, lt_of_le_of_ne w.val.2.property.2 ?_⟩
    · intro he; exact hw (Or.inl ⟨w.val.1, Subtype.ext (Prod.ext rfl (Subtype.ext he.symm).symm)⟩)
    · intro he
      have ht : w.val.2 = 1 := Subtype.ext he
      have hu := w.property.resolve_left (fun h => lt_irrefl _ (ht ▸ h))
      exact hw (Or.inr ⟨⟨w.val.1, hu⟩, Subtype.ext (Prod.ext rfl ht.symm)⟩)
  · rintro ⟨hl, hh⟩ (⟨p, rfl⟩ | ⟨u, rfl⟩)
    · exact lt_irrefl 0 hl
    · exact lt_irrefl 1 hh

private def bufU (s : ℝ) : ℝ := min |s| (1 / 2 : ℝ)
private lemma bufU_nonneg (s : ℝ) : 0 ≤ bufU s := le_min (abs_nonneg _) (by norm_num)
private lemma bufU_le (s : ℝ) : bufU s ≤ 1 / 2 := min_le_right _ _
private lemma bufU_pos {s : ℝ} (hs : 0 < s) : 0 < bufU s := lt_min (abs_pos.mpr hs.ne') (by norm_num)

private def pushW (z : ℝ × W U) : W U :=
  ⟨(z.2.val.1, ⟨max (bufU z.1) (min (1 - bufU z.1) (z.2.val.2 : ℝ)),
    ⟨(bufU_nonneg z.1).trans (le_max_left _ _),
      max_le (by linarith [bufU_le z.1]) ((min_le_right _ _).trans z.2.val.2.property.2)⟩⟩),
    z.2.property.imp_left fun ht => by
      change max (bufU z.1) (min (1 - bufU z.1) (z.2.val.2 : ℝ)) < 1
      exact max_lt (by linarith [bufU_le z.1]) ((min_le_right _ _).trans_lt ht)⟩

private lemma pushW_fixed (s : ℝ) (w : W U)
    (hl : bufU s ≤ (w.val.2 : ℝ)) (hh : (w.val.2 : ℝ) ≤ 1 - bufU s) :
    pushW (s, w) = w := by
  refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
  change max (bufU s) (min (1 - bufU s) (w.val.2 : ℝ)) = w.val.2
  rw [min_eq_right hh, max_eq_right hl]

private lemma pushW_zero (w : W U) : pushW (0, w) = w :=
  pushW_fixed 0 w (by simpa [bufU] using w.val.2.property.1) (by simpa [bufU] using w.val.2.property.2)

private lemma pushW_interior {s : ℝ} (hs : 0 < s) (w : W U) :
    pushW (s, w) ∈ interiorStratum U := by
  apply (height_mem_interiorStratum_iff _).mpr
  change 0 < max (bufU s) (min (1 - bufU s) (w.val.2 : ℝ)) ∧
    max (bufU s) (min (1 - bufU s) (w.val.2 : ℝ)) < 1
  exact ⟨(bufU_pos hs).trans_le (le_max_left _ _),
    max_lt (by linarith [bufU_le s]) ((min_le_left _ _).trans_lt (by linarith [bufU_pos hs]))⟩

private lemma continuous_pushW : Continuous (pushW : ℝ × W U → W U) := by
  have hb : Continuous bufU := continuous_abs.min continuous_const
  have hh : Continuous (fun w : W U => (w.val.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
    (((hb.comp continuous_fst).max ((continuous_const.sub (hb.comp continuous_fst)).min
      (hh.comp continuous_snd))).subtype_mk _)).subtype_mk _

/-- Any frontier-only 2-disk `f : C(UnitDisk, Y)` in an open set `B` can be pushed off
`V_bottom ∪ V_top` into `B ∩ interiorStratum U` while staying in `Y`, keeping its boundary in
`frontier Y`, and representing the EXACT SAME class in `H₂(Y, ∂⁻_n Y; ℤ)`. -/
theorem frontier_disk_push_into_interiorStratum (R : OriginalRealization U) (n : ℕ)
    {Y B : Set (W U)} (NY : NeatFrontier U Y) (hK : IsCompact (compactCompl Y)) (hB : IsOpen B)
    (f : C(UnitDisk, Y)) (hfB : ∀ z, (f z).val ∈ B)
    (hfF : ∀ z : UnitDisk, z.val ∈ sphere (0 : Disk 2) 1 → (f z).val ∈ frontier Y)
    (c : integralRelativeHomology 2 unitDiskBoundary) :
    ∃ (f' : C(UnitDisk, Y))
      (hfF' : ∀ z : UnitDisk, z.val ∈ sphere (0 : Disk 2) 1 → (f' z).val ∈ frontier Y),
      (∀ z, (f' z).val ∈ B ∩ interiorStratum U) ∧
      integralRelativeHomologyMap 2 f'
          (show MapsTo f' unitDiskBoundary (minusBoundary n Y) from fun z hz => Or.inl (hfF' z hz)) c =
        integralRelativeHomologyMap 2 f
          (show MapsTo f unitDiskBoundary (minusBoundary n Y) from fun z hz => Or.inl (hfF z hz)) c := by
  classical
  have hY : IsClosed Y := neat_isClosed NY
  -- Step 1: Push boundary circle `f|_{S¹}` into `frontier Y ∩ B ∩ interiorStratum U`
  let fBdry : C(CollarSphere, frontier Y) := collarDiskBoundary f hfF
  obtain ⟨gBdry, Hbdry, hHB, hgI⟩ :=
    I5X.frontier_push_compact_in_band NY hB fBdry (fun q => hfB (sphereIntoDisk q))
  have hgB (q : CollarSphere) : (gBdry q).val ∈ B := by
    have h1 := hHB (1, q); rwa [Hbdry.apply_one q] at h1
  -- Step 2: Paste `Hbdry.symm` onto `f` inside `Y ∩ B`
  let YB : Set (W U) := Y ∩ B
  let f₀ : C(UnitDisk, YB) :=
    ⟨fun z => ⟨(f z).val, (f z).property, hfB z⟩,
      (continuous_subtype_val.comp f.continuous).subtype_mk _⟩
  let g₀ : C(CollarSphere, YB) :=
    ⟨fun q => ⟨(gBdry q).val, hY.frontier_subset (gBdry q).property, hgB q⟩,
      (continuous_subtype_val.comp gBdry.continuous).subtype_mk _⟩
  let H₀ : (f₀.comp sphereIntoDisk).Homotopy g₀ :=
    { toFun := fun p => ⟨(Hbdry p).val, hY.frontier_subset (Hbdry p).property, hHB p⟩
      continuous_toFun := (continuous_subtype_val.comp Hbdry.continuous).subtype_mk _
      map_zero_left := fun q => Subtype.ext (by
        change (Hbdry (0, q)).val = (f (sphereIntoDisk q)).val; rw [Hbdry.apply_zero q]; rfl)
      map_one_left := fun q => Subtype.ext (by
        change (Hbdry (1, q)).val = (gBdry q).val; rw [Hbdry.apply_one q]) }
  let q₀ : CollarSphere := collarCircleToSphere (collarTurn 0)
  obtain ⟨f₁, hf₁S⟩ := fill_collar_sphere_of_homotopy (H₀.symm.trans (diskBoundaryContraction f₀ q₀))
  -- Step 3: Push `f₁` inward along `NY.ρ` on `ball 0 1`, fixing `S¹` pointwise
  let K₁ : Set (W U) := range (fun z : UnitDisk => (f₁ z).val)
  have hK₁_comp : IsCompact K₁ := isCompact_range (continuous_subtype_val.comp f₁.continuous)
  let L : Set (W U) := K₁ ∩ {w | NY.ρ w = NY.c}
  have hL_comp : IsCompact L := hK₁_comp.inter_right (isClosed_eq NY.smooth.continuous continuous_const)
  have hK₁_B : K₁ ⊆ B := by rintro _ ⟨z, rfl⟩; exact (f₁ z).property.2
  have hK₁_Y : K₁ ⊆ Y := by rintro _ ⟨z, rfl⟩; exact (f₁ z).property.1
  obtain ⟨V, ε, F, hV, hLV, hε, hFs, hF0, hFρ, hFO⟩ :=
    DGP.compact_native_level_window NY hL_comp inter_subset_right hB (inter_subset_left.trans hK₁_B)
  have hK₁ρ (w : W U) (hw : w ∈ K₁) : NY.c ≤ NY.ρ w := by
    have := hK₁_Y hw; rwa [NY.eq] at this
  have hδ : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∀ w ∈ K₁, NY.ρ w ≤ NY.c + δ → w ∈ V := by
    by_cases hn : (K₁ \ V).Nonempty
    · obtain ⟨p, hp, hmin⟩ := (hK₁_comp.diff hV).exists_isMinOn hn NY.smooth.continuous.continuousOn
      have hpρ : NY.c < NY.ρ p := lt_of_le_of_ne (hK₁ρ p hp.1)
        fun he => hp.2 (hLV ⟨hp.1, he.symm⟩)
      let δ := min (ε / 2) ((NY.ρ p - NY.c) / 2)
      refine ⟨δ, lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by linarith),
        fun w hw hwρ => by
          by_contra hwV
          have h1 : NY.ρ p ≤ NY.ρ w := hmin ⟨hw, hwV⟩
          have h2 : δ ≤ (NY.ρ p - NY.c) / 2 := min_le_right _ _
          linarith⟩
    · refine ⟨ε / 2, by linarith, by linarith, fun w hw _ => by
        by_contra hwV; exact hn ⟨w, hw, hwV⟩⟩
  obtain ⟨δ, hδ0, hδε, hWV⟩ := hδ
  let margin (z : UnitDisk) : ℝ := δ * (1 - ‖z.val‖)
  have hmargin_cont : Continuous margin :=
    continuous_const.mul (continuous_const.sub (continuous_norm.comp continuous_subtype_val))
  have hmargin_nn (z : UnitDisk) : 0 ≤ margin z :=
    mul_nonneg hδ0.le (sub_nonneg.mpr (mem_closedBall_zero_iff.mp z.property))
  have hmargin_le (z : UnitDisk) : margin z ≤ δ := by
    have h0 : 0 ≤ ‖z.val‖ := norm_nonneg _; dsimp only [margin]; nlinarith
  let f₂_fun (z : UnitDisk) : W U :=
    if NY.ρ (f₁ z).val ≤ NY.c + margin z then
      F ((f₁ z).val, NY.c + margin z - NY.ρ (f₁ z).val)
    else (f₁ z).val
  have hf₂_cont : Continuous f₂_fun := by
    let D1 : Set UnitDisk := {z | NY.ρ (f₁ z).val ≤ NY.c + margin z}
    let D2 : Set UnitDisk := {z | NY.c + margin z ≤ NY.ρ (f₁ z).val}
    have hρc : Continuous (fun z : UnitDisk => NY.ρ (f₁ z).val) :=
      NY.smooth.continuous.comp (continuous_subtype_val.comp f₁.continuous)
    refine continuousOn_univ.mp ((eq_univ_of_forall fun z =>
        le_total (NY.ρ (f₁ z).val) (NY.c + margin z) : D1 ∪ D2 = univ) ▸
      ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le hρc (continuous_const.add hmargin_cont))
        (isClosed_le (continuous_const.add hmargin_cont) hρc))
    · refine (hFs.continuousOn.comp ((continuous_subtype_val.comp f₁.continuous).prodMk
        ((continuous_const.add hmargin_cont).sub hρc)).continuousOn fun z hz => ?_).congr
        fun z hz => ite_eq_left hz
      have hge := hK₁ρ (f₁ z).val (mem_range_self z)
      have hz' : NY.ρ (f₁ z).val ≤ NY.c + margin z := hz
      have hle : NY.ρ (f₁ z).val ≤ NY.c + δ := le_trans hz' (by linarith [hmargin_le z])
      exact ⟨hWV _ (mem_range_self z) hle,
        show -ε < NY.c + margin z - NY.ρ (f₁ z).val by linarith [hmargin_le z, hmargin_nn z],
        show NY.c + margin z - NY.ρ (f₁ z).val < ε by linarith [hmargin_le z]⟩
    · refine (continuous_subtype_val.comp f₁.continuous).continuousOn.congr fun z hz => ?_
      dsimp only [f₂_fun]; split_ifs with hle
      · have hzero : NY.c + margin z - NY.ρ (f₁ z).val = 0 := by linarith [show NY.c + margin z ≤ NY.ρ (f₁ z).val from hz]
        rw [hzero]
        exact hF0 _ (hWV _ (mem_range_self z) (le_trans hle (by linarith [hmargin_le z])))
      · rfl
  have hf₂_B (z : UnitDisk) : f₂_fun z ∈ B := by
    dsimp only [f₂_fun]; split_ifs with hle
    · have hge := hK₁ρ (f₁ z).val (mem_range_self z)
      exact hFO ⟨hWV _ (mem_range_self z) (le_trans hle (by linarith [hmargin_le z])),
        by linarith [hmargin_le z, hmargin_nn z], by linarith [hmargin_le z]⟩
    · exact (f₁ z).property.2
  have hf₂_Y (z : UnitDisk) : f₂_fun z ∈ Y := by
    rw [NY.eq]; change NY.c ≤ NY.ρ (f₂_fun z)
    dsimp only [f₂_fun]; split_ifs with hle
    · have hge := hK₁ρ (f₁ z).val (mem_range_self z)
      have hV' := hWV _ (mem_range_self z) (le_trans hle (by linarith [hmargin_le z]))
      rw [hFρ _ hV' _ ⟨by linarith [hmargin_le z, hmargin_nn z], by linarith [hmargin_le z]⟩]
      linarith [hmargin_nn z]
    · exact hK₁ρ _ (mem_range_self z)
  have hf₂_bdry (q : CollarSphere) : f₂_fun (sphereIntoDisk q) = (gBdry q).val := by
    have hnorm : ‖(sphereIntoDisk q).val‖ = 1 := mem_sphere_zero_iff_norm.mp q.property
    have hm0 : margin (sphereIntoDisk q) = 0 := by simp [margin, hnorm]
    have hfg : (f₁ (sphereIntoDisk q)).val = (gBdry q).val := congrArg Subtype.val (hf₁S q)
    have hρc : NY.ρ (f₁ (sphereIntoDisk q)).val = NY.c := by
      rw [hfg]; exact (neat_frontier_eq NY).subset (gBdry q).property
    dsimp only [f₂_fun]; rw [hm0, add_zero, hρc, ite_eq_left (le_rfl : NY.c ≤ NY.c), sub_self]
    rw [hF0 _ (hLV ⟨mem_range_self _, hρc⟩), hfg]
  have hf₂_intY (z : UnitDisk) (hz : z.val ∉ sphere (0 : Disk 2) 1) : f₂_fun z ∈ interior Y := by
    rw [neat_interior_eq NY]
    change NY.c < NY.ρ (f₂_fun z)
    have hlt : ‖z.val‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.property)
      fun h => hz (mem_sphere_zero_iff_norm.mpr h)
    have hm_pos : 0 < margin z := mul_pos hδ0 (sub_pos.mpr hlt)
    dsimp only [f₂_fun]; split_ifs with hle
    · have hge := hK₁ρ (f₁ z).val (mem_range_self z)
      have hV' := hWV _ (mem_range_self z) (le_trans hle (by linarith [hmargin_le z]))
      rw [hFρ _ hV' _ ⟨by linarith [hmargin_le z, hmargin_nn z], by linarith [hmargin_le z]⟩]
      linarith
    · linarith [not_le.mp hle]
  -- Step 4: Vertical `pushW (s, ·)` for small `s > 0` fixing `S¹` and pushing all of `UnitDisk` into `Y ∩ B ∩ interiorStratum U`
  have hcompD : CompactSpace UnitDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have hbuf_c : Continuous bufU := continuous_abs.min continuous_const
  have hh_c : Continuous (fun w : W U => (w.val.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  let Ω : Set (ℝ × UnitDisk) :=
    {p | pushW (p.1, f₂_fun p.2) ∈ B ∧
      (pushW (p.1, f₂_fun p.2) ∈ interior Y ∨
        (bufU p.1 < ((f₂_fun p.2).val.2 : ℝ) ∧ ((f₂_fun p.2).val.2 : ℝ) < 1 - bufU p.1))}
  have hΩ_open : IsOpen Ω :=
    (hB.preimage (continuous_pushW.comp (continuous_fst.prodMk (hf₂_cont.comp continuous_snd)))).inter
      ((isOpen_interior.preimage (continuous_pushW.comp (continuous_fst.prodMk (hf₂_cont.comp continuous_snd)))).union
        ((isOpen_lt (hbuf_c.comp continuous_fst) (hh_c.comp (hf₂_cont.comp continuous_snd))).inter
          (isOpen_lt (hh_c.comp (hf₂_cont.comp continuous_snd)) (continuous_const.sub (hbuf_c.comp continuous_fst)))))
  have hΩ_zero : ({0} : Set ℝ) ×ˢ (univ : Set UnitDisk) ⊆ Ω := by
    rintro ⟨s, z⟩ ⟨hs, _⟩; change s = 0 at hs; subst s
    refine ⟨by simpa only [pushW_zero] using hf₂_B z, ?_⟩
    by_cases hzs : z.val ∈ sphere (0 : Disk 2) 1
    · right
      have hq : f₂_fun z = (gBdry ⟨z.val, hzs⟩).val := hf₂_bdry ⟨z.val, hzs⟩
      simpa [bufU, hq] using (height_mem_interiorStratum_iff _).mp (hgI ⟨z.val, hzs⟩)
    · left; simpa only [pushW_zero] using hf₂_intY z hzs
  obtain ⟨D₁, E₁, hD₁, _, h0D₁, hE₁, hDE₁⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hΩ_open hΩ_zero
  let Ω₂ : Set (ℝ × CollarSphere) :=
    {p | bufU p.1 < ((gBdry p.2).val.val.2 : ℝ) ∧ ((gBdry p.2).val.val.2 : ℝ) < 1 - bufU p.1}
  have hΩ₂_open : IsOpen Ω₂ :=
    (isOpen_lt (hbuf_c.comp continuous_fst) (hh_c.comp (continuous_subtype_val.comp (gBdry.continuous.comp continuous_snd)))).inter
      (isOpen_lt (hh_c.comp (continuous_subtype_val.comp (gBdry.continuous.comp continuous_snd)))
        (continuous_const.sub (hbuf_c.comp continuous_fst)))
  have hΩ₂_zero : ({0} : Set ℝ) ×ˢ (univ : Set CollarSphere) ⊆ Ω₂ := by
    rintro ⟨s, q⟩ ⟨hs, _⟩; change s = 0 at hs; subst s
    change bufU 0 < ((gBdry q).val.val.2 : ℝ) ∧ ((gBdry q).val.val.2 : ℝ) < 1 - bufU 0
    simpa [bufU] using (height_mem_interiorStratum_iff _).mp (hgI q)
  obtain ⟨D₂, E₂, hD₂, _, h0D₂, hE₂, hDE₂⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hΩ₂_open hΩ₂_zero
  obtain ⟨η, hη0, hηsub⟩ := Metric.isOpen_iff.mp (hD₁.inter hD₂) 0 ⟨h0D₁ rfl, h0D₂ rfl⟩
  let s₀ : ℝ := η / 2
  have hs₀_pos : 0 < s₀ := half_pos hη0
  have hs₀_mem : s₀ ∈ D₁ ∩ D₂ := hηsub (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]; dsimp only [s₀]; linarith)
  have hf'_mem (z : UnitDisk) : pushW (s₀, f₂_fun z) ∈ Y ∧ pushW (s₀, f₂_fun z) ∈ B := by
    have hz : (s₀, z) ∈ Ω := hDE₁ (show (s₀, z) ∈ D₁ ×ˢ E₁ from ⟨hs₀_mem.1, hE₁ (mem_univ z)⟩)
    refine ⟨?_, hz.1⟩
    rcases hz.2 with hi | ⟨hl, hh⟩
    · exact interior_subset hi
    · rw [pushW_fixed s₀ _ hl.le hh.le]; exact hf₂_Y z
  let f' : C(UnitDisk, Y) :=
    ⟨fun z => ⟨pushW (s₀, f₂_fun z), (hf'_mem z).1⟩,
      (continuous_pushW.comp (continuous_const.prodMk hf₂_cont)).subtype_mk _⟩
  have hf'_bdry (z : UnitDisk) (hz : z.val ∈ sphere (0 : Disk 2) 1) :
      (f' z).val = (gBdry ⟨z.val, hz⟩).val := by
    let q : CollarSphere := ⟨z.val, hz⟩
    have hq : (s₀, q) ∈ Ω₂ := hDE₂ (show (s₀, q) ∈ D₂ ×ˢ E₂ from ⟨hs₀_mem.2, hE₂ (mem_univ q)⟩)
    have hf2q : f₂_fun z = (gBdry q).val := hf₂_bdry q
    change pushW (s₀, f₂_fun z) = (gBdry q).val
    rw [hf2q]; exact pushW_fixed s₀ _ hq.1.le hq.2.le
  have hfF' : ∀ z : UnitDisk, z.val ∈ sphere (0 : Disk 2) 1 → (f' z).val ∈ frontier Y :=
    fun z hz => by rw [hf'_bdry z hz]; exact (gBdry ⟨z.val, hz⟩).property
  refine ⟨f', hfF', fun z => ⟨(hf'_mem z).2, pushW_interior hs₀_pos _⟩, ?_⟩
  let iFMB : C(frontier Y, minusBoundary n Y) :=
    ⟨fun w => ⟨⟨w.val, hY.frontier_subset w.property⟩, Or.inl w.property⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  have hhom : (singularPairRestriction f' (fun z hz => Or.inl (hfF' z hz))).Homotopic
      (singularPairRestriction f (fun z hz => Or.inl (hfF z hz))) :=
    ⟨{ toFun := fun p => iFMB (Hbdry.symm (p.1, ⟨p.2.val.val, p.2.property⟩))
       continuous_toFun := iFMB.continuous.comp (Hbdry.symm.continuous.comp
         (continuous_fst.prodMk ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)))
       map_zero_left := fun z => Subtype.ext (Subtype.ext (by
         change (Hbdry.symm (0, ⟨z.val.val, z.property⟩)).val = (f' z.val).val
         rw [Hbdry.symm.apply_zero, hf'_bdry z.val z.property]))
       map_one_left := fun z => Subtype.ext (Subtype.ext (by
         change (Hbdry.symm (1, ⟨z.val.val, z.property⟩)).val = (f z.val).val
         rw [Hbdry.symm.apply_one]; rfl)) }⟩
  exact relative_class_eq_of_attaching_homotopy R n NY hK f' f _ _ hhom c

end Poincare4D.H1.Handle.I4U
