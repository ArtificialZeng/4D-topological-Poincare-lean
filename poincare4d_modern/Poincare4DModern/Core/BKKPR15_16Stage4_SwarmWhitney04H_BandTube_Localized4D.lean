import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04H_BandTube_WholeFamily4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04H_BandTube_Restore4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04H_ThinF_TwistedCharts4D
import Poincare4DModern.Core.BKKPR15_16Stage4PreparedReduction4D

/-!
# Swarm Whitney 04H BandTube (Part 3) — Band-Localized Whitney Tubing Inside `{‖u‖ < bandStart k}`

Completes Ingredient B of Frontier #2 (`P1AWhitneyCompletionHyp_v4_canon`), upgrading `04G`'s
smooth twisted outer collars (`SwarmW04HBandWholeFamily` / `SwarmW04HBandCollarSetup`) into
band-localized Whitney discs `Wd k : CInfFramedDisc (B.b_W k)` strictly modified inside
`{‖u‖ < bandStart k}` (`bandStart k = 15 / 32 < 1 / 2`), preserving `inner_match` and **ALL 7**
`band_*` / `*_core_clear` invariants of `SwarmW09Stage3Package` (`09A:1521–1540`) verbatim!

## Architecture

1. **Section 1 (Band-Localized Double-Point Push `swarmW04H_exists_dpAvoid_band`)**:
   Band-localized version of Module `04E8`'s `swarmW04E_dp_step` / `swarmW04E_exists_dpAvoid`:
   pushes every bad double point strictly inside `{‖u‖ < r_in}`, avoiding any closed obstacle
   `C_avoid` missed by `D₀.core` on `{‖u‖ < r_in}` and fixing `D.core` verbatim on `{r_in ≤ ‖u‖}`.
2. **Section 2 (Obstacle-Avoiding Tube Data `swarmW04H_exists_tubeData_avoid`)**:
   Version of Module `04E5`'s `swarmW04E_exists_tubeData` whose dual push-offs `T.g p` are thinned
   against a caller-supplied compact set `C_extra` missed by all `(A.G l).core` (used with all
   nearby `collarExt m '' swarmW04HBandCollarCompact` AND all tightened strip boxes).
3. **Section 3 (Box-Avoiding & Band-Localized Tubing Chain `swarmW04H_tube_chain_band`)**:
   Version of Module `04E3`'s `swarmW04E_tube_chain` that replaces each guiding disc `A.F (T.i p)`
   with the embedded box-avoiding mini-disc `F_sub` from `swarmW04H_exists_miniDisc_avoid_boxes`
   (`Restore4D`), keeping every tube `Tu p` disjoint from all `B.collarExt m '' swarmW04HBandCollarCompact`
   and fixing `D.core` verbatim on `{13 / 32 ≤ ‖u‖ ≤ 1}`.
4. **Section 4 (Per-Pair Band-Localized Whitney Disc `swarmW04H_bandLocalized_pair`)**:
   Chains Sections 1–3 with `swarmW04H_restore_band_framing` (`r_in = 13 / 32`, `r_band = 15 / 32`,
   `Z_obs = stage3WhitneyObstacle P A.F`) and `swarmW04CReobstacle`, yielding
   `Wd : CInfFramedDisc (B.b_W k)` matching `(B.D₀ k).framing` verbatim on `{15 / 32 ≤ ‖p.1‖ ≤ 1}`.
5. **Section 5 (Global Assembly & Master Exports)**:
   - `swarmW04H_bandLocalized_of_setup`: given any `B : SwarmW04HBandCollarSetup F`, produces
     `Wd`, `bandStart := fun _ => 15 / 32`, all 5 Stage-3 Whitney disc properties (`small`, `lf`,
     `bij`, `dp_open`, `dp_fin`), and all 9 `inner_match` / `*_core_clear` / `band_*` invariants.
   - **`swarmW04H_bandLocalized_whitneyFamily`**: unconditional master export discharging all
     Stage-3 Whitney properties and all `inner_match` / `band_*` fields of `SwarmW09Stage3Package`
     for every `(η_fill, P, A)`.
   - `swarmW04H_bandLocalized_stage3_with_thinF`: one-shot zero-transport assembly combining
     AGY #30 (`04H_BandTube`) and AGY #29 (`04H_ThinF`) into an unconditional
     `S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)` with `pushTubes`, `charts`,
     all 7 smooth `collarExt` fields, and all `inner_match` / `*_core_clear` / `band_*` fields!

All results are unconditional (`[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Band-Localized Double-Point Push (`04E8` inside `{‖u‖ < r_in}`) -/

section BandDPAvoid

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}

set_option maxHeartbeats 1600000 in
/-- One bad-double-point push strictly supported inside `{‖u‖ < r_in}` and avoiding a closed set
`C_avoid` missed by `D.core` on `{‖u‖ < r_in}`. -/
private theorem swarmW04H_dp_step_band {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ) {b₀ : FramedDiskBoundary M K}
    (D : CInfFramedDisc b₀) (hD : SwarmW04EDiscGP0 A D)
    (hbd : Disjoint (Set.range D.framing) (⋃ l, Set.range (P.boundary l).map))
    {r_in : ℝ} (hr_in_lt : r_in < 1)
    {C_avoid : Set M} (hC_closed : IsClosed C_avoid)
    (hD_avoid : ∀ z : ClosedD2, ‖(z : Euc 2)‖ < r_in → D.core z ∉ C_avoid)
    {zz : ClosedD2 × ClosedD2} (hzz : zz ∈ swarmW04EBad A D)
    (hz₂_in : ‖(zz.2 : Euc 2)‖ < r_in) :
    ∃ D' : CInfFramedDisc b₀, SwarmW04EDiscGP0 A D' ∧
      Set.range D'.framing ⊆ Set.range D.framing ∧
      swarmW04EBad A D' ⊆ swarmW04EBad A D ∧ zz ∉ swarmW04EBad A D' ∧
      (∀ z : ClosedD2, r_in ≤ ‖(z : Euc 2)‖ → D'.core z = D.core z) ∧
      (∀ z : ClosedD2, ‖(z : Euc 2)‖ < r_in → D'.core z ∉ C_avoid) := by
  classical
  have hcD2 : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨hne₀, heq₀, hbad₀⟩ := hzz
  set z₂ : ClosedD2 := zz.2 with hz₂_def
  have hz₂n : ‖(z₂ : Euc 2)‖ < r_in := hz₂_in
  have hz₂_lt1 : ‖(z₂ : Euc 2)‖ < 1 := lt_trans hz₂n hr_in_lt
  set ZFG : Set M := (⋃ i, Set.range (A.F i).core) ∪ ⋃ i, Set.range (A.G i).core with hZFG_def
  have hZFG : IsClosed ZFG := swarmW04E_isClosed_ZFG A
  set R₀ : Set M := Set.range D.framing with hR₀_def
  have hR₀c : IsCompact R₀ := swarmW04E_isCompact_range_disc D
  set I : Set ι := {l | ((Set.range (A.F l).framing ∪ Set.range (A.G l).framing) ∩ R₀).Nonempty}
    with hI_def
  have hIfin : I.Finite := A.FG_lf.finite_nonempty_inter_compact hR₀c
  have hIdx : ∀ (l : ι) (m : M), m ∈ R₀ →
      m ∈ Set.range (A.F l).framing ∪ Set.range (A.G l).framing → l ∈ I :=
    fun l m hm hl => ⟨m, hl, hm⟩
  have hFcoreI : ∀ (l : ι) (w : ClosedD2), (A.F l).core w ∈ R₀ → l ∈ I := fun l w h =>
    hIdx l _ h (Or.inl ((A.F l).range_core_subset ⟨w, rfl⟩))
  have hGcoreI : ∀ (l : ι) (u : SphereS2), (A.G l).core u ∈ R₀ → l ∈ I := fun l u h =>
    hIdx l _ h (Or.inr ((A.G l).range_core_subset ⟨u, rfl⟩))
  have hcoreR : ∀ z : ClosedD2, D.core z ∈ R₀ := fun z => D.range_core_subset ⟨z, rfl⟩
  set Sp : Set ClosedD2 :=
    (Prod.fst '' {ww : ClosedD2 × ClosedD2 | ww.1 ≠ ww.2 ∧ D.core ww.1 = D.core ww.2}) ∪
      {z | D.core z ∈ ZFG} with hSp_def
  have hHit : {z : ClosedD2 | D.core z ∈ ZFG}.Finite := by
    refine ((hD.hitF_fin.image Prod.fst).union (hIfin.biUnion fun l _ =>
      (hD.hitG_fin l).image Prod.fst)).subset ?_
    intro z hz
    rcases hz with hz | hz
    · obtain ⟨l, w, hw⟩ := mem_iUnion.mp hz
      exact Or.inl ⟨(z, l, w), hw.symm, rfl⟩
    · obtain ⟨l, u, hu⟩ := mem_iUnion.mp hz
      exact Or.inr (mem_iUnion₂.mpr ⟨l, hGcoreI l u (hu ▸ hcoreR z), ⟨(z, u), hu.symm, rfl⟩⟩)
  have hSpfin : Sp.Finite := (hD.dp_fin.image Prod.fst).union hHit
  set Sp' : Set (Euc 2) := (fun z : ClosedD2 => (z : Euc 2)) '' (Sp \ {z₂}) with hSp'_def
  have hSp'c : IsClosed Sp' := ((hSpfin.subset Set.sdiff_subset).image _).isClosed
  have hz₂Sp' : (z₂ : Euc 2) ∉ Sp' := by
    rintro ⟨z, ⟨-, hz⟩, hzz⟩; exact hz (Subtype.ext hzz)
  obtain ⟨r₁, hr₁, hr₁sub⟩ := Metric.isOpen_iff.mp hSp'c.isOpen_compl _ hz₂Sp'
  obtain ⟨δi, hδi, εi, hεi, hinj⟩ := disc_uniform_local_inj D hD.bij
  -- Shrink `r` strictly inside `{‖u‖ < r_in}`!
  set r : ℝ := min (r₁ / 2) (min (δi / 2) ((r_in - ‖(z₂ : Euc 2)‖) / 2)) with hr_def
  have hr : 0 < r := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hr_r₁ : r < r₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr_δ : r ≤ δi / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_rin : r ≤ (r_in - ‖(z₂ : Euc 2)‖) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hiso : ∀ z : ClosedD2, ‖(z : Euc 2) - z₂‖ ≤ r → z ∈ Sp → z = z₂ := by
    intro z hz hzS; by_contra hne
    refine hr₁sub (mem_ball.mpr ?_) ⟨z, ⟨hzS, hne⟩, rfl⟩
    rw [dist_eq_norm]; linarith
  have hin_rin : ∀ z : ClosedD2, ‖(z : Euc 2) - z₂‖ ≤ r → ‖(z : Euc 2)‖ < r_in := fun z hz => by
    have h := norm_sub_norm_le (z : Euc 2) (z₂ : Euc 2); linarith
  have hint : ∀ z : ClosedD2, ‖(z : Euc 2) - z₂‖ ≤ r → (z : Euc 2) ∈ OpenD2 := fun z hz =>
    mem_ball_zero_iff.mpr (lt_trans (hin_rin z hz) hr_in_lt)
  set Ann : Set ClosedD2 := {u | r / 2 ≤ ‖(u : Euc 2) - z₂‖ ∧ ‖(u : Euc 2) - z₂‖ ≤ 3 / 4 * r}
  set Sup : Set ClosedD2 := {u | ‖(u : Euc 2) - z₂‖ ≤ 3 / 4 * r}
  set Out : Set ClosedD2 := {u | r ≤ ‖(u : Euc 2) - z₂‖}
  have hcn : Continuous fun u : ClosedD2 => ‖(u : Euc 2) - z₂‖ :=
    (continuous_subtype_val.sub continuous_const).norm
  have hAnnc : IsCompact Ann :=
    ((isClosed_le continuous_const hcn).inter (isClosed_le hcn continuous_const)).isCompact
  have hSupc : IsCompact Sup := (isClosed_le hcn continuous_const).isCompact
  have hOutc : IsCompact Out := (isClosed_le continuous_const hcn).isCompact
  set OutImg : Set M := D.core '' Out
  have hOutImgc : IsClosed OutImg := (hOutc.image D.core.continuous).isClosed
  set Bdy : Set M := D.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ = 1}
  have hBdyc : IsClosed Bdy :=
    ((isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact.image
      D.core.continuous).isClosed
  set CDP : Set M := swarmW04ECassonDP A I
  have hCDPfin : CDP.Finite := swarmW04E_cassonDP_finite A hIfin
  have hext0 : ∀ u : ClosedD2, D.extMap (euc2ProdToEuc4 ((u : Euc 2), 0)) = D.core u :=
    fun u => discCoreMap4D_eq_core D u
  have hEc : Continuous fun p : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 ((p.1 : Euc 2), p.2)) :=
    D.contMDiff_extMap.continuous.comp
      (swarmW04C_contDiff_euc2ProdToEuc4.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have : CompactSpace Ann := isCompact_iff_compactSpace.mp hAnnc
  have : CompactSpace Sup := isCompact_iff_compactSpace.mp hSupc
  obtain ⟨ε₁, hε₁, hε₁s⟩ := swarmW04E_c0_avoid (A := Ann)
    (F := fun p : Ann × Euc 2 => D.extMap (euc2ProdToEuc4 (((p.1 : ClosedD2) : Euc 2), p.2)))
    (hEc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    ((hZFG.union hOutImgc).union hCDPfin.isClosed) (by
      rintro ⟨a, ha1, ha2⟩
      change D.extMap (euc2ProdToEuc4 ((a : Euc 2), 0)) ∉ _
      rw [hext0]
      have hane : a ≠ z₂ := fun h => by rw [h, sub_self, norm_zero] at ha1; linarith
      have hla : ‖(a : Euc 2) - z₂‖ ≤ r := by linarith
      rintro ((h | h) | h)
      · exact hane (hiso a hla (Or.inr h))
      · obtain ⟨b, hb, hbe⟩ := h
        have hab : a ≠ b := fun h' => by rw [h'] at ha2; have := hb.out; linarith
        exact hane (hiso a hla (Or.inl ⟨(a, b), ⟨hab, hbe.symm⟩, rfl⟩))
      · obtain ⟨a', b', hab', -, -, ha', hb'⟩ := h
        exact hD.avoid_dp a a' b' hab' (ha'.trans hb'.symm) ha'.symm)
  obtain ⟨ε₂, hε₂, hε₂s⟩ := swarmW04E_c0_avoid (A := Sup)
    (F := fun p : Sup × Euc 2 => D.extMap (euc2ProdToEuc4 (((p.1 : ClosedD2) : Euc 2), p.2)))
    (hEc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (hBdyc.union hC_closed) (by
      rintro ⟨a, ha⟩ (⟨x, hx, hxe⟩ | hC)
      · change D.core x = D.extMap (euc2ProdToEuc4 ((a : Euc 2), 0)) at hxe
        have hai : (a : Euc 2) ∈ OpenD2 := hint a (by have := ha.out; linarith)
        have hxa : x ≠ a := fun h => by
          rw [h] at hx; rw [mem_ball_zero_iff] at hai; linarith [hx.out]
        rw [hext0] at hxe
        have := (hD.dp_open x a hxa hxe).1
        rw [mem_ball_zero_iff] at this; linarith [hx.out]
      · change D.extMap (euc2ProdToEuc4 ((a : Euc 2), 0)) ∈ C_avoid at hC
        rw [hext0] at hC
        exact hD_avoid a (hin_rin a (by have := ha.out; linarith)) hC)
  obtain ⟨Bψ, hBψ, hBψs⟩ := radialBump2D_fderiv_bounded (z₂ : Euc 2) hr
  set ψ : Euc 2 → ℝ := radialBump2D (z₂ : Euc 2) r with hψ_def
  have hψc : ContDiff ℝ ∞ ψ := radialBump2D_contDiff _ _
  set L : List ι := hIfin.toFinset.toList with hL_def
  set Ls : List (Euc 2 → M) := discCoreMap4D D :: L.flatMap fun l =>
    [discCoreMap4D (A.F l), swarmW04EGPlus (A.G l), swarmW04EGMinus (A.G l)] with hLs_def
  have hLs_sm : ∀ j : Fin Ls.length, ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (Ls.get j)
      ((fun _ : Fin Ls.length => (Set.univ : Set (Euc 2))) j) := fun j => by
    have hmem : Ls.get j ∈ Ls := List.get_mem _ _
    rcases List.mem_cons.mp hmem with h | h
    · rw [h]; exact (swarmW03_contMDiff_discCoreMap4D D).contMDiffOn
    · obtain ⟨l, -, hl⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with h' | h' | h' <;> rw [h']
      · exact (swarmW03_contMDiff_discCoreMap4D _).contMDiffOn
      · exact (swarmW04E_contMDiff_GPlus _).contMDiffOn
      · exact (swarmW04E_contMDiff_GMinus _).contMDiffOn
  have hLs_D : ∃ j : Fin Ls.length, Ls.get j = discCoreMap4D D :=
    List.mem_iff_get.mp (by rw [hLs_def]; exact List.mem_cons_self)
  have hLs_mem : ∀ l ∈ I, ∀ f ∈ [discCoreMap4D (A.F l), swarmW04EGPlus (A.G l),
      swarmW04EGMinus (A.G l)], ∃ j : Fin Ls.length, Ls.get j = f := fun l hl f hf =>
    List.mem_iff_get.mp (by
      rw [hLs_def]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨l, Finset.mem_toList.mpr (hIfin.mem_toFinset.mpr hl), hf⟩))
  set Z : Set M := D.core '' {z : ClosedD2 | D.core z ∈ ZFG} ∪ CDP
  have hZfin : Z.Finite := (hHit.image _).union hCDPfin
  set K₀ : Set (Euc 2) := Metric.closedBall (z₂ : Euc 2) (r / 2)
  have hK₀D : ∀ u ∈ K₀, u ∈ ClosedD2 := fun u hu => by
    have h1 := mem_closedBall_iff_norm.mp hu
    have h2 := norm_sub_norm_le u (z₂ : Euc 2)
    exact mem_closedBall_zero_iff.mpr (by linarith)
  have hFbij : ∀ u ∈ K₀, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (euc2ProdToEuc4 (u, 0))) ∘ D.extMap)
        (euc2ProdToEuc4 (u, 0))) := fun u hu =>
    hD.bij (⟨u, hK₀D u hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  set η : ℝ := min (min ε₁ ε₂) (min (εi / (Bψ + 1)) (1 / 4))
  have hη : 0 < η := lt_min (lt_min hε₁ hε₂) (lt_min (div_pos hεi (by linarith)) (by norm_num))
  obtain ⟨c, hc, htrc, havc⟩ := exists_small_normal_shift_transverse_and_avoiding
    D.contMDiff_extMap (isCompact_closedBall _ _) hFbij (V := fun _ => Set.univ)
    (surf := Ls.get) (fun _ => isOpen_univ) hLs_sm hZfin hη
  have hc1 : ‖c‖ < ε₁ := lt_of_lt_of_le hc ((min_le_left _ _).trans (min_le_left _ _))
  have hc2 : ‖c‖ < ε₂ := lt_of_lt_of_le hc ((min_le_left _ _).trans (min_le_right _ _))
  have hc3 : ‖c‖ < εi / (Bψ + 1) := lt_of_lt_of_le hc ((min_le_right _ _).trans (min_le_left _ _))
  have hc4 : ‖c‖ < 1 / 4 := lt_of_lt_of_le hc ((min_le_right _ _).trans (min_le_right _ _))
  set φ : Euc 2 → Euc 2 := fun u => ψ u • c with hφ_def
  have hφc : ContDiff ℝ ∞ φ := hψc.smul contDiff_const
  have hψb : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1 := fun u => radialBump2D_mem_Icc _ _ u
  have hφn : ∀ u, ‖φ u‖ ≤ ‖c‖ := fun u => by
    rw [hφ_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψb u).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hψb u).2
  have hφ_patch : ∀ u : Euc 2, ‖u - z₂‖ ≤ r / 2 → φ u = c := fun u hu => by
    rw [hφ_def]; dsimp only; rw [hψ_def, radialBump2D_one_of_le hr hu, one_smul]
  have hφ_out : ∀ u : Euc 2, 3 / 4 * r ≤ ‖u - z₂‖ → φ u = 0 := fun u hu => by
    rw [hφ_def]; dsimp only; rw [hψ_def, radialBump2D_zero_of_ge hr hu, zero_smul]
  set r₀ : ℝ := (r_in + ‖(z₂ : Euc 2)‖) / 2 with hr₀_def
  have hr₀p : 0 < r₀ := by
    have : 0 ≤ ‖(z₂ : Euc 2)‖ := norm_nonneg _; linarith only [hr₀_def, hz₂n, this]
  have hr₀_rin : r₀ < r_in := by linarith only [hr₀_def, hz₂n]
  have hr₀1 : r₀ < 1 := lt_trans hr₀_rin hr_in_lt
  have hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0 := fun u hu => hφ_out u (by
    have h := norm_sub_norm_le u (z₂ : Euc 2); linarith only [hr₀_def, hr_rin, hr, h, hu])
  have hφ_norm : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4 := fun u => (hφn u).trans hc4.le
  set D' := normalShearDisc D hr₀p hr₀1 φ hφc hφ_supp hφ_norm hD.bij
  have hcore' : ∀ u : ClosedD2, D'.core u = D.extMap (euc2ProdToEuc4 ((u : Euc 2), φ u)) :=
    fun u => normalShearDisc_core_eq D hr₀p hr₀1 φ hφc hφ_supp hφ_norm hD.bij u
  have hrange' : Set.range D'.framing ⊆ Set.range D.framing :=
    normalShearDisc_range_subset D hr₀p hr₀1 φ hφc hφ_supp hφ_norm hD.bij
  have hcoreR' : ∀ z : ClosedD2, D'.core z ∈ R₀ := fun z =>
    hrange' (D'.range_core_subset ⟨z, rfl⟩)
  have hcore_out : ∀ u : ClosedD2, 3 / 4 * r ≤ ‖(u : Euc 2) - z₂‖ → D'.core u = D.core u :=
    fun u hu => by rw [hcore', hφ_out _ hu, hext0]
  have hcore_patch : ∀ u : ClosedD2, ‖(u : Euc 2) - z₂‖ ≤ r / 2 →
      D'.core u = D.extMap (euc2ProdToEuc4 ((u : Euc 2), c)) := fun u hu => by
    rw [hcore', hφ_patch _ hu]
  have hφd : ∀ u : Euc 2, ‖fderiv ℝ φ u‖ ≤ Bψ * ‖c‖ := fun u => by
    have hd : HasFDerivAt φ ((fderiv ℝ ψ u).smulRight c) u :=
      ((hψc.differentiable (by simp)) u).hasFDerivAt.smul_const c
    rw [hd.fderiv, ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right (hBψs u) (norm_nonneg _)
  have hεc : (Bψ + 1) * ‖c‖ < εi := by
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < Bψ + 1)).mp hc3; linarith
  have hinj' : ∀ u₁ u₂ : ClosedD2, ‖(u₁ : Euc 2) - (u₂ : Euc 2)‖ < δi → u₁ ≠ u₂ →
      D'.core u₁ ≠ D'.core u₂ := fun u₁ u₂ hd hne => by
    rw [hcore', hcore']
    refine hinj φ hφc (fun u _ => lt_of_le_of_lt (hφn u) (by nlinarith [norm_nonneg c]))
      (fun u _ => lt_of_le_of_lt (hφd u) (by nlinarith [norm_nonneg c])) u₁ u₂ hd hne
  have hann : ∀ u : ClosedD2, r / 2 ≤ ‖(u : Euc 2) - z₂‖ → ‖(u : Euc 2) - z₂‖ ≤ 3 / 4 * r →
      D'.core u ∉ (ZFG ∪ OutImg) ∪ CDP := fun u h1 h2 => by
    rw [hcore']; exact hε₁s ⟨u, h1, h2⟩ (φ u) (lt_of_le_of_lt (hφn u) hc1)
  have hsupBC : ∀ u : ClosedD2, ‖(u : Euc 2) - z₂‖ ≤ 3 / 4 * r → D'.core u ∉ Bdy ∪ C_avoid :=
    fun u h => by rw [hcore']; exact hε₂s ⟨u, h⟩ (φ u) (lt_of_le_of_lt (hφn u) hc2)
  have hsupB : ∀ u : ClosedD2, ‖(u : Euc 2) - z₂‖ ≤ 3 / 4 * r → D'.core u ∉ Bdy :=
    fun u h hb => hsupBC u h (Or.inl hb)
  have hclass : ∀ u₁ u₂ : ClosedD2, u₁ ≠ u₂ → D'.core u₁ = D'.core u₂ →
      (3 / 4 * r ≤ ‖(u₁ : Euc 2) - z₂‖ ∧ 3 / 4 * r ≤ ‖(u₂ : Euc 2) - z₂‖) ∨
      (‖(u₁ : Euc 2) - z₂‖ ≤ r / 2 ∧ r ≤ ‖(u₂ : Euc 2) - z₂‖) ∨
      (‖(u₂ : Euc 2) - z₂‖ ≤ r / 2 ∧ r ≤ ‖(u₁ : Euc 2) - z₂‖) := by
    intro u₁ u₂ hne heq
    have hfar : δi ≤ ‖(u₁ : Euc 2) - (u₂ : Euc 2)‖ := by
      by_contra h; push Not at h; exact hinj' u₁ u₂ h hne heq
    have htri : ‖(u₁ : Euc 2) - (u₂ : Euc 2)‖ ≤ ‖(u₁ : Euc 2) - z₂‖ + ‖(u₂ : Euc 2) - z₂‖ := by
      simpa using norm_sub_le ((u₁ : Euc 2) - z₂) ((u₂ : Euc 2) - z₂)
    by_cases h1 : 3 / 4 * r ≤ ‖(u₁ : Euc 2) - z₂‖
    · by_cases h2 : 3 / 4 * r ≤ ‖(u₂ : Euc 2) - z₂‖
      · exact Or.inl ⟨h1, h2⟩
      · push Not at h2
        have hu1 : r ≤ ‖(u₁ : Euc 2) - z₂‖ := by linarith
        by_cases h3 : ‖(u₂ : Euc 2) - z₂‖ ≤ r / 2
        · exact Or.inr (Or.inr ⟨h3, hu1⟩)
        · push Not at h3; exfalso
          exact hann u₂ h3.le h2.le (Or.inl (Or.inr ⟨u₁, hu1, by rw [← heq, hcore_out u₁ h1]⟩))
    · push Not at h1
      have hu2 : r ≤ ‖(u₂ : Euc 2) - z₂‖ := by linarith
      by_cases h3 : ‖(u₁ : Euc 2) - z₂‖ ≤ r / 2
      · exact Or.inr (Or.inl ⟨h3, hu2⟩)
      · push Not at h3; exfalso
        exact hann u₁ h3.le h1.le (Or.inl (Or.inr ⟨u₂, hu2, by rw [heq, hcore_out u₂ (by linarith)]⟩))
  have hpatchZ : ∀ u : ClosedD2, ‖(u : Euc 2) - z₂‖ ≤ r / 2 → ∀ v : ClosedD2,
      D'.core u = D.core v → D.core v ∉ ZFG := fun u hu v huv hv => by
    rw [hcore_patch u hu] at huv
    exact havc u (mem_closedBall_iff_norm.mpr hu) (Or.inl ⟨v, hv, huv.symm⟩)
  set α : Euc 2 → M := fun u => D.extMap (euc2ProdToEuc4 (u, c))
  have hα_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α :=
    D.contMDiff_extMap.comp (swarmW04C_contDiff_euc2ProdToEuc4.comp
      (contDiff_id.prodMk contDiff_const)).contMDiff
  have hfinα : ∀ f : Euc 2 → M, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f →
      (∃ j : Fin Ls.length, Ls.get j = f) →
      {pq : Euc 2 × Euc 2 | pq.1 ∈ K₀ ∧ pq.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        α pq.1 = f pq.2}.Finite := by
    rintro f hf ⟨j, hj⟩
    refine finite_manifold_transverse_intersections (rfl : 2 + 2 = 4) (isCompact_closedBall _ _)
      isOpen_univ (Set.subset_univ _) hα_sm.contMDiffOn (isCompact_closedBall _ _) isOpen_univ
      (Set.subset_univ _) hf.contMDiffOn fun x hx y _ => ?_
    have := htrc j x hx y (Set.mem_univ _); rwa [hj] at this
  have htrα : ∀ f : Euc 2 → M, (∃ j : Fin Ls.length, Ls.get j = f) → ∀ x ∈ K₀, ∀ y : Euc 2,
      IsManifoldTransverseAt 4 α f x y := by
    rintro f ⟨j, hj⟩ x hx y; have := htrc j x hx y (Set.mem_univ _); rwa [hj] at this
  have hgerm_out : ∀ u : ClosedD2, 3 / 4 * r < ‖(u : Euc 2) - z₂‖ → (u : Euc 2) ∈ OpenD2 →
      discCoreMap4D D' =ᶠ[𝓝 (u : Euc 2)] discCoreMap4D D := fun u hu huo => by
    have hU : {v : Euc 2 | 3 / 4 * r < ‖v - z₂‖} ∩ OpenD2 ∈ 𝓝 (u : Euc 2) :=
      Filter.inter_mem ((isOpen_lt continuous_const
        (continuous_id.sub continuous_const).norm).mem_nhds hu) (Metric.isOpen_ball.mem_nhds huo)
    filter_upwards [hU] with v hv
    have hvD : v ∈ ClosedD2 := Metric.ball_subset_closedBall hv.2
    rw [discCoreMap4D_eq_core D' ⟨v, hvD⟩, discCoreMap4D_eq_core D ⟨v, hvD⟩]
    exact hcore_out ⟨v, hvD⟩ hv.1.le
  have hgerm_patch : ∀ u : ClosedD2, ‖(u : Euc 2) - z₂‖ < r / 2 →
      discCoreMap4D D' =ᶠ[𝓝 (u : Euc 2)] α := fun u hu => by
    have hU : {v : Euc 2 | ‖v - z₂‖ < r / 2} ∩ OpenD2 ∈ 𝓝 (u : Euc 2) :=
      Filter.inter_mem ((isOpen_lt (continuous_id.sub continuous_const).norm
        continuous_const).mem_nhds hu) (Metric.isOpen_ball.mem_nhds (hint u (by linarith)))
    filter_upwards [hU] with v hv
    have hvD : v ∈ ClosedD2 := Metric.ball_subset_closedBall hv.2
    rw [discCoreMap4D_eq_core D' ⟨v, hvD⟩]; exact hcore_patch ⟨v, hvD⟩ hv.1.le
  have hhit_reg : ∀ u : ClosedD2, D'.core u ∈ ZFG →
      3 / 4 * r < ‖(u : Euc 2) - z₂‖ ∨ ‖(u : Euc 2) - z₂‖ < r / 2 := fun u hu => by
    by_contra h; push Not at h; exact hann u h.2 h.1 (Or.inl (Or.inl hu))
  have hpatchI : ∀ u : ClosedD2, ∀ l : ι, ∀ w : ClosedD2, D'.core u = (A.F l).core w → l ∈ I :=
    fun u l w h => hFcoreI l w (h ▸ hcoreR' u)
  have hpatchIG : ∀ u : ClosedD2, ∀ l : ι, ∀ w : SphereS2, D'.core u = (A.G l).core w → l ∈ I :=
    fun u l w h => hGcoreI l w (h ▸ hcoreR' u)
  have hcl_e : ∀ {X : Type} (S : Set (Euc 2 × X)), S.Finite →
      {q : ClosedD2 × X | ((q.1 : Euc 2), q.2) ∈ S}.Finite := fun _ hS =>
    hS.preimage fun _ _ _ _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (Subtype.ext h.1) h.2
  refine ⟨D', ?_, hrange', fun ww hww => ?_, fun hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · refine
      { bij := normalShearDisc_bijective_fderiv D hr₀p hr₀1 φ hφc hφ_supp hφ_norm hD.bij
        dp_fin := ?_
        dp_open := ?_
        bdy_avoid := fun z hz => Set.disjoint_left.mp hbd (hcoreR' z) hz
        b_avoid_F := hD.b_avoid_F
        b_avoid_G := hD.b_avoid_G
        hitF_fin := ?_
        hitF_tr := ?_
        hitG_fin := ?_
        hitG_tr := ?_
        avoid_dp := ?_ }
    · obtain ⟨j₀, hj₀⟩ := hLs_D
      have hT := hcl_e _ (hfinα (discCoreMap4D D) (swarmW03_contMDiff_discCoreMap4D D) ⟨j₀, hj₀⟩)
      have hT' : {q : ClosedD2 × ClosedD2 | ((q.1 : Euc 2), (q.2 : Euc 2)) ∈
          {pq : Euc 2 × Euc 2 | pq.1 ∈ K₀ ∧ pq.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
            α pq.1 = discCoreMap4D D pq.2}}.Finite :=
        (hT.preimage (f := fun q : ClosedD2 × ClosedD2 => (q.1, (q.2 : Euc 2)))
          fun _ _ _ _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Subtype.ext h.2)).subset
          fun _ h => h
      refine ((hD.dp_fin.union hT').union (hT'.image Prod.swap)).subset ?_
      rintro ⟨u₁, u₂⟩ ⟨hne, heq⟩
      rcases hclass u₁ u₂ hne heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Or.inl ⟨hne, by rw [← hcore_out u₁ h1, ← hcore_out u₂ h2]; exact heq⟩)
      · refine Or.inl (Or.inr ⟨mem_closedBall_iff_norm.mpr h1, u₂.2, ?_⟩)
        change α u₁ = discCoreMap4D D u₂
        rw [discCoreMap4D_eq_core, ← hcore_out u₂ (by linarith), ← heq, hcore_patch u₁ h1]
      · refine Or.inr ⟨(u₂, u₁), ⟨mem_closedBall_iff_norm.mpr h1, u₁.2, ?_⟩, rfl⟩
        change α u₂ = discCoreMap4D D u₁
        rw [discCoreMap4D_eq_core, ← hcore_out u₁ (by linarith), heq, hcore_patch u₂ h1]
    · intro u₁ u₂ hne heq
      rcases hclass u₁ u₂ hne heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hD.dp_open u₁ u₂ hne (by rw [← hcore_out u₁ h1, ← hcore_out u₂ h2]; exact heq)
      · refine ⟨hint u₁ (by linarith), ?_⟩
        by_contra hb
        have hb1 : ‖(u₂ : Euc 2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u₂.2) (by rw [mem_ball_zero_iff] at hb; linarith)
        exact hsupB u₁ (by linarith) ⟨u₂, hb1, by rw [heq, hcore_out u₂ (by linarith)]⟩
      · refine ⟨?_, hint u₂ (by linarith)⟩
        by_contra hb
        have hb1 : ‖(u₁ : Euc 2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u₁.2) (by rw [mem_ball_zero_iff] at hb; linarith)
        exact hsupB u₂ (by linarith) ⟨u₁, hb1, by rw [← heq, hcore_out u₁ (by linarith)]⟩
    · have hpatch : ∀ l ∈ I, {q : ClosedD2 × ClosedD2 | ((q.1 : Euc 2), (q.2 : Euc 2)) ∈
          {pq : Euc 2 × Euc 2 | pq.1 ∈ K₀ ∧ pq.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
            α pq.1 = discCoreMap4D (A.F l) pq.2}}.Finite := fun l hl =>
        ((hcl_e _ (hfinα _ (swarmW03_contMDiff_discCoreMap4D _)
          (hLs_mem l hl _ (by simp)))).preimage (f := fun q : ClosedD2 × ClosedD2 =>
            (q.1, (q.2 : Euc 2))) fun _ _ _ _ h => by
              simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Subtype.ext h.2)).subset fun _ h => h
      refine (hD.hitF_fin.union (hIfin.biUnion fun l hl => (hpatch l hl).image
        fun q => (q.1, l, q.2))).subset ?_
      rintro ⟨u, l, w⟩ hq
      change D'.core u = (A.F l).core w at hq
      rcases hhit_reg u (by rw [hq]; exact Or.inl (mem_iUnion.mpr ⟨l, w, rfl⟩)) with h | h
      · exact Or.inl (by change D.core u = (A.F l).core w; rw [← hcore_out u h.le]; exact hq)
      · refine Or.inr (mem_iUnion₂.mpr ⟨l, hpatchI u l w hq, ⟨(u, w),
          ⟨mem_closedBall_iff_norm.mpr h.le, w.2, ?_⟩, rfl⟩⟩)
        change α u = discCoreMap4D (A.F l) w
        rw [discCoreMap4D_eq_core, ← hq, hcore_patch u h.le]
    · intro u l w hq
      rcases hhit_reg u (by rw [hq]; exact Or.inl (mem_iUnion.mpr ⟨l, w, rfl⟩)) with h | h
      · have huo : (u : Euc 2) ∈ OpenD2 := by
          by_contra hb
          have hb1 : ‖(u : Euc 2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp u.2) (by rw [mem_ball_zero_iff] at hb; linarith)
          refine hD.b_avoid_F ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
            by simpa [attachingRegion] using hb1⟩ l w ?_
          rw [← D.agrees_boundary, ← hq, hcore_out u h.le]; rfl
        rw [swarmW04E_sign_congr_nhds P.orient (hgerm_out u h huo)]
        exact hD.hitF_tr u l w (by rw [← hcore_out u h.le]; exact hq)
      · rw [swarmW04E_sign_congr_nhds P.orient (hgerm_patch u h)]
        have hEq : α u = discCoreMap4D (A.F l) w := by
          rw [discCoreMap4D_eq_core, ← hq, hcore_patch u h.le]
        exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mpr
          (htrα _ (hLs_mem l (hpatchI u l w hq) _ (by simp)) u (mem_closedBall_iff_norm.mpr h.le) w)
    · intro l
      by_cases hl : l ∈ I
      · have hpatchP := hcl_e _ (hfinα _ (swarmW04E_contMDiff_GPlus (A.G l))
          (hLs_mem l hl _ (by simp)))
        have hpatchM := hcl_e _ (hfinα _ (swarmW04E_contMDiff_GMinus (A.G l))
          (hLs_mem l hl _ (by simp)))
        refine ((hD.hitG_fin l).union ((hpatchP.image fun q =>
            ((q.1, (⟨sphereS2HemispherePlus q.2, sphereS2HemispherePlus_mem_sphere _⟩ : SphereS2)) :
              ClosedD2 × SphereS2)).union
          (hpatchM.image fun q =>
            ((q.1, (⟨sphereS2HemisphereMinusOriented q.2,
              sphereS2HemisphereMinusOriented_mem_sphere _⟩ : SphereS2)) :
              ClosedD2 × SphereS2)))).subset ?_
        rintro ⟨u, y⟩ hq
        change D'.core u = (A.G l).core y at hq
        rcases hhit_reg u (by rw [hq]; exact Or.inr (mem_iUnion.mpr ⟨l, y, rfl⟩)) with h | h
        · exact Or.inl (by change D.core u = (A.G l).core y; rw [← hcore_out u h.le]; exact hq)
        · right
          have hcore := swarmW04E_core_eq_hemi (A.G l) y
          have hpar := sphereLocalParam4D_sphereLocalCoord4D y
          have hu := swarmW04E_sphereLocalCoord4D_norm_le y
          unfold sphereLocalParam4D at hpar
          have hαu : α u = (A.G l).core y := by rw [← hq, hcore_patch u h.le]
          by_cases hy2 : 0 ≤ (y : Euc 3) 2
          · rw [ite_eq_left hy2] at hcore hpar
            refine Or.inl ⟨(u, sphereLocalCoord4D y),
              ⟨mem_closedBall_iff_norm.mpr h.le, mem_closedBall_zero_iff.mpr hu, hαu.trans hcore⟩,
              Prod.ext rfl (Subtype.ext hpar)⟩
          · rw [ite_eq_right hy2] at hcore hpar
            refine Or.inr ⟨(u, sphereLocalCoord4D y),
              ⟨mem_closedBall_iff_norm.mpr h.le, mem_closedBall_zero_iff.mpr hu, hαu.trans hcore⟩,
              Prod.ext rfl (Subtype.ext hpar)⟩
      · exact Set.finite_empty.subset fun ⟨u, y⟩ hq => hl (hpatchIG u l y hq)
    · intro u l y hq
      rcases hhit_reg u (by rw [hq]; exact Or.inr (mem_iUnion.mpr ⟨l, y, rfl⟩)) with h | h
      · have huo : (u : Euc 2) ∈ OpenD2 := by
          by_contra hb
          have hb1 : ‖(u : Euc 2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp u.2) (by rw [mem_ball_zero_iff] at hb; linarith)
          refine hD.b_avoid_G ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
            by simpa [attachingRegion] using hb1⟩ l y ?_
          rw [← D.agrees_boundary, ← hq, hcore_out u h.le]; rfl
        rw [swarmW04E_sign_congr_nhds P.orient (hgerm_out u h huo)]
        exact hD.hitG_tr u l y (by rw [← hcore_out u h.le]; exact hq)
      · rw [swarmW04E_sign_congr_nhds P.orient (hgerm_patch u h)]
        have hEq : α u = sphereLocalCoreMap4D (A.G l) y (sphereLocalCoord4D y) := by
          rw [swarmW04E_sphereLocalCoreMap4D_coord, ← hq, hcore_patch u h.le]
        refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mpr ?_
        have hlI := hpatchIG u l y hq
        rw [swarmW04E_sphereLocalCoreMap4D_eq]; split_ifs
        · exact htrα _ (hLs_mem l hlI _ (by simp)) u (mem_closedBall_iff_norm.mpr h.le) _
        · exact htrα _ (hLs_mem l hlI _ (by simp)) u (mem_closedBall_iff_norm.mpr h.le) _
    · intro z a b hab hEq hza
      have hIa : swarmW04ESheetIdx a ∈ I ∧ swarmW04ESheetIdx b ∈ I := by
        have hm : sheetCore A.F A.G a ∈ R₀ := hza ▸ hcoreR' z
        have hm' : sheetCore A.F A.G b ∈ R₀ := hEq ▸ hm
        exact ⟨by rcases a with ⟨i, x⟩ | ⟨i, u⟩; exact hFcoreI i x hm; exact hGcoreI i u hm,
               by rcases b with ⟨i, x⟩ | ⟨i, u⟩; exact hFcoreI i x hm'; exact hGcoreI i u hm'⟩
      have hCDP : D'.core z ∈ CDP := ⟨a, b, hab, hIa.1, hIa.2, hza.symm, (hza.trans hEq).symm⟩
      by_cases h1 : 3 / 4 * r ≤ ‖(z : Euc 2) - z₂‖
      · rw [hcore_out z h1] at hza; exact hD.avoid_dp z a b hab hEq hza
      · push Not at h1
        by_cases h2 : ‖(z : Euc 2) - z₂‖ ≤ r / 2
        · rw [hcore_patch z h2] at hCDP; exact havc z (mem_closedBall_iff_norm.mpr h2) (Or.inr hCDP)
        · push Not at h2; exact hann z h2.le h1.le (Or.inr hCDP)
  · obtain ⟨hne, heq, hZ⟩ := hww
    rcases hclass ww.1 ww.2 hne heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hne, by rw [← hcore_out ww.1 h1, ← hcore_out ww.2 h2]; exact heq,
        by rw [← hcore_out ww.1 h1]; exact hZ⟩
    · exact absurd (by rw [← hcore_out ww.2 (by linarith), ← heq]; exact hZ)
        (hpatchZ ww.1 h1 ww.2 (by rw [heq, hcore_out ww.2 (by linarith)]))
    · exact absurd (by rw [← hcore_out ww.1 (by linarith)]; exact hZ)
        (hpatchZ ww.2 h1 ww.1 (by rw [← heq, hcore_out ww.1 (by linarith)]))
  · obtain ⟨hne, heq, hZ⟩ := hz
    rcases hclass zz.1 zz.2 hne heq with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨h1, h2⟩
    · rw [hz₂_def, sub_self, norm_zero] at h2; linarith
    · rw [hz₂_def, sub_self, norm_zero] at h2; linarith
    · exact absurd (by rw [← hcore_out zz.1 (by linarith)]; exact hZ)
        (hpatchZ zz.2 h1 zz.1 (by rw [← heq, hcore_out zz.1 (by linarith)]))
  · exact hcore_out z (by have h := norm_sub_norm_le (z : Euc 2) (z₂ : Euc 2); linarith)
  · by_cases h1 : 3 / 4 * r ≤ ‖(z : Euc 2) - z₂‖
    · rw [hcore_out z h1]; exact hD_avoid z hz
    · exact fun hC => hsupBC z (le_of_not_ge h1) (Or.inr hC)

/-- **Band-localized removal of all bad double points** strictly inside `{‖u‖ < r_in}`, fixing
`core` verbatim on `{r_in ≤ ‖u‖ ≤ 1}` and preserving avoidance of `C_avoid` on `{‖u‖ < r_in}`. -/
theorem swarmW04H_exists_dpAvoid_band {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ) {b₀ : FramedDiskBoundary M K}
    (D₀ : CInfFramedDisc b₀) (hD₀ : SwarmW04EDiscGP0 A D₀)
    (hbd : Disjoint (Set.range D₀.framing) (⋃ l, Set.range (P.boundary l).map))
    {r_in : ℝ} (hr_in_lt : r_in < 1)
    {C_avoid : Set M} (hC_closed : IsClosed C_avoid)
    (hD₀_avoid : ∀ z : ClosedD2, ‖(z : Euc 2)‖ < r_in → D₀.core z ∉ C_avoid)
    (hD₀_bad_in : ∀ zz ∈ swarmW04EBad A D₀, ‖(zz.2 : Euc 2)‖ < r_in) :
    ∃ D' : CInfFramedDisc b₀, SwarmW04EDiscGP A D' ∧
      Set.range D'.framing ⊆ Set.range D₀.framing ∧
      (∀ z : ClosedD2, r_in ≤ ‖(z : Euc 2)‖ → D'.core z = D₀.core z) ∧
      (∀ z : ClosedD2, ‖(z : Euc 2)‖ < r_in → D'.core z ∉ C_avoid) := by
  classical
  suffices h : ∀ n : ℕ, ∀ D : CInfFramedDisc b₀, SwarmW04EDiscGP0 A D →
      Disjoint (Set.range D.framing) (⋃ l, Set.range (P.boundary l).map) →
      (∀ z : ClosedD2, ‖(z : Euc 2)‖ < r_in → D.core z ∉ C_avoid) →
      (∀ zz ∈ swarmW04EBad A D, ‖(zz.2 : Euc 2)‖ < r_in) →
      (swarmW04EBad A D).ncard = n →
      ∃ D' : CInfFramedDisc b₀, SwarmW04EDiscGP A D' ∧
        Set.range D'.framing ⊆ Set.range D.framing ∧
        (∀ z : ClosedD2, r_in ≤ ‖(z : Euc 2)‖ → D'.core z = D.core z) ∧
        (∀ z : ClosedD2, ‖(z : Euc 2)‖ < r_in → D'.core z ∉ C_avoid) from
    h _ D₀ hD₀ hbd hD₀_avoid hD₀_bad_in rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D hD hbdD hD_av hD_bad hn
    by_cases hB : swarmW04EBad A D = ∅
    · exact ⟨D, hD.toGP (swarmW04E_dpAvoid_of_bad_empty hB), subset_rfl, fun _ _ => rfl, hD_av⟩
    · obtain ⟨zz, hzz⟩ := Set.nonempty_iff_ne_empty.mpr hB
      obtain ⟨D₁, hD₁, hr₁, hsub, hnot, hfix₁, hav₁⟩ :=
        swarmW04H_dp_step_band A D hD hbdD hr_in_lt hC_closed hD_av hzz (hD_bad zz hzz)
      have hfin : (swarmW04EBad A D).Finite := hD.dp_fin.subset fun ww h => ⟨h.1, h.2.1⟩
      have hlt : (swarmW04EBad A D₁).ncard < n := by
        rw [← hn]
        exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun h => hnot (h ▸ hzz)⟩) hfin
      obtain ⟨D₂, hD₂, hr₂, hfix₂, hav₂⟩ :=
        ih _ hlt D₁ hD₁ (hbdD.mono_left hr₁) hav₁ (fun ww hw => hD_bad ww (hsub hw)) rfl
      exact ⟨D₂, hD₂, hr₂.trans hr₁, fun z hz => (hfix₂ z hz).trans (hfix₁ z hz), hav₂⟩

end BandDPAvoid

/-! ## Section 2: Obstacle-Avoiding Tube Data (`04E5` with extra compact `C_extra`) -/

section AvoidTubeData

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}

/-- Version of `swarmW04E_exists_tubeData` whose dual push-offs `T.g p` also have framings
disjoint from a caller-supplied compact set `C_extra S` (chosen after the relevant finite index
set `S`) missed by every `(A.G l).core`. -/
theorem swarmW04H_exists_tubeData_avoid {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ) {b₀ : FramedDiskBoundary M K} {D₀ : CInfFramedDisc b₀}
    (hGP : SwarmW04EDiscGP A D₀)
    (C_extra : Finset ι → Set M)
    (hC_cpt : ∀ S : Finset ι, IsCompact (C_extra S))
    (hC_avoid : ∀ (S : Finset ι) (l : ι) (u : SphereS2), (A.G l).core u ∉ C_extra S) :
    ∃ (S : Finset ι) (n : ℕ) (T : SwarmW04ETubeData P.orient A.F S D₀ n),
      (∀ (p : Fin n) (w : SphereS2), (T.g p).core w ∉ ⋃ l, Set.range (P.boundary l).map) ∧
      (∀ p : Fin n, Set.range (T.g p).framing ⊆ Set.range (A.G (T.i p)).framing) ∧
      (∀ p : Fin n, Disjoint (Set.range (T.g p).framing) (C_extra S)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨S, hS_in, hS_out⟩ := swarmW04E_exists_relevant A (swarmW04E_isCompact_range_disc D₀)
  have hAc : IsCompact (attachingRegion : Set StandardHandle) :=
    (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp hAc
  have hbc : IsCompact (Set.range b₀.map) := isCompact_range b₀.isEmbedding.continuous
  obtain ⟨Gt, hGt_core, hGt_loc, hGt_rng, hGt_bij, hGt_bC⟩ :=
    swarmW04E_exists_thinDuals A (hbc.union (hC_cpt S)) (fun l u hu => by
      rcases hu with ⟨q, hq⟩ | hC
      · exact hGP.b_avoid_G q l u hq
      · exact hC_avoid S l u hC)
  have hGt_b : ∀ l, Disjoint (Set.range (Gt l).framing) (Set.range b₀.map) :=
    fun l => (hGt_bC l).mono_right Set.subset_union_left
  have hGt_C : ∀ l, Disjoint (Set.range (Gt l).framing) (C_extra S) :=
    fun l => (hGt_bC l).mono_right Set.subset_union_right
  obtain ⟨n, y, i, x, hit_eq, hit_all', hyix⟩ : ∃ (n : ℕ) (y : Fin n → ClosedD2) (i : Fin n → ι)
      (x : Fin n → ClosedD2), (∀ p, D₀.core (y p) = (A.F (i p)).core (x p)) ∧
      (∀ z l w, D₀.core z = (A.F l).core w → ∃ p, z = y p ∧ l = i p ∧ w = x p) ∧
      (∀ p q, y p = y q → i p = i q → x p = x q → p = q) := by
    have := hGP.hitF_fin.to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {q : ClosedD2 × ι × ClosedD2 |
      D₀.core q.1 = (A.F q.2.1).core q.2.2}
    refine ⟨n, fun p => (e.symm p).1.1, fun p => (e.symm p).1.2.1, fun p => (e.symm p).1.2.2,
      fun p => (e.symm p).2, fun z l w h => ⟨e ⟨(z, l, w), h⟩, by simp⟩, fun p q h1 h2 h3 =>
        e.symm.injective (Subtype.ext (Prod.ext h1 (Prod.ext h2 h3)))⟩
  have hFmeet : ∀ p, (Set.range (A.F (i p)).framing ∩ Set.range D₀.framing).Nonempty := fun p =>
    ⟨D₀.core (y p), by rw [hit_eq p]; exact (A.F (i p)).range_core_subset ⟨_, rfl⟩,
      D₀.range_core_subset ⟨_, rfl⟩⟩
  have i_mem : ∀ p, i p ∈ S := fun p => hS_in (i p) (hFmeet p)
  set src : Fin n → {l // l ∈ S} := fun p => ⟨i p, i_mem p⟩ with hsrc_def
  have hF0 := swarmW04E_initFamily A hGP S Gt hGt_core hGt_loc hGt_rng hGt_bij hGt_b src
  have hGG : ∀ l l' : {l // l ∈ S}, l ≠ l' → {ww : SphereS2 × SphereS2 |
      (swarmW04EGs Gt src (Sum.inl l)).core ww.1 =
        (swarmW04EGs Gt src (Sum.inl l')).core ww.2}.Finite := fun l l' hne =>
    (A.GG_ne_balanced l.1 l'.1 (fun h => hne (Subtype.ext h))).1.subset fun ww hww => by
      change (Gt l.1).core ww.1 = (Gt l'.1).core ww.2 at hww
      change (A.G l.1).core ww.1 = (A.G l'.1).core ww.2
      rw [← hGt_core, ← hGt_core]; exact hww
  have hGself : ∀ l : {l // l ∈ S}, {ww : SphereS2 × SphereS2 | ww.1 ≠ ww.2 ∧
      (swarmW04EGs Gt src (Sum.inl l)).core ww.1 =
        (swarmW04EGs Gt src (Sum.inl l)).core ww.2}.Finite := fun l =>
    (A.GG_self_balanced l.1).1.subset fun ww ⟨hne, hww⟩ => by
      change (Gt l.1).core ww.1 = (Gt l.1).core ww.2 at hww
      exact ⟨hne, by rw [← hGt_core, ← hGt_core]; exact hww⟩
  obtain ⟨Gs', hI⟩ := swarmW04E_exists_pushoffs_fin hF0 src hGG hGself
  set g : Fin n → CInfFramedSphere M K := fun p => Gs' (Sum.inr p)
  have hg_sub_Gt : ∀ p, Set.range (g p).framing ⊆ Set.range (Gt (i p)).framing :=
    fun p => hI.rng p p.2
  have hg_sub : ∀ p, Set.range (g p).framing ⊆ Set.range (A.G (i p)).framing :=
    fun p => (hg_sub_Gt p).trans (hGt_rng (i p))
  have hg_disj_C : ∀ p, Disjoint (Set.range (g p).framing) (C_extra S) :=
    fun p => (hGt_C (i p)).mono_left (hg_sub_Gt p)
  have hg_core : ∀ p w, (g p).core w ∈ Set.range (A.G (i p)).framing :=
    fun p w => hg_sub p ((g p).range_core_subset ⟨w, rfl⟩)
  have hg_bdy' : ∀ p (w : SphereS2), (g p).core w ∉ ⋃ l, Set.range (P.boundary l).map := by
    intro p w hb; obtain ⟨l, hl⟩ := mem_iUnion.mp hb
    exact Set.disjoint_left.mp (A.G_disj_bdy (i p) l) (hg_core p w) hl
  have hout : ∀ p l, l ∉ S → ∀ (w : SphereS2) (z : ClosedD2), (A.F l).core z ≠ (g p).core w :=
    fun p l hl w z h => Set.disjoint_left.mp (hS_out l (i p) hl (hFmeet p))
      (Or.inl ((A.F l).range_core_subset ⟨z, rfl⟩)) (Or.inr (h ▸ hg_core p w))
  have hdiag : ∀ p, ∃ q : ClosedD2 × SphereS2, (A.F (i p)).core q.1 = (g p).core q.2 ∧
      ∀ q' : ClosedD2 × SphereS2, (A.F (i p)).core q'.1 = (g p).core q'.2 → q' = q := fun p => by
    obtain ⟨E⟩ := hI.disc p p.2 (some (src p))
    obtain ⟨x₀, u₀, h₀⟩ := A.diag (i p)
    let q₀ : {q : ClosedD2 × SphereS2 | (swarmW04EDd A D₀ S (some (src p))).2.core q.1 =
        (swarmW04EGs Gt src (Sum.inl (src p))).core q.2} :=
      ⟨(x₀, u₀), by change (A.F (i p)).core x₀ = (Gt (i p)).core u₀; rw [hGt_core]; exact h₀⟩
    refine ⟨(E q₀).1, (E q₀).2, fun q' hq' => ?_⟩
    set t := E.symm ⟨q', hq'⟩ with ht_def
    have ht : (A.F (i p)).core t.1.1 = (A.G (i p)).core t.1.2 := by
      have := t.2; change (A.F (i p)).core t.1.1 = (Gt (i p)).core t.1.2 at this
      rwa [hGt_core] at this
    obtain ⟨h1, h2⟩ := A.diag_unique (i p) _ _ _ _ ht h₀
    have : (⟨q', hq'⟩ : {q : ClosedD2 × SphereS2 |
        (swarmW04EDd A D₀ S (some (src p))).2.core q.1 = (Gs' (Sum.inr p)).core q.2}) = E q₀ := by
      rw [← show t = q₀ from Subtype.ext (Prod.ext h1 h2), ht_def, Equiv.apply_symm_apply]
    exact congrArg Subtype.val this
  choose qd hqd hqdu using hdiag
  have act_g : ∀ (p : Fin n) (w : SphereS2), swarmW04ESheetAct (swarmW04EActUpTo n)
      (Sum.inr (Sum.inr p, w) : SwarmW04ESheet (Option {l // l ∈ S}) ({l // l ∈ S} ⊕ Fin n)) :=
    fun p _ => p.2
  have nt := hI.gen.nt
  refine ⟨S, n, {
    y := y, i := i, x := x, g := g, u := fun p => (qd p).2, xe := fun p => (qd p).1
    F_bij := fun l => A.F_bij l
    F_dp_open := fun l w₁ w₂ hne h =>
      ⟨mem_ball_zero_iff.mpr (A.F_dp_open l w₁ w₂ hne h).1,
       mem_ball_zero_iff.mpr (A.F_dp_open l w₁ w₂ hne h).2⟩
    F_dp_fin := fun l => (A.FF_self_balanced l).1
    F_F_fin := fun l l' hne => (A.FF_ne_balanced l l' hne).1
    S_rel := fun p l hl => (hS_out l (i p) hl (hFmeet p)).mono
      ((A.F l).range_core_subset.trans Set.subset_union_left) Set.subset_union_left
    i_mem := i_mem, D₀_bij := hGP.bij, D₀_dp_fin := hGP.dp_fin, D₀_dp_open := hGP.dp_open
    hit_eq := hit_eq
    hit_all := fun z l w h => let ⟨p, hz, _, _⟩ := hit_all' z l w h; ⟨p, hz⟩
    y_inj := fun p q hpq => by
      by_contra hne
      have hsheet : (Sum.inl (i p, x p) : SheetDom ι) ≠ Sum.inl (i q, x q) := fun h => by
        simp only [Sum.inl.injEq, Prod.mk.injEq] at h; exact hne (hyix p q hpq h.1 h.2)
      exact hGP.avoid_dp (y p) _ _ hsheet
        (show (A.F (i p)).core (x p) = (A.F (i q)).core (x q) by rw [← hit_eq p, ← hit_eq q, hpq])
        (hit_eq p)
    y_open := fun p => swarmW04E_core_open_of_not_bdy D₀ fun ⟨q, hq⟩ =>
      hGP.b_avoid_F q (i p) (x p) (hq.trans (hit_eq p))
    x_open := fun p => swarmW04E_core_open_of_not_bdy (A.F (i p)) fun ⟨q, hq⟩ =>
      hGP.bdy_avoid (y p) (mem_iUnion.mpr ⟨i p, ⟨q, hq.trans (hit_eq p).symm⟩⟩)
    hit_tr := fun p => hGP.hitF_tr (y p) (i p) (x p) (hit_eq p)
    hit_simple := fun p l w hne heq => by
      have hsheet : (Sum.inl (i p, x p) : SheetDom ι) ≠ Sum.inl (l, w) := fun h => by
        simp only [Sum.inl.injEq, Prod.mk.injEq] at h; exact hne (by rw [h.1, h.2])
      exact hGP.avoid_dp (y p) _ _ hsheet
        (show (A.F (i p)).core (x p) = (A.F l).core w by rw [← hit_eq p, heq]) (hit_eq p)
    D₀_dp_F := fun z₁ z₂ l w hne heq => hGP.dp_avoid z₁ z₂ hne heq (Sum.inl (l, w))
    g_bij := fun p => hI.gen.sbij (Sum.inr p) p.2
    g_hit := fun p => (hqd p).symm
    g_tr := fun p => hI.gen.trDS (some (src p)) (Sum.inr p) (qd p).1 (qd p).2 p.2 (hqd p)
    g_unique := fun p l w z h => by
      by_cases hl : l ∈ S
      · by_cases hli : l = i p
        · subst hli
          have := hqdu p (z, w) h.symm
          exact ⟨rfl, congrArg Prod.snd this, congrArg Prod.fst this⟩
        · exfalso
          obtain ⟨E⟩ := hI.disc p p.2 (some ⟨l, hl⟩)
          set t := E.symm ⟨(z, w), h.symm⟩
          have ht : (A.F l).core t.1.1 = (A.G (i p)).core t.1.2 := by
            have := t.2; change (A.F l).core t.1.1 = (Gt (i p)).core t.1.2 at this
            rwa [hGt_core] at this
          exact Set.disjoint_left.mp (A.off_diag l (i p) hli) ⟨t.1.1, rfl⟩ ⟨t.1.2, ht.symm⟩
      · exact absurd h.symm (hout p l hl w z)
    xe_open := fun p => swarmW04E_core_open_of_not_bdy (A.F (i p)) fun ⟨q, hq⟩ =>
      hg_bdy' p (qd p).2 (mem_iUnion.mpr ⟨i p, ⟨q, hq.trans (hqd p)⟩⟩)
    xe_simple_F := fun p l w hne heq => by
      by_cases hl : l ∈ S
      · refine nt (Sum.inr (Sum.inr p, (qd p).2)) (Sum.inl (some (src p), (qd p).1))
          (Sum.inl (some ⟨l, hl⟩, w)) (act_g p _) trivial trivial (Or.inl trivial) (by simp)
          (by simp) (fun h => ?_) (hqd p).symm heq.symm
        simp only [Sum.inl.injEq, Prod.mk.injEq, Option.some.injEq, Subtype.mk.injEq, hsrc_def] at h
        exact hne (by rw [h.1, h.2])
      · exact hout p l hl _ w heq
    xe_simple_D := fun p z heq => nt (Sum.inr (Sum.inr p, (qd p).2))
      (Sum.inl (some (src p), (qd p).1)) (Sum.inl (none, z)) (act_g p _) trivial trivial
      (Or.inl trivial) (by simp) (by simp) (by simp) (hqd p).symm heq.symm
    xe_simple_g := fun p q w hqp heq => nt (Sum.inr (Sum.inr p, (qd p).2))
      (Sum.inl (some (src p), (qd p).1)) (Sum.inr (Sum.inr q, w)) (act_g p _) trivial (act_g q _)
      (Or.inl trivial) (by simp)
      (fun h => hqp (by simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact h.1.symm))
      (by simp) (hqd p).symm heq.symm
    g_avoid_hits := fun p q w heq => nt (Sum.inl (none, y p)) (Sum.inl (some (src p), x p))
      (Sum.inr (Sum.inr q, w)) trivial trivial (act_g q _) (Or.inr (Or.inr trivial)) (by simp)
      (by simp) (by simp) (hit_eq p) heq.symm
    g_D₀_fin := fun p => by
      obtain ⟨E⟩ := hI.disc p p.2 none
      have hsrcfin : {q : ClosedD2 × SphereS2 | (swarmW04EDd A D₀ S none).2.core q.1 =
          (swarmW04EGs Gt src (Sum.inl (src p))).core q.2}.Finite :=
        (hGP.hitG_fin (i p)).subset fun q hq => by
          change D₀.core q.1 = (Gt (i p)).core q.2 at hq
          change D₀.core q.1 = (A.G (i p)).core q.2
          rwa [hGt_core] at hq
      exact swarmW04E_finite_swap (swarmW04E_finite_of_equiv hsrcfin ⟨E⟩)
    g_self_fin := fun p => hI.self_fin p p.2
    g_g_fin := fun p q hpq => hI.push_fin p q p.2 q.2 hpq
    g_bdy := fun p w hb => Set.disjoint_left.mp (hI.gen.disj none (Sum.inr p) p.2)
      ((g p).range_core_subset ⟨w, rfl⟩) hb }, hg_bdy', hg_sub, hg_disj_C⟩

end AvoidTubeData

/-! ## Section 3: Strip-Box Images & Box-Avoiding Band-Localized Tubing Chain (`04E3`) -/

section BandTubeChain

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Compact union on `(A.F i).core` of all tightened strip boxes `swarmW04HBandStripBox` belonging
to disc `i`. -/
def swarmW04HBandBoxImg {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {F : SwarmW04HBandWholeFamily A} (B : SwarmW04HBandCollarSetup F) (i : ι) : Set M :=
  ⋃ a ∈ (swarmW04H_finite_arcs_on_disc B.toCollarData i).toFinset,
    (A.F i).core '' {u : ClosedD2 |
      (F.D.stripMap a.1 a.2).symm u.1 ∈ swarmW04HBandStripBox F.D a.1 a.2 (B.δ_box a.1 a.2)}

private lemma isCompact_swarmW04HBandBoxImg {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {F : SwarmW04HBandWholeFamily A} (B : SwarmW04HBandCollarSetup F) (i : ι) :
    IsCompact (swarmW04HBandBoxImg B i) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  refine (Finset.finite_toSet _).isCompact_biUnion fun a _ => ?_
  have hbox_cl : IsClosed (swarmW04HBandStripBox F.D a.1 a.2 (B.δ_box a.1 a.2)) :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs
        continuous_const)
  exact (hbox_cl.preimage ((F.D.stripMap a.1 a.2).symm.continuous.comp continuous_subtype_val)).isCompact.image
    (A.F i).core.continuous

private lemma swarmW04HBandBoxImg_subset_framing {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {F : SwarmW04HBandWholeFamily A} (B : SwarmW04HBandCollarSetup F) (i : ι) :
    swarmW04HBandBoxImg B i ⊆ Set.range (A.F i).framing := by
  intro x hx
  obtain ⟨_, -, u, -, rfl⟩ := mem_iUnion₂.mp hx
  exact (A.F i).range_core_subset ⟨u, rfl⟩

private lemma swarmW04HBandBoxImg_disj_G {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {F : SwarmW04HBandWholeFamily A} (B : SwarmW04HBandCollarSetup F) (i l : ι) (u : SphereS2) :
    (A.G l).core u ∉ swarmW04HBandBoxImg B i := by
  intro hmem
  obtain ⟨a, ha_fin, w, hw_box, hweq⟩ := mem_iUnion₂.mp hmem
  have ha_idx : pairArcIndex A F.D.pair a = i :=
    (swarmW04H_finite_arcs_on_disc B.toCollarData i).mem_toFinset.mp ha_fin
  by_cases hli : i = l
  · subst hli
    let u₀ := (A.diag i).choose_spec.choose
    have hu₀ : (A.F i).core (A.dualPreimage i) = (A.G i).core u₀ :=
      (A.diag i).choose_spec.choose_spec
    have hwd : w = A.dualPreimage i := (A.diag_unique i w (A.dualPreimage i) u u₀ hweq hu₀).1
    rw [hwd, ← ha_idx] at hw_box
    exact B.dual_avoid_box a.1 a.2 hw_box
  · exact Set.disjoint_left.mp (A.off_diag i l hli) ⟨w, rfl⟩ ⟨u, hweq.symm⟩

private lemma swarmW04HBandBoxImg_disj_D₀ {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {F : SwarmW04HBandWholeFamily A} (B : SwarmW04HBandCollarSetup F) (k : F.D.κ) (i : ι)
    (z : ClosedD2) :
    (B.D₀ k).core z ∉ swarmW04HBandBoxImg B i := by
  intro hmem
  obtain ⟨a, ha_fin, w, hw_box, hweq⟩ := mem_iUnion₂.mp hmem
  have ha_idx : pairArcIndex A F.D.pair a = i :=
    (swarmW04H_finite_arcs_on_disc B.toCollarData i).mem_toFinset.mp ha_fin
  subst ha_idx
  exact B.D₀_avoid_box k a.1 a.2 z w hw_box hweq.symm

private lemma swarmW04HBandStripBox_subset_openD2 {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {F : SwarmW04HBandWholeFamily A} (B : SwarmW04HBandCollarSetup F) (l : F.D.κ) (side : Bool) :
    swarmW04HBandStripBox F.D l side (B.δ_box l side) ⊆ OpenD2 := fun w hw => by
  have hm := F.D.stripMargin_pos l side
  have hlt := B.δ_box_lt_margin l side
  have hψw : F.D.stripMap l side w ∈ OpenD2 :=
    (F.D.stripRect l side w (by linarith [hw.1]) (by linarith [hw.2])).1
  by_contra hnot
  have hge : 1 ≤ ‖w‖ := by rwa [OpenD2, mem_ball_zero_iff, not_lt] at hnot
  have hfix := (F.D.stripMap_fix l side w hge).1
  have hlt1 : ‖F.D.stripMap l side w‖ < 1 := mem_ball_zero_iff.mp hψw
  rw [hfix] at hlt1; linarith

omit [SecondCountableTopology M] in
private lemma swarmW04H_sign_comp_left_ne_zero (orient : SmoothOrientation4D M)
    {α β : Euc 2 → M} {h : Euc 2 → Euc 2} {x y : Euc 2}
    (hα_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α (h x))
    (hh_diff : DifferentiableAt ℝ h x) (hh_bij : Function.Bijective (fderiv ℝ h x))
    (hsign : manifoldTransverseSign4D orient α β (h x) y ≠ 0) :
    manifoldTransverseSign4D orient (α ∘ h) β x y ≠ 0 := by
  have hα_diff : DifferentiableAt ℝ (chartAt Euc4 (α (h x)) ∘ α) (h x) :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp (h x)
        hα_sm)).differentiableAt (by simp)
  have hdet : LinearMap.det (fderiv ℝ h x).toLinearMap ≠ 0 := by
    let e := LinearEquiv.ofBijective (fderiv ℝ h x).toLinearMap hh_bij
    have hmul : LinearMap.det (e.symm : Euc 2 →ₗ[ℝ] Euc 2) *
        LinearMap.det (e : Euc 2 →ₗ[ℝ] Euc 2) = 1 := by
      rw [← LinearMap.det_comp,
        show (e.symm : Euc 2 →ₗ[ℝ] Euc 2).comp (e : Euc 2 →ₗ[ℝ] Euc 2) = LinearMap.id from
          LinearMap.ext e.symm_apply_apply, LinearMap.det_id]
    exact right_ne_zero_of_mul_eq_one hmul
  rw [manifoldTransverseSign4D_comp_diffeo_left orient hα_diff hh_diff hdet]
  refine mul_ne_zero ?_ hsign
  split_ifs <;> norm_num

omit [SecondCountableTopology M] in
private lemma swarmW04H_sign_comp_right_ne_zero (orient : SmoothOrientation4D M)
    {α β : Euc 2 → M} {h : Euc 2 → Euc 2} {x y : Euc 2}
    (hEq : α x = β (h y))
    (hβ_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β (h y))
    (hh_diff : DifferentiableAt ℝ h y) (hh_bij : Function.Bijective (fderiv ℝ h y))
    (hsign : manifoldTransverseSign4D orient α β x (h y) ≠ 0) :
    manifoldTransverseSign4D orient α (β ∘ h) x y ≠ 0 := by
  refine (manifoldTransverseSign4D_ne_zero_iff_transverse orient (β := β ∘ h) hEq).mpr ?_
  have htr : IsManifoldTransverseAt 4 α β x (h y) :=
    (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp hsign
  intro he
  have hspan := htr he
  let e := chartAt Euc4 (α x)
  have hβ_diff : DifferentiableAt ℝ (e ∘ β) (h y) :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds (hEq ▸ mem_chart_source _ _))).comp (h y)
        hβ_sm)).differentiableAt (by simp)
  have hfd : fderiv ℝ (e ∘ (β ∘ h)) y = (fderiv ℝ (e ∘ β) (h y)).comp (fderiv ℝ h y) :=
    fderiv_comp (g := e ∘ β) (f := h) y hβ_diff hh_diff
  have hrng : LinearMap.range (fderiv ℝ (e ∘ (β ∘ h)) y).toLinearMap =
      LinearMap.range (fderiv ℝ (e ∘ β) (h y)).toLinearMap := by
    rw [hfd]
    exact LinearMap.range_comp_of_range_eq_top (fderiv ℝ (e ∘ β) (h y)).toLinearMap
      (LinearMap.range_eq_top.mpr hh_bij.2)
  show LinearMap.range (fderiv ℝ (e ∘ α) x).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ (β ∘ h)) y).toLinearMap = ⊤
  rw [hrng]; exact hspan

/-- Inductive state of the band-localized, box-avoiding tubing chain after `m` hits. -/
private structure SwarmW04HBandChainState {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {F : SwarmW04HBandWholeFamily A} (B : SwarmW04HBandCollarSetup F)
    {S : Finset ι} {b₀ : FramedDiskBoundary M K} {D₁ : CInfFramedDisc b₀} {n : ℕ}
    (T : SwarmW04ETubeData P.orient A.F S D₁ n) (m : ℕ) (D : CInfFramedDisc b₀) : Prop where
  bij : SwarmW04EDiscBij D
  balls : ∃ ρ : Fin n → ℝ,
    (∀ p : Fin n, p.1 < m → 0 < ρ p ∧
      Metric.closedBall (T.y p : Euc 2) (ρ p) ⊆ Metric.ball (0 : Euc 2) (13 / 32)) ∧
    (∀ p q : Fin n, p.1 < m → q ≠ p → (T.y q : Euc 2) ∉ Metric.closedBall (T.y p : Euc 2) (ρ p)) ∧
    (∀ p q : Fin n, p.1 < m → q.1 < m → p ≠ q →
      Disjoint (Metric.closedBall (T.y p : Euc 2) (ρ p)) (Metric.closedBall (T.y q : Euc 2) (ρ q))) ∧
    (∀ z : ClosedD2, (∀ p : Fin n, p.1 < m → ρ p < ‖(z : Euc 2) - T.y p‖) → D.core z = D₁.core z)
  rng : ∃ Tu : Fin n → Set M,
    (∀ p q : Fin n, p ≠ q → Disjoint (Tu p) (Set.range (T.g q).core)) ∧
    (∀ p : Fin n, Tu p ⊆ (A.F (T.i p)).framing '' handleInterior) ∧
    (∀ p : Fin n, ∀ l : F.D.κ, Disjoint (Tu p) (B.collarExt l '' swarmW04HBandCollarCompact)) ∧
    ∀ z : ClosedD2, D.core z ∈ Set.range D₁.core ∪ (⋃ p ∈ {p : Fin n | p.1 < m}, Tu p) ∪
      ⋃ p ∈ {p : Fin n | p.1 < m}, Set.range (T.g p).core
  clean : ∀ (z : ClosedD2) l (w : ClosedD2), D.core z = (A.F l).core w → ∃ q : Fin n, m ≤ q.1 ∧ z = T.y q
  dp_fin : {zz : ClosedD2 × ClosedD2 | zz.1 ≠ zz.2 ∧ D.core zz.1 = D.core zz.2}.Finite
  dp_open : ∀ z₁ z₂ : ClosedD2, z₁ ≠ z₂ → D.core z₁ = D.core z₂ →
    (z₁ : Euc 2) ∈ OpenD2 ∧ (z₂ : Euc 2) ∈ OpenD2
  frange : Set.range D.framing ⊆ Set.range D₁.framing ∪
    ⋃ p ∈ {p : Fin n | p.1 < m}, (Set.range (A.F (T.i p)).framing ∪ Set.range (T.g p).framing)
  central_clear : ∀ (z : ClosedD2) (l : F.D.κ), ‖(z : Euc 2)‖ < 13 / 32 →
    D.core z ∉ B.collarExt l '' swarmW04HBandCollarCompact

set_option maxHeartbeats 1600000 in
private theorem SwarmW04HBandChainState.step {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {F : SwarmW04HBandWholeFamily A} (B : SwarmW04HBandCollarSetup F)
    {S : Finset ι} {b₀ : FramedDiskBoundary M K} {D₁ : CInfFramedDisc b₀} {n : ℕ}
    (T : SwarmW04ETubeData P.orient A.F S D₁ n)
    (hy_in : ∀ p : Fin n, ‖(T.y p : Euc 2)‖ < 13 / 32)
    (hx_box : ∀ p : Fin n, (A.F (T.i p)).core (T.x p) ∉ swarmW04HBandBoxImg B (T.i p))
    (hxe_box : ∀ p : Fin n, (A.F (T.i p)).core (T.xe p) ∉ swarmW04HBandBoxImg B (T.i p))
    (hg_col : ∀ p : Fin n, ∀ l : F.D.κ,
      Disjoint (Set.range (T.g p).core) (B.collarExt l '' swarmW04HBandCollarCompact))
    {m : ℕ} (hm : m < n) {D : CInfFramedDisc b₀}
    (hS : SwarmW04HBandChainState B T m D) :
    ∃ D' : CInfFramedDisc b₀, SwarmW04HBandChainState B T (m + 1) D' := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  set p₀ : Fin n := ⟨m, hm⟩ with hp₀_def
  set l₀ : ι := T.i p₀ with hl₀_def
  set F₀ := A.F l₀ with hF₀_def
  set yc : Euc 2 := (T.y p₀ : Euc 2) with hyc_def
  obtain ⟨ρ, hρ1, hρ2, hρ3, hρout⟩ := hS.balls
  obtain ⟨Tu, hTu, hTuI, hTu_col, hTu_mem⟩ := hS.rng
  have hlt_ne : ∀ p : Fin n, p.1 < m → p ≠ p₀ := fun p hp h => by rw [h] at hp; exact lt_irrefl m hp
  set B_balls : Set (Euc 2) :=
    (⋃ p ∈ {p : Fin n | p.1 < m}, Metric.closedBall (T.y p : Euc 2) (ρ p)) ∪
      ((fun q : Fin n => (T.y q : Euc 2)) '' {q | q ≠ p₀})
  have hB_closed : IsClosed B_balls :=
    ((Set.toFinite _).isClosed_biUnion fun _ _ => isClosed_closedBall).union
      ((Set.toFinite _).image _).isClosed
  have hyB : yc ∉ B_balls := by
    rintro (h | ⟨q, hq, hqe⟩)
    · obtain ⟨p, hp, hmem⟩ := mem_iUnion₂.mp h
      exact hρ2 p p₀ hp (hlt_ne p hp).symm hmem
    · exact hq (T.y_inj (Subtype.ext hqe))
  obtain ⟨r_b, hr_b, hrB⟩ := Metric.isOpen_iff.mp hB_closed.isOpen_compl yc hyB
  have hnear : ∀ u ∈ Metric.ball yc r_b, ∀ p : Fin n, p.1 < m → ρ p < ‖u - (T.y p : Euc 2)‖ :=
    fun u hu p hp => by
      have hnot : u ∉ Metric.closedBall (T.y p : Euc 2) (ρ p) :=
        fun hc => hrB hu (Or.inl (mem_iUnion₂.mpr ⟨p, hp, hc⟩))
      rwa [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
  -- Finite avoided set `Z` in the parameter disc of `F₀`
  set Zdp : Set (Euc 2) := (fun ww : ClosedD2 × ClosedD2 => (ww.1 : Euc 2)) ''
    {ww | ww.1 ≠ ww.2 ∧ F₀.core ww.1 = F₀.core ww.2}
  set ZFF : Set (Euc 2) := ⋃ l ∈ S.erase l₀, (fun ww : ClosedD2 × ClosedD2 => (ww.1 : Euc 2)) ''
    {ww | F₀.core ww.1 = (A.F l).core ww.2}
  set Zg : Set (Euc 2) := (fun q : Fin n => (T.xe q : Euc 2)) '' {q | q ≠ p₀ ∧ T.i q = l₀}
  set ZD : Set (Euc 2) := (fun q : Fin n => (T.x q : Euc 2)) '' {q | q ≠ p₀ ∧ T.i q = l₀}
  set Z : Set (Euc 2) := Zdp ∪ ZFF ∪ Zg ∪ ZD
  have hZ_fin : Z.Finite :=
    (((T.F_dp_fin l₀).image _).union ((Finset.finite_toSet _).biUnion fun l hl =>
      (T.F_F_fin l₀ l (Finset.ne_of_mem_erase hl).symm).image _)).union
      ((Set.toFinite _).image _) |>.union ((Set.toFinite _).image _)
  have hZ_dp : ∀ u₁ u₂ : ClosedD2, u₁ ≠ u₂ → F₀.core u₁ = F₀.core u₂ → u₁.1 ∈ Z ∧ u₂.1 ∈ Z :=
    fun u₁ u₂ hne heq =>
      ⟨Or.inl (Or.inl (Or.inl ⟨(u₁, u₂), ⟨hne, heq⟩, rfl⟩)),
       Or.inl (Or.inl (Or.inl ⟨(u₂, u₁), ⟨hne.symm, heq.symm⟩, rfl⟩))⟩
  have hcl : ∀ w : Euc 2, w ∈ OpenD2 → w ∈ ClosedD2 := fun _ hw => Metric.ball_subset_closedBall hw
  have hxs_Z : (T.x p₀ : Euc 2) ∉ Z := by
    rintro (((h | h) | h) | h)
    · obtain ⟨ww, ⟨hne, heq⟩, hw1⟩ := h
      have h1 : ww.1 = T.x p₀ := Subtype.ext hw1; rw [h1] at hne heq
      exact T.hit_simple p₀ l₀ ww.2 (fun h => hne (congrArg Prod.snd h).symm)
        (heq.symm.trans (T.hit_eq p₀).symm)
    · obtain ⟨l, hl, ww, heq, hw1⟩ := mem_iUnion₂.mp h
      change F₀.core ww.1 = (A.F l).core ww.2 at heq
      have h1 : ww.1 = T.x p₀ := Subtype.ext hw1; rw [h1] at heq
      exact T.hit_simple p₀ l ww.2 (fun h => Finset.ne_of_mem_erase hl (congrArg Prod.fst h))
        (heq.symm.trans (T.hit_eq p₀).symm)
    · obtain ⟨q, ⟨-, hqi⟩, hqe⟩ := h
      exact T.g_avoid_hits p₀ q (T.u q) (by rw [T.g_hit q, hqi, Subtype.ext hqe, ← T.hit_eq p₀])
    · obtain ⟨q, ⟨hq, hqi⟩, hqe⟩ := h
      have h2 : D₁.core (T.y q) = D₁.core (T.y p₀) := by
        rw [T.hit_eq q, T.hit_eq p₀, hqi, Subtype.ext hqe]
      exact T.D₀_dp_F (T.y q) (T.y p₀) l₀ (T.x p₀) (fun h => hq (T.y_inj h)) h2
        (h2.trans (T.hit_eq p₀))
  have hxe_Z : (T.xe p₀ : Euc 2) ∉ Z := by
    rintro (((h | h) | h) | h)
    · obtain ⟨ww, ⟨hne, heq⟩, hw1⟩ := h
      have h1 : ww.1 = T.xe p₀ := Subtype.ext hw1; rw [h1] at hne heq
      exact T.xe_simple_F p₀ l₀ ww.2 (fun h => hne (congrArg Prod.snd h).symm)
        (heq.symm.trans (T.g_hit p₀).symm)
    · obtain ⟨l, hl, ww, heq, hw1⟩ := mem_iUnion₂.mp h
      change F₀.core ww.1 = (A.F l).core ww.2 at heq
      have h1 : ww.1 = T.xe p₀ := Subtype.ext hw1; rw [h1] at heq
      exact T.xe_simple_F p₀ l ww.2 (fun h => Finset.ne_of_mem_erase hl (congrArg Prod.fst h))
        (heq.symm.trans (T.g_hit p₀).symm)
    · obtain ⟨q, ⟨hq, hqi⟩, hqe⟩ := h
      exact T.xe_simple_g p₀ q (T.u q) hq (by rw [T.g_hit q, T.g_hit p₀, hqi, Subtype.ext hqe])
    · obtain ⟨q, ⟨-, hqi⟩, hqe⟩ := h
      exact T.xe_simple_D p₀ (T.y q) (by rw [T.hit_eq q, T.g_hit p₀, hqi, Subtype.ext hqe])
  have hx_ne : (T.x p₀ : Euc 2) ≠ (T.xe p₀ : Euc 2) := fun h =>
    T.g_avoid_hits p₀ p₀ (T.u p₀) (by rw [T.g_hit p₀, ← Subtype.ext h, T.hit_eq p₀])
  -- Enumerate the finitely many tightened strip boxes on `F₀ = A.F l₀`
  let Arcs : Finset (F.D.κ × Bool) := (swarmW04H_finite_arcs_on_disc B.toCollarData l₀).toFinset
  have hArcs_iff : ∀ a : F.D.κ × Bool, a ∈ Arcs ↔ pairArcIndex A F.D.pair a = l₀ :=
    fun a => (swarmW04H_finite_arcs_on_disc B.toCollarData l₀).mem_toFinset
  let e_arc : Fin Arcs.card ≃ {a // a ∈ Arcs} := (Fintype.equivFinOfCardEq (Fintype.card_coe Arcs)).symm
  let ψ : Euc 2 ≃ₜ Euc 2 :=
    if h : 0 < Arcs.card then F.D.stripMap (e_arc ⟨0, h⟩).1.1 (e_arc ⟨0, h⟩).1.2
    else Homeomorph.refl (Euc 2)
  have hψ_sm : ContDiff ℝ ∞ ψ := by
    dsimp only [ψ]; split_ifs; exact F.D.stripSmooth _ _; exact contDiff_id
  have hψinv_sm : ContDiff ℝ ∞ ψ.symm := by
    dsimp only [ψ]; split_ifs; exact F.D.stripInverseSmooth _ _; exact contDiff_id
  have hψ_fix : ∀ u : Euc 2, 1 ≤ ‖u‖ → ψ u = u ∧ ψ.symm u = u := fun u hu => by
    dsimp only [ψ]; split_ifs; exact F.D.stripMap_fix _ _ u hu; exact ⟨rfl, rfl⟩
  have hψ_eq : ∀ j : Fin Arcs.card, ψ = F.D.stripMap (e_arc j).1.1 (e_arc j).1.2 := fun j => by
    have hpos : 0 < Arcs.card := Fin.pos j
    dsimp only [ψ]; split_ifs
    exact F.D.stripMap_same _ _ _ _
      (((hArcs_iff _).mp (e_arc ⟨0, hpos⟩).2).trans ((hArcs_iff _).mp (e_arc j).2).symm)
  let a_b : Fin Arcs.card → ℝ := fun j => 1 / 4 + B.δ_box (e_arc j).1.1 (e_arc j).1.2
  let b_b : Fin Arcs.card → ℝ := fun j => B.δ_box (e_arc j).1.1 (e_arc j).1.2
  let y_b : Fin Arcs.card → ℝ := fun j => F.D.stripY (e_arc j).1.1 (e_arc j).1.2
  let R_box : Fin Arcs.card → Set (Euc 2) := fun j => {w | |w 0| ≤ a_b j ∧ |w 1 - y_b j| ≤ b_b j}
  have hnot_box : ∀ u : ClosedD2, F₀.core u ∉ swarmW04HBandBoxImg B l₀ →
      u.1 ∉ ⋃ j : Fin Arcs.card, ψ '' R_box j := fun u hu hmem => by
    obtain ⟨j, w, hw, hw_eq⟩ := mem_iUnion.mp hmem
    refine hu (mem_iUnion₂.mpr ⟨(e_arc j).1, (e_arc j).2, u, ?_, rfl⟩)
    change (F.D.stripMap (e_arc j).1.1 (e_arc j).1.2).symm u.1 ∈
      swarmW04HBandStripBox F.D (e_arc j).1.1 (e_arc j).1.2 (B.δ_box (e_arc j).1.1 (e_arc j).1.2)
    rw [← hw_eq, hψ_eq j, (F.D.stripMap _ _).symm_apply_apply]; exact hw
  have hbox_sep : ∀ j₁ j₂ : Fin Arcs.card, j₁ ≠ j₂ → b_b j₁ + b_b j₂ < |y_b j₁ - y_b j₂| := by
    intro j₁ j₂ hne
    have hne' : (e_arc j₁).1 ≠ (e_arc j₂).1 := fun h => hne (e_arc.injective (Subtype.ext h))
    have hidx : pairArcIndex A F.D.pair (e_arc j₁).1 = pairArcIndex A F.D.pair (e_arc j₂).1 :=
      ((hArcs_iff _).mp (e_arc j₁).2).trans ((hArcs_iff _).mp (e_arc j₂).2).symm
    have hs1 := F.D.stripSep _ _ _ _ hne' hidx
    have hs2 := F.D.stripSep _ _ _ _ hne'.symm hidx.symm
    rw [abs_sub_comm] at hs2
    have hb1 := B.δ_box_lt_margin (e_arc j₁).1.1 (e_arc j₁).1.2
    have hb2 := B.δ_box_lt_margin (e_arc j₂).1.1 (e_arc j₂).1.2
    have habs : 0 ≤ |F.D.stripY (e_arc j₁).1.1 (e_arc j₁).1.2 - F.D.stripY (e_arc j₂).1.1 (e_arc j₂).1.2| :=
      abs_nonneg _
    dsimp only [b_b, y_b]; linarith only [hs1, hs2, hb1, hb2, habs]
  -- Build embedded box-avoiding mini-disc `F_sub` on `F₀`!
  obtain ⟨b_sub, F_sub, Ψ_sub, U_34, S_far, hΨ_cd, hΨ_bij, hΨ_0, hΨ_half, hFsub_coreMap,
    hFsub_bij, hFsub_inj, hFsub_rng_core, hFsub_rng_fr, _, hSfar_cpt, hSfar_eq, hSfar_disj,
    hFsub_U34⟩ :=
    swarmW04H_exists_miniDisc_avoid_boxes F₀ (T.F_bij l₀) ψ hψ_sm hψinv_sm hψ_fix
      a_b b_b y_b (fun j => by dsimp only [a_b]; linarith [B.δ_box_pos (e_arc j).1.1 (e_arc j).1.2])
      (fun j => B.δ_box_pos _ _) hbox_sep (fun j => swarmW04HBandStripBox_subset_openD2 B _ _)
      hZ_fin hZ_dp
      ⟨T.x_open p₀, fun h => h.elim hxs_Z (hnot_box (T.x p₀) (hx_box p₀))⟩
      ⟨T.xe_open p₀, fun h => h.elim hxe_Z (hnot_box (T.xe p₀) (hxe_box p₀))⟩ hx_ne
  -- Helper: any point in `discCoreMap4D F_sub '' OpenD2` lies in `F₀.core '' (OpenD2 \ (Z ∪ ⋃ ψ '' R_box))`
  have hFsub_mem_Ω : ∀ w : Euc 2, w ∈ OpenD2 →
      ∃ v : ClosedD2, v.1 ∈ OpenD2 \ (Z ∪ ⋃ j : Fin Arcs.card, ψ '' R_box j) ∧
        discCoreMap4D F_sub w = F₀.core v := fun w hw => by
    rw [discCoreMap4D_eq_core F_sub ⟨w, hcl w hw⟩]
    obtain ⟨v, hv, hveq⟩ := hFsub_rng_core ⟨⟨w, hcl w hw⟩, rfl⟩
    exact ⟨v, hv, hveq.symm⟩
  -- Nearby collars meeting `Set.range F₀.framing`
  let J_F : Set F.D.κ := {l | (F.N l ∩ Set.range F₀.framing).Nonempty}
  have hJF_fin : J_F.Finite := F.N_lf.finite_nonempty_inter_compact (swarmW04E_isCompact_range_disc F₀)
  let C_col_F : Set M := ⋃ l ∈ J_F, B.collarExt l '' swarmW04HBandCollarCompact
  have hCcolF_cpt : IsCompact C_col_F := hJF_fin.isCompact_biUnion fun l _ =>
    isCompact_swarmW04HBandCollarCompact.image_of_continuousOn
      ((B.hce_sm l).continuousOn.mono swarmW04HBandCollarCompact_subset_domain)
  let C_avoid : Set M :=
    ((⋃ l ∈ S.erase l₀, Set.range (A.F l).core) ∪
      ⋃ q ∈ {q : Fin n | q ≠ p₀}, Set.range (T.g q).core) ∪ (S_far ∪ C_col_F)
  have hC_cpt : IsCompact C_avoid :=
    (((Finset.finite_toSet _).isCompact_biUnion fun l _ => isCompact_range (A.F l).core.continuous).union
      ((Set.toFinite _).isCompact_biUnion fun q _ => isCompact_range (T.g q).core.continuous)).union
      (hSfar_cpt.union hCcolF_cpt)
  have hC_disj : Disjoint (discCoreMap4D F_sub '' (OpenD2 \ ∅)) C_avoid := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, ⟨hwo, -⟩, rfl⟩ hC
    obtain ⟨v, ⟨_, hv_not⟩, hveq⟩ := hFsub_mem_Ω w hwo
    rcases hC with (h | h) | (h | h)
    · rw [hveq] at h; obtain ⟨l, hl, u, hu⟩ := mem_iUnion₂.mp h
      exact hv_not (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨l, hl, ⟨(v, u), hu.symm, rfl⟩⟩)))))
    · rw [hveq] at h; obtain ⟨q, hq, u, hu⟩ := mem_iUnion₂.mp h
      obtain ⟨hli, -, hz⟩ := T.g_unique q l₀ u v hu
      exact hv_not (Or.inl (Or.inl (Or.inr ⟨q, ⟨hq, hli.symm⟩, by show (T.xe q : Euc 2) = v.1; rw [← hz]⟩)))
    · rw [discCoreMap4D_eq_core F_sub ⟨w, hcl w hwo⟩] at h
      exact Set.disjoint_left.mp hSfar_disj ⟨⟨w, hcl w hwo⟩, rfl⟩ h
    · rw [hveq] at h; obtain ⟨l, -, hl_col⟩ := mem_iUnion₂.mp h
      obtain ⟨side, hside, hbox⟩ := B.collar_core_in_box l₀ v l hl_col
      have ha_mem : (l, side) ∈ Arcs := (hArcs_iff (l, side)).mpr hside
      let j : Fin Arcs.card := e_arc.symm ⟨(l, side), ha_mem⟩
      refine hv_not (Or.inr (mem_iUnion.mpr ⟨j, (F.D.stripMap l side).symm v.1, ?_, ?_⟩))
      · simpa [R_box, a_b, b_b, y_b, j, e_arc.apply_symm_apply, swarmW04HBandStripBox] using hbox
      · rw [hψ_eq j]; simp [j, e_arc.apply_symm_apply]
  -- Core & transversality hypotheses on `F_sub`
  let x_e : Euc 2 := WithLp.toLp 2 ![1 / 2, (0 : ℝ)]
  have hxe_open : x_e ∈ OpenD2 := by
    rw [OpenD2, mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [x_e]; norm_num
  have h0_ne_xe : (0 : Euc 2) ≠ x_e := fun h => by
    have := congrArg (fun q : Euc 2 => q 0) h; simp [x_e] at this
  have hDF_eq : discCoreMap4D D yc = discCoreMap4D F_sub 0 := by
    rw [hFsub_coreMap, Function.comp_apply, hΨ_0, discCoreMap4D_eq_core D (T.y p₀),
      discCoreMap4D_eq_core F₀ (T.x p₀), hρout _ (hnear yc (Metric.mem_ball_self hr_b)), T.hit_eq p₀]
  have hgerm : discCoreMap4D D =ᶠ[𝓝 yc] discCoreMap4D D₁ := by
    filter_upwards [Filter.inter_mem (Metric.ball_mem_nhds yc hr_b)
      (Metric.isOpen_ball.mem_nhds (T.y_open p₀))] with u hu
    rw [discCoreMap4D_eq_core D ⟨u, hcl u hu.2⟩, discCoreMap4D_eq_core D₁ ⟨u, hcl u hu.2⟩]
    exact hρout _ (hnear u hu.1)
  have hDF_tr : manifoldTransverseSign4D P.orient (discCoreMap4D D) (discCoreMap4D F_sub) yc 0 ≠ 0 := by
    rw [swarmW04E_sign_congr_nhds P.orient hgerm, hFsub_coreMap]
    exact swarmW04H_sign_comp_right_ne_zero P.orient
      (by rw [hΨ_0, discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact T.hit_eq p₀)
      (swarmW03_contMDiff_discCoreMap4D F₀).contMDiffAt
      (hΨ_cd.differentiable (by simp) 0) (hΨ_bij 0) (by rw [hΨ_0]; exact T.hit_tr p₀)
  have hgF_eq : (T.g p₀).core (T.u p₀) = discCoreMap4D F_sub x_e := by
    rw [hFsub_coreMap, Function.comp_apply, hΨ_half, discCoreMap4D_eq_core F₀ (T.xe p₀)]
    exact T.g_hit p₀
  have hgF_tr : manifoldTransverseSign4D P.orient (discCoreMap4D F_sub)
      (sphereLocalCoreMap4D (T.g p₀) (T.u p₀)) x_e (sphereLocalCoord4D (T.u p₀)) ≠ 0 := by
    rw [hFsub_coreMap]
    exact swarmW04H_sign_comp_left_ne_zero P.orient
      (swarmW03_contMDiff_discCoreMap4D F₀).contMDiffAt
      (hΨ_cd.differentiable (by simp) x_e) (hΨ_bij x_e) (by rw [hΨ_half]; exact T.g_tr p₀)
  have hFsub_arc_inj : ∀ x₁ x₂ : Euc 2, x₁ ∈ OpenD2 \ ∅ → x₂ ∈ OpenD2 \ ∅ →
      discCoreMap4D F_sub x₁ = discCoreMap4D F_sub x₂ → x₁ = x₂ := fun x₁ x₂ hx1 hx2 heq => by
    rw [discCoreMap4D_eq_core F_sub ⟨x₁, hcl x₁ hx1.1⟩,
        discCoreMap4D_eq_core F_sub ⟨x₂, hcl x₂ hx2.1⟩] at heq
    exact congrArg Subtype.val (hFsub_inj trivial trivial heq)
  have hFsub_no_self : ∀ x₁ ∈ OpenD2 \ ∅, ∀ x₂ : ClosedD2,
      F_sub.core x₂ = discCoreMap4D F_sub x₁ → x₂.1 = x₁ ∨ x₂.1 = yc := fun x₁ hx1 x₂ heq => by
    rw [discCoreMap4D_eq_core F_sub ⟨x₁, hcl x₁ hx1.1⟩] at heq
    exact Or.inl (congrArg Subtype.val (hFsub_inj trivial trivial heq))
  have hD_avoid : ∀ z : ClosedD2, D.core z ∈ discCoreMap4D F_sub '' (OpenD2 \ ∅) → z.1 = yc := by
    rintro z ⟨w, ⟨hwo, -⟩, hw⟩
    obtain ⟨v, ⟨_, hv_not⟩, hveq⟩ := hFsub_mem_Ω w hwo
    rw [hveq] at hw
    obtain ⟨q, hqm, rfl⟩ := hS.clean z l₀ v hw.symm
    by_cases hq : q = p₀
    · rw [hq]
    · exfalso
      have hqm' : m < q.1 := lt_of_le_of_ne hqm fun h => hq (Fin.ext h.symm)
      have hout : ∀ p : Fin n, p.1 < m → ρ p < ‖(T.y q : Euc 2) - T.y p‖ := fun p hp => by
        have := hρ2 p q hp (fun h => by subst h; omega)
        rwa [Metric.mem_closedBall, dist_eq_norm, not_le] at this
      have hval : F₀.core v = (A.F (T.i q)).core (T.x q) := by
        rw [hw, hρout _ hout, T.hit_eq q]
      by_cases hiq : T.i q = l₀
      · rw [hiq] at hval
        by_cases hvx : v = T.x q
        · exact hv_not (Or.inl (Or.inr ⟨q, ⟨hq, hiq⟩, by show (T.x q : Euc 2) = v.1; rw [← hvx]⟩))
        · exact hv_not (Or.inl (Or.inl (Or.inl (Or.inl ⟨(v, T.x q), ⟨hvx, hval⟩, rfl⟩))))
      · exact hv_not (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr
          ⟨T.i q, Finset.mem_erase.mpr ⟨hiq, T.i_mem q⟩, ⟨(v, T.x q), hval, rfl⟩⟩)))))
  have hg_only : ∀ w : SphereS2, (T.g p₀).core w ∈ discCoreMap4D F_sub '' (OpenD2 \ ∅) →
      w = T.u p₀ := by
    rintro w ⟨v, ⟨hvo, -⟩, hv⟩
    obtain ⟨u', -, hu'eq⟩ := hFsub_mem_Ω v hvo
    rw [hu'eq] at hv
    exact (T.g_unique p₀ l₀ w u' hv.symm).2.1
  -- Strictly localize `ρ_cap` inside `{‖u‖ < 13 / 32}`!
  let ρ_cap : ℝ := min (r_b / 2) ((13 / 32 - ‖yc‖) / 2)
  have hρcap_pos : 0 < ρ_cap := lt_min (by linarith) (by linarith [hy_in p₀])
  obtain ⟨D', ρ₀, r_in_t, r_out_t, flip_b, K_arc, U_tube, hρ₀, hρ₀cap, hball, hr_in_t, hr_io, hr_out_t,
      _, hKZ, _, _, hU, hUC, hbij', hout', hin', hinj', htube', hsep1, hsep2, _, hrng', -⟩ :=
    disc_tube_along_guiding_arc_4d P.orient F_sub hFsub_bij D hS.bij (T.g p₀) (T.g_bij p₀)
      (Metric.mem_ball_self one_pos) hxe_open h0_ne_xe Set.finite_empty
      (Set.notMem_empty _) (Set.notMem_empty _) (T.y_open p₀)
      hDF_eq hDF_tr (T.u p₀) hgF_eq hgF_tr hFsub_arc_inj hFsub_no_self (Or.inl hD_avoid) hg_only
      hC_cpt hC_disj (r_tube_max := 1) one_pos (ρ_cap := ρ_cap) hρcap_pos
  have hball_13 : Metric.closedBall yc ρ₀ ⊆ Metric.ball (0 : Euc 2) (13 / 32) := fun u hu => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have hle : ρ₀ ≤ (13 / 32 - ‖yc‖) / 2 := hρ₀cap.trans (min_le_right _ _)
    have htri := norm_sub_norm_le u yc
    rw [mem_ball_zero_iff]; linarith [hy_in p₀]
  have hball_r : Metric.closedBall yc ρ₀ ⊆ Metric.ball yc r_b :=
    Metric.closedBall_subset_ball (lt_of_le_of_lt (hρ₀cap.trans (min_le_left _ _)) (by linarith))
  have htri : ∀ z : ClosedD2, ρ₀ ≤ ‖(z : Euc 2) - yc‖ ∨ ‖(z : Euc 2) - yc‖ < 1 / 2 * ρ₀ ∨
      (1 / 2 * ρ₀ ≤ ‖(z : Euc 2) - yc‖ ∧ ‖(z : Euc 2) - yc‖ < ρ₀) := fun z => by
    rcases le_or_gt ρ₀ ‖(z : Euc 2) - yc‖ with h | h
    · exact Or.inl h
    · rcases lt_or_ge ‖(z : Euc 2) - yc‖ (1 / 2 * ρ₀) with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨h', h⟩)
  have hin_open : ∀ z : ClosedD2, ‖(z : Euc 2) - yc‖ < ρ₀ → (z : Euc 2) ∈ OpenD2 :=
    fun z hz => hball (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.le)
  set Φ : Euc 2 → SphereS2 := zone3SphereParam (T.u p₀) yc flip_b ρ₀
  have hΦinj : Function.Injective Φ := zone3SphereParam_injective (T.u p₀) yc flip_b hρ₀
  set TU : Set M := F_sub.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out_t))
  have hTU_sub_Fsub : TU ⊆ Set.range F_sub.framing := by
    rintro _ ⟨_, ⟨⟨xF, bF⟩, ⟨hxF, hbF⟩, rfl⟩, rfl⟩
    exact ⟨(⟨xF, hcl xF (hKZ hxF).1⟩, ⟨bF, mem_closedBall_zero_iff.mpr
      (le_of_lt (lt_of_lt_of_le (mem_ball_zero_iff.mp hbF) (hr_out_t.trans (min_le_left _ _))))⟩),
      (F_sub.extMap_eq _).symm⟩
  have hTU_int : TU ⊆ F₀.framing '' handleInterior := hTU_sub_Fsub.trans hFsub_rng_fr
  have hTU_fr : TU ⊆ Set.range F₀.framing := hTU_int.trans (Set.image_subset_range _ _)
  have htube : ∀ z : ClosedD2, 1 / 2 * ρ₀ ≤ ‖(z : Euc 2) - yc‖ → ‖(z : Euc 2) - yc‖ < ρ₀ →
      D'.core z ∈ TU := fun z h1 h2 => by
    obtain ⟨xF, hxF, bF, -, hbF, hval⟩ := htube' z h1 h2
    exact ⟨_, ⟨(xF, bF), ⟨hxF, mem_ball_zero_iff.mpr hbF⟩, rfl⟩, hval.symm⟩
  have hTU_g : ∀ q : Fin n, q ≠ p₀ → Disjoint TU (Set.range (T.g q).core) :=
    fun q hq => hUC.mono_right fun _ hv => Or.inl (Or.inr (mem_iUnion₂.mpr ⟨q, hq, hv⟩))
  have hTU_F : ∀ l ∈ S.erase l₀, Disjoint TU (Set.range (A.F l).core) :=
    fun l hl => hUC.mono_right fun _ hv => Or.inl (Or.inl (mem_iUnion₂.mpr ⟨l, hl, hv⟩))
  have hTU_Sfar : Disjoint TU S_far := hUC.mono_right fun _ hv => Or.inr (Or.inl hv)
  have hTU_col : ∀ l : F.D.κ, Disjoint TU (B.collarExt l '' swarmW04HBandCollarCompact) := fun l => by
    by_cases hl : l ∈ J_F
    · exact hUC.mono_right fun _ hv => Or.inr (Or.inr (mem_iUnion₂.mpr ⟨l, hl, hv⟩))
    · rw [Set.disjoint_left]; intro v hvT hvC
      exact hl ⟨v, interior_subset (B.hce_subN l (Set.image_mono swarmW04HBandCollarCompact_subset_domain hvC)), hTU_fr hvT⟩
  -- Double-point finiteness sets (identical to `04E3`)
  set Vg : Set SphereS2 :=
    (Prod.fst '' {wz : SphereS2 × ClosedD2 | (T.g p₀).core wz.1 = D₁.core wz.2}) ∪
      ⋃ q ∈ {q : Fin n | q.1 < m},
        Prod.fst '' {ww : SphereS2 × SphereS2 | (T.g p₀).core ww.1 = (T.g q).core ww.2}
  have hVg : Vg.Finite :=
    ((T.g_D₀_fin p₀).image _).union ((Set.toFinite _).biUnion fun q hq =>
      (T.g_g_fin p₀ q (hlt_ne q hq).symm).image _)
  set Vs : Set SphereS2 :=
    (Prod.fst '' {ww : SphereS2 × SphereS2 | ww.1 ≠ ww.2 ∧ (T.g p₀).core ww.1 = (T.g p₀).core ww.2}) ∪
      (Prod.snd '' {ww : SphereS2 × SphereS2 | ww.1 ≠ ww.2 ∧ (T.g p₀).core ww.1 = (T.g p₀).core ww.2})
  have hVs : Vs.Finite := ((T.g_self_fin p₀).image _).union ((T.g_self_fin p₀).image _)
  set Xin : Set ClosedD2 := (fun z : ClosedD2 => Φ z) ⁻¹' (Vg ∪ Vs)
  have hXin : Xin.Finite := (hVg.union hVs).preimage ((hΦinj.comp Subtype.val_injective).injOn)
  set Xout : Set ClosedD2 := D.core ⁻¹' ((T.g p₀).core '' Vg)
  have hXout : Xout.Finite := swarmW04E_preimage_finite D.core hS.dp_fin (hVg.image _)
  have hcross : ∀ z₁ z₂ : ClosedD2, ‖(z₁ : Euc 2) - yc‖ < 1 / 2 * ρ₀ → ρ₀ ≤ ‖(z₂ : Euc 2) - yc‖ →
      D'.core z₁ = D'.core z₂ → z₁ ∈ Xin ∧ z₂ ∈ Xout ∧ (z₂ : Euc 2) ∈ OpenD2 := fun z₁ z₂ h1 h2 heq => by
    rw [hin' z₁ h1, hout' z₂ h2] at heq
    have hopen : (z₂ : Euc 2) ∈ OpenD2 :=
      swarmW04E_core_open_of_not_bdy D (heq ▸ T.g_bdy p₀ (Φ z₁))
    have hΦV : Φ z₁ ∈ Vg := by
      rcases hTu_mem z₂ with (⟨z', hz'⟩ | h) | h
      · exact Or.inl ⟨(Φ z₁, z'), heq.trans hz'.symm, rfl⟩
      · exfalso; obtain ⟨p, hp, hmem⟩ := mem_iUnion₂.mp h
        exact Set.disjoint_left.mp (hTu p p₀ (hlt_ne p hp)) hmem ⟨Φ z₁, heq⟩
      · obtain ⟨p, hp, w', hw'⟩ := mem_iUnion₂.mp h
        exact Or.inr (mem_iUnion₂.mpr ⟨p, hp, ⟨(Φ z₁, w'), heq.trans hw'.symm, rfl⟩⟩)
    exact ⟨Or.inl hΦV, ⟨Φ z₁, hΦV, heq⟩, hopen⟩
  refine ⟨D', ⟨hbij', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- balls inside `ball 0 (13/32)`
    refine ⟨Function.update ρ p₀ ρ₀, fun p hp => ?_, fun p q hp hq => ?_, fun p q hp hq hpq => ?_,
      fun z hz => ?_⟩
    · by_cases hpp : p = p₀
      · subst hpp; rw [Function.update_self]; exact ⟨hρ₀, hball_13⟩
      · rw [Function.update_of_ne hpp]
        exact hρ1 p (lt_of_le_of_ne (Nat.lt_succ_iff.mp hp) fun h => hpp (Fin.ext h))
    · by_cases hpp : p = p₀
      · subst hpp; rw [Function.update_self]
        exact fun hmem => hrB (hball_r hmem) (Or.inr ⟨q, hq, rfl⟩)
      · rw [Function.update_of_ne hpp]
        exact hρ2 p q (lt_of_le_of_ne (Nat.lt_succ_iff.mp hp) fun h => hpp (Fin.ext h)) hq
    · have hfar : ∀ q : Fin n, q.1 < m →
          Disjoint (Metric.closedBall yc ρ₀) (Metric.closedBall (T.y q : Euc 2) (ρ q)) :=
        fun q hq' => Set.disjoint_left.mpr fun _ hv hv' =>
          hrB (hball_r hv) (Or.inl (mem_iUnion₂.mpr ⟨q, hq', hv'⟩))
      by_cases hpp : p = p₀
      · subst hpp; rw [Function.update_self, Function.update_of_ne (Ne.symm hpq)]
        exact hfar q (lt_of_le_of_ne (Nat.lt_succ_iff.mp hq) fun h => hpq (Fin.ext h.symm))
      · by_cases hqq : q = p₀
        · subst hqq; rw [Function.update_self, Function.update_of_ne hpp]
          exact (hfar p (lt_of_le_of_ne (Nat.lt_succ_iff.mp hp) fun h => hpp (Fin.ext h))).symm
        · rw [Function.update_of_ne hpp, Function.update_of_ne hqq]
          exact hρ3 p q (lt_of_le_of_ne (Nat.lt_succ_iff.mp hp) fun h => hpp (Fin.ext h))
            (lt_of_le_of_ne (Nat.lt_succ_iff.mp hq) fun h => hqq (Fin.ext h)) hpq
    · have h0 := hz p₀ (Nat.lt_succ_self m); rw [Function.update_self] at h0
      rw [hout' z h0.le]
      exact hρout z fun p hp => by
        have := hz p (Nat.lt_succ_of_lt hp); rwa [Function.update_of_ne (hlt_ne p hp)] at this
  · -- core range + collar avoidance of `Tu`
    refine ⟨Function.update Tu p₀ TU, fun p q hpq => ?_, fun p => ?_, fun p l => ?_, fun z => ?_⟩
    · by_cases hpp : p = p₀
      · subst hpp; rw [Function.update_self]; exact hTU_g q (Ne.symm hpq)
      · rw [Function.update_of_ne hpp]; exact hTu p q hpq
    · by_cases hpp : p = p₀
      · subst hpp; rw [Function.update_self]; exact hTU_int
      · rw [Function.update_of_ne hpp]; exact hTuI p
    · by_cases hpp : p = p₀
      · subst hpp; rw [Function.update_self]; exact hTU_col l
      · rw [Function.update_of_ne hpp]; exact hTu_col p l
    · rcases htri z with h | h | ⟨h1, h2⟩
      · rw [hout' z h]
        rcases hTu_mem z with (h' | h') | h'
        · exact Or.inl (Or.inl h')
        · obtain ⟨p, hp, hmem⟩ := mem_iUnion₂.mp h'
          exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨p, Nat.lt_succ_of_lt hp,
            by rw [Function.update_of_ne (hlt_ne p hp)]; exact hmem⟩))
        · obtain ⟨p, hp, hmem⟩ := mem_iUnion₂.mp h'
          exact Or.inr (mem_iUnion₂.mpr ⟨p, Nat.lt_succ_of_lt hp, hmem⟩)
      · rw [hin' z h]; exact Or.inr (mem_iUnion₂.mpr ⟨p₀, Nat.lt_succ_self m, ⟨Φ z, rfl⟩⟩)
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨p₀, Nat.lt_succ_self m,
          by rw [Function.update_self]; exact htube z h1 h2⟩))
  · -- clean against all `A.F l`
    intro z l w hzw
    rcases htri z with h | h | ⟨h1, h2⟩
    · rw [hout' z h] at hzw
      obtain ⟨q, hqm, rfl⟩ := hS.clean z l w hzw
      refine ⟨q, Nat.succ_le_of_lt (lt_of_le_of_ne hqm fun hq => ?_), rfl⟩
      rw [show q = p₀ from Fin.ext hq.symm] at h
      have : ‖(T.y p₀ : Euc 2) - yc‖ = 0 := by rw [hyc_def, sub_self, norm_zero]
      linarith
    · exfalso; rw [hin' z h] at hzw
      exact zone3SphereParam_ne_pole (T.u p₀) yc flip_b ρ₀ (z : Euc 2)
        (T.g_unique p₀ l (Φ z) w hzw).2.1
    · exfalso
      by_cases hl : l = l₀
      · subst hl
        by_cases hwU : w.1 ∈ U_34
        · obtain ⟨xF, hxF, bF, hb1, hb2, hval⟩ := htube' z h1 h2
          exact hFsub_U34 xF (hKZ hxF).1 bF (lt_trans hr_in_t hb1)
            (lt_of_lt_of_le hb2 (hr_out_t.trans (min_le_left _ _))) w hwU (hval.symm.trans hzw)
        · exact Set.disjoint_left.mp hTU_Sfar (htube z h1 h2)
            (hSfar_eq ▸ ⟨w, hwU, hzw.symm⟩)
      · by_cases hlS : l ∈ S
        · exact Set.disjoint_left.mp (hTU_F l (Finset.mem_erase.mpr ⟨hl, hlS⟩))
            (htube z h1 h2) ⟨w, hzw.symm⟩
        · exact Set.disjoint_left.mp (T.S_rel p₀ l hlS) ⟨w, hzw.symm⟩ (hTU_fr (htube z h1 h2))
  · -- finite double points
    refine (((hS.dp_fin.union (hXin.prod hXin)).union (hXin.prod hXout)).union
      (hXout.prod hXin)).subset ?_
    rintro ⟨z₁, z₂⟩ ⟨hne, heq⟩
    change z₁ ≠ z₂ at hne; change D'.core z₁ = D'.core z₂ at heq
    rcases htri z₁ with a1 | a1 | ⟨a1, b1⟩ <;> rcases htri z₂ with a2 | a2 | ⟨a2, b2⟩
    · exact Or.inl (Or.inl (Or.inl ⟨hne, by rw [← hout' z₁ a1, ← hout' z₂ a2]; exact heq⟩))
    · obtain ⟨h1, h2, -⟩ := hcross z₂ z₁ a2 a1 heq.symm; exact Or.inr ⟨h2, h1⟩
    · exact absurd (heq.symm.trans (hout' z₁ a1)) (hsep1 z₂ z₁ a2 b2 a1)
    · obtain ⟨h1, h2, -⟩ := hcross z₁ z₂ a1 a2 heq; exact Or.inl (Or.inr ⟨h1, h2⟩)
    · have hΦne : Φ z₁ ≠ Φ z₂ := fun h => hne (Subtype.ext (hΦinj h))
      rw [hin' z₁ a1, hin' z₂ a2] at heq
      exact Or.inl (Or.inl (Or.inr ⟨Or.inr (Or.inl ⟨(Φ z₁, Φ z₂), ⟨hΦne, heq⟩, rfl⟩),
        Or.inr (Or.inr ⟨(Φ z₁, Φ z₂), ⟨hΦne, heq⟩, rfl⟩)⟩))
    · exact absurd heq.symm (hsep2 z₂ z₁ a2 b2 a1)
    · exact absurd (heq.trans (hout' z₂ a2)) (hsep1 z₁ z₂ a1 b1 a2)
    · exact absurd heq (hsep2 z₁ z₂ a1 b1 a2)
    · exact absurd (hinj' ⟨a1, b1⟩ ⟨a2, b2⟩ heq) hne
  · -- open double points
    intro z₁ z₂ hne heq
    rcases htri z₁ with a1 | a1 | ⟨a1, b1⟩ <;> rcases htri z₂ with a2 | a2 | ⟨a2, b2⟩
    · exact hS.dp_open z₁ z₂ hne (by rw [← hout' z₁ a1, ← hout' z₂ a2]; exact heq)
    · exact ⟨(hcross z₂ z₁ a2 a1 heq.symm).2.2, hin_open z₂ (by linarith)⟩
    · exact absurd (heq.symm.trans (hout' z₁ a1)) (hsep1 z₂ z₁ a2 b2 a1)
    · exact ⟨hin_open z₁ (by linarith), (hcross z₁ z₂ a1 a2 heq).2.2⟩
    · exact ⟨hin_open z₁ (by linarith), hin_open z₂ (by linarith)⟩
    · exact absurd heq.symm (hsep2 z₂ z₁ a2 b2 a1)
    · exact absurd (heq.trans (hout' z₂ a2)) (hsep1 z₁ z₂ a1 b1 a2)
    · exact absurd heq (hsep2 z₁ z₂ a1 b1 a2)
    · exact absurd (hinj' ⟨a1, b1⟩ ⟨a2, b2⟩ heq) hne
  · -- framing range
    intro v hv
    rcases hrng' hv with (h | h) | h
    · rcases hS.frange h with h' | h'
      · exact Or.inl h'
      · obtain ⟨p, hp, hmem⟩ := mem_iUnion₂.mp h'
        exact Or.inr (mem_iUnion₂.mpr ⟨p, Nat.lt_succ_of_lt hp, hmem⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨p₀, Nat.lt_succ_self m, Or.inl (hTU_fr (hU h))⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨p₀, Nat.lt_succ_self m, Or.inr h⟩)
  · -- central core clear of ALL `B.collarExt l '' swarmW04HBandCollarCompact`
    intro z l hz
    rcases htri z with h | h | ⟨h1, h2⟩
    · rw [hout' z h]; exact hS.central_clear z l hz
    · rw [hin' z h]; exact Set.disjoint_left.mp (hg_col p₀ l) ⟨Φ z, rfl⟩
    · exact Set.disjoint_left.mp (hTU_col l) (htube z h1 h2)

/-- **Band-localized, box-avoiding tubing chain**: tubes all `n` hits of `D₁` strictly inside
`{‖u‖ < 13 / 32}`, avoiding every `B.collarExt l '' swarmW04HBandCollarCompact` on `{‖u‖ < 13 / 32}`
and fixing `D₁.core` verbatim on `{13 / 32 ≤ ‖u‖ ≤ 1}`. -/
theorem swarmW04H_tube_chain_band {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {F : SwarmW04HBandWholeFamily A} (B : SwarmW04HBandCollarSetup F)
    {S : Finset ι} {b₀ : FramedDiskBoundary M K} {D₁ : CInfFramedDisc b₀} {n : ℕ}
    (T : SwarmW04ETubeData P.orient A.F S D₁ n)
    (hy_in : ∀ p : Fin n, ‖(T.y p : Euc 2)‖ < 13 / 32)
    (hx_box : ∀ p : Fin n, (A.F (T.i p)).core (T.x p) ∉ swarmW04HBandBoxImg B (T.i p))
    (hxe_box : ∀ p : Fin n, (A.F (T.i p)).core (T.xe p) ∉ swarmW04HBandBoxImg B (T.i p))
    (hD₁_clear : ∀ (z : ClosedD2) (l : F.D.κ), ‖(z : Euc 2)‖ < 13 / 32 →
      D₁.core z ∉ B.collarExt l '' swarmW04HBandCollarCompact)
    (hg_col : ∀ p : Fin n, ∀ l : F.D.κ,
      Disjoint (Set.range (T.g p).core) (B.collarExt l '' swarmW04HBandCollarCompact)) :
    ∃ D : CInfFramedDisc b₀, SwarmW04EDiscBij D ∧
      (∀ (z : ClosedD2) l (w : ClosedD2), D.core z ≠ (A.F l).core w) ∧
      {zz : ClosedD2 × ClosedD2 | zz.1 ≠ zz.2 ∧ D.core zz.1 = D.core zz.2}.Finite ∧
      (∀ z₁ z₂ : ClosedD2, z₁ ≠ z₂ → D.core z₁ = D.core z₂ →
        (z₁ : Euc 2) ∈ OpenD2 ∧ (z₂ : Euc 2) ∈ OpenD2) ∧
      Set.range D.framing ⊆ Set.range D₁.framing ∪
        ⋃ p, (Set.range (A.F (T.i p)).framing ∪ Set.range (T.g p).framing) ∧
      (∀ z : ClosedD2, D.core z ∈ Set.range D₁.core ∪
        (⋃ p, (A.F (T.i p)).framing '' handleInterior) ∪ ⋃ p, Set.range (T.g p).core) ∧
      (∀ z : ClosedD2, (13 / 32 : ℝ) ≤ ‖(z : Euc 2)‖ → D.core z = D₁.core z) ∧
      (∀ (z : ClosedD2) (l : F.D.κ), ‖(z : Euc 2)‖ < 13 / 32 →
        D.core z ∉ B.collarExt l '' swarmW04HBandCollarCompact) := by
  have hzero : SwarmW04HBandChainState B T 0 D₁ :=
    ⟨T.D₀_bij, ⟨fun _ => 1, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl⟩,
     ⟨fun _ => ∅, fun _ _ _ => Set.empty_disjoint _, fun _ => Set.empty_subset _,
      fun _ _ => Set.empty_disjoint _, fun z => Or.inl (Or.inl ⟨z, rfl⟩)⟩,
     fun z l w h => let ⟨p, hp⟩ := T.hit_all z l w h; ⟨p, Nat.zero_le _, hp⟩,
     T.D₀_dp_fin, T.D₀_dp_open, fun _ h => Or.inl h, hD₁_clear⟩
  have key : ∀ m : ℕ, m ≤ n → ∃ D : CInfFramedDisc b₀, SwarmW04HBandChainState B T m D := by
    intro m; induction m with
    | zero => exact fun _ => ⟨D₁, hzero⟩
    | succ m ih =>
      intro hm; obtain ⟨D, hD⟩ := ih (Nat.le_of_succ_le hm)
      exact hD.step B T hy_in hx_box hxe_box hg_col (Nat.lt_of_succ_le hm)
  obtain ⟨D, hD⟩ := key n le_rfl
  obtain ⟨ρ, hρ1, -, -, hρout⟩ := hD.balls
  obtain ⟨Tu, -, hTuI, -, hTu_mem⟩ := hD.rng
  refine ⟨D, hD.bij, fun z l w h => ?_, hD.dp_fin, hD.dp_open, ?_, fun z => ?_, fun z hz => ?_,
    hD.central_clear⟩
  · obtain ⟨q, hq, -⟩ := hD.clean z l w h; exact absurd q.2 (not_lt.mpr hq)
  · intro v hv; rcases hD.frange hv with h | h
    · exact Or.inl h
    · obtain ⟨p, -, hp⟩ := mem_iUnion₂.mp h; exact Or.inr (mem_iUnion.mpr ⟨p, hp⟩)
  · rcases hTu_mem z with (h | h) | h
    · exact Or.inl (Or.inl h)
    · obtain ⟨p, -, hp⟩ := mem_iUnion₂.mp h; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨p, hTuI p hp⟩))
    · obtain ⟨p, -, hp⟩ := mem_iUnion₂.mp h; exact Or.inr (mem_iUnion.mpr ⟨p, hp⟩)
  · refine hρout z fun p hp => ?_
    by_contra hle; push Not at hle
    have hmem : (z : Euc 2) ∈ Metric.ball (0 : Euc 2) (13 / 32) :=
      (hρ1 p hp).2 (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hle)
    rw [mem_ball_zero_iff] at hmem; linarith

end BandTubeChain

/-! ## Section 4: Per-Pair Band-Localized Whitney Disc (`r_in = 13/32`, `bandStart = 15/32`) -/

section PerPairLocalized

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Per-pair band-localized Whitney disc builder on `B : SwarmW04HBandCollarSetup F`, fixing
`(B.D₀ k).framing` verbatim on `{15 / 32 ≤ ‖p.1‖ ≤ 1}` and `(B.D₀ k).core` verbatim on
`{13 / 32 ≤ ‖x‖ ≤ 1}`, with central core `{‖x‖ < 13 / 32}` avoiding every
`B.collarExt l '' swarmW04HBandCollarCompact`. -/
theorem swarmW04H_bandLocalized_pair {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {F : SwarmW04HBandWholeFamily A} (B : SwarmW04HBandCollarSetup F) (k : F.D.κ) :
    ∃ Wd : CInfFramedDisc (B.b_W k),
      HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range Wd.framing) ∧
      ((F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D ∩ Set.range Wd.framing).Nonempty ∧
      SwarmW04EDiscBij Wd ∧
      (∀ x y : ClosedD2, x ≠ y → Wd.core x = Wd.core y →
        (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Wd.core p.1 = Wd.core p.2}.Finite ∧
      (∀ p : StandardHandle, (15 / 32 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        Wd.framing p = (B.D₀ k).framing p) ∧
      (∀ x : ClosedD2, (13 / 32 : ℝ) ≤ ‖(x : Euc 2)‖ →
        Wd.core x = (B.D₀ k).core x) ∧
      (∀ (x : ClosedD2) (l : F.D.κ), ‖(x : Euc 2)‖ < 13 / 32 →
        Wd.core x ∉ B.collarExt l '' swarmW04HBandCollarCompact) := by
  classical
  have hD₀_cpt : IsCompact (Set.range (B.D₀ k).framing) := swarmW04E_isCompact_range_disc (B.D₀ k)
  -- Step 1: Compact obstacle `C_dp` of nearby collars and strip boxes for `04E8` push
  let J_col : Set F.D.κ := insert k {l | (F.N l ∩ Set.range (B.D₀ k).framing).Nonempty}
  have hJcol_fin : J_col.Finite := (F.N_lf.finite_nonempty_inter_compact hD₀_cpt).insert k
  let I_box : Set ι := {j | (Set.range (A.F j).framing ∩ Set.range (B.D₀ k).framing).Nonempty}
  have hIbox_fin : I_box.Finite :=
    (A.FG_lf.finite_nonempty_inter_compact hD₀_cpt).subset fun j ⟨v, hvF, hvD⟩ =>
      ⟨v, Or.inl hvF, hvD⟩
  let C_dp : Set M :=
    (⋃ l ∈ J_col, B.collarExt l '' swarmW04HBandCollarCompact) ∪
      (⋃ j ∈ I_box, swarmW04HBandBoxImg B j)
  have hCdp_closed : IsClosed C_dp :=
    ((hJcol_fin.isCompact_biUnion fun l _ =>
      isCompact_swarmW04HBandCollarCompact.image_of_continuousOn
        ((B.hce_sm l).continuousOn.mono swarmW04HBandCollarCompact_subset_domain)).union
      (hIbox_fin.isCompact_biUnion fun j _ => isCompact_swarmW04HBandBoxImg B j)).isClosed
  have hD₀_av_dp : ∀ z : ClosedD2, ‖(z : Euc 2)‖ < 13 / 32 → (B.D₀ k).core z ∉ C_dp := by
    intro z hz hmem
    rcases hmem with h | h
    · obtain ⟨l, -, hl⟩ := mem_iUnion₂.mp h
      by_cases hlk : k = l
      · subst hlk; exact B.D₀_own_clear k z hz hl
      · exact B.D₀_foreign_clear k l hlk z hl
    · obtain ⟨j, -, hj⟩ := mem_iUnion₂.mp h
      exact swarmW04HBandBoxImg_disj_D₀ B k j z hj
  obtain ⟨D₁, hGP₁, hr₁, hfix₁, hav₁⟩ :=
    swarmW04H_exists_dpAvoid_band A (B.D₀ k) (B.D₀_GP0 k) (B.D₀_disj_bdy k) (r_in := 13 / 32)
      (by norm_num) hCdp_closed hD₀_av_dp (fun zz hzz => (B.D₀_dp_central k zz.1 zz.2 hzz.1 hzz.2.1).2)
  have hD₁_clear : ∀ (z : ClosedD2) (l : F.D.κ), ‖(z : Euc 2)‖ < 13 / 32 →
      D₁.core z ∉ B.collarExt l '' swarmW04HBandCollarCompact := fun z l hz hmem => by
    by_cases hl : l ∈ J_col
    · exact hav₁ z hz (Or.inl (mem_iUnion₂.mpr ⟨l, hl, hmem⟩))
    · exact hl (Or.inr ⟨D₁.core z,
        interior_subset (B.hce_subN l (Set.image_mono swarmW04HBandCollarCompact_subset_domain hmem)),
        hr₁ (D₁.range_core_subset ⟨z, rfl⟩)⟩)
  have hD₁_box : ∀ (z : ClosedD2) (j : ι), D₁.core z ∉ swarmW04HBandBoxImg B j := fun z j hmem => by
    by_cases hz : ‖(z : Euc 2)‖ < 13 / 32
    · by_cases hj : j ∈ I_box
      · exact hav₁ z hz (Or.inr (mem_iUnion₂.mpr ⟨j, hj, hmem⟩))
      · exact hj ⟨D₁.core z, swarmW04HBandBoxImg_subset_framing B j hmem,
          hr₁ (D₁.range_core_subset ⟨z, rfl⟩)⟩
    · rw [hfix₁ z (le_of_not_gt hz)] at hmem
      exact swarmW04HBandBoxImg_disj_D₀ B k j z hmem
  -- Step 2: Tube data with dual push-offs thinned away from all nearby collars & strip boxes
  let K_G (S : Finset ι) : Set M := ⋃ l ∈ S, Set.range (A.G l).framing
  have hKG_cpt : ∀ S : Finset ι, IsCompact (K_G S) := fun S =>
    (Finset.finite_toSet S).isCompact_biUnion fun l _ => swarmW04E_isCompact_range_sphere (A.G l)
  let J_G (S : Finset ι) : Set F.D.κ := {l | (F.N l ∩ K_G S).Nonempty}
  have hJG_fin : ∀ S : Finset ι, (J_G S).Finite :=
    fun S => F.N_lf.finite_nonempty_inter_compact (hKG_cpt S)
  let C_extra (S : Finset ι) : Set M :=
    (⋃ l ∈ J_G S, B.collarExt l '' swarmW04HBandCollarCompact) ∪
      (⋃ j ∈ S, swarmW04HBandBoxImg B j)
  obtain ⟨S, n, T, hgbdy, hgsub, hgdisj⟩ :=
    swarmW04H_exists_tubeData_avoid A hGP₁ C_extra
      (fun S => ((hJG_fin S).isCompact_biUnion fun l _ =>
        isCompact_swarmW04HBandCollarCompact.image_of_continuousOn
          ((B.hce_sm l).continuousOn.mono swarmW04HBandCollarCompact_subset_domain)).union
        ((Finset.finite_toSet S).isCompact_biUnion fun j _ => isCompact_swarmW04HBandBoxImg B j))
      (fun S l u hu => by
        rcases hu with h | h
        · obtain ⟨m, -, hm⟩ := mem_iUnion₂.mp h
          exact Set.disjoint_left.mp (F.N_avoid m)
            (interior_subset (B.hce_subN m (Set.image_mono swarmW04HBandCollarCompact_subset_domain hm)))
            (Or.inr (mem_iUnion.mpr ⟨l, u, rfl⟩))
        · obtain ⟨j, -, hj⟩ := mem_iUnion₂.mp h
          exact swarmW04HBandBoxImg_disj_G B j l u hj)
  -- Step 3: Box-avoiding, band-localized tubing chain strictly inside `{‖u‖ < 13 / 32}`
  have hy_in : ∀ p : Fin n, ‖(T.y p : Euc 2)‖ < 13 / 32 := fun p => by
    by_contra hge; push Not at hge
    have hhit := T.hit_eq p; rw [hfix₁ (T.y p) hge] at hhit
    exact absurd (B.D₀_hitF_central k (T.y p) (T.i p) (T.x p) hhit) (not_lt.mpr hge)
  have hx_box : ∀ p : Fin n, (A.F (T.i p)).core (T.x p) ∉ swarmW04HBandBoxImg B (T.i p) :=
    fun p => by rw [← T.hit_eq p]; exact hD₁_box (T.y p) (T.i p)
  have hxe_box : ∀ p : Fin n, (A.F (T.i p)).core (T.xe p) ∉ swarmW04HBandBoxImg B (T.i p) :=
    fun p hmem => by
      rw [← T.g_hit p] at hmem
      exact Set.disjoint_left.mp (hgdisj p) ((T.g p).range_core_subset ⟨T.u p, rfl⟩)
        (Or.inr (mem_iUnion₂.mpr ⟨T.i p, T.i_mem p, hmem⟩))
  have hg_col : ∀ p : Fin n, ∀ l : F.D.κ,
      Disjoint (Set.range (T.g p).core) (B.collarExt l '' swarmW04HBandCollarCompact) := fun p l => by
    by_cases hl : l ∈ J_G S
    · exact (hgdisj p).mono (T.g p).range_core_subset
        fun _ hv => Or.inl (mem_iUnion₂.mpr ⟨l, hl, hv⟩)
    · rw [Set.disjoint_left]; intro v hvG hvC
      exact hl ⟨v, interior_subset (B.hce_subN l (Set.image_mono swarmW04HBandCollarCompact_subset_domain hvC)),
        mem_iUnion₂.mpr ⟨T.i p, T.i_mem p, hgsub p ((T.g p).range_core_subset hvG)⟩⟩
  obtain ⟨D₂, hbij₂, hclean₂, hdpfin₂, hdpopen₂, hfr₂, hcore₂_mem, hfix₂, hclear₂⟩ :=
    swarmW04H_tube_chain_band B T hy_in hx_box hxe_box hD₁_clear hg_col
  -- Step 4: Annulus framing restoration on `{15 / 32 ≤ ‖p.1‖ ≤ 1}` avoiding `stage3WhitneyObstacle P A.F`
  have hZ_cl : IsClosed (stage3WhitneyObstacle P A.F) :=
    P.isClosed_K_union_bdy.union (swarmW04E_isClosed_coreUnion A)
  have hD₂_obs : ∀ x : ClosedD2, D₂.core x ∉ stage3WhitneyObstacle P A.F := by
    intro x hx
    rcases hx with (hK | hB) | hF
    · exact Set.disjoint_left.mp D₂.disjoint_K (D₂.range_core_subset ⟨x, rfl⟩) hK
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hB
      rcases hcore₂_mem x with (⟨z, hz⟩ | h) | h
      · exact hGP₁.bdy_avoid z (hz ▸ hB)
      · obtain ⟨p, hp⟩ := mem_iUnion.mp h
        by_cases hlp : l = T.i p
        · rw [hlp] at hl; exact Set.disjoint_left.mp (A.F_int_disj_bdy (T.i p)) hp hl
        · exact Set.disjoint_left.mp (A.F_disj_bdy_ne (T.i p) l (Ne.symm hlp))
            (Set.image_subset_range _ _ hp) hl
      · obtain ⟨p, w, hw⟩ := mem_iUnion.mp h
        exact hgbdy p w (hw ▸ hB)
    · obtain ⟨i, y, hy⟩ := mem_iUnion.mp hF
      exact hclean₂ x i y hy.symm
  have hband_obs : ∀ p : StandardHandle, (13 / 32 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (B.D₀ k).framing p ∉ stage3WhitneyObstacle P A.F := fun p hp hmem => by
    rw [B.D₀_collar_match k p hp] at hmem
    have hdom : euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2)) ∈ close2CollarDomain :=
      swarmW04HBandCollarCompact_subset_domain (halfHandle_mem_bandCollarCompact hp)
    rw [B.hce_obs k _ hdom] at hmem
    refine close2CollarEmbed_inner_disj_sheets (B.hr_e_pos k) (B.hr_e_le k) ?_ hmem
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [norm_le_one_of_closedD2 p.1]
  let Ω₀ : Set Euc4 :=
    {z : Euc4 | (3 / 8 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ < 17 / 16 ∧ ‖(euc4ToEuc2Prod z).2‖ < 17 / 16}
  have hΩ₀_open : IsOpen Ω₀ :=
    (isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.comp euc4ProdCLE.continuous))).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp euc4ProdCLE.continuous)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp euc4ProdCLE.continuous)) continuous_const))
  let S_half : Euc4 ≃L[ℝ] Euc4 :=
    { toFun := fun z => euc2ProdToEuc4 ((1 / 2 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
      invFun := fun z => euc2ProdToEuc4 ((2 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod] <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod] <;> ring
      left_inv := fun z => by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod]
      right_inv := fun z => by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod]
      continuous_toFun := continuous_euc2ProdToEuc4.comp
        (((continuous_fst.comp euc4ProdCLE.continuous).const_smul (1 / 2 : ℝ)).prodMk
          (continuous_snd.comp euc4ProdCLE.continuous))
      continuous_invFun := continuous_euc2ProdToEuc4.comp
        (((continuous_fst.comp euc4ProdCLE.continuous).const_smul (2 : ℝ)).prodMk
          (continuous_snd.comp euc4ProdCLE.continuous)) }
  have hSh_dom : ∀ z ∈ Ω₀, S_half z ∈ close2CollarDomain := fun z hz => by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [S_half, ContinuousLinearEquiv.coe_mk,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    · linarith [hz.1]
    · linarith [hz.2.1]
    · linarith [hz.2.2]
  have hD₀_eq_Sh : ∀ z ∈ Ω₀, (B.D₀ k).extMap z = B.collarExt k (S_half z) := fun z hz => by
    have := B.D₀_ext_collar_match k (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 hz.1 hz.2.1 hz.2.2
    rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at this
  have hD₀_inj : Set.InjOn (B.D₀ k).extMap Ω₀ := fun z₁ hz₁ z₂ hz₂ hEq => by
    rw [hD₀_eq_Sh z₁ hz₁, hD₀_eq_Sh z₂ hz₂] at hEq
    exact S_half.injective (B.hce_inj k (hSh_dom z₁ hz₁) (hSh_dom z₂ hz₂) hEq)
  have hD₀_bij : ∀ z ∈ Ω₀,
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((B.D₀ k).extMap z) ∘ (B.D₀ k).extMap) z) :=
    fun z hz => by
      have hev : (B.D₀ k).extMap =ᶠ[𝓝 z] fun w => B.collarExt k (S_half w) :=
        Filter.eventually_of_mem (hΩ₀_open.mem_nhds hz) hD₀_eq_Sh
      rw [hev.eq_of_nhds, (hev.fun_comp (chartAt Euc4 (B.collarExt k (S_half z)))).fderiv_eq]
      exact swarmW04D_bij_comp
        ((B.hce_sm k).contMDiffAt (isOpen_close2CollarDomain.mem_nhds (hSh_dom z hz)))
        (B.hce_bij k _ (hSh_dom z hz)) S_half.differentiableAt
        (by rw [S_half.hasFDerivAt.fderiv]; exact S_half.bijective)
  obtain ⟨D_new, hcore_new, hband_new, hbij_new, hobs_new, hrng_new⟩ :=
    swarmW04H_restore_band_framing (B.D₀ k) D₂ hbij₂ (r_in := 13 / 32) (r_band := 15 / 32)
      (by norm_num) (by norm_num) (by norm_num) hΩ₀_open
      (fun _ hz => ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩)
      hD₀_inj hD₀_bij (fun x hx => (hfix₂ x hx).trans (hfix₁ x hx))
      hZ_cl hD₂_obs hband_obs
  let Wd : CInfFramedDisc (B.b_W k) :=
    swarmW04CReobstacle D_new (B.b_W k) (fun p => (B.b₀_map_eq k p).symm) hobs_new
  have hWd_core : ∀ x : ClosedD2, Wd.core x = D₂.core x := fun x =>
    congrArg (fun f : C(ClosedD2, M) => f x) hcore_new
  have hWd_range : Set.range Wd.framing ⊆
      (F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D ∪
        ⋃ l ∈ Set.range T.i, (Set.range (A.F l).framing ∪ Set.range (A.G l).framing) := by
    intro v hv
    rw [swarmW04CReobstacle_framing] at hv
    rcases hrng_new hv with h | ⟨q, -, rfl⟩
    · rcases hfr₂ h with h' | h'
      · exact Or.inl (B.D₀_range_W k (hr₁ h'))
      · obtain ⟨p, hp⟩ := mem_iUnion.mp h'
        refine Or.inr (mem_iUnion₂.mpr ⟨T.i p, ⟨p, rfl⟩, ?_⟩)
        exact hp.elim Or.inl (fun hg => Or.inr (hgsub p hg))
    · exact Or.inl (B.D₀_range_W k ⟨q, rfl⟩)
  have hsmall : HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range Wd.framing) :=
    swarmW04E_small_of_range A (F.W k).small (by
      rintro _ ⟨p, rfl⟩
      exact ⟨D₁.core (T.y p), by rw [T.hit_eq p]; exact (A.F (T.i p)).range_core_subset ⟨_, rfl⟩,
        B.D₀_range_W k (hr₁ (D₁.range_core_subset ⟨_, rfl⟩))⟩) hWd_range
  have hanch : ((F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D ∩
      Set.range Wd.framing).Nonempty := by
    let x₀ : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
    have hx₀n : ‖x₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [x₀]
    let p₀ : attachingRegion :=
      ⟨(⟨x₀, mem_closedBall_zero_iff.mpr hx₀n.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
       mem_sphere_zero_iff_norm.mpr hx₀n⟩
    refine ⟨Wd.framing p₀.1, ?_, ⟨p₀.1, rfl⟩⟩
    rw [Wd.agrees_boundary p₀, ← B.b₀_map_eq k p₀, ← (B.D₀ k).agrees_boundary p₀]
    exact B.D₀_range_W k ⟨p₀.1, rfl⟩
  refine ⟨Wd, hsmall, hanch, fun p => by rw [swarmW04CReobstacle_extMap]; exact hbij_new p,
    fun x y hne h => by rw [hWd_core, hWd_core] at h; exact hdpopen₂ x y hne h,
    hdpfin₂.subset fun zz ⟨hne, h⟩ => ⟨hne, by rwa [← hWd_core, ← hWd_core]⟩,
    fun p hp => hband_new p hp,
    fun x hx => (hWd_core x).trans ((hfix₂ x hx).trans (hfix₁ x hx)),
    fun x l hx => by rw [hWd_core]; exact hclear₂ x l hx⟩

end PerPairLocalized

/-! ## Section 5: Global Assembly & Master Exports (`swarmW04H_bandLocalized_whitneyFamily`) -/

section GlobalExports

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Global band-localized Whitney disc family built on any `B : SwarmW04HBandCollarSetup F`
(with constant `bandStart _ = 15 / 32 ∈ (0, 1 / 2)`), unconditionally discharging all 5 Stage-3
Whitney disc properties AND all 7 `inner_match` / `*_core_clear` / `band_*` invariants of
`SwarmW09Stage3Package`. -/
theorem swarmW04H_bandLocalized_of_setup {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {F : SwarmW04HBandWholeFamily A} (B : SwarmW04HBandCollarSetup F) :
    ∃ (Wd : ∀ k : F.D.κ, CInfFramedDisc (B.b_W k)) (bandStart : F.D.κ → ℝ),
      (∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (Wd k).framing)) ∧
      LocallyFinite (fun k => Set.range (Wd k).framing) ∧
      (∀ k (p : StandardHandle), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((Wd k).extMap (handleToEuc4 p)) ∘ (Wd k).extMap)
          (handleToEuc4 p))) ∧
      (∀ k (x y : ClosedD2), x ≠ y → (Wd k).core x = (Wd k).core y →
        (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2) ∧
      (∀ k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Wd k).core p.1 = (Wd k).core p.2}.Finite) ∧
      (∀ k (p : outerCollarAnnulus) (hp : ‖(p.1.1 : Euc 2)‖ ≤ 1 / 2),
        (B.outerCollar k).collarMap p = (Wd k).framing (preparedInnerHandle p hp)) ∧
      (∀ k (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
        (Wd k).core x ∉ (B.outerCollar k).collarMap '' outerCollarClosedHalf) ∧
      (∀ k l, k ≠ l → Disjoint (Set.range (Wd k).core) (Set.range (B.outerCollar l).collarMap)) ∧
      (∀ k, 0 < bandStart k) ∧
      (∀ k, bandStart k < 1 / 2) ∧
      (∀ k (p q : StandardHandle),
        ((p.2 : Euc 2) = 0 ∨ bandStart k ≤ ‖(p.1 : Euc 2)‖) →
        ((q.2 : Euc 2) = 0 ∨ bandStart k ≤ ‖(q.1 : Euc 2)‖) →
        ((p.2 : Euc 2) ≠ 0 ∨ (q.2 : Euc 2) ≠ 0) →
        (Wd k).framing p = (Wd k).framing q → p = q) ∧
      (∀ k (p : StandardHandle),
        bandStart k ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
        (Wd k).framing p ∉ (B.outerCollar k).collarMap '' outerCollarClosedHalf) ∧
      (∀ k l, k ≠ l → ∀ p : StandardHandle,
        bandStart k ≤ ‖(p.1 : Euc 2)‖ →
        (Wd k).framing p ∉ Set.range (B.outerCollar l).collarMap) := by
  classical
  choose Wd hsmall hanch hbij hdo hdf hband hcore_fix hcentral using
    fun k => swarmW04H_bandLocalized_pair B k
  have hlf : LocallyFinite (fun k => Set.range (Wd k).framing) := by
    let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    exact stage3_locallyFinite_anchored_carriers P.continuous_r P.proper_r
      (B := fun k => (F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D) F.W_lf
      hanch (stage4PieceRadius_A3 η_fill) hsmall
  have hWd_col : ∀ k (p : StandardHandle), (15 / 32 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (Wd k).framing p = B.collarExt k (euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2))) :=
    fun k p hp => (hband k p hp).trans (B.D₀_collar_match k p (by linarith))
  have hhalf_inj : ∀ k (p q : StandardHandle),
      (13 / 32 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → (13 / 32 : ℝ) ≤ ‖(q.1 : Euc 2)‖ →
      B.collarExt k (euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2))) =
        B.collarExt k (euc2ProdToEuc4 ((1 / 2 : ℝ) • (q.1 : Euc 2), (q.2 : Euc 2))) → p = q :=
    fun k p q hp hq hEq => by
      have h1 := B.hce_inj k
        (swarmW04HBandCollarCompact_subset_domain (halfHandle_mem_bandCollarCompact hp))
        (swarmW04HBandCollarCompact_subset_domain (halfHandle_mem_bandCollarCompact hq)) hEq
      have h2 := euc4ProdCLE.symm.injective h1
      exact Prod.ext
        (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) (Prod.mk.inj h2).1))
        (Subtype.ext (Prod.mk.inj h2).2)
  refine ⟨Wd, fun _ => (15 / 32 : ℝ), hsmall, hlf, hbij, hdo, hdf,
    ?_, ?_, ?_, fun _ => by norm_num, fun _ => by norm_num, ?_, ?_, ?_⟩
  · -- `inner_match`
    intro k p hp
    have hnorm : (15 / 32 : ℝ) ≤ ‖((preparedInnerHandle p hp).1 : Euc 2)‖ := by
      change (15 / 32 : ℝ) ≤ ‖(2 : ℝ) • (p.1.1 : Euc 2)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hge : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := p.2; linarith
    rw [hWd_col k (preparedInnerHandle p hp) hnorm, ← B.hce_eq k p]
    congr 1; ext i; fin_cases i <;>
      simp [preparedInnerHandle, handleToEuc4, euc2ProdToEuc4]
  · -- `central_core_clear`
    rintro k x hx ⟨q, hq_half, hq_eq⟩
    rw [← B.hce_eq k q] at hq_eq
    by_cases hx13 : ‖(x : Euc 2)‖ < 13 / 32
    · exact hcentral k x k hx13 ⟨handleToEuc4 q.1, outerCollarAnnulus_mem_bandCollarCompact q, hq_eq⟩
    · have hge : (13 / 32 : ℝ) ≤ ‖(x : Euc 2)‖ := le_of_not_gt hx13
      have hcx : (Wd k).core x =
          B.collarExt k (euc2ProdToEuc4 ((1 / 2 : ℝ) • (x : Euc 2), 0)) :=
        (hcore_fix k x hge).trans
          (B.D₀_collar_match k (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge)
      rw [hcx] at hq_eq
      have h1 := B.hce_inj k (outerCollarAnnulus_mem_close2CollarDomain q)
        (swarmW04HBandCollarCompact_subset_domain
          (halfHandle_mem_bandCollarCompact (p := (x, ⟨0, mem_closedBall_self zero_le_one⟩)) hge))
        hq_eq
      have hfst : (q.1.1 : Euc 2) = (1 / 2 : ℝ) • (x : Euc 2) := by
        have := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) h1
        rwa [euc4ToEuc2Prod_handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at this
      have hn := congrArg norm hfst
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hn
      have hqge : (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ := hq_half
      linarith
  · -- `foreign_core_clear`
    intro k l hkl
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨q, hq_eq⟩
    rw [← B.hce_eq l q] at hq_eq
    have hmem : (Wd k).core x ∈ B.collarExt l '' swarmW04HBandCollarCompact :=
      ⟨handleToEuc4 q.1, outerCollarAnnulus_mem_bandCollarCompact q, hq_eq⟩
    by_cases hx13 : ‖(x : Euc 2)‖ < 13 / 32
    · exact hcentral k x l hx13 hmem
    · rw [hcore_fix k x (le_of_not_gt hx13)] at hmem
      exact B.D₀_foreign_clear k l hkl x hmem
  · -- `band_regular_injective`
    intro k p q hp hq hne0 hEq
    by_cases hpb : (15 / 32 : ℝ) ≤ ‖(p.1 : Euc 2)‖ <;>
      by_cases hqb : (15 / 32 : ℝ) ≤ ‖(q.1 : Euc 2)‖
    · rw [hWd_col k p hpb, hWd_col k q hqb] at hEq
      exact hhalf_inj k p q (by linarith) (by linarith) hEq
    · have hq0 : (q.2 : Euc 2) = 0 := hq.resolve_right hqb
      have hq_sub : q = (q.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
        Prod.ext rfl (Subtype.ext hq0)
      rw [hWd_col k p hpb, hq_sub] at hEq
      by_cases hq13 : ‖(q.1 : Euc 2)‖ < 13 / 32
      · exfalso; exact hcentral k q.1 k hq13
          ⟨_, halfHandle_mem_bandCollarCompact (by linarith : (13 / 32 : ℝ) ≤ ‖(p.1 : Euc 2)‖), hEq⟩
      · have hqge : (13 / 32 : ℝ) ≤ ‖(q.1 : Euc 2)‖ := le_of_not_gt hq13
        have hcq : (Wd k).framing (q.1, ⟨0, mem_closedBall_self zero_le_one⟩) =
            B.collarExt k (euc2ProdToEuc4 ((1 / 2 : ℝ) • (q.1 : Euc 2), 0)) :=
          (hcore_fix k q.1 hqge).trans
            (B.D₀_collar_match k (q.1, ⟨0, mem_closedBall_self zero_le_one⟩) hqge)
        rw [hcq] at hEq
        exact (hhalf_inj k p (q.1, ⟨0, mem_closedBall_self zero_le_one⟩) (by linarith) hqge hEq).trans
          hq_sub.symm
    · have hp0 : (p.2 : Euc 2) = 0 := hp.resolve_right hpb
      have hp_sub : p = (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
        Prod.ext rfl (Subtype.ext hp0)
      rw [hWd_col k q hqb, hp_sub] at hEq
      by_cases hp13 : ‖(p.1 : Euc 2)‖ < 13 / 32
      · exfalso; exact hcentral k p.1 k hp13
          ⟨_, halfHandle_mem_bandCollarCompact (by linarith : (13 / 32 : ℝ) ≤ ‖(q.1 : Euc 2)‖),
           hEq.symm⟩
      · have hpge : (13 / 32 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := le_of_not_gt hp13
        have hcp : (Wd k).framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) =
            B.collarExt k (euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1 : Euc 2), 0)) :=
          (hcore_fix k p.1 hpge).trans
            (B.D₀_collar_match k (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) hpge)
        rw [hcp] at hEq
        exact hp_sub.trans
          (hhalf_inj k (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) q hpge (by linarith) hEq)
    · exfalso
      rcases hne0 with h | h
      · exact h (hp.resolve_right hpb)
      · exact h (hq.resolve_right hqb)
  · -- `band_own_clear`
    rintro k p hp hp1 ⟨q, hq_half, hq_eq⟩
    rw [hWd_col k p hp, ← B.hce_eq k q] at hq_eq
    have h1 := B.hce_inj k (outerCollarAnnulus_mem_close2CollarDomain q)
      (swarmW04HBandCollarCompact_subset_domain
        (halfHandle_mem_bandCollarCompact (by linarith : (13 / 32 : ℝ) ≤ ‖(p.1 : Euc 2)‖))) hq_eq
    have hfst : (q.1.1 : Euc 2) = (1 / 2 : ℝ) • (p.1 : Euc 2) := by
      have := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) h1
      rwa [euc4ToEuc2Prod_handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at this
    have hn := congrArg norm hfst
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hn
    have hqge : (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ := hq_half
    linarith
  · -- `band_foreign_clear`
    rintro k l hkl p hp ⟨q, hq_eq⟩
    rw [hWd_col k p hp, ← B.hce_eq l q] at hq_eq
    have hpk : B.collarExt k (euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2))) ∈ F.N k :=
      interior_subset (B.hce_subN k ⟨_, swarmW04HBandCollarCompact_subset_domain
        (halfHandle_mem_bandCollarCompact (by linarith : (13 / 32 : ℝ) ≤ ‖(p.1 : Euc 2)‖)), rfl⟩)
    have hql : B.collarExt l (handleToEuc4 q.1) ∈ F.N l :=
      interior_subset (B.hce_subN l ⟨_, outerCollarAnnulus_mem_close2CollarDomain q, rfl⟩)
    exact Set.disjoint_left.mp (F.N_pw hkl) hpk (hq_eq ▸ hql)

/-- **Master Export (`swarmW04H_bandLocalized_whitneyFamily`)**:
Unconditionally constructs a whole-interior arc-avoiding A4 Whitney family `F`, matched smooth
twisted outer-collar setup `B` (zero-transport compatible with AGY #29's `SwarmW04HCollarData A`
via `B.toCollarData`), band-localized Whitney discs `Wd k : CInfFramedDisc (B.b_W k)`, and
`bandStart : F.D.κ → ℝ` (`0 < bandStart k < 1 / 2`), discharging all 5 Stage-3 Whitney disc
properties AND all 7 `inner_match` / `*_core_clear` / `band_*` fields of `SwarmW09Stage3Package`! -/
theorem swarmW04H_bandLocalized_whitneyFamily (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    ∃ (F : SwarmW04HBandWholeFamily A) (B : SwarmW04HBandCollarSetup F)
      (Wd : ∀ k : F.D.κ, CInfFramedDisc (B.b_W k)) (bandStart : F.D.κ → ℝ),
      (∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (Wd k).framing)) ∧
      LocallyFinite (fun k => Set.range (Wd k).framing) ∧
      (∀ k (p : StandardHandle), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((Wd k).extMap (handleToEuc4 p)) ∘ (Wd k).extMap)
          (handleToEuc4 p))) ∧
      (∀ k (x y : ClosedD2), x ≠ y → (Wd k).core x = (Wd k).core y →
        (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2) ∧
      (∀ k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Wd k).core p.1 = (Wd k).core p.2}.Finite) ∧
      (∀ k (p : outerCollarAnnulus) (hp : ‖(p.1.1 : Euc 2)‖ ≤ 1 / 2),
        (B.outerCollar k).collarMap p = (Wd k).framing (preparedInnerHandle p hp)) ∧
      (∀ k (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
        (Wd k).core x ∉ (B.outerCollar k).collarMap '' outerCollarClosedHalf) ∧
      (∀ k l, k ≠ l → Disjoint (Set.range (Wd k).core) (Set.range (B.outerCollar l).collarMap)) ∧
      (∀ k, 0 < bandStart k) ∧
      (∀ k, bandStart k < 1 / 2) ∧
      (∀ k (p q : StandardHandle),
        ((p.2 : Euc 2) = 0 ∨ bandStart k ≤ ‖(p.1 : Euc 2)‖) →
        ((q.2 : Euc 2) = 0 ∨ bandStart k ≤ ‖(q.1 : Euc 2)‖) →
        ((p.2 : Euc 2) ≠ 0 ∨ (q.2 : Euc 2) ≠ 0) →
        (Wd k).framing p = (Wd k).framing q → p = q) ∧
      (∀ k (p : StandardHandle),
        bandStart k ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
        (Wd k).framing p ∉ (B.outerCollar k).collarMap '' outerCollarClosedHalf) ∧
      (∀ k l, k ≠ l → ∀ p : StandardHandle,
        bandStart k ≤ ‖(p.1 : Euc 2)‖ →
        (Wd k).framing p ∉ Set.range (B.outerCollar l).collarMap) := by
  obtain ⟨F⟩ := swarmW04H_exists_bandWholeFamily A
  obtain ⟨B, -⟩ := swarmW04H_exists_bandCollarSetup F (fun _ => (1 / 4 : ℝ)) (fun _ => by norm_num)
  obtain ⟨Wd, bandStart, hrest⟩ := swarmW04H_bandLocalized_of_setup B
  exact ⟨F, B, Wd, bandStart, hrest⟩

/-- **Unified Ingredients A + B Stage-3 Builder (`swarmW04H_bandLocalized_stage3_with_thinF`)**:
Direct zero-transport assembly plugging `swarmW04H_bandLocalized_of_setup` (AGY #30) into
`swarmW04H_thinF_buildStage3` (AGY #29), returning an actual
`S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)` together with core preservation,
`Nonempty S.Stage3FramingPushoutTubes`, `S.OuterCollarMatchesTwistedModel`, all 7 smooth
`collarExt` fields, AND all `inner_match` / `*_core_clear` / `band_*` fields of
`SwarmW09Stage3Package` simultaneously! -/
theorem swarmW04H_bandLocalized_stage3_with_thinF (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    ∃ (S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill))
      (collarDomain : S.κ → Set Euc4) (collarExt : S.κ → Euc4 → M)
      (bandStart : S.κ → ℝ),
      (∀ i, (S.F' i).core = (A.F i).core) ∧
      (∀ i, (S.G' i).core = (A.G i).core) ∧
      Nonempty S.Stage3FramingPushoutTubes ∧
      S.OuterCollarMatchesTwistedModel ∧
      (∀ k, IsOpen (collarDomain k)) ∧
      (∀ k (p : outerCollarAnnulus), handleToEuc4 p.1 ∈ collarDomain k) ∧
      (∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (collarExt k) (collarDomain k)) ∧
      (∀ k z, z ∈ collarDomain k →
        Function.Bijective (fderiv ℝ (chartAt Euc4 (collarExt k z) ∘ collarExt k) z)) ∧
      (∀ k p, collarExt k (handleToEuc4 p.1) = (S.outerCollar k).collarMap p) ∧
      (∀ k (p : outerCollarAnnulus) (hp : ‖(p.1.1 : Euc 2)‖ ≤ 1 / 2),
        (S.outerCollar k).collarMap p = (S.whitney k).framing (preparedInnerHandle p hp)) ∧
      (∀ k (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
        (S.whitney k).core x ∉ (S.outerCollar k).collarMap '' outerCollarClosedHalf) ∧
      (∀ k l, k ≠ l → Disjoint (Set.range (S.whitney k).core) (Set.range (S.outerCollar l).collarMap)) ∧
      (∀ k, 0 < bandStart k) ∧
      (∀ k, bandStart k < 1 / 2) ∧
      (∀ k (p q : StandardHandle),
        ((p.2 : Euc 2) = 0 ∨ bandStart k ≤ ‖(p.1 : Euc 2)‖) →
        ((q.2 : Euc 2) = 0 ∨ bandStart k ≤ ‖(q.1 : Euc 2)‖) →
        ((p.2 : Euc 2) ≠ 0 ∨ (q.2 : Euc 2) ≠ 0) →
        (S.whitney k).framing p = (S.whitney k).framing q → p = q) ∧
      (∀ k (p : StandardHandle),
        bandStart k ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
        (S.whitney k).framing p ∉ (S.outerCollar k).collarMap '' outerCollarClosedHalf) ∧
      (∀ k l, k ≠ l → ∀ p : StandardHandle,
        bandStart k ≤ ‖(p.1 : Euc 2)‖ →
        (S.whitney k).framing p ∉ Set.range (S.outerCollar l).collarMap) := by
  obtain ⟨F, B, Wd, bandStart, hsmall, hlf, hbij, hdo, hdf, hinner, hcent, hfor,
    hbs0, hbsH, hreg, hown, hbf⟩ := swarmW04H_bandLocalized_whitneyFamily η_fill P A
  obtain ⟨R, hFcore, hGcore, hTubes, hCharts⟩ :=
    swarmW04H_thinF_exists_stage3_of_collar B.toCollarData Wd hsmall hlf hbij hdo hdf
  exact ⟨swarmW04H_thinF_buildStage3 B.toCollarData R Wd hsmall hlf hbij hdo hdf,
    fun _ => close2CollarDomain, B.collarExt, bandStart,
    hFcore, hGcore, hTubes, hCharts,
    fun _ => isOpen_close2CollarDomain, fun _ => outerCollarAnnulus_mem_close2CollarDomain,
    B.hce_sm, B.hce_bij, B.hce_eq,
    hinner, hcent, hfor, hbs0, hbsH, hreg, hown, hbf⟩

end GlobalExports

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarmW04H_exists_dpAvoid_band
#print axioms Poincare4DModern.Core.swarmW04H_exists_tubeData_avoid
#print axioms Poincare4DModern.Core.swarmW04H_tube_chain_band
#print axioms Poincare4DModern.Core.swarmW04H_bandLocalized_pair
#print axioms Poincare4DModern.Core.swarmW04H_bandLocalized_of_setup
#print axioms Poincare4DModern.Core.swarmW04H_bandLocalized_whitneyFamily
#print axioms Poincare4DModern.Core.swarmW04H_bandLocalized_stage3_with_thinF
