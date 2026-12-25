import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04E7_ReparamDiscGP4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 04E8 — pushing the Whitney disc's double points off the `F'`/`G'` cores (`dp_avoid`)

The last field `dp_avoid` of `SwarmW04EDiscGP` (the double points of the Whitney disc `D₀` miss every
`F'` and `G'` core) is not supplied by A4's builder: its genericity is relative to probes fixed in
advance, while the double points of the disc depend on the disc. It is needed by the tubing route:
two sheets of `D₀` crossing on `F'_i` would make the tube along the guiding arc meet the second
sheet.

This module removes the bad double points one sheet at a time.

- `swarmW04E_dp_step`: for a bad double-point pair `(z₁, z₂)`, the sheet of `D₀` near `z₂` is pushed
  along its own normal framing: `D' = normalShearDisc D₀ φ` with `φ = ψ • c`. Here `ψ` is a radial
  bump around `z₂` and `c` is a small normal shift chosen by the library's genericity theorem
  `exists_small_normal_shift_transverse_and_avoiding`, so that the pushed patch
  `u ↦ D₀.extMap (u, c)`:
  - is transverse to `D₀`'s own core, to the nearby `F'` cores and to the hemisphere maps of the
    nearby `G'` cores;
  - avoids the finitely many points where `D₀` meets `F' ∪ G'` and the nearby Casson double points.

  On the transition annulus, c⁰-smallness (`swarmW04E_c0_avoid`) keeps the disc off `F' ∪ G'`, off
  the far part of `D₀` and off the Casson double points. Uniform local injectivity
  (`disc_uniform_local_inj`) excludes near-diagonal double points. The new disc has the same framed
  boundary, its thickening lies inside the old one, it satisfies `SwarmW04EDiscGP0` again, and its
  bad pairs are a strict subset of the old ones.
- `swarmW04E_exists_dpAvoid`: induction on the number of bad pairs.
- **`SwarmW04EGPFamily.exists_whitney_unconditional`**: the exact `whitney k` disc for every
  Whitney pair `k` of the general-position A4 family, with NO extra hypothesis.

All results are unconditional (`[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section C0

/-- c⁰-small perturbations of a compact family avoid a closed set that the family avoids. -/
lemma swarmW04E_c0_avoid {A N : Type*} [TopologicalSpace A] [CompactSpace A] [MetricSpace N]
    {F : A × Euc 2 → N} (hF : Continuous F) {Z : Set N} (hZ : IsClosed Z)
    (hdisj : ∀ a : A, F (a, 0) ∉ Z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : A) (v : Euc 2), ‖v‖ < ε → F (a, v) ∉ Z := by
  have hn : IsOpen (F ⁻¹' Zᶜ) := hZ.isOpen_compl.preimage hF
  have hp : (Set.univ : Set A) ×ˢ ({0} : Set (Euc 2)) ⊆ F ⁻¹' Zᶜ := by
    rintro ⟨a, v⟩ ⟨-, hv⟩
    rw [Set.mem_singleton_iff] at hv
    subst hv
    exact hdisj a
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hn hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hv 0 (h0v rfl)
  refine ⟨ε, hε, fun a w hw => ?_⟩
  have hw' : w ∈ v := hball (mem_ball_zero_iff.mpr hw)
  exact huv ⟨hu (Set.mem_univ a), hw'⟩

end C0

section Step

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}

/-- The bad double-point pairs of a disc: both sheets through one point of an `F'` or `G'` core. -/
def swarmW04EBad {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ) {b₀ : FramedDiskBoundary M K} (D : CInfFramedDisc b₀) :
    Set (ClosedD2 × ClosedD2) :=
  {zz | zz.1 ≠ zz.2 ∧ D.core zz.1 = D.core zz.2 ∧
    D.core zz.1 ∈ (⋃ i, Set.range (A.F i).core) ∪ ⋃ i, Set.range (A.G i).core}

lemma swarmW04E_isClosed_ZFG {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ) :
    IsClosed ((⋃ i, Set.range (A.F i).core) ∪ ⋃ i, Set.range (A.G i).core) := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  refine (swarmW04E_isClosed_coreUnion A).union ?_
  refine LocallyFinite.isClosed_iUnion (A.FG_lf.subset fun j => ?_) fun j =>
    (isCompact_range (A.G j).core.continuous).isClosed
  rintro _ ⟨y, rfl⟩
  exact Or.inr ((A.G j).range_core_subset ⟨y, rfl⟩)

lemma swarmW04E_dpAvoid_of_bad_empty {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {A : Stage3CassonGeometricData P δ} {b₀ : FramedDiskBoundary M K} {D : CInfFramedDisc b₀}
    (hB : swarmW04EBad A D = ∅) :
    ∀ z₁ z₂ : ClosedD2, z₁ ≠ z₂ → D.core z₁ = D.core z₂ →
      ∀ a : SheetDom ι, D.core z₁ ≠ sheetCore A.F A.G a := by
  intro z₁ z₂ hne heq a h
  have hmem : (z₁, z₂) ∈ swarmW04EBad A D := by
    refine ⟨hne, heq, ?_⟩
    rcases a with ⟨i, x⟩ | ⟨i, u⟩
    · exact Or.inl (mem_iUnion.mpr ⟨i, x, h.symm⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨i, u, h.symm⟩)
  rw [hB] at hmem
  exact hmem

set_option maxHeartbeats 1600000 in
/-- **One push.** A bad pair `(z₁, z₂)` disappears after pushing the sheet near `z₂`; no new bad
pair appears and the general-position bundle (without `dp_avoid`) is kept. -/
theorem swarmW04E_dp_step {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ) {b₀ : FramedDiskBoundary M K}
    (D : CInfFramedDisc b₀) (hD : SwarmW04EDiscGP0 A D)
    (hbd : Disjoint (Set.range D.framing) (⋃ l, Set.range (P.boundary l).map))
    {zz : ClosedD2 × ClosedD2} (hzz : zz ∈ swarmW04EBad A D) :
    ∃ D' : CInfFramedDisc b₀, SwarmW04EDiscGP0 A D' ∧
      Set.range D'.framing ⊆ Set.range D.framing ∧
      swarmW04EBad A D' ⊆ swarmW04EBad A D ∧ zz ∉ swarmW04EBad A D' := by
  classical
  have hcD2 : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨hne₀, heq₀, hbad₀⟩ := hzz
  set z₂ : ClosedD2 := zz.2 with hz₂_def
  have hz₂o : (z₂ : Euc 2) ∈ OpenD2 := (hD.dp_open zz.1 zz.2 hne₀ heq₀).2
  have hz₂n : ‖(z₂ : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hz₂o
  set ZFG : Set M := (⋃ i, Set.range (A.F i).core) ∪ ⋃ i, Set.range (A.G i).core with hZFG_def
  have hZFG : IsClosed ZFG := swarmW04E_isClosed_ZFG A
  -- the relevant finite index set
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
  -- special parameters: double-point parameters and hit parameters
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
      have hl : l ∈ I := hGcoreI l u (hu ▸ hcoreR z)
      exact Or.inr (mem_iUnion₂.mpr ⟨l, hl, ⟨(z, u), hu.symm, rfl⟩⟩)
  have hSpfin : Sp.Finite := (hD.dp_fin.image Prod.fst).union hHit
  -- a radius isolating `z₂` from the other special parameters
  set Sp' : Set (Euc 2) := (fun z : ClosedD2 => (z : Euc 2)) '' (Sp \ {z₂}) with hSp'_def
  have hSp'c : IsClosed Sp' := ((hSpfin.subset Set.sdiff_subset).image _).isClosed
  have hz₂Sp' : (z₂ : Euc 2) ∉ Sp' := by
    rintro ⟨z, ⟨-, hz⟩, hzz⟩
    exact hz (Subtype.ext hzz)
  obtain ⟨r₁, hr₁, hr₁sub⟩ := Metric.isOpen_iff.mp hSp'c.isOpen_compl _ hz₂Sp'
  obtain ⟨δi, hδi, εi, hεi, hinj⟩ := disc_uniform_local_inj D hD.bij
  set r : ℝ := min (r₁ / 2) (min (δi / 2) ((1 - ‖(z₂ : Euc 2)‖) / 2)) with hr_def
  have hr : 0 < r := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hr_r₁ : r < r₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr_δ : r ≤ δi / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_b : r ≤ (1 - ‖(z₂ : Euc 2)‖) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- the only special parameter in the closed `r`-ball is `z₂`
  have hiso : ∀ z : ClosedD2, ‖(z : Euc 2) - z₂‖ ≤ r → z ∈ Sp → z = z₂ := by
    intro z hz hzS
    by_contra hne
    refine hr₁sub (mem_ball.mpr ?_) ⟨z, ⟨hzS, hne⟩, rfl⟩
    rw [dist_eq_norm]; linarith
  have hint : ∀ z : ClosedD2, ‖(z : Euc 2) - z₂‖ ≤ r → (z : Euc 2) ∈ OpenD2 := by
    intro z hz
    rw [mem_ball_zero_iff]
    have := norm_le_insert' (z : Euc 2) (z₂ : Euc 2)
    calc ‖(z : Euc 2)‖ ≤ ‖(z : Euc 2) - z₂‖ + ‖(z₂ : Euc 2)‖ := by
          have h := norm_sub_norm_le (z : Euc 2) (z₂ : Euc 2); linarith
      _ < 1 := by linarith
  -- compact regions of the parameter disc
  set Ann : Set ClosedD2 := {u | r / 2 ≤ ‖(u : Euc 2) - z₂‖ ∧ ‖(u : Euc 2) - z₂‖ ≤ 3 / 4 * r}
    with hAnn_def
  set Sup : Set ClosedD2 := {u | ‖(u : Euc 2) - z₂‖ ≤ 3 / 4 * r} with hSup_def
  set Out : Set ClosedD2 := {u | r ≤ ‖(u : Euc 2) - z₂‖} with hOut_def
  have hcn : Continuous fun u : ClosedD2 => ‖(u : Euc 2) - z₂‖ :=
    (continuous_subtype_val.sub continuous_const).norm
  have hAnnc : IsCompact Ann :=
    ((isClosed_le continuous_const hcn).inter (isClosed_le hcn continuous_const)).isCompact
  have hSupc : IsCompact Sup := (isClosed_le hcn continuous_const).isCompact
  have hOutc : IsCompact Out := (isClosed_le continuous_const hcn).isCompact
  set OutImg : Set M := D.core '' Out with hOutImg_def
  have hOutImgc : IsClosed OutImg := (hOutc.image D.core.continuous).isClosed
  set Bdy : Set M := D.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ = 1} with hBdy_def
  have hBdyc : IsClosed Bdy :=
    ((isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact.image
      D.core.continuous).isClosed
  set CDP : Set M := swarmW04ECassonDP A I with hCDP_def
  have hCDPfin : CDP.Finite := swarmW04E_cassonDP_finite A hIfin
  have hext0 : ∀ u : ClosedD2, D.extMap (euc2ProdToEuc4 ((u : Euc 2), 0)) = D.core u :=
    fun u => discCoreMap4D_eq_core D u
  have hEc : Continuous fun p : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 ((p.1 : Euc 2), p.2)) :=
    D.contMDiff_extMap.continuous.comp
      (swarmW04C_contDiff_euc2ProdToEuc4.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have : CompactSpace Ann := isCompact_iff_compactSpace.mp hAnnc
  have : CompactSpace Sup := isCompact_iff_compactSpace.mp hSupc
  -- c⁰ radius on the annulus: off `ZFG`, off the far part, off the Casson double points
  obtain ⟨ε₁, hε₁, hε₁s⟩ := swarmW04E_c0_avoid (A := Ann)
    (F := fun p : Ann × Euc 2 => D.extMap (euc2ProdToEuc4 (((p.1 : ClosedD2) : Euc 2), p.2)))
    (hEc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    ((hZFG.union hOutImgc).union hCDPfin.isClosed) (by
      rintro ⟨a, ha1, ha2⟩
      change D.extMap (euc2ProdToEuc4 ((a : Euc 2), 0)) ∉ _
      rw [hext0]
      have hane : a ≠ z₂ := fun h => by
        rw [h, sub_self, norm_zero] at ha1; linarith
      have hla : ‖(a : Euc 2) - z₂‖ ≤ r := by linarith
      rintro ((h | h) | h)
      · exact hane (hiso a hla (Or.inr h))
      · obtain ⟨b, hb, hbe⟩ := h
        have hab : a ≠ b := fun h' => by
          rw [h'] at ha2; have := hb.out; linarith
        exact hane (hiso a hla (Or.inl ⟨(a, b), ⟨hab, hbe.symm⟩, rfl⟩))
      · obtain ⟨a', b', hab', -, -, ha', hb'⟩ := h
        exact hD.avoid_dp a a' b' hab' (ha'.trans hb'.symm) ha'.symm)
  -- c⁰ radius on the support: off the boundary circle image
  obtain ⟨ε₂, hε₂, hε₂s⟩ := swarmW04E_c0_avoid (A := Sup)
    (F := fun p : Sup × Euc 2 => D.extMap (euc2ProdToEuc4 (((p.1 : ClosedD2) : Euc 2), p.2)))
    (hEc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) hBdyc (by
      rintro ⟨a, ha⟩ ⟨x, hx, hxe⟩
      change D.core x = D.extMap (euc2ProdToEuc4 ((a : Euc 2), 0)) at hxe
      have hai : (a : Euc 2) ∈ OpenD2 := hint a (by have := ha.out; linarith)
      have hxa : x ≠ a := fun h => by
        rw [h] at hx; rw [mem_ball_zero_iff] at hai; linarith [hx.out]
      rw [hext0] at hxe
      have := (hD.dp_open x a hxa hxe).1
      rw [mem_ball_zero_iff] at this
      linarith [hx.out])
  -- the bump and its derivative bound
  obtain ⟨Bψ, hBψ, hBψs⟩ := radialBump2D_fderiv_bounded (z₂ : Euc 2) hr
  set ψ : Euc 2 → ℝ := radialBump2D (z₂ : Euc 2) r with hψ_def
  have hψc : ContDiff ℝ ∞ ψ := radialBump2D_contDiff _ _
  -- the generic shift
  set L : List ι := hIfin.toFinset.toList with hL_def
  set Ls : List (Euc 2 → M) := discCoreMap4D D :: L.flatMap fun l =>
    [discCoreMap4D (A.F l), swarmW04EGPlus (A.G l), swarmW04EGMinus (A.G l)] with hLs_def
  have hLs_sm : ∀ j : Fin Ls.length, ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (Ls.get j)
      ((fun _ : Fin Ls.length => (Set.univ : Set (Euc 2))) j) := fun j => by
    have hmem : Ls.get j ∈ Ls := List.get_mem _ _
    have hmem' : Ls.get j ∈ discCoreMap4D D :: L.flatMap fun l =>
        [discCoreMap4D (A.F l), swarmW04EGPlus (A.G l), swarmW04EGMinus (A.G l)] := hmem
    rcases List.mem_cons.mp hmem' with h | h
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
  set Z : Set M := D.core '' {z : ClosedD2 | D.core z ∈ ZFG} ∪ CDP with hZ_def
  have hZfin : Z.Finite := (hHit.image _).union hCDPfin
  set K₀ : Set (Euc 2) := Metric.closedBall (z₂ : Euc 2) (r / 2) with hK₀_def
  have hK₀D : ∀ u ∈ K₀, u ∈ ClosedD2 := fun u hu =>
    Metric.ball_subset_closedBall (hint ⟨u, Metric.ball_subset_closedBall
      (mem_ball_zero_iff.mpr (by
        have h1 := mem_closedBall_iff_norm.mp hu
        have h2 := norm_sub_norm_le u (z₂ : Euc 2)
        linarith))⟩ (by have := mem_closedBall_iff_norm.mp hu; change ‖u - _‖ ≤ r; linarith))
  have hFbij : ∀ u ∈ K₀, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (euc2ProdToEuc4 (u, 0))) ∘ D.extMap)
        (euc2ProdToEuc4 (u, 0))) := fun u hu =>
    hD.bij (⟨u, hK₀D u hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  set η : ℝ := min (min ε₁ ε₂) (min (εi / (Bψ + 1)) (1 / 4)) with hη_def
  have hη : 0 < η := lt_min (lt_min hε₁ hε₂) (lt_min (div_pos hεi (by linarith)) (by norm_num))
  obtain ⟨c, hc, htrc, havc⟩ := exists_small_normal_shift_transverse_and_avoiding
    D.contMDiff_extMap (isCompact_closedBall _ _) hFbij (V := fun _ => Set.univ)
    (surf := Ls.get) (fun _ => isOpen_univ) hLs_sm hZfin hη
  have hc1 : ‖c‖ < ε₁ := lt_of_lt_of_le hc ((min_le_left _ _).trans (min_le_left _ _))
  have hc2 : ‖c‖ < ε₂ := lt_of_lt_of_le hc ((min_le_left _ _).trans (min_le_right _ _))
  have hc3 : ‖c‖ < εi / (Bψ + 1) := lt_of_lt_of_le hc ((min_le_right _ _).trans (min_le_left _ _))
  have hc4 : ‖c‖ < 1 / 4 := lt_of_lt_of_le hc ((min_le_right _ _).trans (min_le_right _ _))
  -- the shear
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
  set r₀ : ℝ := (1 + ‖(z₂ : Euc 2)‖) / 2 with hr₀_def
  have hr₀p : 0 < r₀ := by positivity
  have hr₀1 : r₀ < 1 := by rw [hr₀_def]; linarith
  have hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0 := fun u hu => hφ_out u (by
    have h := norm_sub_norm_le u (z₂ : Euc 2)
    have h2 : 3 / 4 * r ≤ r := by linarith
    linarith)
  have hφ_norm : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4 := fun u => (hφn u).trans hc4.le
  set D' := normalShearDisc D hr₀p hr₀1 φ hφc hφ_supp hφ_norm hD.bij with hD'_def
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
  -- uniform injectivity of the sheared core
  have hφd : ∀ u : Euc 2, ‖fderiv ℝ φ u‖ ≤ Bψ * ‖c‖ := fun u => by
    have hd : HasFDerivAt φ ((fderiv ℝ ψ u).smulRight c) u :=
      ((hψc.differentiable (by simp)) u).hasFDerivAt.smul_const c
    rw [hd.fderiv, ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right (hBψs u) (norm_nonneg _)
  have hεc : (Bψ + 1) * ‖c‖ < εi := by
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < Bψ + 1)).mp hc3
    linarith
  have hinj' : ∀ u₁ u₂ : ClosedD2, ‖(u₁ : Euc 2) - (u₂ : Euc 2)‖ < δi → u₁ ≠ u₂ →
      D'.core u₁ ≠ D'.core u₂ := by
    intro u₁ u₂ hd hne
    rw [hcore', hcore']
    refine hinj φ hφc (fun u _ => ?_) (fun u _ => ?_) u₁ u₂ hd hne
    · exact lt_of_le_of_lt (hφn u) (by nlinarith [norm_nonneg c])
    · exact lt_of_le_of_lt (hφd u) (by nlinarith [norm_nonneg c])
  -- annulus facts
  have hann : ∀ u : ClosedD2, r / 2 ≤ ‖(u : Euc 2) - z₂‖ → ‖(u : Euc 2) - z₂‖ ≤ 3 / 4 * r →
      D'.core u ∉ (ZFG ∪ OutImg) ∪ CDP := fun u h1 h2 => by
    rw [hcore']
    exact hε₁s ⟨u, h1, h2⟩ (φ u) (lt_of_le_of_lt (hφn u) hc1)
  have hsupB : ∀ u : ClosedD2, ‖(u : Euc 2) - z₂‖ ≤ 3 / 4 * r → D'.core u ∉ Bdy := fun u h => by
    rw [hcore']
    exact hε₂s ⟨u, h⟩ (φ u) (lt_of_le_of_lt (hφn u) hc2)
  -- classification of the double points of `D'`
  have hclass : ∀ u₁ u₂ : ClosedD2, u₁ ≠ u₂ → D'.core u₁ = D'.core u₂ →
      (3 / 4 * r ≤ ‖(u₁ : Euc 2) - z₂‖ ∧ 3 / 4 * r ≤ ‖(u₂ : Euc 2) - z₂‖) ∨
      (‖(u₁ : Euc 2) - z₂‖ ≤ r / 2 ∧ r ≤ ‖(u₂ : Euc 2) - z₂‖) ∨
      (‖(u₂ : Euc 2) - z₂‖ ≤ r / 2 ∧ r ≤ ‖(u₁ : Euc 2) - z₂‖) := by
    intro u₁ u₂ hne heq
    have hfar : δi ≤ ‖(u₁ : Euc 2) - (u₂ : Euc 2)‖ := by
      by_contra h; push Not at h; exact hinj' u₁ u₂ h hne heq
    have htri : ‖(u₁ : Euc 2) - (u₂ : Euc 2)‖ ≤ ‖(u₁ : Euc 2) - z₂‖ + ‖(u₂ : Euc 2) - z₂‖ := by
      have := norm_sub_le ((u₁ : Euc 2) - z₂) ((u₂ : Euc 2) - z₂)
      simpa using this
    by_cases h1 : 3 / 4 * r ≤ ‖(u₁ : Euc 2) - z₂‖
    · by_cases h2 : 3 / 4 * r ≤ ‖(u₂ : Euc 2) - z₂‖
      · exact Or.inl ⟨h1, h2⟩
      · push Not at h2
        have hu1 : r ≤ ‖(u₁ : Euc 2) - z₂‖ := by linarith
        by_cases h3 : ‖(u₂ : Euc 2) - z₂‖ ≤ r / 2
        · exact Or.inr (Or.inr ⟨h3, hu1⟩)
        · push Not at h3
          exfalso
          refine hann u₂ h3.le h2.le (Or.inl (Or.inr ⟨u₁, hu1, ?_⟩))
          rw [← heq, hcore_out u₁ h1]
    · push Not at h1
      have hu2 : r ≤ ‖(u₂ : Euc 2) - z₂‖ := by linarith
      by_cases h3 : ‖(u₁ : Euc 2) - z₂‖ ≤ r / 2
      · exact Or.inr (Or.inl ⟨h3, hu2⟩)
      · push Not at h3
        exfalso
        refine hann u₁ h3.le h1.le (Or.inl (Or.inr ⟨u₂, hu2, ?_⟩))
        rw [heq, hcore_out u₂ (by linarith)]
  -- patch points never lie on `ZFG` at a point of the old disc
  have hpatchZ : ∀ u : ClosedD2, ‖(u : Euc 2) - z₂‖ ≤ r / 2 → ∀ v : ClosedD2,
      D'.core u = D.core v → D.core v ∉ ZFG := by
    intro u hu v huv hv
    rw [hcore_patch u hu] at huv
    exact havc u (mem_closedBall_iff_norm.mpr hu) (Or.inl ⟨v, hv, huv.symm⟩)
  -- transverse-intersection finiteness for the patch
  set α : Euc 2 → M := fun u => D.extMap (euc2ProdToEuc4 (u, c)) with hα_def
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
    have := htrc j x hx y (Set.mem_univ _)
    rw [hj] at this
    exact this
  have htrα : ∀ f : Euc 2 → M, (∃ j : Fin Ls.length, Ls.get j = f) → ∀ x ∈ K₀, ∀ y : Euc 2,
      IsManifoldTransverseAt 4 α f x y := by
    rintro f ⟨j, hj⟩ x hx y
    have := htrc j x hx y (Set.mem_univ _)
    rw [hj] at this
    exact this
  -- germs of the new core map
  have hgerm_out : ∀ u : ClosedD2, 3 / 4 * r < ‖(u : Euc 2) - z₂‖ → (u : Euc 2) ∈ OpenD2 →
      discCoreMap4D D' =ᶠ[𝓝 (u : Euc 2)] discCoreMap4D D := by
    intro u hu huo
    have hU : {v : Euc 2 | 3 / 4 * r < ‖v - z₂‖} ∩ OpenD2 ∈ 𝓝 (u : Euc 2) :=
      Filter.inter_mem ((isOpen_lt continuous_const
        (continuous_id.sub continuous_const).norm).mem_nhds hu) (Metric.isOpen_ball.mem_nhds huo)
    filter_upwards [hU] with v hv
    have hvD : v ∈ ClosedD2 := Metric.ball_subset_closedBall hv.2
    rw [discCoreMap4D_eq_core D' ⟨v, hvD⟩, discCoreMap4D_eq_core D ⟨v, hvD⟩]
    exact hcore_out ⟨v, hvD⟩ hv.1.le
  have hgerm_patch : ∀ u : ClosedD2, ‖(u : Euc 2) - z₂‖ < r / 2 →
      discCoreMap4D D' =ᶠ[𝓝 (u : Euc 2)] α := by
    intro u hu
    have huo : (u : Euc 2) ∈ OpenD2 := hint u (by linarith)
    have hU : {v : Euc 2 | ‖v - z₂‖ < r / 2} ∩ OpenD2 ∈ 𝓝 (u : Euc 2) :=
      Filter.inter_mem ((isOpen_lt (continuous_id.sub continuous_const).norm
        continuous_const).mem_nhds hu) (Metric.isOpen_ball.mem_nhds huo)
    filter_upwards [hU] with v hv
    have hvD : v ∈ ClosedD2 := Metric.ball_subset_closedBall hv.2
    rw [discCoreMap4D_eq_core D' ⟨v, hvD⟩]
    exact hcore_patch ⟨v, hvD⟩ hv.1.le
  -- hits of `D'` with `ZFG` lie off the closed annulus
  have hhit_reg : ∀ u : ClosedD2, D'.core u ∈ ZFG →
      3 / 4 * r < ‖(u : Euc 2) - z₂‖ ∨ ‖(u : Euc 2) - z₂‖ < r / 2 := by
    intro u hu
    by_contra h
    push Not at h
    exact hann u h.2 h.1 (Or.inl (Or.inl hu))
  have hpatchI : ∀ u : ClosedD2, ∀ l : ι, ∀ w : ClosedD2, D'.core u = (A.F l).core w → l ∈ I :=
    fun u l w h => hFcoreI l w (h ▸ hcoreR' u)
  have hpatchIG : ∀ u : ClosedD2, ∀ l : ι, ∀ w : SphereS2, D'.core u = (A.G l).core w → l ∈ I :=
    fun u l w h => hGcoreI l w (h ▸ hcoreR' u)
  have hcl_e : ∀ {X : Type} (S : Set (Euc 2 × X)), S.Finite →
      {q : ClosedD2 × X | ((q.1 : Euc 2), q.2) ∈ S}.Finite := fun S hS =>
    hS.preimage (fun q _ q' _ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) h.2)
  refine ⟨D', ?_, hrange', fun ww hww => ?_, fun hz => ?_⟩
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
    · -- double points: finite
      obtain ⟨j₀, hj₀⟩ := hLs_D
      have hT := hcl_e _ (hfinα (discCoreMap4D D) (swarmW03_contMDiff_discCoreMap4D D) ⟨j₀, hj₀⟩)
      have hT' : {q : ClosedD2 × ClosedD2 | ((q.1 : Euc 2), (q.2 : Euc 2)) ∈
          {pq : Euc 2 × Euc 2 | pq.1 ∈ K₀ ∧ pq.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
            α pq.1 = discCoreMap4D D pq.2}}.Finite :=
        (hT.preimage (f := fun q : ClosedD2 × ClosedD2 => (q.1, (q.2 : Euc 2)))
          (fun q _ q' _ h => by
            simp only [Prod.mk.injEq] at h
            exact Prod.ext h.1 (Subtype.ext h.2))).subset fun q hq => hq
      refine ((hD.dp_fin.union hT').union (hT'.image Prod.swap)).subset ?_
      rintro ⟨u₁, u₂⟩ ⟨hne, heq⟩
      rcases hclass u₁ u₂ hne heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; left
        exact ⟨hne, by rw [← hcore_out u₁ h1, ← hcore_out u₂ h2]; exact heq⟩
      · left; right
        refine ⟨mem_closedBall_iff_norm.mpr h1, u₂.2, ?_⟩
        change α u₁ = discCoreMap4D D u₂
        rw [discCoreMap4D_eq_core, ← hcore_out u₂ (by linarith), ← heq, hcore_patch u₁ h1]
      · right
        refine ⟨(u₂, u₁), ⟨mem_closedBall_iff_norm.mpr h1, u₁.2, ?_⟩, rfl⟩
        change α u₂ = discCoreMap4D D u₁
        rw [discCoreMap4D_eq_core, ← hcore_out u₁ (by linarith), heq, hcore_patch u₂ h1]
    · -- double points: interior
      intro u₁ u₂ hne heq
      rcases hclass u₁ u₂ hne heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hD.dp_open u₁ u₂ hne (by rw [← hcore_out u₁ h1, ← hcore_out u₂ h2]; exact heq)
      · refine ⟨hint u₁ (by linarith), ?_⟩
        by_contra hb
        have hb1 : ‖(u₂ : Euc 2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u₂.2) (by
            rw [mem_ball_zero_iff] at hb; push Not at hb; exact hb)
        exact hsupB u₁ (by linarith) ⟨u₂, hb1, by rw [heq, hcore_out u₂ (by linarith)]⟩
      · refine ⟨?_, hint u₂ (by linarith)⟩
        by_contra hb
        have hb1 : ‖(u₁ : Euc 2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u₁.2) (by
            rw [mem_ball_zero_iff] at hb; push Not at hb; exact hb)
        exact hsupB u₂ (by linarith) ⟨u₁, hb1, by rw [← heq, hcore_out u₁ (by linarith)]⟩
    · -- hits with `F'`: finite
      have hpatch : ∀ l ∈ I, {q : ClosedD2 × ClosedD2 | ((q.1 : Euc 2), (q.2 : Euc 2)) ∈
          {pq : Euc 2 × Euc 2 | pq.1 ∈ K₀ ∧ pq.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
            α pq.1 = discCoreMap4D (A.F l) pq.2}}.Finite := fun l hl =>
        ((hcl_e _ (hfinα _ (swarmW03_contMDiff_discCoreMap4D _)
          (hLs_mem l hl _ (by simp)))).preimage (f := fun q : ClosedD2 × ClosedD2 =>
            (q.1, (q.2 : Euc 2))) (fun q _ q' _ h => by
              simp only [Prod.mk.injEq] at h
              exact Prod.ext h.1 (Subtype.ext h.2))).subset fun q hq => hq
      refine (hD.hitF_fin.union (hIfin.biUnion fun l hl => (hpatch l hl).image
        fun q => (q.1, l, q.2))).subset ?_
      rintro ⟨u, l, w⟩ hq
      change D'.core u = (A.F l).core w at hq
      rcases hhit_reg u (by rw [hq]; exact Or.inl (mem_iUnion.mpr ⟨l, w, rfl⟩)) with h | h
      · left
        change D.core u = (A.F l).core w
        rw [← hcore_out u h.le]; exact hq
      · right
        refine mem_iUnion₂.mpr ⟨l, hpatchI u l w hq, ⟨(u, w), ⟨mem_closedBall_iff_norm.mpr h.le,
          w.2, ?_⟩, rfl⟩⟩
        change α u = discCoreMap4D (A.F l) w
        rw [discCoreMap4D_eq_core, ← hq, hcore_patch u h.le]
    · -- hits with `F'`: transverse
      intro u l w hq
      rcases hhit_reg u (by rw [hq]; exact Or.inl (mem_iUnion.mpr ⟨l, w, rfl⟩)) with h | h
      · have huo : (u : Euc 2) ∈ OpenD2 := by
          by_contra hb
          have hb1 : ‖(u : Euc 2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp u.2) (by
              rw [mem_ball_zero_iff] at hb; push Not at hb; exact hb)
          refine hD.b_avoid_F ⟨((u, ⟨0, mem_closedBall_self zero_le_one⟩) : StandardHandle),
            by simpa [attachingRegion] using hb1⟩ l w ?_
          rw [← D.agrees_boundary, ← hq, hcore_out u h.le]
          rfl
        rw [swarmW04E_sign_congr_nhds P.orient (hgerm_out u h huo)]
        exact hD.hitF_tr u l w (by rw [← hcore_out u h.le]; exact hq)
      · rw [swarmW04E_sign_congr_nhds P.orient (hgerm_patch u h)]
        have hEq : α u = discCoreMap4D (A.F l) w := by
          rw [discCoreMap4D_eq_core, ← hq, hcore_patch u h.le]
        exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mpr
          (htrα _ (hLs_mem l (hpatchI u l w hq) _ (by simp)) u
            (mem_closedBall_iff_norm.mpr h.le) w)
    · -- hits with `G'`: finite
      intro l
      by_cases hl : l ∈ I
      · have hpatchP := hcl_e _ (hfinα _ (swarmW04E_contMDiff_GPlus (A.G l))
          (hLs_mem l hl _ (by simp)))
        have hpatchM := hcl_e _ (hfinα _ (swarmW04E_contMDiff_GMinus (A.G l))
          (hLs_mem l hl _ (by simp)))
        refine ((hD.hitG_fin l).union ((hpatchP.image fun q =>
            ((q.1, (⟨sphereS2HemispherePlus q.2, sphereS2HemispherePlus_mem_sphere _⟩ :
              SphereS2)) : ClosedD2 × SphereS2)).union
          (hpatchM.image fun q =>
            ((q.1, (⟨sphereS2HemisphereMinusOriented q.2,
              sphereS2HemisphereMinusOriented_mem_sphere _⟩ : SphereS2)) :
              ClosedD2 × SphereS2)))).subset ?_
        rintro ⟨u, y⟩ hq
        change D'.core u = (A.G l).core y at hq
        rcases hhit_reg u (by rw [hq]; exact Or.inr (mem_iUnion.mpr ⟨l, y, rfl⟩)) with h | h
        · left
          change D.core u = (A.G l).core y
          rw [← hcore_out u h.le]; exact hq
        · right
          have hcore := swarmW04E_core_eq_hemi (A.G l) y
          have hpar := sphereLocalParam4D_sphereLocalCoord4D y
          have hu := swarmW04E_sphereLocalCoord4D_norm_le y
          unfold sphereLocalParam4D at hpar
          have hαu : α u = (A.G l).core y := by rw [← hq, hcore_patch u h.le]
          by_cases hy2 : 0 ≤ (y : Euc 3) 2
          · rw [ite_eq_left hy2] at hcore hpar
            refine Or.inl ⟨((u, sphereLocalCoord4D y) : ClosedD2 × Euc 2),
              ⟨mem_closedBall_iff_norm.mpr h.le, mem_closedBall_zero_iff.mpr hu,
                hαu.trans hcore⟩, ?_⟩
            simp only [Prod.mk.injEq, true_and]
            exact Subtype.ext hpar
          · rw [ite_eq_right hy2] at hcore hpar
            refine Or.inr ⟨((u, sphereLocalCoord4D y) : ClosedD2 × Euc 2),
              ⟨mem_closedBall_iff_norm.mpr h.le, mem_closedBall_zero_iff.mpr hu,
                hαu.trans hcore⟩, ?_⟩
            simp only [Prod.mk.injEq, true_and]
            exact Subtype.ext hpar
      · refine Set.finite_empty.subset ?_
        rintro ⟨u, y⟩ hq
        exact hl (hpatchIG u l y hq)
    · -- hits with `G'`: transverse
      intro u l y hq
      rcases hhit_reg u (by rw [hq]; exact Or.inr (mem_iUnion.mpr ⟨l, y, rfl⟩)) with h | h
      · have huo : (u : Euc 2) ∈ OpenD2 := by
          by_contra hb
          have hb1 : ‖(u : Euc 2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp u.2) (by
              rw [mem_ball_zero_iff] at hb; push Not at hb; exact hb)
          refine hD.b_avoid_G ⟨((u, ⟨0, mem_closedBall_self zero_le_one⟩) : StandardHandle),
            by simpa [attachingRegion] using hb1⟩ l y ?_
          rw [← D.agrees_boundary, ← hq, hcore_out u h.le]
          rfl
        rw [swarmW04E_sign_congr_nhds P.orient (hgerm_out u h huo)]
        exact hD.hitG_tr u l y (by rw [← hcore_out u h.le]; exact hq)
      · rw [swarmW04E_sign_congr_nhds P.orient (hgerm_patch u h)]
        have hEq : α u = sphereLocalCoreMap4D (A.G l) y (sphereLocalCoord4D y) := by
          rw [swarmW04E_sphereLocalCoreMap4D_coord, ← hq, hcore_patch u h.le]
        refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mpr ?_
        have hlI := hpatchIG u l y hq
        rw [swarmW04E_sphereLocalCoreMap4D_eq]
        split_ifs
        · exact htrα _ (hLs_mem l hlI _ (by simp)) u (mem_closedBall_iff_norm.mpr h.le) _
        · exact htrα _ (hLs_mem l hlI _ (by simp)) u (mem_closedBall_iff_norm.mpr h.le) _
    · -- Casson double points
      intro z a b hab hEq hza
      have hIa : swarmW04ESheetIdx a ∈ I ∧ swarmW04ESheetIdx b ∈ I := by
        have hm : sheetCore A.F A.G a ∈ R₀ := hza ▸ hcoreR' z
        have hm' : sheetCore A.F A.G b ∈ R₀ := hEq ▸ hm
        constructor
        · rcases a with ⟨i, x⟩ | ⟨i, u⟩
          · exact hFcoreI i x hm
          · exact hGcoreI i u hm
        · rcases b with ⟨i, x⟩ | ⟨i, u⟩
          · exact hFcoreI i x hm'
          · exact hGcoreI i u hm'
      have hCDP : D'.core z ∈ CDP := ⟨a, b, hab, hIa.1, hIa.2, hza.symm, (hza.trans hEq).symm⟩
      by_cases h1 : 3 / 4 * r ≤ ‖(z : Euc 2) - z₂‖
      · rw [hcore_out z h1] at hza
        exact hD.avoid_dp z a b hab hEq hza
      · push Not at h1
        by_cases h2 : ‖(z : Euc 2) - z₂‖ ≤ r / 2
        · rw [hcore_patch z h2] at hCDP
          exact havc z (mem_closedBall_iff_norm.mpr h2) (Or.inr hCDP)
        · push Not at h2
          exact hann z h2.le h1.le (Or.inr hCDP)
  · -- no new bad pairs
    obtain ⟨hne, heq, hZ⟩ := hww
    rcases hclass ww.1 ww.2 hne heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨hne, ?_, ?_⟩
      · rw [← hcore_out ww.1 h1, ← hcore_out ww.2 h2]; exact heq
      · rw [← hcore_out ww.1 h1]; exact hZ
    · exfalso
      refine hpatchZ ww.1 h1 ww.2 (by rw [heq, hcore_out ww.2 (by linarith)]) ?_
      rw [← hcore_out ww.2 (by linarith), ← heq]; exact hZ
    · exfalso
      refine hpatchZ ww.2 h1 ww.1 (by rw [← heq, hcore_out ww.1 (by linarith)]) ?_
      rw [← hcore_out ww.1 (by linarith)]; exact hZ
  · -- the pushed pair is gone
    obtain ⟨hne, heq, hZ⟩ := hz
    have h0 : ‖((zz.2 : ClosedD2) : Euc 2) - z₂‖ ≤ r / 2 := by
      rw [hz₂_def, sub_self, norm_zero]; linarith
    rcases hclass zz.1 zz.2 hne heq with ⟨-, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hz₂_def, sub_self, norm_zero] at h2; linarith
    · rw [hz₂_def, sub_self, norm_zero] at h2; linarith
    · refine hpatchZ zz.2 h1 zz.1 (by rw [← heq, hcore_out zz.1 (by linarith)]) ?_
      rw [← hcore_out zz.1 (by linarith)]; exact hZ

/-- **All bad double points removed.** By induction on the number of bad pairs. -/
theorem swarmW04E_exists_dpAvoid {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ) {b₀ : FramedDiskBoundary M K}
    (D : CInfFramedDisc b₀) (hD : SwarmW04EDiscGP0 A D)
    (hbd : Disjoint (Set.range D.framing) (⋃ l, Set.range (P.boundary l).map)) :
    ∃ D' : CInfFramedDisc b₀, SwarmW04EDiscGP A D' ∧
      Set.range D'.framing ⊆ Set.range D.framing := by
  classical
  suffices h : ∀ n : ℕ, ∀ D : CInfFramedDisc b₀, SwarmW04EDiscGP0 A D →
      Disjoint (Set.range D.framing) (⋃ l, Set.range (P.boundary l).map) →
      (swarmW04EBad A D).ncard = n →
      ∃ D' : CInfFramedDisc b₀, SwarmW04EDiscGP A D' ∧
        Set.range D'.framing ⊆ Set.range D.framing from h _ D hD hbd rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D hD hbd hn
    by_cases hB : swarmW04EBad A D = ∅
    · exact ⟨D, hD.toGP (swarmW04E_dpAvoid_of_bad_empty hB), subset_rfl⟩
    · obtain ⟨zz, hzz⟩ := Set.nonempty_iff_ne_empty.mpr hB
      obtain ⟨D₁, hD₁, hr₁, hsub, hnot⟩ := swarmW04E_dp_step A D hD hbd hzz
      have hfin : (swarmW04EBad A D).Finite := hD.dp_fin.subset (by exact fun ww h => ⟨h.1, h.2.1⟩)
      have hlt : (swarmW04EBad A D₁).ncard < n := by
        rw [← hn]
        exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun h => hnot (h ▸ hzz)⟩) hfin
      obtain ⟨D₂, hD₂, hr₂⟩ := ih _ hlt D₁ hD₁ (hbd.mono_left hr₁) rfl
      exact ⟨D₂, hD₂, hr₂.trans hr₁⟩

end Step

section Whitney

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **The exact `whitney k` disc, unconditionally**, for every Whitney pair `k` of the
general-position A4 family and every admissible level window: a smooth framed disc on a framed
boundary of the exact type `FramedDiskBoundary M (stage3WhitneyObstacle P A.F)`, with bijective
chart derivative and finitely many double points (all interior). On the boundary circle its core is
`x ↦ W.wCore (lensInnerMap ε (κ x))`. Its thickening lies in A4's Whitney carrier plus finitely many
Casson thickenings, each meeting the carrier. -/
theorem SwarmW04EGPFamily.exists_whitney_unconditional {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04EGPFamily A) (k : F.D.κ) {κ₁ κ₂ : ℝ} (h0 : 0 < κ₁) (h12 : κ₁ < κ₂)
    (h2 : κ₂ ≤ 1 - (F.W k).ε ^ 2 / 4) :
    ∃ κ ∈ Set.Ioo κ₁ κ₂, ∃ (b_W : FramedDiskBoundary M (stage3WhitneyObstacle P A.F))
      (Wd : CInfFramedDisc b_W),
      SwarmW04EDiscBij Wd ∧
      (∀ z₁ z₂ : ClosedD2, z₁ ≠ z₂ → Wd.core z₁ = Wd.core z₂ →
        (z₁ : Euc 2) ∈ OpenD2 ∧ (z₂ : Euc 2) ∈ OpenD2) ∧
      {zz : ClosedD2 × ClosedD2 | zz.1 ≠ zz.2 ∧ Wd.core zz.1 = Wd.core zz.2}.Finite ∧
      (∀ x : ClosedD2, (x : Euc 2) ∈ BoundaryS1 →
        Wd.core x = (F.W k).wCore (lensInnerMap (F.W k).ε (κ • (x : Euc 2)))) ∧
      ∃ I : Set ι, I.Finite ∧
        (∀ l ∈ I, (Set.range (A.F l).framing ∩
          (F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D).Nonempty) ∧
        Set.range Wd.framing ⊆ (F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D ∪
          ⋃ l ∈ I, (Set.range (A.F l).framing ∪ Set.range (A.G l).framing) := by
  obtain ⟨κ, hκI, b₀, D₀, b_W, hmap, hcore, hrange, -, hbd, hGP0, -⟩ :=
    F.exists_discGP k h0 h12 h2
  obtain ⟨D₁, hGP, hr₁⟩ := swarmW04E_exists_dpAvoid A D₀ hGP0 hbd
  obtain ⟨Wd, hb, hdo, hdf, I, hIfin, hImeet, hr⟩ :=
    swarmW04E_whitney_of_discGP A hGP b_W hmap
  refine ⟨κ, hκI, b_W, Wd, hb, hdo, hdf, fun x hx => ?_, I, hIfin,
    fun l hl => (hImeet l hl).mono (Set.inter_subset_inter_right _ (hr₁.trans hrange)), ?_⟩
  · have h1 := Wd.agrees_boundary ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hx⟩
    have h2 := D₀.agrees_boundary ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hx⟩
    change Wd.core x = _
    rw [← hcore x]
    exact h1.trans ((hmap _).trans h2.symm)
  · intro v hv
    rcases hr hv with h | h
    · exact Or.inl (hrange (hr₁ h))
    · exact Or.inr h

end Whitney

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarmW04E_c0_avoid
#print axioms Poincare4DModern.Core.swarmW04E_dp_step
#print axioms Poincare4DModern.Core.swarmW04E_exists_dpAvoid
#print axioms Poincare4DModern.Core.SwarmW04EGPFamily.exists_whitney_unconditional
