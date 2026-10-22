import StraighteningTarget
import Meridian

/-!
# CL-ACTUAL-SUPPORTED-MERIDIAN-STRAIGHTENING (N4c): proofs

1. **Centered chart.** `ξ` is the DG boundaryless chart `extChartAt 𝓘(ℝ,E2) ∞ y₀` of `S²`, translated by
   `translatePD` so that `ξ y₀ = 0`. No atlas is changed, and `X` is never treated as boundaryless.
2. **Native belt-coordinate patch.** `patch` is the composite of `(O-inclusion)⁻¹`, `T⁻¹` and
   (normal-ball inclusion × `ξ`), restricted to the open `Os`, with Euclidean coordinates on `E2 × E2`. Its exact
   laws are `patch_apply`, `patch_symm_apply`, `mem_patch_source`, `patch_source_sub` and `patch_target`.
3. **Local shear.** `shear` is `(t, n, z) ↦ (t, n, z − t • q n)` with `q = ξ ∘ h`. It is defined only on
   `ℝ × (D × E2)`, where `D` is the true open disk on which `q` is C∞; `q 0 = 0`.
4. **Compact track, by choice of output radii.** `a, b` come from the openness of the patch target around `(0, 0)`
   and the continuity of `q` at `0`, so the WHOLE track `(n, (1−t) q n + z)` lies in the patch target. The track is
   proved, not assumed.
5. **Suppliers.**
   - DG `exists_contDiff_compact_isotopy_eqOn_fibers_preserving_linear_map`, with `L = fst` and `A = {0} × E2`,
     gives the Euclidean isotopy.
   - DG `exists_isotopy_extension_of_isCompact` conjugates it to the SAME native level.
6. **Laws derived.**
   - The whole belt zero slice is fixed: `A` is fixed and the patch is injective.
   - The normal coordinate is preserved: `L` is preserved and the complement is fixed.
   - The exact straightening and inverse follow from the tracking and the conjugation.
7. **Raw consumer.** The SAME N3 witnesses (`twoCriticalMarkedCompositionTarget_holds`) and the generic N4a producer
   (`cutLevelTubeTarget_holds`) give the SAME `Ts`, its `B₃` law and its end avoidance. The N3 readout is re-derived,
   and the generic N4c is applied.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSupportedMeridianStraightening
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3 normalBallOpen)
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
/-! ## Helpers: translation, the native belt-coordinate patch, the local shear -/

/-- Translation of `E2` by `-p`, as a C∞ partial diffeomorphism. -/
def translatePD (p : E2) : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) E2 E2 ∞ where
  toPartialEquiv := (Equiv.addRight (-p)).toPartialEquiv
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := by
    apply ContMDiff.contMDiffOn; apply ContDiff.contMDiff
    show ContDiff ℝ ∞ (fun x : E2 => x + -p); fun_prop
  contMDiffOn_invFun := by
    apply ContMDiff.contMDiffOn; apply ContDiff.contMDiff
    show ContDiff ℝ ∞ (fun x : E2 => x + - -p); fun_prop

section SubVal
variable {M : Type} [TopologicalSpace M] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
theorem sub_symm_apply (V : Opens M) (hV : Nonempty V) (x : M) (hx : x ∈ V) :
    (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := I) V hV).symm x = ⟨x, hx⟩ :=
  (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := I) V hV).left_inv (x := ⟨x, hx⟩) (mem_univ _)

theorem mem_of_sub_target (V : Opens M) (hV : Nonempty V) (x : M)
    (hx : x ∈ (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := I) V hV).target) : x ∈ V := by
  have h := (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := I) V hV).right_inv hx
  rw [← h]
  exact ((DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := I) V hV).symm x).property
end SubVal

section Patch
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] {r : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O) (Os : Opens X)
  (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞)
  (hO : Nonempty O) (hb : Nonempty (normalBallOpen r))

/-- The native belt-coordinate patch `x ↦ (n, ξ y)` with `(n, y) = T⁻¹ x`, before restriction. -/
def patch0 : PartialDiffeomorph (𝓡∂ 4) (𝓘(ℝ,E2).prod 𝓘(ℝ,E2)) X (E2 × E2) ∞ :=
  (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal O hO).symm.trans
    (T.symm.toPartialDiffeomorph.trans
      (DifferentialGeometry.Topology.PartialDiffeomorph.prod
        (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (normalBallOpen r) hb) ξ))

/-- The native patch, restricted to `Os`, with the Euclidean model of `E2 × E2`. -/
def patch : PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ, E2 × E2) X (E2 × E2) ∞ where
  toPartialEquiv := (DifferentialGeometry.Topology.PartialDiffeomorph.restrict (patch0 O T ξ hO hb) Os
    Os.isOpen).toPartialEquiv
  open_source := (DifferentialGeometry.Topology.PartialDiffeomorph.restrict (patch0 O T ξ hO hb) Os
    Os.isOpen).open_source
  open_target := (DifferentialGeometry.Topology.PartialDiffeomorph.restrict (patch0 O T ξ hO hb) Os
    Os.isOpen).open_target
  contMDiffOn_toFun := by
    have hid : ContMDiff (𝓘(ℝ,E2).prod 𝓘(ℝ,E2)) 𝓘(ℝ, E2 × E2) ∞ (fun p : E2 × E2 => p) :=
      contMDiff_fst.prodMk_space contMDiff_snd
    exact hid.comp_contMDiffOn (DifferentialGeometry.Topology.PartialDiffeomorph.restrict (patch0 O T ξ hO hb) Os
      Os.isOpen).contMDiffOn_toFun
  contMDiffOn_invFun := by
    have hid : ContMDiff 𝓘(ℝ, E2 × E2) (𝓘(ℝ,E2).prod 𝓘(ℝ,E2)) ∞ (fun p : E2 × E2 => p) :=
      (ContinuousLinearMap.fst ℝ E2 E2).contMDiff.prodMk (ContinuousLinearMap.snd ℝ E2 E2).contMDiff
    exact (DifferentialGeometry.Topology.PartialDiffeomorph.restrict (patch0 O T ξ hO hb) Os
      Os.isOpen).contMDiffOn_invFun.comp hid.contMDiffOn (fun p hp => hp)

theorem patch_apply (x : X) (hx : x ∈ O) :
    patch O T Os ξ hO hb x = ((T.symm ⟨x, hx⟩).1.val, ξ (T.symm ⟨x, hx⟩).2) := by
  show DifferentialGeometry.Topology.PartialDiffeomorph.prod
      (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (normalBallOpen r) hb) ξ
      (T.symm ((DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := 𝓡∂ 4) O hO).symm x)) = _
  rw [sub_symm_apply O hO x hx]
  rfl

theorem patch_symm_apply (n : E2) (hn : ‖n‖ < r) (w : E2) :
    (patch O T Os ξ hO hb).symm (n, w) = (T (⟨n, hn⟩, ξ.symm w)).val := by
  show (T (((DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := 𝓘(ℝ,E2)) (normalBallOpen r)
    hb).symm n), ξ.symm w)).val = _
  rw [sub_symm_apply (normalBallOpen r) hb n hn]
  rfl

theorem mem_patch_source (x : X) (hx : x ∈ O) (hξ : (T.symm ⟨x, hx⟩).2 ∈ ξ.source) (hs : x ∈ Os) :
    x ∈ (patch O T Os ξ hO hb).source := by
  refine ⟨⟨?_, mem_univ _, mem_univ _, ?_⟩, hs⟩
  · exact (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := 𝓡∂ 4) O hO).map_source
      (x := ⟨x, hx⟩) (mem_univ _)
  · show (T.symm ((DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := 𝓡∂ 4) O hO).symm x)).2 ∈
      ξ.source
    rw [sub_symm_apply O hO x hx]
    exact hξ

theorem patch_source_sub (x : X) (hx : x ∈ (patch O T Os ξ hO hb).source) :
    ∃ hxO : x ∈ O, (T.symm ⟨x, hxO⟩).2 ∈ ξ.source ∧ x ∈ Os := by
  have hxO : x ∈ O := mem_of_sub_target (I := 𝓡∂ 4) O hO x hx.1.1
  refine ⟨hxO, ?_, hx.2⟩
  have h := hx.1.2.2.2
  change (T.symm ((DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := 𝓡∂ 4) O hO).symm x)).2 ∈
    ξ.source at h
  rw [sub_symm_apply O hO x hxO] at h
  exact h

theorem patch_target (n w : E2) (hw : (n, w) ∈ (patch O T Os ξ hO hb).target) :
    ‖n‖ < r ∧ w ∈ ξ.target := by
  have hx := (patch O T Os ξ hO hb).map_target hw
  have hr := (patch O T Os ξ hO hb).right_inv hw
  obtain ⟨hxO, hξ, -⟩ := patch_source_sub O T Os ξ hO hb _ hx
  rw [patch_apply O T Os ξ hO hb _ hxO] at hr
  have h1 := congrArg Prod.fst hr
  have h2 := congrArg Prod.snd hr
  simp only at h1 h2
  refine ⟨?_, ?_⟩
  · rw [← h1]; exact (T.symm ⟨_, hxO⟩).1.property
  · rw [← h2]; exact ξ.map_source hξ
end Patch

section Shear
variable (D : Set E2) (hD : IsOpen D) (q : E2 → E2) (hq : ContDiffOn ℝ ∞ q D)

/-- The exact LOCAL time shear `(t, (n, z)) ↦ (t, (n, z − t • q n))` on `ℝ × (D × E2)`. -/
def shear : PartialDiffeomorph 𝓘(ℝ, ℝ × (E2 × E2)) 𝓘(ℝ, ℝ × (E2 × E2)) (ℝ × (E2 × E2)) (ℝ × (E2 × E2)) ∞ where
  toFun p := (p.1, (p.2.1, p.2.2 - p.1 • q p.2.1))
  invFun p := (p.1, (p.2.1, p.2.2 + p.1 • q p.2.1))
  source := univ ×ˢ (D ×ˢ univ)
  target := univ ×ˢ (D ×ˢ univ)
  map_source' p hp := ⟨mem_univ _, hp.2.1, mem_univ _⟩
  map_target' p hp := ⟨mem_univ _, hp.2.1, mem_univ _⟩
  left_inv' p _ := by simp
  right_inv' p _ := by simp
  open_source := isOpen_univ.prod (hD.prod isOpen_univ)
  open_target := isOpen_univ.prod (hD.prod isOpen_univ)
  contMDiffOn_toFun := by
    rw [contMDiffOn_iff_contDiffOn]
    have hq' : ContDiffOn ℝ ∞ (fun p : ℝ × (E2 × E2) => q p.2.1) (univ ×ˢ (D ×ˢ univ)) :=
      hq.comp (contDiff_fst.comp contDiff_snd).contDiffOn (fun p hp => hp.2.1)
    exact contDiffOn_fst.prodMk ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk
      ((contDiff_snd.comp contDiff_snd).contDiffOn.sub (contDiffOn_fst.smul hq')))
  contMDiffOn_invFun := by
    rw [contMDiffOn_iff_contDiffOn]
    have hq' : ContDiffOn ℝ ∞ (fun p : ℝ × (E2 × E2) => q p.2.1) (univ ×ˢ (D ×ˢ univ)) :=
      hq.comp (contDiff_fst.comp contDiff_snd).contDiffOn (fun p hp => hp.2.1)
    exact contDiffOn_fst.prodMk ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk
      ((contDiff_snd.comp contDiff_snd).contDiffOn.add (contDiffOn_fst.smul hq')))

theorem shear_apply (p : ℝ × (E2 × E2)) : shear D hD q hq p = (p.1, (p.2.1, p.2.2 - p.1 • q p.2.1)) := rfl
end Shear

/-! ## N4c (generic) -/

open Poincare4D.NormalTubeParallelTransversality Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualMeridianLocalNormalForm

theorem prod_norm_lt {n w : E2} {ε : ℝ} (hn : ‖n‖ < ε) (hw : ‖w‖ < ε) : (n, w) ∈ Metric.ball (0 : E2 × E2) ε := by
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
  exact max_lt hn hw

theorem diffeo_symm_eq_of {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    (e : M ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ M) {x y : M} (h : e x = y) : e.symm y = x := by
  rw [← h]; exact e.symm_apply_apply x

theorem supportedStraighteningTarget_holds : supportedStraighteningTarget := by
  intro X _ _ _ _ r O T σ hσ Os h0 y₀ m₀ h₀ hOs κ hκ ht
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) h0
  -- N4b: the SAME local inverse of the actual normal reading
  obtain ⟨hv₀, R, hsrc, hR, hRa, -, -, hrt, hlt, hgraph, hm0, hy0, hsmm, hsmh⟩ :=
    localMeridianGraphTarget_holds O T σ hσ ⟨0, h0⟩ y₀ m₀ h₀ ht
  -- the centered sphere chart
  let ξ₀ := DifferentialGeometry.PartialDiffeomorph.extChartAt 𝓘(ℝ,E2) ∞ y₀
  let ξ := ξ₀.trans (translatePD (ξ₀ y₀))
  have hy₀ξ : y₀ ∈ ξ.source := ⟨mem_extChartAt_source (I := 𝓘(ℝ,E2)) y₀, mem_univ _⟩
  have hξ0 : ξ y₀ = 0 := by
    show ξ₀ y₀ + -(ξ₀ y₀) = 0
    rw [add_neg_cancel]
  have hξsymm0 : ξ.symm 0 = y₀ := by rw [← hξ0]; exact ξ.left_inv hy₀ξ
  -- the graph coordinate `h` and `q = ξ ∘ h`
  set hfun := meridianGraph O T σ hσ R with hhfun
  let q : E2 → E2 := fun n => ξ (hfun n)
  have hRa' : R ⟨m₀, hv₀⟩ = 0 := hRa
  have hy0' : hfun 0 = y₀ := hy0
  have h0T : (0 : E2) ∈ R.target := by rw [← hRa']; exact R.map_source hsrc
  let D : Set E2 := (R.target ∩ hfun ⁻¹' ξ.source) ∩ Metric.ball 0 r
  have hDo : IsOpen D :=
    (hsmh.continuousOn.isOpen_inter_preimage R.open_target ξ.open_source).inter Metric.isOpen_ball
  have h0D : (0 : E2) ∈ D := ⟨⟨h0T, by show hfun 0 ∈ ξ.source; rw [hy0']; exact hy₀ξ⟩,
    by rw [Metric.mem_ball, dist_self]; exact hr⟩
  have hqD : ContDiffOn ℝ ∞ q D := by
    have h := ξ.contMDiffOn_toFun.comp (hsmh.mono (fun n (hn : n ∈ D) => hn.1.1)) (fun n (hn : n ∈ D) => hn.1.2)
    exact contMDiffOn_iff_contDiffOn.mp h
  have hq0 : q 0 = 0 := by show ξ (hfun 0) = 0; rw [hy0', hξ0]
  -- the native patch
  let c := patch O T Os ξ ⟨⟨σ m₀, hv₀⟩⟩ ⟨⟨0, h0⟩⟩
  have hTx₀ : T.symm ⟨σ m₀, hv₀⟩ = (⟨0, h0⟩, y₀) := by
    have he : (⟨σ m₀, hv₀⟩ : O) = T (⟨0, h0⟩, y₀) := Subtype.ext h₀.symm
    rw [he, Diffeomorph.symm_apply_apply]
  have hx₀src : σ m₀ ∈ c.source :=
    mem_patch_source O T Os ξ _ _ (σ m₀) hv₀ (by rw [hTx₀]; exact hy₀ξ) hOs
  have hcx₀ : c (σ m₀) = (0, 0) := by
    rw [patch_apply O T Os ξ _ _ (σ m₀) hv₀, hTx₀]
    exact Prod.ext rfl hξ0
  obtain ⟨ε, hε, hεball⟩ := Metric.isOpen_iff.mp c.open_target (0, 0) (hcx₀ ▸ c.map_source hx₀src)
  obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp hDo 0 h0D
  have hqc : ContinuousAt q 0 := hqD.continuousOn.continuousAt (hDo.mem_nhds h0D)
  obtain ⟨δq, hδq, hδqb⟩ := Metric.continuousAt_iff.mp hqc (ε/2) (by positivity)
  -- the output radii
  set a := min (min (δ/2) (ε/2)) (min (δq/2) (min (κ/2) (r/2))) with ha
  set b := ε/4 with hb
  have ha0 : 0 < a := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have haδ : a < δ := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have haε : a < ε := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have haδq : a < δq := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have haκ : a < κ := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
    ((min_le_left _ _).trans_lt (by linarith)))
  have har : a < r := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
    ((min_le_right _ _).trans_lt (by linarith)))
  have hb0 : 0 < b := by positivity
  have hnD : ∀ n : E2, ‖n‖ ≤ a → n ∈ D := fun n hn =>
    hδball (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  have hqsmall : ∀ n : E2, ‖n‖ ≤ a → ‖q n‖ < ε/2 := by
    intro n hn
    have h := hδqb (x := n) (by rw [dist_zero_right]; linarith)
    rwa [hq0, dist_zero_right] at h
  have htrack : ∀ (n z : E2) (t : ℝ), ‖n‖ ≤ a → ‖z‖ ≤ b → t ∈ Icc (0:ℝ) 1 →
      (n, (1 - t) • q n + z) ∈ c.target := by
    intro n z t hn hz ht
    apply hεball
    have hq := hqsmall n hn
    have h1 : ‖(1 - t) • q n + z‖ < ε := by
      calc ‖(1 - t) • q n + z‖ ≤ ‖(1 - t) • q n‖ + ‖z‖ := norm_add_le _ _
        _ = |1 - t| * ‖q n‖ + ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖q n‖ + ‖z‖ := by
            gcongr
            rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
        _ < ε := by linarith
    exact prod_norm_lt (by linarith) h1
  have htrack1 : ∀ (n z : E2), ‖n‖ ≤ a → ‖z‖ ≤ b → (n, q n + z) ∈ c.target := by
    intro n z hn hz
    simpa using htrack n z 0 hn hz ⟨le_rfl, zero_le_one⟩
  -- the local shear and its compact Euclidean isotopy
  let φ := shear D hDo q hqD
  let K : Set (E2 × E2) := (fun p : E2 × E2 => (p.1, q p.1 + p.2)) ''
    (Metric.closedBall (0 : E2) a ×ˢ Metric.closedBall (0 : E2) b)
  have hK : IsCompact K := by
    apply (isCompact_closedBall _ _ |>.prod (isCompact_closedBall _ _)).image_of_continuousOn
    apply ContinuousOn.prodMk continuousOn_fst
    apply ContinuousOn.add _ continuousOn_snd
    apply hqD.continuousOn.comp continuousOn_fst
    intro p hp
    exact hnD _ (mem_closedBall_zero_iff.mp hp.1)
  have hsource : Icc (0:ℝ) 1 ×ˢ K ⊆ φ.source := by
    rintro ⟨t, w⟩ ⟨-, ⟨p, hp, rfl⟩⟩
    exact ⟨mem_univ _, hnD _ (mem_closedBall_zero_iff.mp hp.1), mem_univ _⟩
  have himage : φ '' (Icc (0:ℝ) 1 ×ˢ K) ⊆ univ ×ˢ c.target := by
    rintro _ ⟨⟨t, w⟩, ⟨ht, ⟨p, hp, rfl⟩⟩, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    have he : q p.1 + p.2 - t • q p.1 = (1 - t) • q p.1 + p.2 := by
      rw [sub_smul, one_smul]; abel
    show (p.1, q p.1 + p.2 - t • q p.1) ∈ c.target
    rw [he]
    exact htrack p.1 p.2 t (mem_closedBall_zero_iff.mp hp.1) (mem_closedBall_zero_iff.mp hp.2) ht
  obtain ⟨V, -, hKV, -, Φ, hΦs, hΦis, hΦ0, hΦtrack, hΦA, hΦL, S, hS, hSsub, hSfix⟩ :=
    PartialDiffeomorph.exists_contDiff_compact_isotopy_eqOn_fibers_preserving_linear_map φ
      (fun z _ => rfl) (ContinuousLinearMap.fst ℝ E2 E2) (fun z _ => rfl) (A := {0} ×ˢ univ)
      (fun z _ hz => by
        obtain ⟨h1, -⟩ := hz
        refine Prod.ext rfl ?_
        show z.2.2 - z.1 • q z.2.1 = z.2.2
        rw [show z.2.1 = (0 : E2) from h1, hq0, smul_zero, sub_zero])
      (fun z _ hz => hz) hK hsource c.open_target himage
  have hid : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ, E2 × E2)) 𝓘(ℝ, ℝ × (E2 × E2)) ∞ (fun p : ℝ × (E2 × E2) => p) :=
    contMDiff_fst.prodMk_space contMDiff_snd
  have hD : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ, E2 × E2)) 𝓘(ℝ, E2 × E2) ∞ (fun z : ℝ × (E2 × E2) => Φ z.1 z.2) :=
    hΦs.contMDiff.comp hid
  have hDi : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ, E2 × E2)) 𝓘(ℝ, E2 × E2) ∞
      (fun z : ℝ × (E2 × E2) => (Φ z.1).symm z.2) :=
    hΦis.contMDiff.comp hid
  -- the native isotopy of the SAME level
  obtain ⟨Ψ, hΨs, hΨis, hΨsrc, hconj1, hconj2, hrefl, hQc, hQsub, hQfix⟩ :=
    PartialDiffeomorph.exists_isotopy_extension_of_isCompact c Φ hD hDi hS hSsub
      (fun p x hx => (hSfix p).1 hx)
  have hΦtr : ∀ (n z : E2) (t : ℝ), ‖n‖ ≤ a → ‖z‖ ≤ b → t ∈ Icc (0:ℝ) 1 →
      Φ t (n, q n + z) = (n, (1 - t) • q n + z) := by
    intro n z t hn hz ht
    have hmem : (n, q n + z) ∈ V := hKV ⟨(n, z), ⟨mem_closedBall_zero_iff.mpr hn,
      mem_closedBall_zero_iff.mpr hz⟩, rfl⟩
    have h := hΦtrack t ht (n, q n + z) hmem
    have h0' : (φ (0, (n, q n + z))).2 = (n, q n + z) := by
      show (n, q n + z - (0:ℝ) • q n) = (n, q n + z); rw [zero_smul, sub_zero]
    rw [h0'] at h
    rw [h]
    show (n, q n + z - t • q n) = (n, (1 - t) • q n + z)
    rw [sub_smul, one_smul]; congr 1; abel
  have hsrcO : ∀ x ∈ c.source, x ∈ O := fun x hx => (patch_source_sub O T Os ξ _ _ x hx).1
  have hΨmem : ∀ t x, x ∈ c.source → Ψ t x ∈ c.source := fun t x hx => hΨsrc t ▸ ⟨x, hx, rfl⟩
  have hΨinv_mem : ∀ t x, x ∈ c.source → (Ψ t).symm x ∈ c.source := by
    intro t x hx
    rw [← hΨsrc t] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    rw [← hyx, Diffeomorph.symm_apply_apply]; exact hy
  refine ⟨hv₀, R, ξ, a, b, Ψ, c.symm '' S, hsrc, hR, hRa, hrt, hlt, hgraph, hm0, hy0, hsmm, hsmh,
    hy₀ξ, hξ0, ha0, haκ, har, hb0, fun n hn => (hnD n (mem_closedBall_zero_iff.mp hn)).1.1,
    fun n hn => (hnD n (mem_closedBall_zero_iff.mp hn)).1.2, hrefl 0 hΦ0, hΨs, hΨis, hQc,
    fun x hx => hsrcO x (hQsub hx), fun x hx => (patch_source_sub O T Os ξ _ _ x (hQsub hx)).2.2,
    hQfix, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the WHOLE belt zero slice is fixed
    intro t y
    have hfix : Ψ t (normalSlice O T ⟨0, h0⟩ y) = normalSlice O T ⟨0, h0⟩ y := by
      by_cases hx : normalSlice O T ⟨0, h0⟩ y ∈ c.source
      · have hxO : normalSlice O T ⟨0, h0⟩ y ∈ O := (T (⟨0, h0⟩, y)).property
        have hTy : T.symm ⟨normalSlice O T ⟨0, h0⟩ y, hxO⟩ = (⟨0, h0⟩, y) := by
          have he : (⟨normalSlice O T ⟨0, h0⟩ y, hxO⟩ : O) = T (⟨0, h0⟩, y) := rfl
          rw [he, Diffeomorph.symm_apply_apply]
        have hcx : c (normalSlice O T ⟨0, h0⟩ y) = (0, ξ y) := by
          rw [patch_apply O T Os ξ _ _ _ hxO, hTy]
        have h1 : c (Ψ t (normalSlice O T ⟨0, h0⟩ y)) = c (normalSlice O T ⟨0, h0⟩ y) := by
          rw [hconj2 t _ hx, hcx]
          exact (hΦA t).1 (show ((0 : E2), ξ y) ∈ ({0} ×ˢ univ : Set (E2 × E2)) from ⟨rfl, mem_univ _⟩)
        exact c.injOn (hΨmem t _ hx) hx h1
      · exact (hQfix t _ (fun h => hx (hQsub h))).1
    exact ⟨hfix, diffeo_symm_eq_of (Ψ t) hfix⟩
  · -- `O` and its first normal coordinate, forward
    intro t x hx
    by_cases hxs : x ∈ c.source
    · have hy := hΨmem t x hxs
      have hyO := hsrcO _ hy
      refine ⟨hyO, Subtype.ext ?_⟩
      have h1 := congrArg Prod.fst (hconj2 t x hxs)
      rw [patch_apply O T Os ξ _ _ _ hyO, patch_apply O T Os ξ _ _ _ hx] at h1
      simp only at h1
      rw [h1]
      exact hΦL t _
    · have he := (hQfix t x (fun h => hxs (hQsub h))).1
      have hxO' : Ψ t x ∈ O := by rw [he]; exact hx
      refine ⟨hxO', ?_⟩
      have : (⟨Ψ t x, hxO'⟩ : O) = ⟨x, hx⟩ := Subtype.ext he
      rw [this]
  · -- `O` and its first normal coordinate, inverse
    intro t x hx
    by_cases hxs : x ∈ c.source
    · have hy := hΨinv_mem t x hxs
      have hyO := hsrcO _ hy
      refine ⟨hyO, Subtype.ext ?_⟩
      have h1 := congrArg Prod.fst (hconj2 t _ hy)
      rw [Diffeomorph.apply_symm_apply, patch_apply O T Os ξ _ _ _ hyO, patch_apply O T Os ξ _ _ _ hx] at h1
      simp only at h1
      rw [h1]
      exact (hΦL t ((T.symm ⟨(Ψ t).symm x, hyO⟩).1.val, ξ (T.symm ⟨(Ψ t).symm x, hyO⟩).2)).symm
    · have he := (hQfix t x (fun h => hxs (hQsub h))).2
      have hxO' : (Ψ t).symm x ∈ O := by rw [he]; exact hx
      refine ⟨hxO', ?_⟩
      have : (⟨(Ψ t).symm x, hxO'⟩ : O) = ⟨x, hx⟩ := Subtype.ext he
      rw [this]
  · -- the exact straightening law
    intro n z t hn hz ht hnr
    have hT1 := htrack1 n z hn hz
    have hTt := htrack n z t hn hz ht
    refine ⟨(patch_target O T Os ξ _ _ _ _ hT1).2, (patch_target O T Os ξ _ _ _ _ hTt).2, ?_, ?_⟩
    · have h := hconj1 t (n, q n + z) hT1
      rw [hΦtr n z t hn hz ht, patch_symm_apply O T Os ξ _ _ n hnr, patch_symm_apply O T Os ξ _ _ n hnr] at h
      exact h
    · apply diffeo_symm_eq_of
      have h := hconj1 t (n, q n + z) hT1
      rw [hΦtr n z t hn hz ht, patch_symm_apply O T Os ξ _ _ n hnr, patch_symm_apply O T Os ξ _ _ n hnr] at h
      exact h
  · -- the SAME `σ(m(n))` is straightened
    intro n hn hnr
    have hT1 := htrack1 n 0 hn (by rw [norm_zero]; exact hb0.le)
    have hξs : hfun n ∈ ξ.source := (hnD n hn).1.2
    have hg := hgraph n (hnD n hn).1.1 hnr
    have e1 : hfun n = ξ.symm (q n + 0) := by rw [add_zero]; exact (ξ.left_inv hξs).symm
    have h := hconj1 1 (n, q n + 0) hT1
    rw [hΦtr n 0 1 hn (by rw [norm_zero]; exact hb0.le) ⟨zero_le_one, le_rfl⟩,
      patch_symm_apply O T Os ξ _ _ n hnr, patch_symm_apply O T Os ξ _ _ n hnr] at h
    rw [sub_self, zero_smul, zero_add, hξsymm0] at h
    have hσ' : σ (R.symm n).val = (T (⟨n, hnr⟩, ξ.symm (q n + 0))).val := by
      rw [← hg, ← e1]
      rfl
    refine ⟨by rw [hσ']; exact h, ?_⟩
    apply diffeo_symm_eq_of; rw [hσ']; exact h
  · -- for every ORIGINAL attaching parameter in the source
    intro w hw hwa hnr
    have hRw := hlt w hw
    have hT1 := htrack1 _ 0 hwa (by rw [norm_zero]; exact hb0.le)
    have hξs : hfun (normalReading O T σ hσ w) ∈ ξ.source := (hnD _ hwa).1.2
    have hg := hgraph _ (hnD _ hwa).1.1 hnr
    have hσw : σ w.val = σ (R.symm (normalReading O T σ hσ w)).val := by rw [hRw]
    have e1 : hfun (normalReading O T σ hσ w) = ξ.symm (q (normalReading O T σ hσ w) + 0) := by
      rw [add_zero]; exact (ξ.left_inv hξs).symm
    have h := hconj1 1 (normalReading O T σ hσ w, q (normalReading O T σ hσ w) + 0) hT1
    rw [hΦtr _ 0 1 hwa (by rw [norm_zero]; exact hb0.le) ⟨zero_le_one, le_rfl⟩,
      patch_symm_apply O T Os ξ _ _ _ hnr, patch_symm_apply O T Os ξ _ _ _ hnr] at h
    rw [sub_self, zero_smul, zero_add, hξsymm0] at h
    have hσ' : σ w.val = (T (⟨normalReading O T σ hσ w, hnr⟩, ξ.symm (q (normalReading O T σ hσ w) + 0))).val := by
      rw [hσw, ← hg, ← e1]
      rfl
    refine ⟨by rw [hσ']; exact h, ?_⟩
    apply diffeo_symm_eq_of; rw [hσ']; exact h


/-! ## N4c raw consumer on the SAME original N3/N4a witnesses -/

section Raw
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary ActualRegularMiddleLevelSmooth ActualCommonLevelPair RelativeMarkedTrace
open ActualTubeCorrection FiniteCommonCriticalAttachments ActualPointwiseMarkedCrossing
open ActualIndexThreeIncomingMarking ActualTwoCriticalComposition FramedSphereTransport
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open Poincare4D.ActualSmoothMorseNormalProducts (beltTubeOpen actualIndexTwoBeltTubeDiffeomorph)
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **N4c PROVED (raw consumer).** -/
theorem supportedStraighteningRawTarget_holds :
    supportedStraighteningRawTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) := by
  intro A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂, _, C₃, _, _, _, _, _, _, H₂, lo₃, hi₃, R₃, B₃, ε₃, L, _, _, Θ₃, _, _, hsl, _, _, _, _, _, _, _,
    _, hε₃, hlo₃, hshi₃, _, _, _, _, _, _, _, _, _, _, _, _, hΘ3f, _, hmark2, _⟩ :=
    twoCriticalMarkedCompositionTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  have hδ₃ := C₃.scales.cut_eq
  have hsl' : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 < c₃ - C₃.scales.cut.δ := by
    rw [hδ₃]; exact hsl
  have hτ : c₃ - C₃.scales.cut.δ ∈ Icc lo₃ hi₃ := ⟨by linarith, hshi₃.le⟩
  have hs : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 ∈ Icc lo₃ hi₃ := ⟨by linarith, by linarith⟩
  have hχ := toIndexThree_χ (F.interior.D p₃.val) hk3 p₃.property
  have hRad := toIndexThree_handleRadius (F.interior.D p₃.val) hk3 p₃.property
  have hHt := toIndexThree_handleHeight (F.interior.D p₃.val) hk3 p₃.property
  have hR0 := beltNormalRadius_pos (F.interior.D p₃.val)
  have hsle := (C₃.scales.cut.d (.inl p₃)).s_le
  have hspos := (C₃.scales.cut.d (.inl p₃)).s_pos
  have hκ : handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s <
      9/8 * handleRadius (indexThreeChart F p₃ hk3) := by
    show _ < 9/8 * handleRadius (toIndexThree (F.interior.D p₃.val) hk3 p₃.property)
    rw [hRad]; nlinarith
  have hδpos : 0 < C₃.scales.cut.δ := C₃.scales.cut.δ_pos
  have hδE : C₃.scales.cut.δ < handleHeight (indexThreeChart F p₃ hk3) / 2 := by
    have h1 := (C₃.scales.cut.d (.inl p₃)).δ_small
    rw [C₃.scales.cut.δ_eq (.inl p₃), C₃.scales.cut.E_eq (.inl p₃)] at h1
    show _ < handleHeight (toIndexThree (F.interior.D p₃.val) hk3 p₃.property) / 2
    rw [hHt]; exact h1
  have hint : ∀ y ∈ (indexThreeChart F p₃ hk3).χ.source,
      nativeModel.IsInteriorPoint ((indexThreeChart F p₃ hk3).χ y) := by
    intro y hy
    have hy' : y ∈ (F.interior.D p₃.val).χ.source := by
      have : (indexThreeChart F p₃ hk3).χ = (F.interior.D p₃.val).χ := hχ
      rw [this] at hy; exact hy
    have : (indexThreeChart F p₃ hk3).χ y = (F.interior.D p₃.val).χ y := by
      show (toIndexThree (F.interior.D p₃.val) hk3 p₃.property).χ y = _
      rw [hχ]
    rw [this]
    exact F.interior.interior p₃.val _ ((F.interior.D p₃.val).χ.map_source hy')
  obtain ⟨-, Oτ, Tτ, Os, Ts, hTf, -, -, -, hTsmap, hTsflow, hTsinv, -, hTint, hTends⟩ :=
    cutLevelTubeTarget_holds A₀.smooth (indexThreeChart F p₃ hk3) C₃.scales.cut.δ hδpos hδE hint R₃ B₃ hτ _ hs
  let _ := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) :=
    actualFullLevel_isManifold U g A₀.smooth _ (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs)
      (bandTopRegular R₃ _ hs)
  have h0 : ‖(0 : E2)‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3) := by
    have := beltNormalRadius_pos (indexThreeChart F p₃ hk3); rw [norm_zero]; positivity
  have h02 : ‖(0 : E2)‖ < handleRadius (indexTwoChart F p₂ hk2) := by
    rw [norm_zero]; exact beltNormalRadius_pos _
  have hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) :=
    (contMDiff_subtype_val (I := 𝓡∂ 4) (U := Os)).comp (Ts.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  have hflow : ∀ z : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)), (Ts z).val.val =
      B₃.dynamics.flow ((F.interior.D p₃.val).χ (attachingModelPoint ActualSmoothMorseNormalProducts.three_le_five
        (Real.sqrt (2*C₃.scales.cut.δ)) z.1.val z.2))
        (c₃ - C₃.scales.cut.δ - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) := by
    intro z
    rw [hTsflow z]
    show B₃.dynamics.flow ((toIndexThree (F.interior.D p₃.val) hk3 p₃.property).χ _) _ = _
    rw [hχ]
  have hread : ∀ (m : CellBoundary 3) (hz : (0 : EuclideanSpace ℝ (Fin (5-3))) ∈ Metric.closedBall 0
        (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
      (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨0, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
      (H₂ (L.symm ⟨_, h⟩)).val = (Ts (⟨0, h0⟩, m)).val.val := by
    intro m hz h
    obtain ⟨hpt, -, hrest⟩ := hmark2 (Θ₃.symm (m, ⟨0, hz⟩))
    rw [Homeomorph.apply_symm_apply] at hpt
    obtain ⟨-, hH, -, -⟩ := hrest h
    rw [hH, hflow, hpt]
    congr 2
    simp only [attachingModelPoint]
    rw [Real.sq_sqrt (by positivity), hδ₃, show 2 * (C₃.scales.b / 4) = C₃.scales.b / 2 by ring, add_comm]
  have hOsends : ∀ y : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2), y ∈ Os →
      y.val ∉ range (bottom (U:Set P)) ∧ y.val ∉ range (top (U:Set P)) := by
    intro y hy
    have hyz : (Ts (Ts.symm ⟨y, hy⟩)).val = y := congrArg Subtype.val (Ts.apply_symm_apply ⟨y, hy⟩)
    obtain ⟨-, hb, ht⟩ := hTint (Ts.symm ⟨y, hy⟩)
    obtain ⟨heb, het⟩ := hTends (Ts.symm ⟨y, hy⟩)
    rw [← hyz]
    exact ⟨fun h => hb (heb.mp h), fun h => ht (het.mp h)⟩
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₃, hs, Os, Ts, h0, h02, hσ, hflow, hread, hOsends, ?_⟩
  intro y₀ m₀ h₀ ht
  obtain ⟨hv₀, R, ξ, a, b, Ψ, Q, _, _, _, _, _, _, hm0, _, _, _, hy₀ξ, hξ0, ha0, haκ, har, hb0, hball, _,
    hΨ0, hΨs, hΨis, hQc, hQO, hQOs, hQfix, hbelt, _, _, _, hstr, _⟩ :=
    supportedStraighteningTarget_holds (beltTubeOpen U g (indexTwoChart F p₂ hk2))
      (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
        (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
      (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) hσ Os h02 y₀ m₀ h₀ (Ts (⟨0, h0⟩, m₀)).property
      (Real.sqrt (3*C₂.scales.b/4)) (Real.sqrt_pos.2 (by have := C₂.scales.positive; positivity)) ht
  refine ⟨R, ξ, a, b, Ψ, Q, hm0, hy₀ξ, hξ0, ha0, haκ, har, hb0, hball, hΨ0, hΨs, hΨis, hQc, hQO, hQOs, hQfix,
    ?_, fun t y => (hbelt t y).1, ?_⟩
  · intro t x hx
    apply hQfix
    intro hxQ
    have he := hOsends x (hQOs hxQ)
    rcases hx with h | h
    · exact he.1 h
    · exact he.2 h
  · intro n hn hnr hz h
    exact ⟨hread _ hz h, (hstr n hn hnr).1⟩
end Raw

end Poincare4D.ActualSupportedMeridianStraightening

#print axioms Poincare4D.ActualSupportedMeridianStraightening.supportedStraighteningTarget_holds
#print axioms Poincare4D.ActualSupportedMeridianStraightening.supportedStraighteningRawTarget_holds
