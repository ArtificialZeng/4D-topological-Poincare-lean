import FiniteNativeBandCoreTarget
import FiniteNativeBandCoreRaw
import SmoothPieceLocalization
import AnnulusIntersectionSupportCover

/-! Proof of CL-ACTUAL-FINITE-NATIVE-BAND-CORE: a FINITE family of ORIGINAL native bands.

- `merged_bands`: per-band cf1c23d39 `block_local` at the same compact ball, merged over `Σ l, Fin (m l)`, with band
  labels and the EXACT image union `(⋃ l, range nativeBand_l) ∩ chartMap i '' val⁻¹' K`.
- (1) ONE call of root's `finiteChartRegularAvoidanceTarget_holds` (06e3707c9) with the merged family: ONE common
  vector and isotopy for all bands. Root d08bf1215's inverse-displacement argument is reused unchanged, together with
  my e95956e5f curve localization.
- (2) my 06f377a51 support-cover argument with `B` (`band_interior`, `local_ball`, finite subcover).
- `specializes_single_band`: (1) at `κ = Unit` gives root's UNCHANGED `targetCoreClearingTarget`. -/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteNativeBandCoreProof
attribute [local instance] ActualFiniteChartRelativeAvoidance.blockTopology
open Set Metric unitInterval
open scoped ContDiff
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Ambient)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualSupportedTranslation ActualSupportedCutoffIsotopy
open ActualFiniteChartRelativeAvoidance
open ActualTerminalCompactChartCover (nativeBand)
open ActualFiniteNativeBandCoreNext

/-- The per-band one-chart localizations merged into ONE finite family, with the EXACT image union over all bands. -/
theorem merged_bands {n : ℕ} (sign : Fin n → Bool) {κ : Type} [Finite κ] (k : κ → Fin n) (r s : κ → I)
    (hrs : ∀ l, 0 < (r l : ℝ) ∧ r l < s l ∧ (s l : ℝ) < 1)
    (i : ChartIndex n) (K : Set Ambient) (hK : IsCompact K) (hKs : K ⊆ sourceSet i) :
    ∃ (Idx : Type) (_ : Finite Idx) (J : Idx → Set (ℝ × ℝ)) (B : Idx → ℝ × ℝ → Ambient),
      (∀ q, IsCompact (J q)) ∧ (∀ q, ContDiff ℝ ∞ (B q)) ∧ (∀ q, B q '' J q ⊆ K) ∧
      (⋃ q, chartMap sign i '' (Subtype.val ⁻¹' (B q '' J q))) =
        (⋃ l, range (nativeBand sign (k l) (r l) (s l))) ∩ chartMap sign i '' (Subtype.val ⁻¹' K) := by
  classical
  have hL := fun l => ActualAnnulusOneChartLocalizationProof.block_local sign (k l) (r l) (s l)
    (hrs l).1 (hrs l).2.1 (hrs l).2.2 i K hK hKs
  let m : κ → ℕ := fun l => Classical.choose (hL l)
  let J : ∀ l, Fin (m l) → Set (ℝ × ℝ) := fun l => Classical.choose (Classical.choose_spec (hL l))
  let B : ∀ l, Fin (m l) → ℝ × ℝ → Ambient := fun l =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hL l)))
  have hspec := fun l =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hL l))))
  refine ⟨Σ l, Fin (m l), inferInstance, fun q => J q.1 q.2, fun q => B q.1 q.2, ?_, ?_, ?_, ?_⟩
  · rintro ⟨l, q⟩
    obtain ⟨_, h1, -⟩ := hspec l
    exact h1 q
  · rintro ⟨l, q⟩
    obtain ⟨_, -, h2, -⟩ := hspec l
    exact h2 q
  · rintro ⟨l, q⟩
    obtain ⟨_, -, -, -, -, h5, -⟩ := hspec l
    exact h5 q
  · rw [iUnion_sigma, iUnion_inter]
    refine iUnion_congr fun l => ?_
    obtain ⟨_, -, -, -, -, -, -, -, h8⟩ := hspec l
    exact h8

theorem finiteNativeBandCoreTarget_holds : finiteNativeBandCoreTarget := by
  refine ⟨?_, ?_⟩
  · -- (1) ONE common move for the whole finite band family
    intro n sign κ _ k r s hrs ι _ c D f i z a b R ε P hD hf hfs ha hab hbR hε hball hP hneq
    have hbsource : closedBall z b ⊆ sourceSet i :=
      (closedBall_subset_closedBall hbR.le).trans hball
    have hasource : closedBall z a ⊆ sourceSet i :=
      (closedBall_subset_closedBall hab.le).trans hbsource
    obtain ⟨D',g,hD',hgsource,hDc,hgeq,hgC,hgK,hgexact,hgmark,hgimage⟩ :=
      ActualSmoothPieceLocalizationProof.smoothPieceLocalizationTarget_holds
        ℝ ι n sign c D f i (closedBall z b) hD hf hfs (isCompact_closedBall z b) hbsource
    obtain ⟨Idx, hIdx, J, B, hJ, hBC, hBK, hBimage⟩ :=
      merged_bands sign k r s hrs i (closedBall z a) (isCompact_closedBall z a) hasource
    have hgS : ∀ j, g j '' D' j ⊆ sourceSet i := fun j => (hgK j).trans hbsource
    have hBS : ∀ q, B q '' J q ⊆ sourceSet i := fun q => (hBK q).trans hasource
    have hloc : (⋃ j, g j '' D' j) ∩ (⋃ q, B q '' J q) ⊆ ball z b := by
      intro x hx
      obtain ⟨q,hq⟩ := mem_iUnion.mp hx.2
      exact mem_ball.mpr ((mem_closedBall.mp (hBK q hq)).trans_lt hab)
    obtain ⟨ρ,v,h,hmem,hmem',H,hρ,hv,hiso,hmark,hmark',hcont,hcont',hzero,
      htail,hcomp,hfix,hclosure,hbd,himage,hprotect,hsmooth,havoid⟩ :=
      finiteChartRegularAvoidanceTarget_holds n sign i ι Idx g D' B J z b R
        (min ε (b-a)) P hP hneq (ha.trans hab) hbR (lt_min hε (sub_pos.mpr hab))
        hball hDc hJ
        (fun j => ((hgC j).differentiable (by simp)).differentiableOn)
        (fun q => ((hBC q).differentiable (by simp)).differentiableOn) hgS hBS hloc
    have hsize (t : ℝ) : ‖Real.smoothTransition t • v‖ ≤ ‖v‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg t)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)
    have hsmall (t : ℝ) (x : Ambient) :
        dist (h t x) x < min ε (b-a) ∧ dist ((h t).symm x) x < min ε (b-a) := by
      exact ⟨((hiso.1 t).2.2.2.2.2.1 x |>.trans (hsize t)).trans_lt hv,
        ((hiso.1 t).2.2.2.2.2.2 x |>.trans (hsize t)).trans_lt hv⟩
    refine ⟨ρ,v,h,hmem,hmem',H,hρ,hv,hiso,hmark,hmark',hcont,hcont',hzero,
      htail,hcomp,hfix,hclosure,hbd,hprotect,hsmooth,hsmall,?_⟩
    -- root d08bf1215's inverse-displacement argument, unchanged, now with the merged exact band union
    apply Set.disjoint_left.mpr
    intro y hyA hyB
    obtain ⟨x,hxA,hxy⟩ := hyA
    obtain ⟨q,hqa,hqy⟩ := hyB.2
    let p : sourceSet i := ⟨(h 1).symm (q : Ambient), hmem' 1 q⟩
    have hpx : chartMap sign i p = x := by
      change chartMap sign i ⟨(h 1).symm (q : Ambient), hmem' 1 q⟩ = x
      rw [← hmark' 1 q, hqy, ← hxy]
      exact (H 1).symm_apply_apply x
    have hpball : (p : Ambient) ∈ closedBall z b := by
      apply mem_closedBall.mpr
      have hd := (hsmall 1 (q : Ambient)).2.trans_le (min_le_right ε (b-a))
      have hqa' : dist (q : Ambient) z ≤ a := mem_closedBall.mp hqa
      have ht := dist_triangle ((h 1).symm (q : Ambient)) (q : Ambient) z
      change dist ((h 1).symm (q : Ambient)) z ≤ b
      linarith
    have hxlocal : x ∈ ⋃ j, chartMap sign i '' (Subtype.val ⁻¹' (g j '' D' j)) := by
      rw [hgimage]
      exact ⟨hxA, p, hpball, hpx⟩
    have hylocal : y ∈ ⋃ q, chartMap sign i '' (Subtype.val ⁻¹' (B q '' J q)) := by
      rw [hBimage]
      exact hyB
    obtain ⟨j,hxj⟩ := mem_iUnion.mp hxlocal
    obtain ⟨l,hyl⟩ := mem_iUnion.mp hylocal
    exact (Set.disjoint_left.mp (havoid j l)) ⟨x,hxj,hxy⟩ hyl
  · -- (2) the finite-band nested support cover
    intro n sign κ _ k r s hrs A U hA hU hAU
    classical
    let Bs : Set (FiniteKinkPlumbing.Space sign) := ⋃ l, range (nativeBand sign (k l) (r l) (s l))
    have hBs : IsCompact Bs := isCompact_iUnion fun l =>
      isCompact_range (ActualTerminalCompactChartCover.nativeBand_continuous sign (k l) (r l) (s l))
    let Z : Set (FiniteKinkPlumbing.Space sign) := A ∩ Bs
    have hZ : IsCompact Z := hA.inter_right hBs.isClosed
    have hloc : ∀ x : Z, ∃ w : (Σ i : ChartIndex n, sourceSet i × ℝ), 0 < w.2.2 ∧
        chartMap sign w.1 w.2.1 = x ∧ closedBall (w.2.1 : Ambient) w.2.2 ⊆ sourceSet w.1 ∧
        chartMap sign w.1 '' (Subtype.val ⁻¹' closedBall (w.2.1 : Ambient) w.2.2) ⊆ U := by
      rintro ⟨x, hxA, hxB⟩
      obtain ⟨l, hl⟩ := mem_iUnion.mp hxB
      obtain ⟨p, rfl⟩ := hl
      exact ActualAnnulusIntersectionSupportCoverProof.local_ball sign hU _
        (ActualAnnulusIntersectionSupportCoverProof.band_interior sign (k l) (r l) (s l)
          (hrs l).2.1 (hrs l).2.2 p) (hAU ⟨hxA, hxB⟩)
    let w : Z → (Σ i : ChartIndex n, sourceSet i × ℝ) := fun x => Classical.choose (hloc x)
    have hw : ∀ x : Z, 0 < (w x).2.2 ∧ chartMap sign (w x).1 (w x).2.1 = x ∧
        closedBall ((w x).2.1 : Ambient) (w x).2.2 ⊆ sourceSet (w x).1 ∧
        chartMap sign (w x).1 '' (Subtype.val ⁻¹' closedBall ((w x).2.1 : Ambient) (w x).2.2) ⊆ U :=
      fun x => Classical.choose_spec (hloc x)
    let V : Z → Set (FiniteKinkPlumbing.Space sign) := fun x =>
      chartMap sign (w x).1 '' (Subtype.val ⁻¹' ball ((w x).2.1 : Ambient) ((w x).2.2 / 4))
    have hVo : ∀ x, IsOpen (V x) := fun x =>
      (FiniteOrientationTransitions.isOpenEmbedding_chartMap sign _).isOpenMap _
        (isOpen_ball.preimage continuous_subtype_val)
    have hZV : Z ⊆ ⋃ x, V x := by
      intro y hy
      have h0 := (hw ⟨y, hy⟩).1
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, (w ⟨y, hy⟩).2.1, mem_ball_self (by linarith), (hw ⟨y, hy⟩).2.1⟩
    obtain ⟨t, ht⟩ := hZ.elim_finite_subcover V hVo hZV
    let e : Fin t.card ≃ t := t.equivFin.symm
    let x : Fin t.card → Z := fun j => (e j : Z)
    refine ⟨t.card, fun j => (w (x j)).1, fun j => ((w (x j)).2.1 : Ambient), fun j => (w (x j)).2.2 / 4,
      fun j => (w (x j)).2.2 / 2, fun j => (w (x j)).2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      have h0 := (hw (x j)).1
      exact ⟨by positivity, by linarith, by linarith⟩
    · exact fun j => (hw (x j)).2.2.1
    · exact fun j => (hw (x j)).2.2.2
    · intro y hy
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (ht hy)
      refine mem_iUnion.mpr ⟨e.symm ⟨z, hz⟩, ?_⟩
      have hxj : x (e.symm ⟨z, hz⟩) = z := by
        simp only [x, Equiv.apply_symm_apply]
      show y ∈ V (x (e.symm ⟨z, hz⟩))
      rw [hxj]
      exact hyz
    · intro j
      refine ⟨ActualAnnulusOneChartLocalizationProof.isCompact_chartImage sign _ (isCompact_closedBall _ _)
        (hw (x j)).2.2.1, ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨y, -, rfl⟩
      exact FiniteOrientationTransitions.chartMap_not_mem_boundary sign _ y
    · intro j l
      exact ActualAnnulusOneChartLocalizationProof.block_local sign (k l) (r l) (s l)
        (hrs l).1 (hrs l).2.1 (hrs l).2.2 _ _ (isCompact_closedBall _ _) (hw (x j)).2.2.1

/-- Specialization to ONE band (`κ = Unit`): root d08bf1215's UNCHANGED single-band target. -/
theorem specializes_single_band : ActualChartTargetCoreClearing.targetCoreClearingTarget := by
  intro n sign k r s hr hrs hs ι _ c D f i z a b R ε P hD hf hfs ha hab hbR hε hball hP hneq
  obtain ⟨ρ, v, h, hmem, hmem', H, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17⟩ := finiteNativeBandCoreTarget_holds.1 n sign Unit (fun _ => k) (fun _ => r) (fun _ => s)
      (fun _ => ⟨hr, hrs, hs⟩) ι c D f i z a b R ε P hD hf hfs ha hab hbR hε hball hP hneq
  refine ⟨ρ, v, h, hmem, hmem', H, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, ?_⟩
  simpa only [iUnion_const] using h17

/-- The exact frozen raw consumer, applied to the real producer. -/
theorem exact_consumer : finiteNativeBandCoreTarget := exactRaw finiteNativeBandCoreTarget_holds

end Poincare4D.ActualFiniteNativeBandCoreProof

#print axioms Poincare4D.ActualFiniteNativeBandCoreProof.finiteNativeBandCoreTarget_holds
#print axioms Poincare4D.ActualFiniteNativeBandCoreProof.specializes_single_band
