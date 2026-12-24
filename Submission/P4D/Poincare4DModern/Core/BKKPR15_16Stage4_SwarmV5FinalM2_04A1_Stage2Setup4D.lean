import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM2_02A_CurveAvoidance4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM2_03B_Stage1Push4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #69 — Frontier #2 Final M2 Module 04A1: Stage 2 Setup & Pairing-Segment Finiteness

Defines:
1. Smooth-curve extraction `swarmV5FinalM2_exists_U_seg_curves`: for every `(k, b)`, the image
   `swarmV5FinalUCore fb k b '' swarmV5FinalUSegSet fb k b` is covered by finitely many smooth
   1D curves `γ i : ℝ → M` on `[0, 1]` whose `[0, 1]`-images lie inside `Set.range (U k b).framing`
   (reusing `finite_manifold_transverse_intersections`, `swarmV5M2_collar_stability_self`, and
   `pkg.meridian{A,B}_framing_injective`).
2. `swarmV5FinalM2Stage2ClosedAvoid st1 l` (including `swarmV5FinalM2AllChartWCore fb` and
   `⋃ k, Set.range (st1.symFam.sph k).sphere.core`), its closedness, and `st1.W₂ l` avoidance.
3. `SwarmV5FinalStage2State`, base state `swarmV5FinalM2_stage2_initState`, and extracted
   foreign-chart / foreign-body / sym-sphere clearance lemmas.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Stage2SetupHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Finiteness of transverse intersections between any two `CInfFramedDisc` cores on `ClosedD2`. -/
lemma swarmV5FinalM2_finite_disc_inter
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂)
    (htr : ∀ x y : ClosedD2, IsManifoldTransverseAt 4 (discCoreMap4D D₁) (discCoreMap4D D₂) x.1 y.1) :
    {p : ClosedD2 × ClosedD2 | D₁.core p.1 = D₂.core p.2}.Finite := by
  have hsm₁ : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D₁) :=
    D₁.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hsm₂ : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D₂) :=
    D₂.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hfin : {p : Euc 2 × Euc 2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧
      discCoreMap4D D₁ p.1 = discCoreMap4D D₂ p.2}.Finite :=
    finite_manifold_transverse_intersections (by norm_num)
      (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _) hsm₁.contMDiffOn
      (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _) hsm₂.contMDiffOn
      (fun x hx y hy => htr ⟨x, hx⟩ ⟨y, hy⟩)
  let f : ClosedD2 × ClosedD2 → Euc 2 × Euc 2 := fun p => (p.1.1, p.2.1)
  have hf : Function.Injective f := fun p q hpq =>
    Prod.ext (Subtype.ext (congrArg Prod.fst hpq)) (Subtype.ext (congrArg Prod.snd hpq))
  refine (hfin.preimage hf.injOn).subset fun p hp => ⟨p.1.2, p.2.2, ?_⟩
  exact (discCoreMap4D_eq_core D₁ p.1).trans (hp.trans (discCoreMap4D_eq_core D₂ p.2).symm)

omit [SecondCountableTopology M] in
/-- Smoothness of the affine line segment `t ↦ discCoreMap4D D ((1 - t) • a + t • c)` on `ℝ`. -/
lemma swarmV5FinalM2_contMDiff_discSeg
    {K' : Set M} {b : FramedDiskBoundary M K'} (D : CInfFramedDisc b) (a c : Euc 2) :
    ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞
      (fun t : ℝ => discCoreMap4D D ((1 - t) • a + t • c)) := by
  have hline : ContDiff ℝ ∞ (fun t : ℝ => ((1 - t) • a + t • c : Euc 2)) :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)
  exact D.contMDiff_extMap.comp
    (contDiff_euc2ProdToEuc4.comp (hline.prodMk contDiff_const)).contMDiff

/-- Finiteness of self-double points of a tubed meridian cap `U k b`. -/
lemma swarmV5FinalM2_U_self_dp_finite
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) :
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb k b p.2}.Finite := by
  have hint_one : ∀ x y : ClosedD2, x ≠ y →
      swarmV5FinalUCore fb k b x = swarmV5FinalUCore fb k b y → ‖(x : Euc 2)‖ < 1 / 2 := by
    intro x y hne hEq
    by_contra hge; push Not at hge
    let px : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    let py : StandardHandle := (y, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hpx_raw : (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) px =
        fb.B.S3.pkg.rawMeridianFraming k b px := by
      cases b
      · exact fb.U.meridianA_tubed_outer_eq k px hge
      · exact fb.U.meridianB_tubed_outer_eq k px hge
    have hEq_fr : (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) px =
        (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) py := by
      cases b <;> exact hEq
    rcases fb.U.cap_cases k b py with hpy_raw | hpy_add
    · have hraw_eq : fb.B.S3.pkg.rawMeridianFraming k b px = fb.B.S3.pkg.rawMeridianFraming k b py :=
        hpx_raw.symm.trans (hEq_fr.trans hpy_raw)
      cases b
      · exact hne (congrArg Prod.fst (fb.B.S3.pkg.meridianA_framing_injective k hraw_eq))
      · exact hne (congrArg Prod.fst (fb.B.S3.pkg.meridianB_framing_injective k hraw_eq))
    · exact Set.disjoint_left.mp (fb.U.added_outer_meridian k k b b) hpy_add
        ⟨px, hge, hpx_raw.symm.trans hEq_fr⟩
  cases b
  · exact (swarmV5M2_collar_stability_self P.orient (fb.U.meridianA_tubed k) (fb.U.meridianA_tubed_bij k)
      (fun x y hne hEq => ⟨(hint_one x y hne hEq).trans (by norm_num),
        (hint_one y x hne.symm hEq.symm).trans (by norm_num)⟩)
      (fun x y hne hEq => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
        (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr
        (fb.U.cap_transverse k k false false x y (fun h => hne (by cases h; rfl))))).1
  · exact (swarmV5M2_collar_stability_self P.orient (fb.U.meridianB_tubed k) (fb.U.meridianB_tubed_bij k)
      (fun x y hne hEq => ⟨(hint_one x y hne hEq).trans (by norm_num),
        (hint_one y x hne.symm hEq.symm).trans (by norm_num)⟩)
      (fun x y hne hEq => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
        (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr
        (fb.U.cap_transverse k k true true x y (fun h => hne (by cases h; rfl))))).1

/-- For any `(k, b)`, the set of endpoint pairs defining `swarmV5FinalUSegSet fb k b` is finite,
yielding finitely many smooth `ℝ → M` curves covering `U k b '' swarmV5FinalUSegSet fb k b`. -/
lemma swarmV5FinalM2_U_seg_endpoints_finite
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) :
    ∃ E : Set (ClosedD2 × ClosedD2), E.Finite ∧
      swarmV5FinalUSegSet fb k b ⊆ ⋃ e ∈ E, Set.range (closedD2SegPath e.1 e.2) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let κ := fb.B.S3.S.κ
  let NearL : Set κ := {l : κ | (Set.range (swarmV5FinalUCore fb k b) ∩
    ((fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
      Set.range (fb.U.meridianA_tubed l).framing ∪ Set.range (fb.U.meridianB_tubed l).framing)).Nonempty}
  have hNearL_fin : NearL.Finite :=
    swarmV5M2_locallyFinite_finite_inter_compact fb.U.transverse_lf
      (isCompact_range (swarmV5FinalUCore fb k b).continuous)
  have hmem_near : ∀ l b' x y, swarmV5FinalUCore fb k b x = swarmV5FinalUCore fb l b' y → l ∈ NearL := by
    intro l b' x y hEq
    refine ⟨swarmV5FinalUCore fb k b x, ⟨x, rfl⟩, ?_⟩
    rw [hEq]; cases b'
    · left; right; exact (fb.U.meridianA_tubed l).range_core_subset ⟨y, rfl⟩
    · right; exact (fb.U.meridianB_tubed l).range_core_subset ⟨y, rfl⟩
  have hPair_fin : ∀ l₁ l₂ (b₁ b₂ : Bool), (l₁, b₁) ≠ (l₂, b₂) →
      {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb l₁ b₁ p.1 = swarmV5FinalUCore fb l₂ b₂ p.2}.Finite := by
    intro l₁ l₂ b₁ b₂ hne
    have htr : ∀ x y : ClosedD2, IsManifoldTransverseAt 4
        (if b₁ then discCoreMap4D (fb.U.meridianB_tubed l₁) else discCoreMap4D (fb.U.meridianA_tubed l₁))
        (if b₂ then discCoreMap4D (fb.U.meridianB_tubed l₂) else discCoreMap4D (fb.U.meridianA_tubed l₂)) x.1 y.1 :=
      fun x y => fb.U.cap_transverse l₁ l₂ b₁ b₂ x y fun h => hne (by
        have h1 := congrArg Prod.fst h; have h2 := congrArg (fun t => t.2.1) h
        dsimp only at h1 h2; exact Prod.ext h1 h2)
    cases b₁ <;> cases b₂
    · exact swarmV5FinalM2_finite_disc_inter (fb.U.meridianA_tubed l₁) (fb.U.meridianA_tubed l₂) htr
    · exact swarmV5FinalM2_finite_disc_inter (fb.U.meridianA_tubed l₁) (fb.U.meridianB_tubed l₂) htr
    · exact swarmV5FinalM2_finite_disc_inter (fb.U.meridianB_tubed l₁) (fb.U.meridianA_tubed l₂) htr
    · exact swarmV5FinalM2_finite_disc_inter (fb.U.meridianB_tubed l₁) (fb.U.meridianB_tubed l₂) htr
  let E₁ : Set (ClosedD2 × ClosedD2) := ⋃ l ∈ NearL, ⋃ b' : Bool,
    if hne : (k, b) ≠ (l, b') then
      Set.range (fun p : {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb l b' p.2} =>
        (p.1.1, (Classical.choose (fb.U.distinct_pair_fill k l b b' hne) p).1.1))
    else ∅
  let E₂ : Set (ClosedD2 × ClosedD2) := ⋃ l ∈ NearL, ⋃ b' : Bool,
    if hne : (l, b') ≠ (k, b) then
      Set.range (fun p : {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb l b' p.1 = swarmV5FinalUCore fb k b p.2} =>
        (p.1.2, (Classical.choose (fb.U.distinct_pair_fill l k b' b hne) p).1.2))
    else ∅
  let E₃ : Set (ClosedD2 × ClosedD2) :=
    Set.range (fun p : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb k b p.2} =>
      (p.1.1, (Classical.choose (fb.U.self_pair_fill k b) p).1.1)) ∪
    Set.range (fun p : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb k b p.2} =>
      (p.1.2, (Classical.choose (fb.U.self_pair_fill k b) p).1.2))
  have hE₁ : E₁.Finite := hNearL_fin.biUnion fun l _ => Set.finite_iUnion fun b' => by
    by_cases hne : (k, b) ≠ (l, b')
    · rw [dif_pos hne]
      have : Finite {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb l b' p.2} :=
        (hPair_fin k l b b' hne).to_subtype
      exact Set.finite_range _
    · rw [dif_neg hne]; exact Set.finite_empty
  have hE₂ : E₂.Finite := hNearL_fin.biUnion fun l _ => Set.finite_iUnion fun b' => by
    by_cases hne : (l, b') ≠ (k, b)
    · rw [dif_pos hne]
      have : Finite {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb l b' p.1 = swarmV5FinalUCore fb k b p.2} :=
        (hPair_fin l k b' b hne).to_subtype
      exact Set.finite_range _
    · rw [dif_neg hne]; exact Set.finite_empty
  have hE₃ : E₃.Finite := by
    have : Finite {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb k b p.2} :=
      (swarmV5FinalM2_U_self_dp_finite fb k b).to_subtype
    exact (Set.finite_range _).union (Set.finite_range _)
  refine ⟨E₁ ∪ E₂ ∪ E₃, (hE₁.union hE₂).union hE₃, ?_⟩
  rintro x ((h1 | h2) | h3)
  · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp h1; obtain ⟨b', hb'⟩ := Set.mem_iUnion.mp hl
    obtain ⟨hne, hp⟩ := Set.mem_iUnion.mp hb'; obtain ⟨p, hpx⟩ := Set.mem_iUnion.mp hp
    refine Set.mem_iUnion₂.mpr ⟨(p.1.1, (Classical.choose (fb.U.distinct_pair_fill k l b b' hne) p).1.1), ?_, hpx⟩
    exact Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨l, hmem_near l b' p.1.1 p.1.2 p.2,
      Set.mem_iUnion.mpr ⟨b', by rw [dif_pos hne]; exact ⟨p, rfl⟩⟩⟩))
  · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp h2; obtain ⟨b', hb'⟩ := Set.mem_iUnion.mp hl
    obtain ⟨hne, hp⟩ := Set.mem_iUnion.mp hb'; obtain ⟨p, hpx⟩ := Set.mem_iUnion.mp hp
    refine Set.mem_iUnion₂.mpr ⟨(p.1.2, (Classical.choose (fb.U.distinct_pair_fill l k b' b hne) p).1.2), ?_, hpx⟩
    exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨l, hmem_near l b' p.1.2 p.1.1 p.2.symm,
      Set.mem_iUnion.mpr ⟨b', by rw [dif_pos hne]; exact ⟨p, rfl⟩⟩⟩))
  · obtain ⟨p, hpx⟩ := Set.mem_iUnion.mp h3
    rcases hpx with hL | hR
    · exact Set.mem_iUnion₂.mpr ⟨_, Or.inr (Or.inl ⟨p, rfl⟩), hL⟩
    · exact Set.mem_iUnion₂.mpr ⟨_, Or.inr (Or.inr ⟨p, rfl⟩), hR⟩

/-- Static closed obstacle set for Stage 2 induction at disc `l`. -/
abbrev swarmV5FinalM2Stage2ClosedAvoid
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A}
    {pre : SwarmV5FinalM1Pre fb}
    {ε_max : fb.B.S3.S.κ → ℝ}
    (st1 : SwarmV5FinalStage1Push fb pre ε_max) (l : fb.B.S3.S.κ) : Set M :=
  ((fb.B.S3.S.outerCollar l).collarMap '' outerCollarClosedHalf) ∪
  (⋃ m ∈ {m : fb.B.S3.S.κ | m ≠ l}, Set.range (fb.B.S3.S.outerCollar m).collarMap) ∪
  (⋃ m : fb.B.S3.S.κ, swarmV5FinalM2BodySet fb m) ∪
  (⋃ m : fb.B.S3.S.κ, ⋃ b : Bool, fb.B.S3.pkg.rawMeridianFraming m b ''
    {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
  ((fb.B.S3.S.whitney l).framing '' {p : StandardHandle | fb.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖}) ∪
  (⋃ m ∈ {m : fb.B.S3.S.κ | m ≠ l}, (fb.B.S3.S.whitney m).core ''
    {x : ClosedD2 | fb.B.S3.bandStart m ≤ ‖(x : Euc 2)‖}) ∪
  swarmV5FinalM2AllChartWCore fb ∪
  (⋃ k : fb.B.S3.S.κ, Set.range (st1.symFam.sph k).sphere.core)

lemma swarmV5FinalM2_stage2_ClosedAvoid_closed
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A}
    {pre : SwarmV5FinalM1Pre fb}
    {ε_max : fb.B.S3.S.κ → ℝ}
    (st1 : SwarmV5FinalStage1Push fb pre ε_max) (l : fb.B.S3.S.κ) :
    IsClosed (swarmV5FinalM2Stage2ClosedAvoid st1 l) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  let κ := fb.B.S3.S.κ
  have h1 : IsClosed ((fb.B.S3.S.outerCollar l).collarMap '' outerCollarClosedHalf) :=
    (isCompact_outerCollarClosedHalf.image (fb.B.S3.S.outerCollar l).isEmbedding.continuous).isClosed
  have h2 : IsClosed (⋃ m ∈ {m : κ | m ≠ l}, Set.range (fb.B.S3.S.outerCollar m).collarMap) := by
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
    rw [show (⋃ m ∈ {m : κ | m ≠ l}, Set.range (fb.B.S3.S.outerCollar m).collarMap) =
        ⋃ m : {m : κ // m ≠ l}, Set.range (fb.B.S3.S.outerCollar m.1).collarMap by ext; simp]
    exact (fb.B.S3.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun m =>
      (isCompact_range (fb.B.S3.S.outerCollar m.1).isEmbedding.continuous).isClosed
  have h3 : IsClosed (⋃ m : κ, swarmV5FinalM2BodySet fb m) :=
    (fb.B.S3.pkg.CC.locally_finite.subset fun m => fb.B.S3.pkg.body_and_puncture_subset_imgBall m).isClosed_iUnion
      fun m => ((fb.B.S3.pkg.lift m).model.toThickened.isCompact_thickening.union
        (isCompact_range (fb.B.S3.pkg.lift m).punctureCap.disc.framing.continuous)).isClosed
  have h4 : IsClosed (⋃ m : κ, ⋃ b : Bool, fb.B.S3.pkg.rawMeridianFraming m b ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
    have hlf : LocallyFinite (fun m : κ => ⋃ b : Bool, fb.B.S3.pkg.rawMeridianFraming m b ''
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
      refine fb.U.transverse_lf.subset fun m => Set.iUnion_subset fun b => ?_
      rintro _ ⟨p, hp, rfl⟩; cases b
      · left; right; exact ⟨p, fb.U.meridianA_tubed_outer_eq m p hp⟩
      · right; exact ⟨p, fb.U.meridianB_tubed_outer_eq m p hp⟩
    exact hlf.isClosed_iUnion fun m => isClosed_iUnion_of_finite fun b => by
      have hdom : IsCompact {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
      cases b
      · exact (hdom.image (fb.B.S3.pkg.lift m).meridianA.framing.continuous).isClosed
      · exact (hdom.image (fb.B.S3.pkg.lift m).meridianB.framing.continuous).isClosed
  have h5 : IsClosed ((fb.B.S3.S.whitney l).framing '' {p : StandardHandle | fb.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖}) :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
      (fb.B.S3.S.whitney l).framing.continuous).isClosed
  have h6 : IsClosed (⋃ m ∈ {m : κ | m ≠ l}, (fb.B.S3.S.whitney m).core ''
      {x : ClosedD2 | fb.B.S3.bandStart m ≤ ‖(x : Euc 2)‖}) := by
    rw [show (⋃ m ∈ {m : κ | m ≠ l}, (fb.B.S3.S.whitney m).core ''
        {x : ClosedD2 | fb.B.S3.bandStart m ≤ ‖(x : Euc 2)‖}) =
        ⋃ m : {m : κ // m ≠ l}, (fb.B.S3.S.whitney m.1).core ''
          {x : ClosedD2 | fb.B.S3.bandStart m.1 ≤ ‖(x : Euc 2)‖} by ext; simp]
    exact ((fb.B.S3.S.whitney_lf.comp_injective Subtype.val_injective).subset fun m =>
      (Set.image_subset_range _ _).trans (fb.B.S3.S.whitney m.1).range_core_subset).isClosed_iUnion
      fun m => ((isClosed_le continuous_const continuous_subtype_val.norm).isCompact.image
        (fb.B.S3.S.whitney m.1).core.continuous).isClosed
  have h7 : IsClosed (swarmV5FinalM2AllChartWCore fb) := swarmV5FinalM2_allChartWCore_closed fb
  have h8 : IsClosed (⋃ k : κ, Set.range (st1.symFam.sph k).sphere.core) :=
    (pre.env_lf.subset fun k =>
      (Set.range_subset_iff.mpr fun q =>
        st1.symFam.framing_sub_env k ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)).isClosed_iUnion
      fun k => (isCompact_range (st1.symFam.sph k).sphere.core.continuous).isClosed
  exact ((((((h1.union h2).union h3).union h4).union h5).union h6).union h7).union h8

lemma swarmV5FinalM2_stage2_W2_clAv
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A}
    {pre : SwarmV5FinalM1Pre fb}
    {ε_max : fb.B.S3.S.κ → ℝ}
    (st1 : SwarmV5FinalStage1Push fb pre ε_max) (l : fb.B.S3.S.κ) (x : ClosedD2)
    (hx_lt : ‖(x : Euc 2)‖ < fb.B.S3.bandStart l) (hx_notK : x.1 ∉ swarmV5FinalM2KChart fb l) :
    (st1.W₂ l).core x ∉ swarmV5FinalM2Stage2ClosedAvoid st1 l := by
  intro hMem
  rcases hMem with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8
  · exact st1.hW₂_central_collar l x (hx_lt.trans ((fb.B.S3.bandStart_lt_half l).trans (by norm_num))) h1
  · obtain ⟨m, hmne, hm⟩ := Set.mem_iUnion₂.mp h2
    exact Set.disjoint_left.mp (st1.hW₂_foreign_collar l m (Ne.symm hmne)) ⟨x, rfl⟩ hm
  · exact st1.hW₂_bodyPunc_avoid l x hx_lt hx_notK h3
  · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h4; obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hm
    exact Set.disjoint_left.mp (st1.hW₂_outer_meridian_disj m l b) ⟨x, rfl⟩ hb
  · exact st1.hW₂_band_self_avoid l x hx_lt h5
  · obtain ⟨m, hmne, y, hy, hyEq⟩ := Set.mem_iUnion₂.mp h6
    have hy2 := st1.hW₂_band_eq m (y, ⟨0, mem_closedBall_self zero_le_one⟩) hy
    exact Set.disjoint_left.mp (st1.hW₂_outer_clear m l hmne) ⟨y, hy, hy2.trans hyEq⟩
      ((st1.W₂ l).range_core_subset ⟨x, rfl⟩)
  · exact st1.hW₂_allChart_avoid l x hx_lt hx_notK h7
  · obtain ⟨k, u, huEq⟩ := Set.mem_iUnion.mp h8
    have huniq := st1.hW₂_sym_clear l k x u huEq
    exact hx_notK (by rw [huniq.1, huniq.2.1]; exact swarmV5FinalM2_xsym_mem_KChart pre k)

/-- Inductive Stage 2 state at step `n : ℕ`. -/
structure SwarmV5FinalStage2State
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    {ε_max : fb.B.S3.S.κ → ℝ}
    (st1 : SwarmV5FinalStage1Push fb pre ε_max)
    (enum : fb.B.S3.S.κ → ℕ) (n : ℕ) where
  D : ∀ l, CInfFramedDisc (fb.B.S3.S.b_W l)
  V_fix : fb.B.S3.S.κ → Set (Euc 2)
  hVf_open : ∀ l, IsOpen (V_fix l)
  hKc_sub : ∀ l, swarmV5FinalM2KChart fb l ⊆ V_fix l
  hVf_map : ∀ l, ∀ u ∈ V_fix l, discCoreMap4D (D l) u = discCoreMap4D (st1.W₂ l) u
  hVf_core : ∀ l (x : ClosedD2), x.1 ∈ V_fix l → (D l).core x = (st1.W₂ l).core x
  sub : ∀ l, Set.range (D l).framing ⊆ Set.range (st1.W₂ l).framing
  band_eq : ∀ l (p : StandardHandle), fb.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖ →
    (D l).framing p = (st1.W₂ l).framing p
  bij : ∀ l (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((D l).extMap (handleToEuc4 p)) ∘ (D l).extMap) (handleToEuc4 p))
  self_central : ∀ l (x y : ClosedD2), x ≠ y → (D l).core x = (D l).core y →
    ‖x.1‖ < fb.B.S3.bandStart l ∧ ‖y.1‖ < fb.B.S3.bandStart l ∧
      x.1 ∉ swarmV5FinalM2KChart fb l ∧ y.1 ∉ swarmV5FinalM2KChart fb l
  cl_avoid : ∀ l (x : ClosedD2), ‖x.1‖ < fb.B.S3.bandStart l →
    x.1 ∉ swarmV5FinalM2KChart fb l → (D l).core x ∉ swarmV5FinalM2Stage2ClosedAvoid st1 l
  self_tr : ∀ l, enum l < n → ∀ x y : ClosedD2, x ≠ y → (D l).core x = (D l).core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D (D l)) (discCoreMap4D (D l)) x.1 y.1 ≠ 0
  pair_tr : ∀ k l, enum k < n → enum l < n → k ≠ l → ∀ x y : ClosedD2,
    (D k).core x = (D l).core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D (D k)) (discCoreMap4D (D l)) x.1 y.1 ≠ 0
  no_triple : ∀ k l m (x y z : ClosedD2),
    enum k < n → enum l < n → enum m < n →
    (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
    (D k).core x = (D l).core y → (D k).core x ≠ (D m).core z
  cap_tr : ∀ l, enum l < n → ∀ (k : fb.B.S3.S.κ) (b : Bool) (x y : ClosedD2),
    IsManifoldTransverseAt 4
      (if b then discCoreMap4D (fb.U.meridianB_tubed k) else discCoreMap4D (fb.U.meridianA_tubed k))
      (discCoreMap4D (D l)) x.1 y.1
  cap_avoid_dp : ∀ k b (x : ClosedD2) l₁ l₂ (y₁ y₂ : ClosedD2),
    enum l₁ < n → enum l₂ < n → (l₁, y₁) ≠ (l₂, y₂) →
    (D l₁).core y₁ = (D l₂).core y₂ → swarmV5FinalUCore fb k b x ≠ (D l₁).core y₁
  avoid_U_segs : ∀ l, enum l < n → ∀ k (b : Bool) (x : ClosedD2),
    x ∈ swarmV5FinalUSegSet fb k b → swarmV5FinalUCore fb k b x ∉ Set.range (D l).core
  avoid_UM : ∀ l, enum l < n → ∀ k m (b s : Bool) (x u : ClosedD2),
    swarmV5FinalUCore fb k b x = (if s then (pre.MB_par m).core else (pre.MA_par m).core) u →
    swarmV5FinalUCore fb k b x ∉ Set.range (D l).core
  init_ge : ∀ l, n ≤ enum l → D l = st1.W₂ l ∧ V_fix l = Set.univ

def swarmV5FinalM2_stage2_initState
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    {ε_max : fb.B.S3.S.κ → ℝ}
    (st1 : SwarmV5FinalStage1Push fb pre ε_max)
    (enum : fb.B.S3.S.κ → ℕ) :
    SwarmV5FinalStage2State fb pre st1 enum 0 where
  D := st1.W₂
  V_fix := fun _ => Set.univ
  hVf_open := fun _ => isOpen_univ
  hKc_sub := fun _ => Set.subset_univ _
  hVf_map := fun _ _ _ => rfl
  hVf_core := fun _ _ _ => rfl
  sub := fun _ => Set.Subset.rfl
  band_eq := fun _ _ _ => rfl
  bij := st1.hW₂_bij
  self_central := st1.hW₂_self_central
  cl_avoid := swarmV5FinalM2_stage2_W2_clAv st1
  self_tr := fun _ h => (Nat.not_lt_zero _ h).elim
  pair_tr := fun _ _ h => (Nat.not_lt_zero _ h).elim
  no_triple := fun _ _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim
  cap_tr := fun _ h => (Nat.not_lt_zero _ h).elim
  cap_avoid_dp := fun _ _ _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim
  avoid_U_segs := fun _ h => (Nat.not_lt_zero _ h).elim
  avoid_UM := fun _ h => (Nat.not_lt_zero _ h).elim
  init_ge := fun _ _ => ⟨rfl, rfl⟩

lemma swarmV5FinalM2_stage2_state_foreign_chart
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A}
    {pre : SwarmV5FinalM1Pre fb}
    {ε_max : fb.B.S3.S.κ → ℝ}
    {st1 : SwarmV5FinalStage1Push fb pre ε_max}
    {enum : fb.B.S3.S.κ → ℕ} {n : ℕ}
    (S : SwarmV5FinalStage2State fb pre st1 enum n)
    (m l : fb.B.S3.S.κ) (hml : m ≠ l) :
    Disjoint (Set.range (S.D m).core) (swarmV5FinalM2ChartWCore fb l) := by
  rw [Set.disjoint_left]; rintro _ ⟨y, rfl⟩ ⟨hWl, hCl⟩
  by_cases hyb : fb.B.S3.bandStart m ≤ ‖(y : Euc 2)‖
  · have hy0 : (S.D m).core y = (fb.B.S3.S.whitney m).core y :=
      (S.band_eq m (y, ⟨0, mem_closedBall_self zero_le_one⟩) hyb).trans
        (st1.hW₂_band_eq m (y, ⟨0, mem_closedBall_self zero_le_one⟩) hyb)
    exact Set.disjoint_left.mp (fb.Q.hQNF_foreign l m (Ne.symm hml)) hCl ⟨y, hy0.symm⟩
  · push Not at hyb
    by_cases hyK : y.1 ∈ swarmV5FinalM2KChart fb m
    · have hy0 : (S.D m).core y = (fb.B.S3.S.whitney m).core y :=
        (S.hVf_core m y (S.hKc_sub m hyK)).trans (st1.hVf_core m y (st1.hKc_sub m hyK))
      exact Set.disjoint_left.mp (fb.Q.hQNF_foreign l m (Ne.symm hml)) hCl ⟨y, hy0.symm⟩
    · exact S.cl_avoid m y hyb hyK (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hWl, hCl⟩)))

lemma swarmV5FinalM2_stage2_state_foreign_B
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A}
    {pre : SwarmV5FinalM1Pre fb}
    {ε_max : fb.B.S3.S.κ → ℝ}
    {st1 : SwarmV5FinalStage1Push fb pre ε_max}
    {enum : fb.B.S3.S.κ → ℕ} {n : ℕ}
    (S : SwarmV5FinalStage2State fb pre st1 enum n)
    (l k : fb.B.S3.S.κ) (hlk : l ≠ k) :
    Disjoint (Set.range (S.D l).core) (swarmV5FinalM2BodySet fb k) := by
  rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hxB
  have h4 := swarmV5FinalM2_bodySet_subset_chart4 fb k hxB
  by_cases hxb : fb.B.S3.bandStart l ≤ ‖(x : Euc 2)‖
  · have hx0 : (S.D l).core x = (fb.B.S3.S.whitney l).core x :=
      (S.band_eq l (x, ⟨0, mem_closedBall_self zero_le_one⟩) hxb).trans
        (st1.hW₂_band_eq l (x, ⟨0, mem_closedBall_self zero_le_one⟩) hxb)
    exact Set.disjoint_left.mp (fb.Q.hQNF_foreign k l (Ne.symm hlk)) h4 ⟨x, hx0.symm⟩
  · push Not at hxb
    by_cases hxK : x.1 ∈ swarmV5FinalM2KChart fb l
    · have hx0 : (S.D l).core x = (fb.B.S3.S.whitney l).core x :=
        (S.hVf_core l x (S.hKc_sub l hxK)).trans (st1.hVf_core l x (st1.hKc_sub l hxK))
      exact Set.disjoint_left.mp (fb.Q.hQNF_foreign k l (Ne.symm hlk)) h4 ⟨x, hx0.symm⟩
    · exact S.cl_avoid l x hxb hxK
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hxB⟩)))))))

lemma swarmV5FinalM2_stage2_state_sym_clear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A}
    {pre : SwarmV5FinalM1Pre fb}
    {ε_max : fb.B.S3.S.κ → ℝ}
    {st1 : SwarmV5FinalStage1Push fb pre ε_max}
    {enum : fb.B.S3.S.κ → ℕ} {n : ℕ}
    (S : SwarmV5FinalStage2State fb pre st1 enum n)
    (l k : fb.B.S3.S.κ) (x : ClosedD2) (u : SphereS2)
    (hEq : (st1.symFam.sph k).sphere.core u = (S.D l).core x) :
    l = k ∧ x = pre.x_sym k ∧ u = symHitPole := by
  by_cases hxb : fb.B.S3.bandStart l ≤ ‖(x : Euc 2)‖
  · have hx2 : (S.D l).core x = (st1.W₂ l).core x :=
      S.band_eq l (x, ⟨0, mem_closedBall_self zero_le_one⟩) hxb
    exact st1.hW₂_sym_clear l k x u (hEq.trans hx2)
  · push Not at hxb
    by_cases hxK : x.1 ∈ swarmV5FinalM2KChart fb l
    · exact st1.hW₂_sym_clear l k x u (hEq.trans (S.hVf_core l x (S.hKc_sub l hxK)))
    · exact False.elim (S.cl_avoid l x hxb hxK (Or.inr (Set.mem_iUnion.mpr ⟨k, u, hEq⟩)))

end Stage2SetupHelpers

#print axioms swarmV5FinalM2_U_seg_endpoints_finite
#print axioms swarmV5FinalM2_stage2_ClosedAvoid_closed
#print axioms swarmV5FinalM2_stage2_state_sym_clear

end Poincare4DModern.Core
