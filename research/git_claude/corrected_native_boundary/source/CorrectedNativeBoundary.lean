import CorrectedNativeBoundaryTarget
import ActualMultiChildInterface
import ActualFilledCutBallBoundary
import Poincare4D.FoldBoundaryRecognition
import Poincare4D.CutFoldAway

/-!
# CL-CORRECTED-NATIVE-BOUNDARY, checkpoint 1: the parent boundary law

We prove the frozen `parentBoundaryTarget`. For every finite sign assignment and every point `p`
of the WHOLE original unfilled parent,

  `ArbitraryTree.block sign p ∈ compactBoundary n ↔ p ∈ boundarySet sign ∧ p ∉ outgoingOpen sign`.

Route. Every parent point is a host point or a point of a single-kink block (`host_blocks_cover`).
* **Host points.** `block = finitePair ∘ parentIn` is the literal host coordinate map with a normal
  phase rotation (`finitePair_host`). The literal boundary is therefore the literal outside
  boundary (`host_law`). The host misses every explicit tube (`hostIn_ne_tube`).
* **Block points `ArbitraryFinite.block sign k y`.** The chain is:
  1. the existing localized law `ActualMultiChildFramed.block_mem_boundary_iff`;
  2. the outer-torus formula of `localPair` (`localPair_normal_iff`);
  3. invariance of the bidisk boundary under the existing one-kink `cancellation`
     (`localPair_bidisk_iff`);
  4. the one-kink filled boundary of a parent point in PLUMBING coordinates
     (`lower_mem_filledBoundary_iff_space`). This is derived from the existing cut-ball law CP2 and
     the fold boundary recognition `cutBall_boundary_iff`;
  5. the single/multi boundary comparison along the block embedding
     (`kinkBlock_mem_boundarySet_iff`). The open single outer torus is exactly the host interface;
  6. the identification of the open outgoing trace with the open restricted tube
     (`kinkBlock_mem_outgoingOpen_iff`).

No hypothesis beyond the frozen statement is used. Not claimed here: the whole cap law (DS205), the
node/infinite boundary, any raw/corrected transfer, Casson standardness.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.CorrectedNativeBoundary

open Set Metric Topology Function unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius)
open CassonDesignRealization.ArbitraryFinite (CompactHandle finitePair parentIn localPair LocalFilled
  filledBlock localOuterIn hostIn hostSet)

variable {n : ℕ}

/-! ### Host points -/

theorem treeBlock_host (sign : Fin n → Bool) (h : hostSet n) :
    CassonDesignRealization.ArbitraryTree.block sign (hostIn sign h) =
      CassonDesignRealization.ArbitraryFinite.mappedHost sign h :=
  CassonDesignRealization.ArbitraryFinite.finitePair_host sign h

theorem host_mem_compactBoundary_iff (sign : Fin n → Bool) (h : hostSet n) :
    CassonDesignRealization.ArbitraryTree.block sign (hostIn sign h) ∈ compactBoundary n ↔
      h.val ∈ FiniteKinkBoundary.outsideBoundary := by
  rw [treeBlock_host, FiniteKinkBoundary.outsideBoundary_iff]
  change ‖(h.val.1 : Plane)‖ = FiniteKinkPorts.outerRadius n ∨
      ‖((CassonDesignRealization.ArbitraryFinite.hostPhase sign
        (CassonDesignRealization.ArbitraryFinite.hostBaseCoordinates h).1 : Circle) : Plane) *
        (h.val.2 : Plane)‖ = normalRadius ↔ _
  rw [norm_mul, Circle.norm_coe, one_mul]

theorem hostIn_not_mem_outgoingOpen (sign : Fin n → Bool) (h : hostSet n) :
    hostIn sign h ∉ outgoingOpen sign := by
  intro hm
  obtain ⟨j, a, -, he⟩ := mem_iUnion.mp hm
  exact CassonDesignRealization.ArbitraryFinite.hostIn_ne_tube sign h j _ he.symm

theorem host_law (sign : Fin n → Bool) (h : hostSet n) :
    CassonDesignRealization.ArbitraryTree.block sign (hostIn sign h) ∈ compactBoundary n ↔
      hostIn sign h ∈ FiniteKinkBoundary.boundarySet sign ∧ hostIn sign h ∉ outgoingOpen sign := by
  rw [host_mem_compactBoundary_iff]
  change _ ↔ FiniteKinkPlumbing.outsideInclusion sign h.val ∈ _ ∧ _
  rw [FiniteKinkBoundary.outsideInclusion_mem_iff]
  exact ⟨fun hb => ⟨hb, hostIn_not_mem_outgoingOpen sign h⟩, fun hb => hb.1⟩

/-! ### The one-kink filled boundary in plumbing coordinates -/

section OneKink

variable (negative : Bool) {r : ℝ} (hr : 0 < r) (hle : r ≤ ExplicitPeriodicTube.radius negative)

theorem restrictedTube_mem_boundarySet (q : loopCircle × ReferenceCancellation.NormalDisk r) :
    SingleKinkCancellation.restrictedTube negative hle q ∈
      GlobalPlumbingBoundaryDefs.boundarySet negative :=
  (ExplicitPeriodicTube.tube negative (q.1, Set.inclusion (closedBall_subset_closedBall hle) q.2)).property

theorem injective_restrictedTube : Injective (SingleKinkCancellation.restrictedTube negative hle) := by
  intro a b h
  have he := (ExplicitPeriodicTube.isClosedEmbedding_tube negative).injective (Subtype.ext h)
  have h1 : a.1 = b.1 := congrArg (fun c : ExplicitPeriodicTube.SolidTorus negative => c.1) he
  have h2 : (a.2 : Plane) = (b.2 : Plane) :=
    congrArg (fun c : ExplicitPeriodicTube.SolidTorus negative => (c.2 : Plane)) he
  exact Prod.ext h1 (Subtype.ext h2)

/-- A folded foot point is on the literal single-plumbing boundary iff its co-core parameter is on
the co-core boundary. -/
theorem cocore_mem_boundarySet_iff (p : ActualParentKirbyBridge.Cocore) :
    GlobalSelfPlumbing.outsideInclusion negative (ActualParentKirbyBridge.cocoreOutside p) ∈
      GlobalPlumbingBoundaryDefs.boundarySet negative ↔ p ∈ CocoreBall.boundarySet := by
  rw [GlobalPlumbingBoundaryDefs.outsideInclusion_mem_iff]
  have hy := p.1.2
  have hv := mem_closedBall_zero_iff.1 p.2.2
  have hiff : (‖(ActualParentKirbyBridge.imaginaryPoint p.1 : ℂ)‖ < 3 ∧
      ‖(p.2 : ℂ)‖ < GlobalSelfPlumbing.normalRadius) ↔ p ∉ CocoreBall.boundarySet := by
    rw [ActualParentKirbyBridge.norm_imaginaryPoint]
    simp only [CocoreBall.boundarySet, CocoreBall.boundaryPredicate, Set.mem_ofPred_eq, not_or]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_, h2.ne⟩
      · intro h3
        rw [h3] at h1
        norm_num at h1
      · intro h3
        rw [h3] at h1
        norm_num at h1
    · rintro ⟨h1, h2, h3⟩
      exact ⟨abs_lt.2 ⟨lt_of_le_of_ne hy.1 (Ne.symm h1), lt_of_le_of_ne hy.2 h2⟩, lt_of_le_of_ne hv h3⟩
  change ¬ (‖(ActualParentKirbyBridge.imaginaryPoint p.1 : ℂ)‖ < 3 ∧
    ‖(p.2 : ℂ)‖ < GlobalSelfPlumbing.normalRadius) ↔ _
  rw [hiff, not_not]

/-- **One-kink filled boundary of a parent point, in plumbing coordinates.** A parent point of the
restricted single-kink filling is on the fixed filled boundary iff it is on the literal parent
boundary and off the OPEN restricted attaching tube. -/
theorem lower_mem_filledBoundary_iff_space (y : GlobalSelfPlumbing.Space negative) :
    adjunctionLower (i := ReferenceCancellation.attachingInclusion r)
        (SingleKinkCancellation.restrictedTube negative hle) y ∈
      ActualFilledCutBallBoundary.filledBoundary negative hr hle ↔
      y ∈ GlobalPlumbingBoundaryDefs.boundarySet negative ∧
      ∀ q : loopCircle × ReferenceCancellation.NormalDisk r, ‖(q.2 : ℂ)‖ < r →
        y ≠ SingleKinkCancellation.restrictedTube negative hle q := by
  obtain ⟨x, rfl⟩ := (CutParentBall.isQuotientMap_ballFold negative).surjective y
  change ActualFilledCutBallBoundary.lowerPoint negative hle x ∈ _ ↔ _
  by_cases hT : (x : StandardKirbyReference.E4) ∈ ActualFilledCutBallBoundary.subTube negative r
  · obtain ⟨t, w, hw, hx⟩ := hT
    have hxe : x = CutParentBall.ballTube negative (t, w) :=
      Subtype.ext (hx.trans (ActualCutGeneratorBallTube.ballTube_explicit negative t w).symm)
    subst hxe
    rw [ActualFilledCutBallBoundary.lowerPoint_ballTube_mem_iff negative hr hle t w hw]
    have hfold : CutParentBall.ballFold negative (CutParentBall.ballTube negative (t, w)) =
        SingleKinkCancellation.restrictedTube negative hle
          ((((3/4 + (t : ℝ)) : ℝ) : loopCircle), ⟨(w : ℂ), mem_closedBall_zero_iff.2 hw⟩) := by
      rw [CutParentBall.ballFold_ballTube]
      rfl
    rw [hfold]
    constructor
    · intro hwr
      refine ⟨restrictedTube_mem_boundarySet negative hle _, ?_⟩
      intro q hq he
      have hqe := injective_restrictedTube negative hle he
      rw [← hqe] at hq
      change ‖(w : ℂ)‖ < r at hq
      rw [hwr] at hq
      exact lt_irrefl _ hq
    · rintro ⟨-, hall⟩
      by_contra hne
      exact hall _ (lt_of_le_of_ne hw hne) rfl
  · have hnot : ∀ q : loopCircle × ReferenceCancellation.NormalDisk r, ‖(q.2 : ℂ)‖ < r →
        CutParentBall.ballFold negative x ≠ SingleKinkCancellation.restrictedTube negative hle q :=
      fun q _ he => ActualFilledCutBallBoundary.ballFold_not_mem_tube negative hle hT ⟨q, he.symm⟩
    have h3 : ∀ (t : I) (w : CutGeneratorLift.NormalDisk negative), ‖(w : ℂ)‖ < r →
        (x : StandardKirbyReference.E4) ≠ ActualCutGeneratorBallTube.explicitTubePoint negative t w :=
      fun t w hw he => hT ⟨t, w, hw.le, he⟩
    have key : (‖(x : StandardKirbyReference.E4)‖ = 1 ∧
        (∀ b p, (x : StandardKirbyReference.E4) =
          (CutParentBall.ballCocore negative b p : StandardKirbyReference.E4) →
            p ∈ CocoreBall.boundarySet)) ↔
        CutParentBall.ballFold negative x ∈ GlobalPlumbingBoundaryDefs.boundarySet negative := by
      by_cases hF : x ∈ ActualFilledCutBallBoundary.feet negative
      · obtain ⟨b, p, rfl⟩ : ∃ b p, x = CutParentBall.ballCocore negative b p := by
          rcases hF with ⟨p, hp⟩ | ⟨p, hp⟩
          · exact ⟨false, p, hp.symm⟩
          · exact ⟨true, p, hp.symm⟩
        have hfold : CutParentBall.ballFold negative (CutParentBall.ballCocore negative b p) =
            GlobalSelfPlumbing.outsideInclusion negative (ActualParentKirbyBridge.cocoreOutside p) :=
          CutParentBall.ballFold_ballCocore negative b p
        rw [hfold, cocore_mem_boundarySet_iff]
        constructor
        · rintro ⟨-, hf⟩
          exact hf b p rfl
        · intro hp
          refine ⟨ActualCofaceCutBall.norm_ballCocore negative b p, ?_⟩
          intro b' p' he
          have he' : CutParentBall.ballCocore negative b p = CutParentBall.ballCocore negative b' p' :=
            Subtype.ext he
          have hb : b' = b := by
            by_contra hne
            cases b <;> cases b'
            · exact hne rfl
            · exact Set.disjoint_left.1 (CutParentBall.disjoint_ballCocore negative) ⟨p, rfl⟩
                ⟨p', he'.symm⟩
            · exact Set.disjoint_left.1 (CutParentBall.disjoint_ballCocore negative) ⟨p', rfl⟩
                ⟨p, he'⟩
            · exact hne rfl
          subst hb
          rw [← (CutParentBall.isClosedEmbedding_ballCocore negative b').injective he']
          exact hp
      · have hoff : x ∈ CutFoldBoundaryHomeomorph.ballAway negative := by
          rw [CutFoldBoundaryHomeomorph.ballAway_eq_compl_feet]
          exact hF
        have hb := CutFoldBoundaryHomeomorph.cutBall_boundary_iff negative
          ((CutParentBall.homeomorph negative).symm x) hoff
        rw [Homeomorph.apply_symm_apply] at hb
        constructor
        · rintro ⟨h1, -⟩
          exact hb.1 (mem_sphere_zero_iff_norm.2 h1)
        · intro hbd
          refine ⟨mem_sphere_zero_iff_norm.1 (hb.2 hbd), ?_⟩
          intro b p he
          exact absurd (show x ∈ ActualFilledCutBallBoundary.feet negative by
            have hx : x = CutParentBall.ballCocore negative b p := Subtype.ext he
            rw [hx]
            cases b
            · exact Or.inl ⟨p, rfl⟩
            · exact Or.inr ⟨p, rfl⟩) hF
    rw [ActualFilledCutBallBoundary.lower_mem_filledBoundary_iff negative hr hle x]
    constructor
    · rintro ⟨h1, hf, -⟩
      exact ⟨key.1 ⟨h1, hf⟩, hnot⟩
    · rintro ⟨hb, -⟩
      obtain ⟨h1, hf⟩ := key.2 hb
      exact ⟨h1, hf, h3⟩

end OneKink

/-! ### Block points -/

theorem blockRadius_le (sign : Fin n → Bool) (k : Fin n) :
    ExplicitFiniteGeneratorTubes.radius sign k ≤ ExplicitPeriodicTube.radius (sign k) :=
  ((ExplicitFiniteGeneratorTubes.radius_lt sign k).trans (ExplicitProtectedTube.radius_lt (sign k))).le

/-- The parent-lower point of a single-plumbing point in the localized filled block `k`. -/
def lower (sign : Fin n → Bool) (k : Fin n) (y : GlobalSelfPlumbing.Space (sign k)) :
    LocalFilled sign k :=
  adjunctionLower (i := ReferenceCancellation.attachingInclusion (ExplicitFiniteGeneratorTubes.radius sign k))
    (SingleKinkCancellation.restrictedTube (sign k) (blockRadius_le sign k)) y

theorem filledBlock_lower (sign : Fin n → Bool) (k : Fin n) (y : GlobalSelfPlumbing.Space (sign k)) :
    filledBlock sign k (lower sign k y) =
      parentIn sign (CassonDesignRealization.ArbitraryFinite.block sign k y) := rfl

theorem injective_lower (sign : Fin n → Bool) (k : Fin n) : Injective (lower sign k) := by
  intro y y' h
  have h' := congrArg (filledBlock sign k) h
  rw [filledBlock_lower, filledBlock_lower] at h'
  exact CassonDesignRealization.ArbitraryFinite.injective_block sign k
    ((CoreFramedTubeBridge.isClosedEmbedding_parentInclusion sign (fun _ => 0)
      (fun _ => Fin.elim0)).injective h')

/-- Step 1: the existing localized boundary law. -/
theorem treeBlock_kinkBlock_mem_iff (sign : Fin n → Bool) (k : Fin n)
    (y : GlobalSelfPlumbing.Space (sign k)) :
    CassonDesignRealization.ArbitraryTree.block sign
        (CassonDesignRealization.ArbitraryFinite.block sign k y) ∈ compactBoundary n ↔
      ‖((localPair sign k (lower sign k y)).2 : Plane)‖ = normalRadius :=
  ActualMultiChildFramed.block_mem_boundary_iff sign k (lower sign k y)

/-- Step 2: the local normal sphere is the local bidisk boundary off the open host interface. -/
theorem localPair_normal_iff (sign : Fin n → Bool) (k : Fin n) (x : LocalFilled sign k) :
    ‖((localPair sign k x).2 : Plane)‖ = normalRadius ↔
      localPair sign k x ∈
          ActualFilledCutBallBoundary.bidiskBoundary (FiniteKinkPorts.outerRadius 1) normalRadius ∧
        ¬ ∃ p : FiniteKinkPorts.OuterTorus 1, ‖(p.2 : Plane)‖ < normalRadius ∧
          x = localOuterIn sign k (FiniteSingleCancellation.outerCoordinates p) := by
  have hnorm : ∀ p : FiniteKinkPorts.OuterTorus 1,
      ‖((localPair sign k (localOuterIn sign k (FiniteSingleCancellation.outerCoordinates p))).2 :
        Plane)‖ = ‖(p.2 : Plane)‖ := by
    intro p
    rw [CassonDesignRealization.ArbitraryFinite.localPair_outer_raw_normal, norm_mul, Circle.norm_coe,
      one_mul]
  constructor
  · intro h
    refine ⟨Or.inr h, ?_⟩
    rintro ⟨p, hp, rfl⟩
    rw [hnorm] at h
    rw [h] at hp
    exact lt_irrefl _ hp
  · rintro ⟨hb | hb, hno⟩
    · obtain ⟨p, rfl⟩ := CassonDesignRealization.ArbitraryFinite.localPair_boundary_preimage sign k x hb
      rw [hnorm]
      have hle := mem_closedBall_zero_iff.mp p.2.2
      by_contra hne
      exact hno ⟨p, lt_of_le_of_ne hle hne, rfl⟩
    · exact hb

/-- Step 3: invariance of the bidisk boundary between `localPair` and the one-kink cancellation. -/
theorem localPair_bidisk_iff (sign : Fin n → Bool) (k : Fin n) (x : LocalFilled sign k) :
    localPair sign k x ∈
        ActualFilledCutBallBoundary.bidiskBoundary (FiniteKinkPorts.outerRadius 1) normalRadius ↔
      x ∈ ActualFilledCutBallBoundary.filledBoundary (sign k)
        (ExplicitFiniteGeneratorTubes.radius_pos sign k) (blockRadius_le sign k) := by
  let C := SingleKinkCancellation.cancellation (sign k) (ExplicitFiniteGeneratorTubes.radius_pos sign k)
    (blockRadius_le sign k)
  let H : ActualFilledCutBallBoundary.Bidisk (FiniteKinkPorts.outerRadius 1) normalRadius ≃ₜ
      ActualFilledCutBallBoundary.Bidisk 2 (ExplicitFiniteGeneratorTubes.radius sign k) :=
    (localPair sign k).symm.trans C
  have h := ActualFilledCutBallBoundary.homeomorph_mem_bidiskBoundary_iff
    (FiniteKinkPorts.outerRadius_pos 1) (by norm_num [GlobalSelfPlumbing.normalRadius])
    (by norm_num) (ExplicitFiniteGeneratorTubes.radius_pos sign k) H (localPair sign k x)
  have he : H (localPair sign k x) = C x := by
    change C ((localPair sign k).symm (localPair sign k x)) = C x
    rw [Homeomorph.symm_apply_apply]
  rw [he] at h
  exact h.symm

/-- Step 4 (instance): the one-kink filled boundary of the lower point. -/
theorem lower_mem_filledBoundary_iff (sign : Fin n → Bool) (k : Fin n)
    (y : GlobalSelfPlumbing.Space (sign k)) :
    lower sign k y ∈ ActualFilledCutBallBoundary.filledBoundary (sign k)
        (ExplicitFiniteGeneratorTubes.radius_pos sign k) (blockRadius_le sign k) ↔
      y ∈ GlobalPlumbingBoundaryDefs.boundarySet (sign k) ∧
      ∀ q : loopCircle × ReferenceCancellation.NormalDisk (ExplicitFiniteGeneratorTubes.radius sign k),
        ‖(q.2 : ℂ)‖ < ExplicitFiniteGeneratorTubes.radius sign k →
          y ≠ SingleKinkCancellation.restrictedTube (sign k) (blockRadius_le sign k) q :=
  lower_mem_filledBoundary_iff_space (sign k) (ExplicitFiniteGeneratorTubes.radius_pos sign k)
    (blockRadius_le sign k) y

/-- The open local host interface is the open single outer torus. -/
theorem lower_openOuter_iff (sign : Fin n → Bool) (k : Fin n) (y : GlobalSelfPlumbing.Space (sign k)) :
    (∃ p : FiniteKinkPorts.OuterTorus 1, ‖(p.2 : Plane)‖ < normalRadius ∧
        lower sign k y = localOuterIn sign k (FiniteSingleCancellation.outerCoordinates p)) ↔
      ∃ a : GlobalSelfPlumbing.OuterTorus, ‖(a.2 : Plane)‖ < normalRadius ∧
        y = GlobalSelfPlumbing.outerMark (sign k) a := by
  constructor
  · rintro ⟨p, hp, he⟩
    exact ⟨FiniteSingleCancellation.outerCoordinates p, hp, injective_lower sign k he⟩
  · rintro ⟨a, ha, rfl⟩
    have hn : ((FiniteSingleCancellation.outerCoordinates.symm a).2 : Plane) = (a.2 : Plane) := by
      have h := congrArg (fun z : GlobalSelfPlumbing.OuterTorus => (z.2 : Plane))
        (FiniteSingleCancellation.outerCoordinates.apply_symm_apply a)
      exact h
    refine ⟨FiniteSingleCancellation.outerCoordinates.symm a, by rw [hn]; exact ha, ?_⟩
    rw [Homeomorph.apply_symm_apply]
    rfl

/-- Step 5: on a block, the multi-kink boundary is the single boundary off the open outer torus. -/
theorem kinkBlock_mem_boundarySet_iff (sign : Fin n → Bool) (k : Fin n)
    (y : GlobalSelfPlumbing.Space (sign k)) :
    CassonDesignRealization.ArbitraryFinite.block sign k y ∈ FiniteKinkBoundary.boundarySet sign ↔
      y ∈ GlobalPlumbingBoundaryDefs.boundarySet (sign k) ∧
      ¬ ∃ a : GlobalSelfPlumbing.OuterTorus, ‖(a.2 : Plane)‖ < normalRadius ∧
        y = GlobalSelfPlumbing.outerMark (sign k) a := by
  induction y using Quot.ind with
  | mk y =>
    cases y with
    | inl q =>
      have hno : ¬ ∃ a : GlobalSelfPlumbing.OuterTorus, ‖(a.2 : Plane)‖ < normalRadius ∧
          GlobalSelfPlumbing.localInclusion (sign k) q = GlobalSelfPlumbing.outerMark (sign k) a := by
        rintro ⟨a, -, he⟩
        obtain ⟨b, -, hb⟩ := (adjunction_cell_eq_lower_iff (GlobalSelfPlumbing.localPorts (sign k))
          GlobalSelfPlumbing.outsidePorts GlobalSelfPlumbing.injective_outsidePorts q
          (GlobalSelfPlumbing.outerMarkOutside a)).mp he
        exact GlobalSelfPlumbing.outerMarkOutside_ne_outsidePorts a b hb.symm
      change FiniteKinkPlumbing.localInclusion sign k q ∈ FiniteKinkBoundary.boundarySet sign ↔
        GlobalSelfPlumbing.localInclusion (sign k) q ∈ GlobalPlumbingBoundaryDefs.boundarySet (sign k) ∧
        ¬ ∃ a : GlobalSelfPlumbing.OuterTorus, ‖(a.2 : Plane)‖ < normalRadius ∧
          GlobalSelfPlumbing.localInclusion (sign k) q = GlobalSelfPlumbing.outerMark (sign k) a
      rw [FiniteKinkBoundary.localInclusion_mem_iff, GlobalPlumbingBoundaryDefs.localInclusion_mem_iff]
      exact ⟨fun h => ⟨h, hno⟩, fun h => h.1⟩
    | inr v =>
      have hv1 : ‖(v.1 : Plane)‖ ≤ 3 := mem_closedBall_zero_iff.mp v.1.property.1
      have hv2 : ‖(v.2 : Plane)‖ ≤ normalRadius := mem_closedBall_zero_iff.mp v.2.property
      have hbase : ‖((CassonDesignRealization.ArbitraryFinite.blockOutside k v).1 : Plane)‖ <
          FiniteKinkPorts.outerRadius n := by
        have hd : dist (CassonDesignRealization.ArbitraryFinite.blockBase k v.1)
            (FiniteKinkGeneratorTubes.blockCenter k) ≤ 7 / 4 :=
          CassonDesignRealization.ArbitraryFinite.blockBase_mem_disk k hv1
        have hc : ‖FiniteKinkGeneratorTubes.blockCenter k‖ = 4 * (k.val : ℝ) := by
          rw [FiniteKinkGeneratorTubes.blockCenter, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
          exact mul_nonneg (by norm_num) (Nat.cast_nonneg k.val)
        have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
        have ht := norm_le_norm_add_norm_sub' (CassonDesignRealization.ArbitraryFinite.blockBase k v.1)
          (FiniteKinkGeneratorTubes.blockCenter k)
        rw [← dist_eq_norm, hc] at ht
        change ‖CassonDesignRealization.ArbitraryFinite.blockBase k v.1‖ < _
        norm_num [FiniteKinkPorts.outerRadius]
        nlinarith
      have houter : (∃ a : GlobalSelfPlumbing.OuterTorus, ‖(a.2 : Plane)‖ < normalRadius ∧
          GlobalSelfPlumbing.outsideInclusion (sign k) v = GlobalSelfPlumbing.outerMark (sign k) a) ↔
          ‖(v.1 : Plane)‖ = 3 ∧ ‖(v.2 : Plane)‖ < normalRadius := by
        constructor
        · rintro ⟨a, ha, he⟩
          have hva : v = GlobalSelfPlumbing.outerMarkOutside a :=
            (GlobalSelfPlumbing.isClosedEmbedding_outsideInclusion (sign k)).injective he
          subst hva
          exact ⟨mem_sphere_zero_iff_norm.mp a.1.property, ha⟩
        · rintro ⟨h1, h2⟩
          refine ⟨(⟨v.1.val, mem_sphere_zero_iff_norm.mpr h1⟩, v.2), h2, ?_⟩
          rfl
      change FiniteKinkPlumbing.outsideInclusion sign
          (CassonDesignRealization.ArbitraryFinite.blockOutside k v) ∈ FiniteKinkBoundary.boundarySet sign ↔
        GlobalSelfPlumbing.outsideInclusion (sign k) v ∈ GlobalPlumbingBoundaryDefs.boundarySet (sign k) ∧
        ¬ ∃ a : GlobalSelfPlumbing.OuterTorus, ‖(a.2 : Plane)‖ < normalRadius ∧
          GlobalSelfPlumbing.outsideInclusion (sign k) v = GlobalSelfPlumbing.outerMark (sign k) a
      rw [houter, FiniteKinkBoundary.outsideInclusion_mem_iff, FiniteKinkBoundary.outsideBoundary_iff,
        GlobalPlumbingBoundaryDefs.outsideInclusion_mem_iff]
      change (_ ∨ ‖(v.2 : Plane)‖ = normalRadius) ↔
        ¬ (‖(v.1 : Plane)‖ < 3 ∧ ‖(v.2 : Plane)‖ < normalRadius) ∧ _
      constructor
      · rintro (h | h)
        · exact absurd h hbase.ne
        · refine ⟨fun hg => ?_, fun hg => ?_⟩
          · rw [h] at hg
            exact lt_irrefl _ hg.2
          · rw [h] at hg
            exact lt_irrefl _ hg.2
      · rintro ⟨hg, ho⟩
        right
        by_contra hne
        have h2 : ‖(v.2 : Plane)‖ < normalRadius := lt_of_le_of_ne hv2 hne
        rcases lt_or_eq_of_le hv1 with h1 | h1
        · exact hg ⟨h1, h2⟩
        · exact ho ⟨h1, h2⟩

/-- The explicit zero-child attaching map is the block image of the restricted tube. -/
theorem explicitAttach_eq_block (sign : Fin n → Bool) (j : Fin n) (a : FiniteKinkPorts.OuterTorus 0) :
    CoreFramedTubeBridge.explicitAttachMap sign (fun _ => 0) j a =
      CassonDesignRealization.ArbitraryFinite.block sign j
        (SingleKinkCancellation.restrictedTube (sign j) (blockRadius_le sign j)
          (FiniteOuterCoordinates.torusCoordinates 0 (ExplicitFiniteGeneratorTubes.radius sign j)
            (ExplicitFiniteGeneratorTubes.radius_pos sign j) a)) :=
  (CassonDesignRealization.ArbitraryFinite.block_tube sign j _).symm

theorem torusCoordinates_normal_norm (δ : ℝ) (hδ : 0 < δ) (a : FiniteKinkPorts.OuterTorus 0) :
    ‖((FiniteOuterCoordinates.torusCoordinates 0 δ hδ a).2 : Plane)‖ =
      (δ / normalRadius) * ‖(a.2 : Plane)‖ := by
  change ‖(δ / normalRadius) • (a.2 : Plane)‖ = _
  rw [norm_smul, Real.norm_of_nonneg (div_pos hδ (by norm_num [GlobalSelfPlumbing.normalRadius])).le]

/-- Step 6: on a block, the open outgoing trace is the open restricted tube. -/
theorem kinkBlock_mem_outgoingOpen_iff (sign : Fin n → Bool) (k : Fin n)
    (y : GlobalSelfPlumbing.Space (sign k)) :
    CassonDesignRealization.ArbitraryFinite.block sign k y ∈ outgoingOpen sign ↔
      ∃ q : loopCircle × ReferenceCancellation.NormalDisk (ExplicitFiniteGeneratorTubes.radius sign k),
        ‖(q.2 : ℂ)‖ < ExplicitFiniteGeneratorTubes.radius sign k ∧
        y = SingleKinkCancellation.restrictedTube (sign k) (blockRadius_le sign k) q := by
  have hnr : (0 : ℝ) < normalRadius := by norm_num [GlobalSelfPlumbing.normalRadius]
  constructor
  · intro hm
    obtain ⟨j, a, ha, he⟩ := mem_iUnion.mp hm
    rw [explicitAttach_eq_block] at he
    by_cases hjk : j = k
    · subst hjk
      refine ⟨FiniteOuterCoordinates.torusCoordinates 0 (ExplicitFiniteGeneratorTubes.radius sign j)
        (ExplicitFiniteGeneratorTubes.radius_pos sign j) a, ?_,
        (CassonDesignRealization.ArbitraryFinite.injective_block sign j he).symm⟩
      have hpos := div_pos (ExplicitFiniteGeneratorTubes.radius_pos sign j) hnr
      change ‖((FiniteOuterCoordinates.torusCoordinates 0 _ _ a).2 : Plane)‖ < _
      rw [torusCoordinates_normal_norm]
      have ha' : ‖(a.2 : Plane)‖ < normalRadius := ha
      calc (ExplicitFiniteGeneratorTubes.radius sign j / normalRadius) * ‖(a.2 : Plane)‖
          < (ExplicitFiniteGeneratorTubes.radius sign j / normalRadius) * normalRadius :=
            mul_lt_mul_of_pos_left ha' hpos
        _ = ExplicitFiniteGeneratorTubes.radius sign j := div_mul_cancel₀ _ hnr.ne'
    · exact absurd he (fun h => Set.disjoint_left.1
        (CassonDesignRealization.ArbitraryFinite.disjoint_blocks sign hjk) ⟨_, h⟩ ⟨y, rfl⟩)
  · rintro ⟨q, hq, rfl⟩
    let tc := FiniteOuterCoordinates.torusCoordinates 0 (ExplicitFiniteGeneratorTubes.radius sign k)
      (ExplicitFiniteGeneratorTubes.radius_pos sign k)
    refine mem_iUnion.mpr ⟨k, tc.symm q, ?_, ?_⟩
    · have h1 := torusCoordinates_normal_norm (ExplicitFiniteGeneratorTubes.radius sign k)
        (ExplicitFiniteGeneratorTubes.radius_pos sign k) (tc.symm q)
      rw [Homeomorph.apply_symm_apply] at h1
      have hpos := div_pos (ExplicitFiniteGeneratorTubes.radius_pos sign k) hnr
      change ‖((tc.symm q).2 : Plane)‖ < normalRadius
      have hq' : (ExplicitFiniteGeneratorTubes.radius sign k / normalRadius) * ‖((tc.symm q).2 : Plane)‖ <
          (ExplicitFiniteGeneratorTubes.radius sign k / normalRadius) * normalRadius := by
        rw [← h1, div_mul_cancel₀ _ hnr.ne']
        exact hq
      exact lt_of_mul_lt_mul_left hq' hpos.le
    · rw [explicitAttach_eq_block, Homeomorph.apply_symm_apply]

/-- The block-point law, assembled from steps 1–6. -/
theorem kinkBlock_law (sign : Fin n → Bool) (k : Fin n) (y : GlobalSelfPlumbing.Space (sign k)) :
    CassonDesignRealization.ArbitraryTree.block sign
        (CassonDesignRealization.ArbitraryFinite.block sign k y) ∈ compactBoundary n ↔
      CassonDesignRealization.ArbitraryFinite.block sign k y ∈ FiniteKinkBoundary.boundarySet sign ∧
        CassonDesignRealization.ArbitraryFinite.block sign k y ∉ outgoingOpen sign := by
  rw [treeBlock_kinkBlock_mem_iff, localPair_normal_iff, localPair_bidisk_iff, lower_openOuter_iff,
    lower_mem_filledBoundary_iff, kinkBlock_mem_boundarySet_iff, kinkBlock_mem_outgoingOpen_iff]
  constructor
  · rintro ⟨⟨hA, hT⟩, hO⟩
    exact ⟨⟨hA, hO⟩, fun ⟨q, hq, he⟩ => hT q hq he⟩
  · rintro ⟨⟨hA, hO⟩, hT⟩
    exact ⟨⟨hA, fun q hq he => hT ⟨q, hq, he⟩⟩, hO⟩

/-! ### The frozen target -/

/-- **Checkpoint 1.** The parent boundary law on the whole original unfilled parent. -/
theorem parentBoundary : parentBoundaryTarget := by
  intro n sign p
  rcases Set.eq_univ_iff_forall.mp (CassonDesignRealization.ArbitraryFinite.host_blocks_cover sign) p with
    ⟨h, rfl⟩ | hp
  · exact host_law sign h
  · obtain ⟨k, y, rfl⟩ := mem_iUnion.mp hp
    exact kinkBlock_law sign k y

end Poincare4D.CorrectedNativeBoundary
