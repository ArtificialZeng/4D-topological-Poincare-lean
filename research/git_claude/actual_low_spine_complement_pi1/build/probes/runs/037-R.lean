import LowSpineCollar
import BlockFlatPieces
import Poincare4D.ExplicitFiniteTubeInterior

/-! Assembly of the collar-free surjectivity obligation from the block pushoff. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualLowSpinePi1Proof
open Set Topology Function Metric unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex rootVertex_unique)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian
open ActualLowSpinePi1Next
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open ActualReembeddingContract (PositiveBoundary positiveBoundary negativeFace)
open ActualKinkyBlockMappingCylinder (positiveRay)

/-! ## The open attaching tube is relatively open in the parent boundary -/

theorem explicit_open_tube {n : ℕ} (parentSign : Fin n → Bool) (count : Fin n → ℕ) (k : Fin n) :
    ∃ U : Set (FiniteKinkPlumbing.Space parentSign), IsOpen U ∧
      U ∩ FiniteKinkBoundary.boundarySet parentSign =
        CoreFramedTubeBridge.explicitAttachMap parentSign count k '' {a | ‖(a.2 : Plane)‖ < normalRadius} := by
  have hopen := (ExplicitFiniteGeneratorTubes.isOpenEmbedding_interiorBoundaryTube parentSign k).isOpen_range
  obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.mp hopen
  refine ⟨U, hU, ?_⟩
  have hrad := ExplicitFiniteGeneratorTubes.radius_pos parentSign k
  have hnr : (0 : ℝ) < normalRadius := by norm_num [GlobalSelfPlumbing.normalRadius]
  ext y
  constructor
  · rintro ⟨hyU, hyb⟩
    have hmem : (⟨y, hyb⟩ : FiniteKinkBoundary.BoundarySpace parentSign) ∈
        range (ExplicitFiniteGeneratorTubes.interiorBoundaryTube parentSign k) := by
      rw [← hpre]
      exact hyU
    obtain ⟨⟨θ, v⟩, hv⟩ := hmem
    have hy : ExplicitFiniteGeneratorTubes.tube parentSign k (θ, ⟨v, ball_subset_closedBall v.2⟩) = y :=
      congrArg Subtype.val hv
    let a := (FiniteOuterCoordinates.torusCoordinates (count k) (ExplicitFiniteGeneratorTubes.radius parentSign k)
      hrad).symm (θ, ⟨v, ball_subset_closedBall v.2⟩)
    refine ⟨a, ?_, ?_⟩
    · change ‖((BoundaryTubeMarking.diskScale normalRadius _ (by norm_num) hrad).symm
        ⟨v, ball_subset_closedBall v.2⟩ : Plane)‖ < normalRadius
      rw [BoundaryTubeMarking.diskScale_symm_coe, norm_smul, Real.norm_of_nonneg (div_pos hnr hrad).le]
      have hv' : ‖(v : Plane)‖ < ExplicitFiniteGeneratorTubes.radius parentSign k := mem_ball_zero_iff.mp v.2
      calc normalRadius / ExplicitFiniteGeneratorTubes.radius parentSign k * ‖(v : Plane)‖
          < normalRadius / ExplicitFiniteGeneratorTubes.radius parentSign k *
            ExplicitFiniteGeneratorTubes.radius parentSign k :=
            mul_lt_mul_of_pos_left hv' (div_pos hnr hrad)
        _ = normalRadius := div_mul_cancel₀ _ hrad.ne'
    · change ExplicitFiniteGeneratorTubes.tube parentSign k
        ((FiniteOuterCoordinates.torusCoordinates (count k) _ hrad) a) = y
      rw [Homeomorph.apply_symm_apply]
      exact hy
  · rintro ⟨a, ha, rfl⟩
    let tc := FiniteOuterCoordinates.torusCoordinates (count k) (ExplicitFiniteGeneratorTubes.radius parentSign k) hrad a
    have hnorm : ‖(tc.2 : Plane)‖ < ExplicitFiniteGeneratorTubes.radius parentSign k := by
      change ‖((BoundaryTubeMarking.diskScale normalRadius _ (by norm_num) hrad) a.2 : Plane)‖ < _
      rw [BoundaryTubeMarking.diskScale_coe, norm_smul, Real.norm_of_nonneg (div_pos hrad hnr).le]
      have ha' : ‖(a.2 : Plane)‖ < normalRadius := ha
      calc ExplicitFiniteGeneratorTubes.radius parentSign k / normalRadius * ‖(a.2 : Plane)‖
          < ExplicitFiniteGeneratorTubes.radius parentSign k / normalRadius * normalRadius :=
            mul_lt_mul_of_pos_left ha' (div_pos hrad hnr)
        _ = _ := div_mul_cancel₀ _ hnr.ne'
    have hb := CoreFramedTubeBridge.explicitAttachMap_mem_boundary parentSign count k a
    refine ⟨?_, hb⟩
    have hrange : (⟨_, hb⟩ : FiniteKinkBoundary.BoundarySpace parentSign) ∈
        range (ExplicitFiniteGeneratorTubes.interiorBoundaryTube parentSign k) :=
      ⟨(tc.1, ⟨tc.2, mem_ball_zero_iff.mpr hnorm⟩), Subtype.ext rfl⟩
    rw [← hpre] at hrange
    exact hrange


variable (T : LevelTree)

/-- Parent points that are, through the original seam, corrected marks of `w` with normal strictly inside. -/
def tubeOpenAt (u : Vertex T 0) (w : Vertex T 1) : Set (FiniteKinkPlumbing.Space (T.sign 0 u)) :=
  {q | ∃ a : FiniteKinkPorts.OuterTorus (T.kinkCount 1 w), ‖(a.2 : Plane)‖ < normalRadius ∧
    blockIn T 0 u q = blockIn T 1 w (FiniteCorrectedOuterMark.correctedMark (T.sign 1 w) a)}

theorem tubeOpenAt_rel_open (u : Vertex T 0) (w : Vertex T 1) :
    ∃ U, IsOpen U ∧ U ∩ FiniteKinkBoundary.boundarySet (T.sign 0 u) = tubeOpenAt T u w := by
  obtain rfl : u = (T.children 0 w).1 := (rootVertex_unique T u).trans (rootVertex_unique T _).symm
  obtain ⟨U, hU, hUe⟩ := explicit_open_tube (T.sign 0 (T.children 0 w).1) (fun _ => T.kinkCount (0 + 1) w)
    (T.children 0 w).2
  refine ⟨U, hU, hUe.trans ?_⟩
  ext q
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, Quotient.sound (Relation.EqvGen.rel _ _
      (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge.seam 0 w a))⟩
  · rintro ⟨a, ha, he⟩
    have hn := blockIn_eq_nodeBlock T he
    obtain ⟨a', hq, hc⟩ :=
      (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff T 0 w q _).mp hn
    have haa : a = a' := (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark _).injective hc
    exact ⟨a, ha, by rw [hq, haa]⟩

theorem isClosed_rootPB_diff_tube (w : Vertex T 1) :
    IsClosed (positiveBoundary (rsign T) \ tubeOpenAt T (rootVertex T) w) := by
  obtain ⟨U, hU, hUe⟩ := tubeOpenAt_rel_open T (rootVertex T) w
  have he : positiveBoundary (rsign T) \ tubeOpenAt T (rootVertex T) w = positiveBoundary (rsign T) ∩ Uᶜ := by
    rw [← hUe]
    ext q
    constructor
    · rintro ⟨hq, hn⟩
      exact ⟨hq, fun hu => hn ⟨hu, positiveBoundary_subset_boundary _ hq⟩⟩
    · rintro ⟨hq, hu⟩
      exact ⟨hq, fun h => hu h.1⟩
  rw [he]
  exact isClosed_closure.inter hU.isClosed_compl

/-! ## Child-block facts in the actual quotient -/

theorem explicit_mem_positiveBoundary {m : ℕ} (sign : Fin m → Bool) (q : ℕ) (k : Fin m)
    (a : FiniteKinkPorts.OuterTorus q) :
    CoreFramedTubeBridge.explicitAttachMap sign (fun _ => q) k a ∈ positiveBoundary sign := by
  refine subset_closure ⟨CoreFramedTubeBridge.explicitAttachMap_mem_boundary sign (fun _ => q) k a, ?_⟩
  rintro ⟨b, hb⟩
  exact explicitAttach_ne_outerMark sign q k a (FiniteCorrectedOuterMark.markingTwist _ b) hb.symm

theorem blockIn_one_injective (w : Vertex T 1) : Injective (blockIn T 1 w) := fun _ _ h =>
  (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T 1 w).injective (blockIn_eq_nodeBlock T h)

/-- A child point shared with a depth-2 block is on the child's positive boundary. -/
theorem child_depth2_mem_positiveBoundary (w : Vertex T 1) (p : FiniteKinkPlumbing.Space (T.sign 1 w))
    (u : Vertex T 2) (q : FiniteKinkPlumbing.Space (T.sign 2 u)) (h : blockIn T 1 w p = blockIn T 2 u q) :
    p ∈ positiveBoundary (T.sign 1 w) := by
  have hn := blockIn_eq_nodeBlock T h
  by_cases hw : (T.children 1 u).1 = w
  · subst hw
    obtain ⟨a, rfl, -⟩ :=
      (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff T 1 u p q).mp hn
    exact explicit_mem_positiveBoundary _ _ _ a
  · exfalso
    have h2 : CassonDesignRealization.ArbitraryTree.nodeBlock T 2 u q ∈
        CassonDesignRealization.ArbitraryTree.region T 1 (T.children 1 u).1 :=
      CassonDesignRealization.ArbitraryTree.region_nested T 1 u ⟨_, rfl⟩
    rw [← hn] at h2
    exact disjoint_left.mp (CassonDesignRealization.ArbitraryTree.disjoint_regions T 1 (Ne.symm hw)) ⟨_, rfl⟩ h2

/-- No child-block point is an open-collar point. -/
theorem childBlock_not_collar (w : Vertex T 1) (p : FiniteKinkPlumbing.Space (T.sign 1 w)) :
    blockIn T 1 w p ∉ collarSet T := by
  rintro ⟨b, s, hs, he⟩
  have hnode := blockIn_eq_nodeBlock T he
  have hPB := root_overlap_mem_positiveBoundary T _ _ w _ hnode
  have he' := ActualKinkyBlockMappingCylinder.positiveRay_injective _
    ((rayHomeo_one (rsign T) ⟨_, hPB⟩).trans rfl : positiveRay (rsign T) (⟨_, hPB⟩, oneTime) = _)
  have h1 : (s : ℝ) = 1 :=
    (congrArg (fun q : PositiveBoundary (rsign T) × ActualPlumbingMappingCylinder.PositiveTime => (q.2 : ℝ)) he').symm
  linarith

theorem childBlock_not_rootCore (w : Vertex T 1) (p : FiniteKinkPlumbing.Space (T.sign 1 w)) :
    blockIn T 1 w p ∉ RootCore T := by
  rintro ⟨c, hc, he⟩
  apply root_point_not_core T (rootVertex T) c w p (blockIn_eq_nodeBlock T he)
  rw [← FiniteKinkRetraction.range_coreDisk]
  exact hc

theorem childBlock_mem_prefix (w : Vertex T 1) (p : FiniteKinkPlumbing.Space (T.sign 1 w)) :
    blockIn T 1 w p ∈ threeStagePrefix T :=
  mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨w, p, rfl⟩⟩

/-- Off the open collar, a root point of `T₃ − C₁` lies on the root positive boundary. -/
theorem root_collarFree_mem_positiveBoundary (q : FiniteKinkPlumbing.Space (rsign T))
    (hq : rootBlock T q ∉ RootCore T) (hc : rootBlock T q ∉ collarSet T) : q ∈ positiveBoundary (rsign T) := by
  obtain ⟨⟨b, s⟩, hbs⟩ := (rayHomeo (rsign T)).surjective ⟨q, mem_coreCompl_of T hq⟩
  have hq' : positiveRay (rsign T) (b, s) = q := congrArg Subtype.val hbs
  by_cases hs : (s : ℝ) < 1
  · exact absurd ⟨b, s, hs, by rw [hq']⟩ hc
  · have hs1 : s = oneTime := Subtype.ext (le_antisymm s.2.2 (not_lt.mp hs))
    rw [← hq', hs1, ← rayHomeo_val, rayHomeo_one]
    exact b.2

/-! ## (P-N): child pieces avoiding the positive boundary are open in the collar-free part -/

theorem childPiece_open (w : Vertex T 1) (W : Set (FiniteKinkPlumbing.Space (T.sign 1 w))) (hW : IsOpen W)
    (hPB : Disjoint W (positiveBoundary (T.sign 1 w)))
    (hneg : ∀ a, FiniteCorrectedOuterMark.correctedMark (T.sign 1 w) a ∈ W → ‖(a.2 : Plane)‖ < normalRadius) :
    ∃ O : Set (BlockUnion T), IsOpen O ∧
      ∀ x : RootComplement T, x.val ∉ collarSet T → (x.val ∈ O ↔ x.val ∈ blockIn T 1 w '' W) := by
  let Z : Set (BlockUnion T) :=
    rootBlock T '' (positiveBoundary (rsign T) \ tubeOpenAt T (rootVertex T) w) ∪
      (⋃ w' : {w' : Vertex T 1 // w' ≠ w}, range (blockIn T 1 w'.1)) ∪
      (⋃ u : Vertex T 2, range (blockIn T 2 u)) ∪ blockIn T 1 w '' Wᶜ
  have hZ : IsClosed Z := by
    refine (((((isClosed_rootPB_diff_tube T w).isCompact.image (rootBlock T).continuous).isClosed).union
      (isClosed_iUnion_of_finite fun w' : {w' : Vertex T 1 // w' ≠ w} =>
        (isCompact_range (blockIn T 1 w'.1).continuous).isClosed)).union
      (isClosed_iUnion_of_finite fun u => (isCompact_range (blockIn T 2 u).continuous).isClosed)).union
      ((hW.isClosed_compl.isCompact.image (blockIn T 1 w).continuous).isClosed)
  refine ⟨Zᶜ, hZ.isOpen_compl, fun x hx => ⟨fun hxZ => ?_, ?_⟩⟩
  · rcases prefix_cover T x.2.1 with hr | hh
    · obtain ⟨q, hq⟩ := hr
      have hqc : rootBlock T q ∉ RootCore T := by rw [hq]; exact x.2.2
      have hqcol : rootBlock T q ∉ collarSet T := by rw [hq]; exact hx
      have hqPB := root_collarFree_mem_positiveBoundary T q hqc hqcol
      by_cases hqt : q ∈ tubeOpenAt T (rootVertex T) w
      · obtain ⟨a, -, he⟩ := hqt
        by_cases ha : FiniteCorrectedOuterMark.correctedMark (T.sign 1 w) a ∈ W
        · exact ⟨_, ha, by rw [← he, hq]⟩
        · exact (hxZ (show (x : BlockUnion T) ∈ Z from Or.inr ⟨_, ha, by rw [← he, hq]⟩)).elim
      · exact (hxZ (show (x : BlockUnion T) ∈ Z from Or.inl (Or.inl (Or.inl ⟨q, ⟨hqPB, hqt⟩, hq⟩)))).elim
    · rcases hh with h1 | h2
      · obtain ⟨w', p, hp⟩ := by simpa only [mem_iUnion, mem_range] using h1
        by_cases hw' : w' = w
        · subst hw'
          by_cases hpW : p ∈ W
          · exact ⟨p, hpW, hp⟩
          · exact (hxZ (show (x : BlockUnion T) ∈ Z from Or.inr ⟨p, hpW, hp⟩)).elim
        · exact (hxZ (show (x : BlockUnion T) ∈ Z from Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨w', hw'⟩, p, hp⟩))))).elim
      · exact (hxZ (show (x : BlockUnion T) ∈ Z from Or.inl (Or.inr h2))).elim
  · rintro ⟨p, hpW, hp⟩ hxZ
    rcases hxZ with ((hZ1 | hZ2) | hZ3) | hZ4
    · obtain ⟨q, ⟨_, hqt⟩, hq⟩ := hZ1
      have he : rootBlock T q = blockIn T 1 w p := hq.trans hp.symm
      obtain ⟨-, a, rfl⟩ := root_child_coincidence T (rootVertex T) q w p (blockIn_eq_nodeBlock T he)
      exact hqt ⟨a, hneg a hpW, he⟩
    · obtain ⟨⟨w', hw'⟩, q, hq⟩ := mem_iUnion.mp hZ2
      have hn := blockIn_eq_nodeBlock T (hq.trans hp.symm)
      exact disjoint_left.mp (CassonDesignRealization.ArbitraryTree.disjoint_regions T 1 hw')
        ⟨_, rfl⟩ ⟨_, hn.symm⟩
    · obtain ⟨u, q, hq⟩ := mem_iUnion.mp hZ3
      exact disjoint_left.mp hPB hpW (child_depth2_mem_positiveBoundary T w p u q (hp.trans hq.symm))
    · obtain ⟨p', hp', hpe⟩ := hZ4
      exact hp' (blockIn_one_injective T w (hpe.trans hp.symm) ▸ hpW)


/-! ## The collar-free part: pushoff off the depth-1 cores -/

/-- The collar-free part of `T₃ − C₁`. -/
abbrev CollarFree := {x : RootComplement T // x.val ∉ collarSet T}

/-- The low spine inside the collar-free part (by `collarFree_lowSpine_iff`, exactly the depth-1 cores). -/
def collarFreeSpine : Set (CollarFree T) := {x | x.val.val ∈ lowSpine T}

theorem isClosed_lowSpine : IsClosed (lowSpine T) := by
  rw [← range_spineEval]
  exact (isClosedEmbedding_spineEval T).isClosed_range

theorem isClosed_collarFreeSpine : IsClosed (collarFreeSpine T) :=
  (isClosed_lowSpine T).preimage (continuous_subtype_val.comp continuous_subtype_val)

/-- Every spine point of the collar-free part lies in a flat piece transported from its own child block. -/
theorem collarFree_flatPiece (x : CollarFree T) (hx : x ∈ collarFreeSpine T) :
    ∃ F : FlatPiece (collarFreeSpine T) Ambient, x ∈ range F.Φ := by
  obtain ⟨w, hw⟩ := (collarFree_lowSpine_iff T x.val x.2).mp hx
  obtain ⟨c, hc, hce⟩ := hw
  have hcs : c ∈ FiniteKinkRetraction.coreSet (T.sign 1 w) := by
    rw [← FiniteKinkRetraction.range_coreDisk]
    exact hc
  obtain ⟨F, ⟨k₀, hk₀⟩, hPB, hneg⟩ := core_flatPiece (T.sign 1 w) c hcs
  obtain ⟨O, hO, hOiff⟩ := childPiece_open T w (range F.Φ) F.emb.isOpen_range hPB hneg
  let Φ' : F.K → CollarFree T := fun k =>
    ⟨⟨blockIn T 1 w (F.Φ k), childBlock_mem_prefix T w _, childBlock_not_rootCore T w _⟩,
      childBlock_not_collar T w _⟩
  have hvv : IsEmbedding (fun y : CollarFree T => (y.val.val : BlockUnion T)) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hbemb : IsEmbedding (blockIn T 1 w) :=
    ((blockIn T 1 w).continuous.isClosedEmbedding (blockIn_one_injective T w)).isEmbedding
  have hemb : IsEmbedding Φ' := (hvv.of_comp_iff).mp (hbemb.comp F.emb.isEmbedding)
  have hrange : range Φ' = (fun y : CollarFree T => (y.val.val : BlockUnion T)) ⁻¹' O := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      exact (hOiff _ (childBlock_not_collar T w _)).mpr ⟨_, ⟨k, rfl⟩, rfl⟩
    · intro hy
      obtain ⟨p, ⟨k, rfl⟩, hp⟩ := (hOiff y.val y.2).mp hy
      exact ⟨k, Subtype.ext (Subtype.ext hp)⟩
  have hopen : IsOpenEmbedding Φ' := ⟨hemb, by rw [hrange]; exact hO.preimage hvv.continuous⟩
  have hcore : ∀ k : F.K, Φ' k ∈ collarFreeSpine T ↔ (k : Ambient) ∈ F.P := by
    intro k
    rw [← F.core k]
    constructor
    · intro h
      by_contra hn
      exact child_point_not_mem_lowSpine T w (F.Φ k) hn h
    · intro h
      have h' : F.Φ k ∈ range (FiniteKinkCore.coreDisk (T.sign 1 w)) := by
        rw [FiniteKinkRetraction.range_coreDisk]
        exact h
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨w, F.Φ k, h', rfl⟩))
  refine ⟨⟨F.K, F.convex, F.P, Φ', hopen, hcore, F.conn, F.dense⟩, k₀, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change blockIn T 1 w (F.Φ k₀) = x.val.val
  rw [hk₀, hce]

/-- **The collar-free surjectivity obligation holds.** -/
theorem collarSurjObligation_holds : CollarSurjObligation T := by
  intro y γ hγ
  have hy0 : (lowSpineRootInclusion T y).val ∉ collarSet T := by
    have h := hγ 0
    rw [γ.source] at h
    exact h
  let y₁ : CollarFree T := ⟨lowSpineRootInclusion T y, hy0⟩
  let γ₁ : Path y₁ y₁ :=
    { toFun := fun t => ⟨γ t, hγ t⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  have hy₁ : y₁ ∉ collarFreeSpine T := y.2.2
  obtain ⟨γ', hγ', hh⟩ := path_pushoff_of_flat (isClosed_collarFreeSpine T)
    (fun x hx => collarFree_flatPiece T x hx) hy₁ hy₁ γ₁
  let γY : Path y y :=
    { toFun := fun t => ⟨(γ' t).val.val, (γ' t).val.2.1, hγ' t⟩
      continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).comp γ'.continuous).subtype_mk _
      source' := Subtype.ext (congrArg (fun z : CollarFree T => z.val.val) γ'.source)
      target' := Subtype.ext (congrArg (fun z : CollarFree T => z.val.val) γ'.target) }
  refine ⟨γY, ?_⟩
  have h1 : γ₁.map continuous_subtype_val = γ := by
    ext t
    rfl
  have h2 : γ'.map continuous_subtype_val = γY.map (lowSpineRootInclusion T).continuous := by
    ext t
    rfl
  rw [← h2, ← h1]
  exact (hh.map ⟨Subtype.val, continuous_subtype_val⟩).symm

/-- **The surjectivity checkpoint, at EVERY basepoint, with no premise.** -/
theorem lowSpineSurjectivityTarget_holds : lowSpineSurjectivityTarget :=
  fun T _ y => surjective_of_collar T (collarSurjObligation_holds T) y

end Poincare4D.ActualLowSpinePi1Proof
