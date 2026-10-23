import StageRayCover

/-! Exact intersection of the original local spines with the original whole
attaching solid tori. This is the saturation needed for global spine avoidance. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteStageRays
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder ActualFiniteStageOffSeam
open ActualGlobalPortRay ActualStageConnectingSpine ActualKinkyBlockMappingCylinder
open ActualAttachingCoreNDR ActualOriginalPortRay CoreFramedTubeBridge
open ActualMultiportCoreNDR (allPortSpine)

theorem oldBoundary_not_core {n : ℕ} (sign : Fin n → Bool)
    (b : ActualReembeddingContract.PositiveBoundary sign) :
    b.val ∉ range (FiniteKinkCore.coreDisk sign) := by
  obtain ⟨s,_,hs⟩ := blockRay_positive sign b 1 one_ne_zero
  have h := positiveRay_away sign (b,s)
  rw [hs,blockRay_one] at h
  exact h

theorem originalTube_not_negative {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (q : ExplicitFiniteGeneratorTubes.SolidTorus sign k) :
    ExplicitFiniteGeneratorTubes.tube sign k q ∉ ActualReembeddingContract.negativeFace sign := by
  rw [ActualReembeddingContract.negativeFace_eq_raw]
  rintro ⟨a,ha⟩
  exact ExplicitFiniteGeneratorTubes.tube_avoids_outerCollar sign k q
    ⟨(a,0),(FiniteChildOuterCollar.collar_zero sign a).trans ha⟩

theorem tube_mem_expanded_iff_center {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (q : ExplicitFiniteGeneratorTubes.SolidTorus sign k) :
    ExplicitFiniteGeneratorTubes.tube sign k q ∈ allPortSpine sign ↔
      q.2 = ExplicitFiniteGeneratorTubes.center sign k := by
  constructor
  · rintro (hc | ⟨j,z,t,he⟩)
    · exact False.elim (oldBoundary_not_core sign (originalPositiveTube sign k q) hc)
    · by_cases ht : t = 0
      · rw [ht,blockRay_zero] at he
        have hc : ExplicitFiniteGeneratorTubes.tube sign k q ∈ range (FiniteKinkCore.coreDisk sign) :=
          he ▸ (blockProjection sign _).property
        exact False.elim (oldBoundary_not_core sign (originalPositiveTube sign k q) hc)
      · have htp : (0:ℝ) < t := lt_of_le_of_ne t.property.1 (fun h => ht (Subtype.ext h.symm))
        have hb := blockRay_positive_base_eq sign
          (originalPositiveTube sign j (z,ExplicitFiniteGeneratorTubes.center sign j))
          (originalPositiveTube sign k q) t 1 htp (by norm_num)
          (he.trans (blockRay_one sign (originalPositiveTube sign k q)).symm)
        have hv := congrArg Subtype.val hb
        have hj : j = k := by
          by_contra hj
          exact disjoint_left.mp (ExplicitFiniteGeneratorTubes.disjoint_tubes sign hj)
            ⟨(z,ExplicitFiniteGeneratorTubes.center sign j),rfl⟩ ⟨q,hv.symm⟩
        subst j
        exact (congrArg Prod.snd ((ExplicitFiniteGeneratorTubes.isClosedEmbedding_tube sign k).injective hv)).symm
  · intro hq
    refine Or.inr ⟨k,q.1,1,?_⟩
    rw [blockRay_one]
    exact congrArg (ExplicitFiniteGeneratorTubes.tube sign k) (Prod.ext rfl hq.symm)

theorem attach_mem_expanded_iff {n : ℕ} (sign : Fin n → Bool) (m : ℕ) (k : Fin n)
    (a : FiniteKinkPorts.OuterTorus m) :
    explicitAttachMap sign (fun _ => m) k a ∈ allPortSpine sign ↔
      a.2 = GlobalPlumbingCore.normalZero := by
  change ExplicitFiniteGeneratorTubes.tube sign k
    (FiniteOuterCoordinates.torusCoordinates m _ _ a) ∈ _ ↔ _
  rw [tube_mem_expanded_iff_center]
  constructor
  · intro h
    have he : FiniteOuterCoordinates.torusCoordinates m (ExplicitFiniteGeneratorTubes.radius sign k)
        (ExplicitFiniteGeneratorTubes.radius_pos sign k) a =
        FiniteOuterCoordinates.torusCoordinates m (ExplicitFiniteGeneratorTubes.radius sign k)
          (ExplicitFiniteGeneratorTubes.radius_pos sign k) (a.1,GlobalPlumbingCore.normalZero) := by
      rw [FiniteOuterCoordinates.torusCoordinates_core]
      exact Prod.ext rfl h
    exact congrArg Prod.snd ((FiniteOuterCoordinates.torusCoordinates m _ _).injective he)
  · intro h
    rw [show a = (a.1,GlobalPlumbingCore.normalZero) from Prod.ext rfl h,
      FiniteOuterCoordinates.torusCoordinates_core]
    rfl

theorem corrected_mem_expanded_iff {n : ℕ} (sign : Fin n → Bool)
    (a : FiniteKinkPorts.OuterTorus n) :
    FiniteCorrectedOuterMark.correctedMark sign a ∈ allPortSpine sign ↔
      a.2 = GlobalPlumbingCore.normalZero := by
  constructor
  · rintro (hc | ⟨j,z,t,he⟩)
    · exact (correctedMark_mem_core_iff sign a).mp hc
    · by_cases ht : t = 0
      · rw [ht,blockRay_zero] at he
        exact (correctedMark_mem_core_iff sign a).mp (he ▸ (blockProjection sign _).property)
      · have htp : (0:ℝ) < t := lt_of_le_of_ne t.property.1 (fun h => ht (Subtype.ext h.symm))
        have hn : blockRay sign (originalPositiveTube sign j
            (z,ExplicitFiniteGeneratorTubes.center sign j),t) ∈ ActualReembeddingContract.negativeFace sign :=
          he.symm ▸ ⟨a,rfl⟩
        have hb := (blockRay_negative_iff sign _ t htp).mp hn
        exact False.elim (originalTube_not_negative sign j _ hb)
  · intro ha
    exact Or.inl ((correctedMark_mem_core_iff sign a).mpr ha)

variable (T : LevelTree) (N : ℕ)

theorem localSpine_seam (d : ℕ) (hd : d+1 ≤ N) (w : Vertex T (d+1))
    (a : FiniteKinkPorts.OuterTorus (T.kinkCount (d+1) w)) :
    explicitAttachMap (T.sign d (T.children d w).1) (fun _ => T.kinkCount (d+1) w)
      (T.children d w).2 a ∈ localSpine T N d (T.children d w).1 ↔
    FiniteCorrectedOuterMark.correctedMark (T.sign (d+1) w) a ∈ localSpine T N (d+1) w := by
  classical
  have hp : d < N := Nat.lt_of_succ_le hd
  simp only [localSpine,ite_eq_left hp,attach_mem_expanded_iff]
  by_cases hc : d+1 < N
  · simp only [ite_eq_left hc,corrected_mem_expanded_iff]
  · simp only [ite_eq_right hc,correctedMark_mem_core_iff]

theorem localSpine_ordered {d e : ℕ} (hd : d ≤ N) (he : e ≤ N) (hde : d ≤ e)
    (v : Vertex T d) (w : Vertex T e)
    (p : FiniteKinkPlumbing.Space (T.sign d v)) (q : FiniteKinkPlumbing.Space (T.sign e w))
    (hpq : stageBlock T N d hd v p = stageBlock T N e he w q) :
    p ∈ localSpine T N d v ↔ q ∈ localSpine T N e w := by
  by_cases hsame : d = e
  · subst e
    have hv := same_level T N hpq
    subst w
    have heq := (isClosedEmbedding_stageBlock T N d hd v).injective hpq
    subst q
    rfl
  · have hlt : d < e := lt_of_le_of_ne hde hsame
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hs | hf
    · subst e
      have hv := adjacent_level T N hpq
      subst v
      obtain ⟨a,rfl,rfl⟩ := (InfiniteCorrected.adjacent_block_equal_iff T d w p q).mp
        (nodeBlock_eq_of_stage T N hpq)
      exact localSpine_seam T N d he w a
    · exact False.elim (far_levels T N (Nat.succ_le_of_lt hf) p q hpq)

theorem localSpine_transport {d e : ℕ} (hd : d ≤ N) (he : e ≤ N)
    (v : Vertex T d) (w : Vertex T e)
    (p : FiniteKinkPlumbing.Space (T.sign d v)) (q : FiniteKinkPlumbing.Space (T.sign e w))
    (hpq : stageBlock T N d hd v p = stageBlock T N e he w q) :
    p ∈ localSpine T N d v ↔ q ∈ localSpine T N e w := by
  rcases le_total d e with h | h
  · exact localSpine_ordered T N hd he h v w p q hpq
  · exact (localSpine_ordered T N he hd h w v q p hpq.symm).symm

end Poincare4D.ActualFiniteStageRays

#print axioms Poincare4D.ActualFiniteStageRays.localSpine_transport
