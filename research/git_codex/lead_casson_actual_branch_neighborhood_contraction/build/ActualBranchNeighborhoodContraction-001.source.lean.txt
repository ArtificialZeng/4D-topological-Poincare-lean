import ActualSelectedShellSharedPort
import ActualEndStandardTubeBasis
import ActualWhiteheadLiftedTube

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Set Metric Topology
open scoped unitInterval
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualBoundaryPsi (continuous_signedTubeParam₀)
open ActualDesignOpenCharts (toPair)

private def liftedPrototypeContraction (b : Bool) (q : unitInterval × Parameters) :
    Parameters :=
  let t := 1 - (q.1 : ℝ)
  let z := continuousLiftedTube b q.2
  (((t * z.1 : ℝ) : Real.Angle), ⟨t • z.2, by
    have ht : 0 ≤ t := sub_nonneg.mpr q.1.property.2
    have ht₁ : t ≤ 1 := sub_le_self _ q.1.property.1
    have hz : ‖z.2‖ ≤ 2 := mem_closedBall_zero_iff.mp (signedTubeParam₀ b q.2).2.property
    apply mem_closedBall_zero_iff.mpr
    rw [norm_smul, Real.norm_of_nonneg ht]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht₁).trans hz⟩)

private theorem continuous_liftedPrototypeContraction (b : Bool) :
    Continuous (liftedPrototypeContraction b) := by
  let t : unitInterval × Parameters → ℝ := fun q => 1 - (q.1 : ℝ)
  let z : unitInterval × Parameters → ℝ × ℂ := fun q => continuousLiftedTube b q.2
  have ht : Continuous t := continuous_const.sub (continuous_subtype_val.comp continuous_fst)
  have hz : Continuous z := (continuousLiftedTube b).continuous.comp continuous_snd
  exact (Real.Angle.continuous_coe.comp (ht.mul (continuous_fst.comp hz))).prodMk
    ((ht.smul (continuous_snd.comp hz)).subtype_mk _)

/-- The whole original signed placement is nullhomotopic as a map into
its chosen solid torus. The time-zero map is the literal marked map. -/
def signedPrototypePlacementContraction (b : Bool) :
    (⟨signedTubeParam₀ b, continuous_signedTubeParam₀ b⟩ : C(Parameters,Parameters)).Homotopy
      (ContinuousMap.const Parameters (zeroTubeParam 0)) where
  toContinuousMap := ⟨liftedPrototypeContraction b, continuous_liftedPrototypeContraction b⟩
  map_zero_left p := by
    apply injective_toPair_parameter
    convert continuousLiftedTube_project b p using 1
    · change ((((1 - ((0 : unitInterval) : ℝ)) * (continuousLiftedTube b p).1 : ℝ) : Real.Angle),
        (1 - ((0 : unitInterval) : ℝ)) • (continuousLiftedTube b p).2) = _
      simp [projectLift]
  map_one_left p := by
    apply injective_toPair_parameter
    change ((((1 - ((1 : unitInterval) : ℝ)) * (continuousLiftedTube b p).1 : ℝ) : Real.Angle),
      (1 - ((1 : unitInterval) : ℝ)) • (continuousLiftedTube b p).2) = (0,0)
    simp

end Poincare4D.ActualDesignDatum

namespace Poincare4D.ActualFrontier
open Set Topology Function
open scoped unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonGeometricControl (End)
open ActualSignedRamifiedDesignBridge (Parameters parameterGauge signedTubeParam₀)
open ActualBoundaryPsi (continuous_parameterGauge continuous_signedTubeParam₀)
open ActualDepthDesign (stdPath continuous_stdPath injective_stdPath stdPath_interior
  isOpen_image_interiorP disjoint_stdPath)
open ActualDesignDatum
open ActualDesignComplement (standardEnds)
open ActualDesignComponents (componentRel std_child_interior)

theorem selectedHostPlacement_into_parentInterior (T : LevelTree) (n : ℕ)
    (v : Vertex T n) (k : Fin (T.kinkCount n v)) (p : Parameters) :
    selectedHostPlacement T n v k p ∈ interior (range (stdPath T n v)) := by
  have ho := isOpen_image_interiorP (continuous_stdPath T n v) (injective_stdPath T n v)
    (stdPath_interior T n v)
  exact interior_maximal (image_subset_range _ _) ho
    ⟨childChart (T.sign n v) k p, childChart_interior (T.sign n v) k p, rfl⟩

/-- A nullhomotopy of the original one-step child into the actual open
parent tube, keeping the whole original parameter disk at time zero. -/
theorem originalChild_placement_nullhomotopic_into_parentInterior
    (T : LevelTree) (n : ℕ) (v : Vertex T n) (k : Fin (T.kinkCount n v)) :
    ∃ (f : C(Parameters, interior (range (stdPath T n v))))
      (y : interior (range (stdPath T n v))),
      (∀ p, (f p).val = stdPath T (n+1) (portChild T n v k) p) ∧
      Nonempty (f.Homotopy (ContinuousMap.const Parameters y)) := by
  let s := xor (T.sign n v k) true
  let G : C(Parameters, Parameters) :=
    ⟨parameterGauge true (T.sign n v k), continuous_parameterGauge _ _⟩
  let P : C(Parameters, interior (range (stdPath T n v))) :=
    ⟨fun p => ⟨selectedHostPlacement T n v k p, selectedHostPlacement_into_parentInterior T n v k p⟩,
      (continuous_selectedHostPlacement T n v k).subtype_mk _⟩
  let Z := signedPrototypePlacementContraction s
  let f := P.comp ((⟨signedTubeParam₀ s, continuous_signedTubeParam₀ s⟩ : C(Parameters,Parameters)).comp G)
  refine ⟨f, P (zeroTubeParam 0), fun p => (portChild_param_read T n v k p).symm, ⟨?_⟩⟩
  exact {
    toContinuousMap := P.comp (Z.toContinuousMap.comp
      ⟨fun q => (q.1, G q.2), continuous_fst.prodMk (G.continuous.comp continuous_snd)⟩)
    map_zero_left := fun p => congrArg P (Z.apply_zero (G p))
    map_one_left := fun p => congrArg P (Z.apply_one (G p)) }

private theorem choose_port_for_end (T : LevelTree) (b : End T) (n : ℕ) :
    ∃ k : Fin (T.kinkCount n (b.val n)), portChild T n (b.val n) k = b.val (n+1) := by
  have hp := b.property n
  change (T.children n (b.val (n+1))).1 = b.val n at hp
  cases h : T.children n (b.val (n+1)) with
  | mk v k =>
    rw [h] at hp
    change v = b.val n at hp
    subst v
    refine ⟨k, ?_⟩
    unfold portChild
    rw [← h, Equiv.symm_apply_apply]

/-- The whole next closed branch tube contracts inside its actual parent
interior. The contraction needs no unary-tail assumption. -/
theorem signedTube_successor_inclusion_nullhomotopic (T : LevelTree) (b : End T) (n : ℕ) :
    ∃ y : interior (signedTube T b n),
      Nonempty ((ContinuousMap.inclusion (signedTube_succ_interior T b n)).Homotopy
        (ContinuousMap.const (signedTube T b (n+1)) y)) := by
  obtain ⟨k,hk⟩ := choose_port_for_end T b n
  obtain ⟨f,y,hf,⟨H⟩⟩ :=
    originalChild_placement_nullhomotopic_into_parentInterior T n (b.val n) k
  let e : Parameters ≃ₜ signedTube T b (n+1) := parentPortCoordinates T (n+1) (b.val (n+1))
  have hin (x : signedTube T b (n+1)) :
      f (e.symm x) = ContinuousMap.inclusion (signedTube_succ_interior T b n) x := by
    apply Subtype.ext
    rw [hf, hk]
    exact congrArg Subtype.val (e.apply_symm_apply x)
  refine ⟨y, ⟨{
    toContinuousMap := H.toContinuousMap.comp
      ⟨fun q => (q.1, e.symm q.2), continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)⟩
    map_zero_left := fun x => (H.apply_zero (e.symm x)).trans (hin x)
    map_one_left := fun x => H.apply_one (e.symm x) }⟩⟩

/-- Every point of the actual nested limit has an address in the original
tree, with the full tubes at every depth. -/
theorem exists_original_branch_address_of_standardEnd (T : LevelTree)
    {a : Parameters} (ha : a ∈ standardEnds T) :
    ∃ b : End T, ∀ n, a ∈ signedTube T b n := by
  have h (n : ℕ) : ∃ v : Vertex T n, a ∈ range (stdPath T n v) :=
    mem_iUnion.mp (mem_iInter.mp ha n)
  choose v hv using h
  have hparent (n : ℕ) : (T.children n (v (n+1))).1 = v n := by
    by_contra hne
    exact disjoint_left.mp (disjoint_stdPath T n hne)
      (interior_subset (std_child_interior T n (v (n+1)) (hv (n+1)))) (hv n)
  exact ⟨⟨v,hparent⟩,hv⟩

/-- A full actual fiber has arbitrarily small saturated neighborhoods whose
whole inclusion contracts in an arbitrary prescribed ambient open set.
Other ends inside the same chosen tube are retained. -/
theorem standardEnd_has_contracting_preimage_neighborhood
    {T : LevelTree} {b : End T} {a : Parameters}
    (ha : ∀ n, a ∈ signedTube T b n)
    {U : Set Parameters} (hU : IsOpen U)
    (hFiber : {x | Quot.mk (componentRel (standardEnds T)) x =
      Quot.mk (componentRel (standardEnds T)) a} ⊆ U) (N : ℕ) :
    ∃ (n : ℕ) (_ : N ≤ n) (V : Set (StandardFrontier T)),
      V = signedFrontierNeighborhood T b (n+1) ∧ IsOpen V ∧
      Quot.mk (componentRel (standardEnds T)) a ∈ V ∧
      ∃ (h : Quot.mk (componentRel (standardEnds T)) ⁻¹' V ⊆ U) (y : U),
        Nonempty ((ContinuousMap.inclusion h).Homotopy
          (ContinuousMap.const (Quot.mk (componentRel (standardEnds T)) ⁻¹' V) y)) := by
  rw [standardEnd_fiber_eq ha] at hFiber
  have hc (n : ℕ) : IsCompact (signedTube T b n) :=
    isCompact_range (continuous_stdPath T n _)
  have hanti : Antitone (signedTube T b) :=
    antitone_nat_of_succ_le fun n => (signedTube_succ_interior T b n).trans interior_subset
  obtain ⟨m,hm⟩ := exists_subset_nhds_of_isCompact' (V := signedTube T b)
    (fun i j => ⟨max i j, hanti (le_max_left _ _), hanti (le_max_right _ _)⟩) hc
    (fun n => (hc n).isClosed) (hU.mem_nhdsSet.mpr hFiber)
  let n := max m N
  have hn : signedTube T b n ⊆ U := (hanti (le_max_left _ _)).trans hm
  let V := signedFrontierNeighborhood T b (n+1)
  have hv : Quot.mk (componentRel (standardEnds T)) ⁻¹' V =
      interior (signedTube T b (n+1)) := preimage_signedFrontierNeighborhood T b (n+1)
  have hvchild : Quot.mk (componentRel (standardEnds T)) ⁻¹' V ⊆ signedTube T b (n+1) :=
    hv.symm ▸ interior_subset
  let j := ContinuousMap.inclusion hvchild
  let i := ContinuousMap.inclusion (interior_subset.trans hn)
  obtain ⟨y, ⟨H⟩⟩ := signedTube_successor_inclusion_nullhomotopic T b n
  refine ⟨n,le_max_right _ _,V,rfl,isOpen_signedFrontierNeighborhood T b (n+1),
    mem_signedFrontierNeighborhood ha (n+1),
    hvchild.trans ((signedTube_succ_interior T b n).trans (interior_subset.trans hn)),
    i y,⟨?_⟩⟩
  exact {
    toContinuousMap := i.comp (H.toContinuousMap.comp
      ⟨fun q => (q.1,j q.2),continuous_fst.prodMk (j.continuous.comp continuous_snd)⟩)
    map_zero_left := fun x => Subtype.ext
      (congrArg (fun z : interior (signedTube T b n) => z.val) (H.apply_zero (j x)))
    map_one_left := fun x => congrArg i (H.apply_one (j x)) }

end Poincare4D.ActualFrontier
