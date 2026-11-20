import H345Leaves
import RGCNonVacuity
import R10FModelFrame
import H3SanityR4
import Mathlib.Analysis.Real.Cardinality

/-! Checks for the resolved degeneracies and the concrete R4 operands.
The unary tower witnesses antecedents of placement. A full anchored H2–H5
model would additionally need the placement, returns, and live motion. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H345

open Section10Skeleton OriginalCountableMorseDecomposition
open H2F H2R5 H3 H2R5Port H3.SanityR4
open H1.Handle H1.Handle.H1F
open PlacementContractR3 PlacementContractR4 R4NonVacuity
open FiniteBranchingPlumbingTower

/-- A genuine nonterminal six-stage operand of the Row 8 source theorem. -/
theorem unary_source_operand :
    Nonempty (GeometricTower JointAssociation.unary 5) :=
  nonempty_actualGeometricTower5 _ unary_nonterminal

/-- The native retained atlas on an explicit unary defining geometry. -/
theorem unary_retained_operand :
    Nonempty (RetainedGeometryR4 (ActualStableStage.definingData JointAssociation.unary unary_nonterminal)) :=
  unary_explicit_data_nonempty.1

/-- A terminal vertex in the six retained layers excludes the actual
source-theorem operand, and therefore excludes placement at that request. -/
theorem geometricTower_empty_at_terminal (Q : LevelTree) (d : Fin 6)
    (v : Vertex Q d.val) (h : Q.kinkCount d.val v = 0) :
    IsEmpty (GeometricTower Q 5) :=
  ⟨fun G => (Nat.ne_of_gt (G.nonterminal d v)) h⟩

/-- A concrete raw framed tower, with a wide collar at half the root radius. -/
theorem unary_framed_operand :
    Nonempty (ThreadingContract.FramedTower
      (FiniteBranchingPlumbingTower.Stage JointAssociation.unary 5 × ℝ) JointAssociation.unary) := by
  let radius := FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks JointAssociation.unary)
  have hp : 0 < radius := FiniteKinkPorts.outerRadius_pos _
  exact R10F.nonempty_modelFrame JointAssociation.unary (radius / 2) (by linarith)
    (show radius / 2 < radius by linarith)

/-- The ambient entry itself is inhabited on the concrete standard sphere.
All later geometry must use this same selected realization. -/
theorem sphere_anchored_entry (p : Sphere4) :
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set Sphere4),
      letI := c
      ∃ hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set Sphere4),
        letI := hc
        ∃ (U : Opens ({p}ᶜ : Set Sphere4)) (seed : OriginalRealization U),
          stagesMeetFrontier (anchoredOriginalRealization seed) := by
  obtain ⟨c, hc, U, ⟨seed⟩⟩ :=
    exists_original_countable_morse_decomposition (ContinuousMap.HomotopyEquiv.refl Sphere4) p
  exact ⟨c, hc, U, seed, anchoredOriginalRealization_stagesMeetFrontier seed⟩

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {R : OriginalRealization U}
  {E : Section10SkeletonR2.ImprovedEndsR2 R} {Bc : BlueprintCore E}
  {T : RawMiddleR3 Bc} {N : PassNormalizationR3 T} {J : RequestFamilyR3 T}
  {H : ReturnedFamilyR3 J}

theorem threading_empty_at_terminal {S₀ S₁ : Set (W U)} {Q : LevelTree}
    (ρ : ThreadingRequestR3 R S₀ S₁ Q) (d : Fin 6)
    (v : Vertex Q d.val) (h : Q.kinkCount d.val v = 0) :
    IsEmpty (R10F.H4R4.Threaded ρ) :=
  ⟨fun T => (geometricTower_empty_at_terminal Q d v h).false T.input.geometric⟩

/-- The legacy predicate can be selected independently of an actual action. -/
def falseWhitney (R : OriginalRealization U) : RemainingGeometryR3 R where
  protected_exchanges := fun _ => False
  blueprint := fun _ _ => False
  towers := fun _ _ _ => False
  passes := fun _ _ _ _ => False
  whitney_formula := fun _ _ _ _ _ _ => False
  exchange_geometry := fun _ _ _ _ _ _ _ _ _ => False

theorem falseWhitney_refutes_legacy (N : PassNormalizationR3 T) (H : ReturnedFamilyR3 J) :
    ¬ H5TargetR3 R (falseWhitney R) N H := by
  rintro ⟨_motion, h, _action⟩
  exact h

/-- Nonempty plus and minus carriers already suffice to separate the support
formulas as set-theoretic implications. This checks the inference at H5/H6. -/
theorem broad_support_insufficient :
    ∃ (S Kplus Kminus Casson : Set (Fin 3)), Kplus.Nonempty ∧ Kminus.Nonempty ∧
      S ⊆ Kplus ∪ Kminus ∪ Casson ∧ ¬ S ⊆ Kplus := by
  refine ⟨{1}, {0}, {1}, {2}, ⟨0, rfl⟩, ⟨1, rfl⟩, ?_, ?_⟩
  · exact (subset_union_right : ({1} : Set (Fin 3)) ⊆ {0} ∪ {1}).trans subset_union_left
  · intro h
    have he : (1 : Fin 3) = 0 := h (by simp)
    omega

/-- An H2 frame with every carved away slab footprint empty cannot enter
the middle contract. This is the nonempty branch of the frozen A2 check. -/
theorem h2Read_away_footprint {seed : OriginalRealization U}
    {O : AnchoredOutput seed} {labels : Diagram106Labels} (C : H2Read O labels) :
    ∃ i, ((C.frame.carving.Yslabs i).away.carrier \ C.frame.windows.Y i).Nonempty :=
  C.checked.a2.1

section FlowChecks
variable {O : H1.H1Output R} {B : BlueprintR21 O}

theorem criticalSet_countable (B : BlueprintR21 O) : (criticalSet B).Countable := by
  unfold criticalSet
  apply countable_iUnion
  intro i
  exact ((((finite_range _).union (finite_range _)).image _).union
    (((finite_range _).union (finite_range _)).image _)).countable

/-- There are always noncritical points of the actual W. The handle centres
form a countable set, whereas a cap point has an entire interval of times. -/
theorem actual_noncritical_point (B : BlueprintR21 O) : ∃ w, w ∉ criticalSet B := by
  obtain ⟨x, hx⟩ := R.cap_nonempty
  let f : unitInterval → W U := fun t => ⟨(x, t), Or.inr hx⟩
  have hf : Function.Injective f := fun t s h => congrArg (fun w : W U => w.val.2) h
  have hu : Uncountable unitInterval := Cardinal.aleph0_lt_mk_iff.mp (by
    change Cardinal.aleph0 < Cardinal.mk (Set.Icc (0 : ℝ) 1)
    rw [Cardinal.mk_Icc_real zero_lt_one]
    exact Cardinal.aleph0_lt_continuum)
  by_contra! h
  exact @not_countable_univ unitInterval hu
    (((criticalSet_countable B).preimage hf).mono (fun t _ => h (f t)))

theorem zero_flow_refuted (F : FlowExportR3 B) :
    F.flow ≠ H3.Sanity.zeroFlow R :=
  H3.Sanity.zeroFlow_not_export F (actual_noncritical_point B)

end FlowChecks

section Compare
variable {O : H1.H1Output R} {B : BlueprintR21 O}

theorem no_zero_comparison_with_three (J : JointDraft B) (h : JointChecks J)
    (σ : H3.Handle B.core) (hσ : σ.is3 1) (hz : J.compare3 = 0) :
    ¬ CharacteristicCompareLeaf J h := by
  intro hc
  exact compare3_ne_zero_of_three hc σ hσ hz

theorem no_zero_comparison_with_two (J : JointDraft B) (h : JointChecks J)
    (σ : H3.Handle B.core) (hσ : ¬ σ.is3 1) (hz : J.compare2 = 0) :
    ¬ CharacteristicCompareLeaf J h := by
  intro hc
  exact compare2_ne_zero_of_two hc σ hσ hz

theorem identity_incidence_two_parities :
    identityIncR4 (Sum.inr 0) (Sum.inl 0) = 1 ∧
      identityIncR4 (Sum.inl 1) (Sum.inr 1) = 1 :=
  ⟨even_identity_signR4, odd_identity_signR4⟩

end Compare

section ActualMotion
variable {O : H1.H1Output R} {B : BlueprintR21 O} {F : FlowExportR3 B}
  {Pk : PackageR3 B F} {Ho : H4ReadR4 Pk}

theorem h4_refutes_terminal_plus (i : ℕ) (j : Fin (Pk.T.Bconstructed i).count)
    (d : Fin 6) (v : Vertex ((Pk.T.Bconstructed i).tree j) d.val)
    (h : ((Pk.T.Bconstructed i).tree j).kinkCount d.val v = 0) :
    ¬ H4LeafR4 Pk := by
  rintro ⟨H⟩
  exact (threading_empty_at_terminal (Pk.J.Brequest i j) d v h).false (H.plus i j).threaded

theorem casson_fixed_outside_plus (I : H5ReadR4 Pk Ho) (h : LiveWholeMotionLeaf I)
    (i : ℕ) (t : unitInterval) (x : W U)
    (hx : x ∉ ⋃ j, (Ho.returns.Bchosen i j).tube.box.target) :
    (Pk.a.bsys i).casson.map t x = x := by
  rw [← I.b.half_casson]
  exact wholeMotion_fixed_outside I h i (firstHalf t) x hx

theorem casson_motion_refutes_port_support (I : H5ReadR4 Pk Ho)
    (i : ℕ) (t : unitInterval) (x : W U)
    (hx : x ∉ ⋃ j, (Ho.returns.Bchosen i j).tube.box.target)
    (hmoved : (Pk.a.bsys i).casson.map t x ≠ x) :
    ¬ LiveWholeMotionLeaf I := fun h => hmoved (casson_fixed_outside_plus I h i t x hx)

/-- INIT leaves no B-plus tube at zero. The live port therefore forces
the Casson half at zero to be stationary on the whole ambient W. -/
theorem initial_casson_stationary (I : H5ReadR4 Pk Ho) (h : LiveWholeMotionLeaf I)
    (G : CellularExportR4 B.core) (t : unitInterval) (x : W U) :
    (Pk.a.bsys 0).casson.map t x = x := by
  apply casson_fixed_outside_plus I h 0 t x
  intro hx
  obtain ⟨j, _⟩ := mem_iUnion.mp hx
  exact no_B0_towerR4 G Pk.a j

end ActualMotion
end Poincare4D.H345
