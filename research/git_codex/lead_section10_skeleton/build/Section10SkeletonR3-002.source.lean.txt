import Section10SkeletonTargetR3

/-!
R3 small CONDITIONAL adapters only. Original theorem INCOMPLETE.
No geometric node, normalized pass producer, Casson/Whitney geometry,
cancellation, boundary comparison or H6→H7 assembly is proved.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.Section10SkeletonR3
open Section10Skeleton OriginalCountableMorseDecomposition
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

theorem export_boundary_eqR3 {Z : RelTriad U} {Q : Relative23 Z} (C : PresentationExportR3 Q) :
    Q.boundary = C.boundary := C.incidence_eq

theorem characteristic_trace_nonemptyR3 {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} (B : BlueprintR3 E) (i : ℕ)
    (k : Fin (B.raw.Bhandles i).three) : (B.BhandleTrace i k).Nonempty :=
  ⟨_, ⟨(CompactTriadInterface.zeroDisk 3, CompactTriadInterface.zeroDisk 2),rfl⟩⟩

theorem blueprint_selected_tailR3 {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} (B : BlueprintR3 E) (i : ℕ) :
    E.raw.tail (B.raw.tailIndex i) = selectedTailR3 E (B.selectedIndex i) :=
  congrArg E.raw.tail (B.index_eq i)

theorem selected_closed_controlR3 {R : OriginalRealization U}
    (E : Section10SkeletonR2.ImprovedEndsR2 R) (n : ℕ) :
    Section10SkeletonR2.ClosedTailControlR2 R (selectedTailR3 E n) (selectedTailR3 E (n+1)) :=
  E.selected.control n

/-- Valid only AFTER the separately supplied normalization, not for raw T. -/
theorem nonsingular_of_normalizationR3 {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} {B : BlueprintR3 E} {T : RawMiddleR3 B}
    (N : PassNormalizationR3 T) : AugmentedNonsingularTargetR3 T := by
  intro i
  constructor
  · intro v w he
    apply (N.basis i).symm.injective
    funext k
    have hv := N.delta i ((N.basis i).symm v) (N.matching i k)
    have hw := N.delta i ((N.basis i).symm w) (N.matching i k)
    simp only [LinearEquiv.apply_symm_apply, Equiv.symm_apply_apply] at hv hw
    exact hv.symm.trans ((congrFun he (N.matching i k)).trans hw)
  · intro v
    refine ⟨N.basis i (fun k => v (N.matching i k)), ?_⟩
    funext a
    simpa using N.delta i (fun k => v (N.matching i k)) a

/-- Literal imported return theorem on these very chosen source/returned maps. -/
theorem returned_same_trackR3 {R : OriginalRealization U} {S₀ S₁ : Set (W U)}
    {Q : FiniteBranchingPlumbingTower.LevelTree} {J : ThreadingRequestR3 R S₀ S₁ Q}
    (H : ReturnedChartR3 J) (z : ThreadingContract.CompactHandle Q J.radius) :
    (H.returned.chart z).val = J.flow.map
      (H.tube.duration ⟨H.chosen.compactChart z,H.returned.contained (mem_range_self z)⟩)
      (H.chosen.compactChart z).val :=
  ThreadingContract.returned_on_same_track H.returned z

/-- Mandatory action excludes a stationary initial B intersection. -/
theorem action_moves_intersectionR3 {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} {B : BlueprintR3 E} {T : RawMiddleR3 B}
    {N : PassNormalizationR3 T} {J : RequestFamilyR3 T} {H : ReturnedFamilyR3 J}
    {M : PrescribedMotionR3 H} (I : WhitneyActionR3 N H M) (i : ℕ)
    (k : Fin (B.raw.Bhandles i).three) (j : Fin (B.raw.Bhandles i).two) (x : W U)
    (hd : x ∈ T.Bdescending i k) (ha : x ∈ T.Bascending i j) :
    (I.Bmove i).map 1 x ≠ x := by
  intro he
  exact Set.disjoint_left.mp (I.offB i k j) ⟨x,hd,he⟩ ha

theorem H7_to_H8R3 (R : OriginalRealization U) : H7TargetR3 R → H8TargetR3 R := H7_to_H8 R
theorem ownH7_to_ownH8R3 : OwnH7TargetR3 → OwnH8TargetR3 := ownH7_to_ownH8
universe u
theorem ownH8_to_H9R3 : OwnH8TargetR3 → H9TargetR3.{u} := ownH8_to_H9
theorem ownH7_to_H9R3 : OwnH7TargetR3 → H9TargetR3.{u} := ownH7_to_H9
end Poincare4D.Section10SkeletonR3
