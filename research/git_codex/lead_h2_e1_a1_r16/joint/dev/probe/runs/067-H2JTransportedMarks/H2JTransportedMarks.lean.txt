import H2JMarkedWall

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L A2X A2XFit B2S NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem wall_in_footprint {O : AnchoredOutput seed} {w : Windows O} {i : ℕ}
    (D : FittedPatches w i) {B : Set (P ⊕ U)} (hB : IsCompact B)
    {m : P ⊕ U} (hm : m ∈ B) {t : ℝ} (ht : t ∈ Icc 0 (D.depth:ℝ)) :
    wallPoint U m t ∈ (D.triad B hB).carrier := by
  let a := projIcc (0:ℝ) 2 (by norm_num) t
  have hta : (a:ℝ) = t := by
    have ht₂ : t ∈ Icc (0:ℝ) 2 := ⟨ht.1,ht.2.trans D.depth.property.2⟩
    exact congrArg Subtype.val (projIcc_of_mem _ ht₂)
  refine ⟨(m,a),⟨hm,?_⟩,rfl⟩
  change 0 ≤ (a:ℝ) ∧ (a:ℝ) ≤ (D.depth:ℝ)
  rwa [hta]

/-- On actual Q⁺ the inherited mark readings remain inconsistent after
any slab-fixed correction. On the exposed wall the motion is the identity,
so the prescribed height still has unequal one-sided derivatives. -/
theorem no_transported_Q_prescription {O : AnchoredOutput seed} {B X : ℕ → RelTriad U} {i : ℕ}
    (M : SlabPreservingMotion O B X i) (Q : RelTriad U)
    (hupper : ∀ x ∈ (canonicalQ O i).upper, M.finish x ∈ Q.upper)
    (hside : ∀ x : (canonicalQ O i).side, ∃ h : M.finish x.val ∈ Q.side,
      ((Q.side_chart ⟨M.finish x.val,h⟩).2:ℝ) = (((canonicalQ O i).side_chart x).2:ℝ)) :
    IsEmpty (BoundaryData Q) := by
  let D := canonicalFit O i
  let r := (D.depth : ℝ)
  have hr : 0 < r := D.depth_pos
  have hm := Nat.zero_lt_of_lt ((canonical_selection O).1.2.2.1 i).1
  let hfm := ((canonical_selection O).1.2.2.1 i).1.le
  let BB := D.qAway ∪ D.qToward
  have hBB : IsCompact BB := D.qAway_compact.union D.qToward_compact
  obtain ⟨p,hp⟩ := upperPatch_frontier D hm hBB
    (D.qAway_interior.mono (interior_mono subset_union_left))
    (union_subset D.qAway_side D.qToward_side)
    (union_subset (subset_union_right.trans subset_union_left) subset_union_right)
  have hpBB : p ∈ BB := hBB.isClosed.frontier_subset hp
  have hfix (t : ℝ) (ht : t ∈ Icc 0 r) : M.finish (wallPoint U p t) = wallPoint U p t := by
    apply M.on_slabs 1 _
    apply Or.inr
    rcases hpBB with h | h
    · exact Or.inl (wall_in_footprint D D.qAway_compact h ht)
    · exact Or.inr (wall_in_footprint D D.qToward_compact h ht)
  have hsRead := exposed_wall_prescription (D.Qplus hfm).compact hBB hr (Q_exposed D hfm) hp
  refine ⟨fun R => ?_⟩
  have hk : -(1/(r/3)) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero (by positivity))
  apply wall_splice_not_smooth p (a := r/6) (b := r/3) (c := r/2) (by linarith) (by linarith)
    (by linarith) (by linarith [D.depth.property.2]) hk _ _ R.smooth
  · intro t ht
    have h := hupper _ (hsRead.1 t ht)
    rw [hfix t ⟨by linarith [ht.1],by linarith [ht.2]⟩] at h
    exact R.upper _ h
  · intro t ht
    obtain ⟨hh,hval⟩ := hsRead.2 t ht
    have hss : wallPoint U p t ∈ (canonicalQ O i).side := hh
    obtain ⟨hsM,hRead⟩ := hside ⟨_,hss⟩
    have he : M.finish (wallPoint U p t) = wallPoint U p t :=
      hfix t ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have h := (R.side ⟨_,hsM⟩).trans (hRead.trans hval)
    exact he ▸ h

/-- Keeping the inherited Q readings at any index makes the actual
T3 producer empty, even when other marked carriers are changed. -/
theorem no_jointMarkSupply_with_inherited_Q {O : AnchoredOutput seed} {B X : ℕ → RelTriad U}
    (J : JointCorrection O B X) (i : ℕ)
    (hupper : ∀ x ∈ (canonicalQ O i).upper, (J.motion i).finish x ∈ (J.Q i).upper)
    (hside : ∀ x : (canonicalQ O i).side, ∃ h : (J.motion i).finish x.val ∈ (J.Q i).side,
      (((J.Q i).side_chart ⟨(J.motion i).finish x.val,h⟩).2:ℝ) = (((canonicalQ O i).side_chart x).2:ℝ)) :
    IsEmpty (JointMarkSupply J) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨I,_,_⟩ := (S.Q i).rounded
  exact (no_transported_Q_prescription (J.motion i) (J.Q i) hupper hside).false I.boundaryData

end Poincare4D.H2J
