import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_38_ProtectedActualLeafBridge4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M]

theorem cdx24_torus_seam_retained_preimage
    [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {q : BoundaryS1 × BoundaryS1} (hq : q ∈ torusPuncturedBdry) (v : ClosedD2) :
    ∃ p : StandardHandle, p.2 = v ∧
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖) ∧
      (S1.t l).torusMap j (torusThickMap q.1.1 q.2.1 v.1) =
        (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) := by
  let z : BoundaryS1 := ((S1.t l).seamParam j).symm ⟨q, hq⟩
  let p_att : attachingRegion := ⟨(boundaryS1ToD2 z, v), z.2⟩
  have hglue := (S1.t l).hseam_glue j p_att
  have hqz : ((S1.t l).seamParam j z).1 = q := congrArg Subtype.val (((S1.t l).seamParam j).apply_symm_apply ⟨q, hq⟩)
  have hu_eq : ‖(S1.C l).u j + (S1.δ l).1 j • z.1‖ ≤ 1 := by
    have := norm_add_le ((S1.C l).u j) ((S1.δ l).1 j • z.1)
    rw [norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le, norm_eq_one_of_boundaryS1 z, mul_one] at this
    linarith [(S1.C l).size_in (S1.δ l) j]
  let p : StandardHandle := (⟨(S1.C l).u j + (S1.δ l).1 j • z.1, mem_closedBall_zero_iff.mpr hu_eq⟩, v)
  have hp_ret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖ := fun m => by
    by_cases hmj : m = j
    · subst hmj; change (S1.δ l).1 m ≤ ‖((S1.C l).u m + (S1.δ l).1 m • z.1) - (S1.C l).u m‖
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) m).le,
        norm_eq_one_of_boundaryS1 z, mul_one]
    · have hgap := (S1.C l).size_gap (S1.δ l) hmj
      have htri := norm_sub_norm_le ((S1.C l).u m - (S1.C l).u j) ((S1.δ l).1 j • z.1)
      rw [show ((S1.C l).u m - (S1.C l).u j) - (S1.δ l).1 j • z.1 = (S1.C l).u m - p.1.1 by dsimp only [p]; abel,
        norm_sub_rev ((S1.C l).u m) p.1.1, norm_smul,
        Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le, norm_eq_one_of_boundaryS1 z, mul_one] at htri
      linarith
  have heq_tor : (S1.t l).torusMap j (torusThickMap q.1.1 q.2.1 v.1) = (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) := by
    have h1 : torusThickMap q.1.1 q.2.1 v.1 =
        torusThickMap ((S1.t l).seamParam j z).1.1.1 ((S1.t l).seamParam j z).1.2.1 v.1 := by rw [hqz]
    rw [h1]
    exact hglue.symm
  exact ⟨p, rfl, hp_ret, heq_tor⟩

end

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Any actual parallel torus contact with a local normal face, including the
seam itself, forces its normal parameter to be a unit vector. -/
theorem cdx24_localFace_parContact_normalBoundary
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (kp : R2BKeptBaseProbe Qv hLift)
    (hProbe : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) kp.Z_kept)
    (l : Qv.Q.S.κ) (i : Fin (S1.C l).g) (hn : ¬ S1.isParTorus l i)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hp : S1.isParTorus k j)
    (θ φ : BoundaryS1) (v : ClosedD2)
    (hQ : (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2)
    (hit : (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈ cdx24LocalNormalFace S1 l i) :
    ‖(v : Euc 2)‖ = 1 := by
  rcases lt_or_eq_of_le hQ with hlt | he
  · exact cdx24_localBall_contact_parallel_strictAngle_normalBoundary S1 l i hn k j hp θ φ v hlt
      (cdx24_normalFace_sub_closedBall S1 l i hit)
  · obtain ⟨p, hv, hret, heq⟩ := cdx24_torus_seam_retained_preimage Qv hLift S1 k j
      (q := (θ,φ)) (show (θ,φ) ∈ torusPuncturedBdry from he.symm) v
    rw [heq] at hit
    rw [← hv]
    exact cdx24_localFace_retContact_normalBoundary S1 kp hProbe l i hn k p hret hit

/-- On each side of every remaining collision, the normal coordinate has unit
norm. Only these paired normal faces (and the low-angle parallel sector) remain. -/
def Cdx24DoubleFaceClear (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Prop :=
  (∀ l i, ¬ S1.isParTorus l i →
    ∀ k (p : StandardHandle),
      (∀ j, (S1.δ k).1 j ≤ ‖(p.1 : Euc 2) - (S1.C k).u j‖) →
      ‖(p.2 : Euc 2)‖ = 1 →
      (S1.B.base k).F (S1.ρ k) (handleToEuc4 p) ∉ cdx24LocalNormalFace S1 l i) ∧
  (∀ l i k j, ¬ S1.isParTorus l i → S1.isParTorus k j →
    ∀ (θ φ : BoundaryS1) (v : ClosedD2),
      (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ (7 / 16 : ℝ) ^ 2 →
      ‖(v : Euc 2)‖ = 1 →
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ cdx24LocalNormalFace S1 l i)

theorem cdx24_lowAngleFaceClear_iff_doubleFaceClear
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (kp : R2BKeptBaseProbe Qv hLift)
    (hProbe : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) kp.Z_kept) :
    Cdx24LowAngleFaceClear S1 ↔ Cdx24DoubleFaceClear S1 := by
  constructor
  · intro h
    refine ⟨?_, fun l i k j hn hp θ φ v hlo hhi _ => h.2.2 l i k j hn hp θ φ v hlo hhi⟩
    intro l i hn k p hret hv hit
    have hr : (S1.B.base k).F (S1.ρ k) (handleToEuc4 p) ∈ S1.B.swarmRetainedBase S1.ρ k :=
      ⟨_, ⟨p, hret, rfl⟩, rfl⟩
    by_cases hk : k = l
    · subst k
      exact Set.disjoint_left.mp (h.1 l i hn) hit hr
    · exact Set.disjoint_left.mp (h.2.1 l i k hn hk) hit hr
  · intro h
    have hR (l : Qv.Q.S.κ) (i : Fin (S1.C l).g) (hn : ¬ S1.isParTorus l i)
        (k : Qv.Q.S.κ) : Disjoint (cdx24LocalNormalFace S1 l i) (S1.B.swarmRetainedBase S1.ρ k) := by
      rw [Set.disjoint_left]
      rintro y hy ⟨_, ⟨p, hret, rfl⟩, rfl⟩
      exact h.1 l i hn k p hret
        (cdx24_localFace_retContact_normalBoundary S1 kp hProbe l i hn k p hret hy) hy
    refine ⟨fun l i hn => hR l i hn l, fun l i k hn _ => hR l i hn k, ?_⟩
    intro l i k j hn hp θ φ v hlo hhi hit
    exact h.2 l i k j hn hp θ φ v hlo hhi
      (cdx24_localFace_parContact_normalBoundary S1 kp hProbe l i hn k j hp θ φ v hlo hit) hit

end

/-- The globally quantified repair is now a double-normal-boundary condition. -/
def Cdx24Stage1DoubleFaceForce : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∃ Z : Set M, IsClosed Z ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z) ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z) ∧
      ∀ (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
        (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3 ε Z S1 → Cdx24DoubleFaceClear S1

theorem cdx24_stage1LowAngleForce_iff_doubleFaceForce :
    Cdx24Stage1LowAngleFaceForce ↔ Cdx24Stage1DoubleFaceForce := by
  constructor
  · intro h η_fill M _ _ _ _ r K ι P Qv hLift hFull
    obtain ⟨Z, hc, hw, hcol, hf⟩ := h η_fill Qv hLift hFull
    obtain ⟨kp⟩ := r2b_exists_keptBaseProbe Qv hLift
    refine ⟨Z ∪ kp.Z_kept, hc.union kp.hClosed, fun k => (hw k).union_right (kp.hDisj_whitney k),
      fun k => (hcol k).union_right (kp.hDisj_collar k), ?_⟩
    intro ε S1 hClear
    have hProbe := fun l => (hClear.1.2.2.2.2.1 l).mono_right (Set.subset_union_right : kp.Z_kept ⊆ Z ∪ kp.Z_kept)
    exact (cdx24_lowAngleFaceClear_iff_doubleFaceClear S1 kp hProbe).1
      (hf ε S1 (v0Stage1ClearV3_mono_Z Set.subset_union_left hClear))
  · intro h η_fill M _ _ _ _ r K ι P Qv hLift hFull
    obtain ⟨Z, hc, hw, hcol, hf⟩ := h η_fill Qv hLift hFull
    obtain ⟨kp⟩ := r2b_exists_keptBaseProbe Qv hLift
    refine ⟨Z ∪ kp.Z_kept, hc.union kp.hClosed, fun k => (hw k).union_right (kp.hDisj_whitney k),
      fun k => (hcol k).union_right (kp.hDisj_collar k), ?_⟩
    intro ε S1 hClear
    have hProbe := fun l => (hClear.1.2.2.2.2.1 l).mono_right (Set.subset_union_right : kp.Z_kept ⊆ Z ∪ kp.Z_kept)
    exact (cdx24_lowAngleFaceClear_iff_doubleFaceClear S1 kp hProbe).2
      (hf ε S1 (v0Stage1ClearV3_mono_Z Set.subset_union_left hClear))

#print axioms cdx24_torus_seam_retained_preimage
#print axioms cdx24_localFace_parContact_normalBoundary
#print axioms cdx24_lowAngleFaceClear_iff_doubleFaceClear
#print axioms cdx24_stage1LowAngleForce_iff_doubleFaceForce
end Poincare4DModern.Core
