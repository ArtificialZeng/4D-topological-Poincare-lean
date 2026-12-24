import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_70_CompactGuardSpec4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Guard envelopes selected simultaneously before Stage 1. In
particular, no outside puncture center belongs to its own envelope;
this makes the later local-fill classification independent of the
opaque local/parallel kind choice. -/
theorem cdx24P2_exists_selected_compactGuardSpecs
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (Z : Set M) (hZ : IsClosed Z) (hZw : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z) :
    ∃ G : ∀ k : Qv.Q.S.κ, Cdx24P2CompactGuardSpec Qv Z k,
      (∀ k j, cdx24P2PuncCenter (⟨k,j⟩ : SwarmV5.SwarmS1PIdx Qv) ∉ sub24NarrowClosedShellUnion Qv →
        cdx24P2PuncCenter (⟨k,j⟩ : SwarmV5.SwarmS1PIdx Qv) ∉ (G k).B_out) ∧
      (∀ k m, Disjoint (G k).B_out (Set.range (sph m).sphere.core)) ∧
      (∀ k m, m ≠ k → Disjoint (G k).B_out (Set.range (Qv.Q.S.whitney m).core)) ∧
      (∀ k m, Disjoint (G k).B_out (Set.range (Qv.Q.S.outerCollar m).collarMap)) := by
  classical
  let ctr (k : Qv.Q.S.κ) (j : Fin (SwarmV5.swarmS1Choice Qv k).g) : M :=
    cdx24P2PuncCenter ⟨k,j⟩
  let E (k : Qv.Q.S.κ) : Set M := Set.range (ctr k) \ sub24NarrowClosedShellUnion Qv
  have hE (k : Qv.Q.S.κ) : IsClosed (E k) :=
    ((Set.finite_range _).subset (show E k ⊆ Set.range (ctr k) from Set.sdiff_subset)).isClosed
  have hEach (k : Qv.Q.S.κ) :
      ∃ G : Cdx24P2CompactGuardSpec Qv Z k,
        (∀ j, ctr k j ∉ sub24NarrowClosedShellUnion Qv → ctr k j ∉ G.B_out) ∧
        (∀ m, Disjoint G.B_out (Set.range (sph m).sphere.core)) ∧
        (∀ m, m ≠ k → Disjoint G.B_out (Set.range (Qv.Q.S.whitney m).core)) ∧
        (∀ m, Disjoint G.B_out (Set.range (Qv.Q.S.outerCollar m).collarMap)) := by
    have hClear : Disjoint
        (Set.range (Qv.Q.S.whitney k).core ∩ sub24NarrowClosedShellUnion Qv) (Z ∪ E k) := by
      rw [Set.disjoint_left]
      rintro y hy (hz|he)
      · exact Set.disjoint_left.mp (hZw k) hy.1 hz
      · exact he.2 hy.2
    obtain ⟨e,T,V,he,he16,heR,hT,hV,hContact,hCover,hOut,hImg⟩ :=
      cdx24P2_exists_actual_narrowContact_room hEx oc sph k (Z ∪ E k) (hZ.union (hE k)) hClear
    let G : Cdx24P2CompactGuardSpec Qv Z k := {
      e := e
      T := T
      V := V
      he := he
      he16 := he16
      heR := heR
      hT := hT
      hV := hV
      hContact := hContact
      hCover := hCover
      hOutStatic := hOut.mono_right (by
        rintro y (hy|hy)
        · exact Or.inl (Or.inl (Or.inl (Or.inl hy)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl hy)))))
      hOutImg := hImg }
    refine ⟨G,?_,?_,?_,?_⟩
    · intro j hj hx
      exact Set.disjoint_left.mp hOut hx (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨⟨j,rfl⟩,hj⟩)))))
    · intro m
      exact hOut.mono_right (fun _ hx => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m,hx⟩))))
    · intro m hm
      exact hOut.mono_right (fun _ hx => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m,hm⟩,hx⟩)))
    · intro m
      exact hOut.mono_right (fun _ hx => Or.inr (Set.mem_iUnion.mpr ⟨m,hx⟩))
  choose G hCtr hS hW hC using hEach
  exact ⟨G,hCtr,hS,hW,hC⟩

end
#print axioms cdx24P2_exists_selected_compactGuardSpecs
end Poincare4DModern.Core
