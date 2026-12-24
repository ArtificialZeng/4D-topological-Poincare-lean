import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_39_PreSphereTailProtection4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}

/-- The seam of every actual torus, including a parallel torus, belongs
to the entire closed puncture ball. This is the needed stronger fact
when a contraction sphere is allowed to intersect its own retained base. -/
theorem cdx24P2_torus_seam_in_closedPuncture
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    {q : BoundaryS1 × BoundaryS1} (hq : q ∈ torusPuncturedBdry) (v : ClosedD2) :
    (S1.t k).torusMap j (torusThickMap q.1.1 q.2.1 v.1) ∈ s24cPunctureClosedBall S1 k j := by
  let z : BoundaryS1 := ((S1.t k).seamParam j).symm ⟨q,hq⟩
  let p_att : attachingRegion := ⟨(boundaryS1ToD2 z,v),z.2⟩
  have hglue := (S1.t k).hseam_glue j p_att
  have hqz : ((S1.t k).seamParam j z).1 = q :=
    congrArg Subtype.val (((S1.t k).seamParam j).apply_symm_apply ⟨q,hq⟩)
  have hu : ‖(S1.C k).u j + (S1.δ k).1 j • z.1‖ ≤ 1 := by
    have h := norm_add_le ((S1.C k).u j) ((S1.δ k).1 j • z.1)
    rw [norm_smul,Real.norm_of_nonneg ((S1.C k).size_pos (S1.δ k) j).le,
      norm_eq_one_of_boundaryS1 z,mul_one] at h
    linarith [(S1.C k).size_in (S1.δ k) j]
  let p : StandardHandle :=
    (⟨(S1.C k).u j + (S1.δ k).1 j • z.1,mem_closedBall_zero_iff.mpr hu⟩,v)
  have hp : ‖(p.1 : Euc 2) - (S1.C k).u j‖ ≤ (S1.δ k).1 j := by
    change ‖((S1.C k).u j + (S1.δ k).1 j • z.1) - (S1.C k).u j‖ ≤ _
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ((S1.C k).size_pos (S1.δ k) j).le,
      norm_eq_one_of_boundaryS1 z,mul_one]
  have ht : (S1.t k).torusMap j (torusThickMap q.1.1 q.2.1 v.1) =
      (S1.B.base k).F (S1.ρ k) (handleToEuc4 p) := by
    have h1 : torusThickMap q.1.1 q.2.1 v.1 =
        torusThickMap ((S1.t k).seamParam j z).1.1.1
          ((S1.t k).seamParam j z).1.2.1 v.1 := by rw [hqz]
    rw [h1]
    exact hglue.symm
  exact ⟨handleToEuc4 p,⟨p,hp,rfl⟩,ht.symm⟩

/-- Uniform positive angular margins for actual contraction-sphere
contacts, simultaneously over all sphere cores at each actual torus.
In particular neither the attaching seam nor the far parallel-torus
sector has to be modified to clear these remaining contacts. -/
theorem cdx24P2_preSphere_contact_angular_margins
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z S1)
    (hBall : ∀ k j m, Disjoint (s24cPunctureClosedBall S1 k j) (Set.range (sph m).sphere.core))
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (θ φ : BoundaryS1) (v : ClosedD2), (θ,φ) ∈ torusPunctured2D →
        (∃ m, (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈ Set.range (sph m).sphere.core) →
        1 / 16 + δ < cdx24P2AngularEnergy (θ,φ) ∧
          cdx24P2AngularEnergy (θ,φ) < (5 / 16 : ℝ)^2 - δ := by
  let S : Set M := ⋃ m, Set.range (sph m).sphere.core
  have hS : IsClosed S := sub24Prot_preSphereCoreUnion_isClosed Qv hLift hFull oc sph
  let A := cdx24P2ContactSpectrum S1 k j S
  have hAc : IsCompact A := cdx24P2_contactSpectrum_compact S1 k j hS
  have hRange : ∀ a ∈ A, (1 / 16 : ℝ) < a ∧ a < (5 / 16 : ℝ)^2 := by
    rintro _ ⟨q,v,hq,hS',rfl⟩
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hS'
    have hz : torusThickMap q.1.1 q.2.1 v.1 ∈ modelPuncturedTorus4D :=
      ⟨(q,v),⟨hq,Set.mem_univ _⟩,rfl⟩
    have hp : S1.isParTorus k j := by
      by_contra hn
      exact Set.disjoint_left.mp (hBall k j m)
        (cdx24_localFill_torus_sub_closedBall S1 k j hn ⟨_,hz,rfl⟩) hm
    have hgs : Disjoint (Set.range (sph m).sphere.core) (sub24NarrowClosedShellUnion Qv) := by
      rw [Set.disjoint_left]
      rintro y hy hg
      obtain ⟨l,u,hu,rfl⟩ := Set.mem_iUnion.mp hg
      exact Set.disjoint_left.mp ((sph m).clear_parTorusShell l) hy ⟨u,hu.1,rfl⟩
    have hn := cdx24P2_narrowShell_parContact_neck516 S1
      hClear.1.1.2.2.1 hClear.1.2.2.1 hgs k j hp hz hm
    refine ⟨lt_of_le_of_ne hq (fun he => ?_), ((cdx24P2_neck516_iff_angular q.1 q.2 v).1 hn).2⟩
    exact Set.disjoint_left.mp (hBall k j m) (cdx24P2_torus_seam_in_closedPuncture S1 k j he.symm v) hm
  let margin (a : ℝ) := min (a - 1 / 16) ((5 / 16 : ℝ)^2 - a)
  have hm : Continuous margin := (continuous_id.sub continuous_const).min (continuous_const.sub continuous_id)
  have hmpos (a : ℝ) (ha : a ∈ A) : 0 < margin a :=
    lt_min (sub_pos.mpr (hRange a ha).1) (sub_pos.mpr (hRange a ha).2)
  obtain ⟨δ,hδ,hB⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ A, δ < margin a := by
    by_cases hNe : A.Nonempty
    · obtain ⟨a,ha,hmin⟩ := hAc.exists_isMinOn hNe hm.continuousOn
      exact ⟨margin a / 2,half_pos (hmpos a ha),
        fun b hb => (half_lt_self (hmpos a ha)).trans_le (hmin hb)⟩
    · exact ⟨1,one_pos,fun a ha => (hNe ⟨a,ha⟩).elim⟩
  refine ⟨δ,hδ,fun θ φ v hq ⟨m,hm'⟩ => ?_⟩
  have ha : cdx24P2AngularEnergy (θ,φ) ∈ A :=
    ⟨(θ,φ),v,hq,Set.mem_iUnion.mpr ⟨m,hm'⟩,rfl⟩
  have hd := hB _ ha
  exact ⟨by linarith [hd.trans_le (min_le_left _ _)],
    by linarith [hd.trans_le (min_le_right _ _)]⟩

end
#print axioms cdx24P2_torus_seam_in_closedPuncture
#print axioms cdx24P2_preSphere_contact_angular_margins
end Poincare4DModern.Core
