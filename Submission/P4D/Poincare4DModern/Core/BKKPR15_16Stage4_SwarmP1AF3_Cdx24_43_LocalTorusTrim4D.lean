import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_42_RadialTrim4D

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
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Euclidean product coordinates for the exact closed local ball. -/
lemma cdx24_closedLocalBall_eq_prod_image
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    (fun p : Euc 2 × Euc 2 => (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 p)) ''
      (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ Metric.closedBall (0 : Euc 2) 1) =
      s24cPunctureClosedBall S1 l j := by
  ext y
  constructor
  · rintro ⟨⟨u,v⟩, ⟨hu,hv⟩,rfl⟩
    have hu' : ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j := by
      simpa [Metric.mem_closedBall,dist_eq_norm] using hu
    have h1 : ‖u‖ ≤ 1 := by
      have ht := norm_add_le (u - (S1.C l).u j) ((S1.C l).u j)
      rw [sub_add_cancel] at ht
      linarith [(S1.C l).size_in (S1.δ l) j]
    let p : StandardHandle := (⟨u,mem_closedBall_zero_iff.mpr h1⟩,⟨v,hv⟩)
    exact ⟨handleToEuc4 p,⟨p,hu',rfl⟩,rfl⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨(p.1.1,p.2.1),⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hp),p.2.2⟩,rfl⟩

/-- The part of the Stage-1 body that may not touch a trimmed local ball:
foreign Stage-1 thickenings, distinct own tori, and the own retained base
away from the actual seam torus. -/
def cdx24LocalTrimBlockers
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) : Set M :=
  (⋃ k : {k : Qv.Q.S.κ // k ≠ l}, (S1.T k.1).stage.toThickened.thickening) ∪
    (⋃ i : {i : Fin (S1.C l).g // i ≠ j}, (S1.t l).torusMap i.1 '' modelPuncturedTorus4D) ∪
    (S1.B.swarmRetainedBase S1.ρ l \ (S1.t l).torusMap j '' modelPuncturedTorus4D)

lemma cdx24_ownTor_disj_localTrimBlockers
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) (cdx24LocalTrimBlockers S1 l j) := by
  refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
  · refine disjoint_iUnion_right.mpr fun k => (S1.stage1_pw k.2.symm).mono_left ?_
    intro y hy
    change y ∈ (S1.T l).stage.toThickened.thickening
    rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j,hy⟩)
  · exact disjoint_iUnion_right.mpr fun i => (S1.t l).htor_pw i.2.symm
  · exact disjoint_sdiff_right

/-- The literal native open-product disjointness and seam identities already
exclude every contact with the blockers in the strict normal coordinate. -/
lemma cdx24_localTrim_contact_normalBoundary
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hn : ¬ S1.isParTorus l j)
    (p : StandardHandle)
    (hp : ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j)
    (hc : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∈ cdx24LocalTrimBlockers S1 l j) :
    ‖(p.2 : Euc 2)‖ = 1 := by
  rcases lt_or_eq_of_le hp with hlt | heq
  · by_contra hne
    have hv : (p.2 : Euc 2) ∈ OpenD2 :=
      mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.2.2) hne)
    have hO : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∈ cdx24LocalOpenBall S1 l j :=
      ⟨_,⟨p,⟨hlt,hv⟩,rfl⟩,rfl⟩
    rcases hc with (hforeign | hother) | hret
    · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hforeign
      have hf := S1.localFill_disj_foreign_stage1 l k.1 k.2.symm j
      cases hkind : S1.kind l j with
      | parallelTorus => exact False.elim (hn (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hkind]))
      | localFill =>
        rw [hkind] at hf
        exact Set.disjoint_left.mp hf hO ((S1.stage1_thickening_eq k.1) ▸ hk)
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hother
      have hne' : (⟨l,j⟩ : Σ m : Qv.Q.S.κ, Fin (S1.C m).g) ≠ ⟨l,i.1⟩ := by
        intro he; exact i.2 (eq_of_heq (Sigma.mk.inj_iff.mp he).2).symm
      exact Set.disjoint_left.mp (cdx24_localOpen_disj_retTor S1 l j hn l i.1 hne') hO (Or.inr hi)
    · cases hkind : S1.kind l j with
      | parallelTorus => exact False.elim (hn (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hkind]))
      | localFill _ _ _ hr _ _ _ _ => exact Set.disjoint_left.mp hr hO hret.1
  · have ht : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∈
        (S1.t l).torusMap j '' modelPuncturedTorus4D := by
      have hs : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∈
          (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j}) :=
        ⟨_,⟨p,heq,rfl⟩,rfl⟩
      rw [← (S1.t l).hbase_inter_torus j] at hs
      exact hs.2
    exact False.elim (Set.disjoint_left.mp (cdx24_ownTor_disj_localTrimBlockers S1 l j) ht hc)

/-- For an arbitrary legal Stage-1 handoff, one can trim the local ball
radially, keeping the entire actual torus (and hence the entire seam),
so that it is disjoint from foreign Stage-1 bodies and other own tori
and touches the own retained base only at the exact seam.

This is a compact radial trim, not a smooth chart or a new Step-C driver. -/
theorem cdx24_exists_trimmedLocalBall
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hn : ¬ S1.isParTorus l j) :
    ∃ B : Set M, IsCompact B ∧
      (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ B ∧
      B ⊆ s24cPunctureClosedBall S1 l j ∧
      Disjoint B (cdx24LocalTrimBlockers S1 l j) := by
  let F : Euc 2 × Euc 2 → M := fun p => (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 p)
  let D : Set (Euc 2) := Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j)
  let R : Set (Euc 2 × Euc 2) := D ×ˢ Metric.closedBall (0 : Euc 2) 1
  let V : Set M := (S1.t l).torusMap j '' modelPuncturedTorus4D
  let T : Set (Euc 2 × Euc 2) := R ∩ F ⁻¹' V
  let C : Set (Euc 2 × Euc 2) := F ⁻¹' (cdx24LocalTrimBlockers S1 l j)
  have hF : Continuous F := (s24c_baseF_continuous S1 l).comp euc2ProdToEuc4CLM.continuous
  have hR : F '' R = s24cPunctureClosedBall S1 l j := cdx24_closedLocalBall_eq_prod_image S1 l j
  have hV : IsCompact V := SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
    (((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j))
  have hVT : V ⊆ F '' R := hR ▸ cdx24_localFill_torus_sub_closedBall S1 l j hn
  have hTc : IsCompact T :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right (hV.isClosed.preimage hF)
  have hTne : T.Nonempty := by
    let u := (S1.C l).u j + (S1.δ l).1 j • torusBaseE0
    have hu : ‖u - (S1.C l).u j‖ = (S1.δ l).1 j := by
      simp [u,norm_smul,norm_torusBaseE0,abs_of_pos ((S1.C l).size_pos (S1.δ l) j)]
    have hu1 : ‖u‖ ≤ 1 := by
      have hh := norm_add_le ((S1.C l).u j) ((S1.δ l).1 j • torusBaseE0)
      rw [norm_smul,Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le,norm_torusBaseE0,mul_one] at hh
      linarith [(S1.C l).size_in (S1.δ l) j]
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩,⟨0,mem_closedBall_self zero_le_one⟩)
    have hseam : F (u,0) ∈
        (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j}) :=
      ⟨handleToEuc4 p,⟨p,hu,rfl⟩,rfl⟩
    rw [← (S1.t l).hbase_inter_torus j] at hseam
    exact ⟨(u,0),⟨⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm,hu]),mem_closedBall_self zero_le_one⟩,hseam.2⟩⟩
  have hTC : Disjoint T C := by
    rw [Set.disjoint_left]; intro p hp hc
    exact Set.disjoint_left.mp (cdx24_ownTor_disj_localTrimBlockers S1 l j) hp.2 hc
  have hcont : R ∩ C ⊆ {p | ‖p.2‖ = 1} := by
    rintro ⟨u,v⟩ ⟨⟨hu,hv⟩,hc⟩
    have hu' : ‖u - (S1.C l).u j‖ ≤ (S1.δ l).1 j := by
      simpa [D,Metric.mem_closedBall,dist_eq_norm] using hu
    have h1 : ‖u‖ ≤ 1 := by
      have ht := norm_add_le (u - (S1.C l).u j) ((S1.C l).u j)
      rw [sub_add_cancel] at ht
      linarith [(S1.C l).size_in (S1.δ l) j]
    let p : StandardHandle := (⟨u,mem_closedBall_zero_iff.mpr h1⟩,⟨v,hv⟩)
    exact cdx24_localTrim_contact_normalBoundary S1 l j hn p hu' hc
  obtain ⟨B,hBc,hTb,hBR,hBC⟩ := cdx24_exists_radialTrim_disj (D := D) (isCompact_closedBall _ _)
    hTc hTne (show T ⊆ R from Set.inter_subset_left) hTC hcont
  refine ⟨F '' B,hBc.image hF,?_,hR ▸ Set.image_mono hBR,?_⟩
  · intro y hy
    obtain ⟨p,hp,he⟩ := hVT hy
    have hpV : p ∈ F ⁻¹' V := by change F p ∈ V; rw [he]; exact hy
    exact ⟨p,hTb ⟨hp,hpV⟩,he⟩
  · rw [Set.disjoint_left]
    rintro y ⟨p,hp,rfl⟩ hc
    exact Set.disjoint_left.mp hBC hp hc

end
#print axioms cdx24_closedLocalBall_eq_prod_image
#print axioms cdx24_ownTor_disj_localTrimBlockers
#print axioms cdx24_localTrim_contact_normalBoundary
#print axioms cdx24_exists_trimmedLocalBall
end Poincare4DModern.Core
