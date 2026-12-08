import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_79_PostPass01ContactMargins4D

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Only the actual retained fibres over the parameter guard are
promoted to persistent obstacles. Keeping the entire carrier or the
entire auxiliary radial sweep as a persistent obstacle is unnecessary
and may obstruct contraction-sphere meridian caps. -/
def cdx24P2RetainedGuardAt (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (A : Set (Euc 2)) : Set M :=
  (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
    (p.1 : Euc 2) ∈ A ∧ ∀ j, (S1.δ k).1 j ≤ ‖(p.1 : Euc 2) - (S1.C k).u j‖})

lemma cdx24P2_retainedGuard_sub_retained
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (A : Set (Euc 2)) :
    cdx24P2RetainedGuardAt S1 k A ⊆ S1.B.swarmRetainedBase S1.ρ k :=
  Set.image_mono (Set.image_mono fun _ hp => hp.2)

lemma cdx24P2_retainedGuard_compact
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) {A : Set (Euc 2)} (hA : IsClosed A) :
    IsCompact (cdx24P2RetainedGuardAt S1 k A) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  let F : StandardHandle → M := fun p => (S1.B.base k).F (S1.ρ k) (handleToEuc4 p)
  have hF : Continuous F :=
    (cdx24P2_stage1_base_product_continuous S1 k).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  let B : Set StandardHandle := {p | (p.1 : Euc 2) ∈ A ∧
    ∀ j, (S1.δ k).1 j ≤ ‖(p.1 : Euc 2) - (S1.C k).u j‖}
  have hB : IsClosed B := by
    have heq : B = ((fun p : StandardHandle => (p.1 : Euc 2)) ⁻¹' A) ∩
        ⋂ j, {p : StandardHandle | (S1.δ k).1 j ≤ ‖(p.1 : Euc 2) - (S1.C k).u j‖} := by
      ext p; simp [B]
    rw [heq]
    exact (hA.preimage (continuous_subtype_val.comp continuous_fst)).inter
      (isClosed_iInter fun j => isClosed_le continuous_const
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm))
  have hEq : cdx24P2RetainedGuardAt S1 k A = F '' B := by
    simp only [cdx24P2RetainedGuardAt, F, B, Set.image_image]
  rw [hEq]
  exact hB.isCompact.image hF

lemma cdx24P2_retainedGuardUnion_closed
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (A : Qv.Q.S.κ → Set (Euc 2)) (hA : ∀ k, IsClosed (A k)) :
    IsClosed (⋃ k, cdx24P2RetainedGuardAt S1 k (A k)) := by
  refine (S1.B.N_lf.subset fun k => ?_).isClosed_iUnion
    fun k => (cdx24P2_retainedGuard_compact S1 k (hA k)).isClosed
  exact (cdx24P2_retainedGuard_sub_retained S1 k (A k)).trans
    ((S1.B.base_sub k (S1.ρ k)).trans interior_subset)

lemma cdx24P2_retainedGuard_fibre_avoid
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (A : Qv.Q.S.κ → Set (Euc 2)) (k : Qv.Q.S.κ) (p : StandardHandle)
    (hp : ∀ j, (S1.δ k).1 j ≤ ‖(p.1 : Euc 2) - (S1.C k).u j‖)
    (hn : (p.1 : Euc 2) ∉ A k) :
    (S1.B.base k).F (S1.ρ k) (handleToEuc4 p) ∉
      ⋃ m, cdx24P2RetainedGuardAt S1 m (A m) := by
  intro hy
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hy
  by_cases he : m = k
  · subst m
    rcases hm with ⟨_,⟨q,hq,rfl⟩,hEq⟩
    have hz := ((S1.B.base k).chartOK (S1.ρ k)).2.2.2.2.1
      ⟨q,hq.2,rfl⟩ ⟨p,hp,rfl⟩ hEq
    have hu : (q.1 : Euc 2) = (p.1 : Euc 2) := by
      simpa [handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4] using
        congrArg (fun z => (euc4ToEuc2Prod z).1) hz
    exact hn (hu ▸ hq.1)
  · exact Set.disjoint_left.mp (S1.B.N_separated he)
      (interior_subset (S1.B.base_sub m (S1.ρ m) (cdx24P2_retainedGuard_sub_retained S1 m (A m) hm)))
      (interior_subset (S1.B.base_sub k (S1.ρ k) ⟨handleToEuc4 p,⟨p,hp,rfl⟩,rfl⟩))

theorem cdx24P2_retainedGuardUnion_clear
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {Z_bdry : Set M} (boxSpec : ∀ k : Qv.Q.S.κ, Cdx24P2CompactGuardSpec Qv Z_bdry k)
    (A : Qv.Q.S.κ → Set (Euc 2)) (hA : ∀ k, IsClosed (A k))
    (S : Set M)
    (hCover : ∀ k u, u ∈ A k → ∀ v : Euc 2, ‖v‖ ≤ 1 →
      (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u,v)) ∈
        Qv.swarmClosedTorusCarrier k ∪ (boxSpec k).B_box ∧
      (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u,v)) ∉ S) :
    IsClosed (⋃ k, cdx24P2RetainedGuardAt S1 k (A k)) ∧
      Disjoint (⋃ k, cdx24P2RetainedGuardAt S1 k (A k)) S ∧
      (⋃ k, cdx24P2RetainedGuardAt S1 k (A k)) ⊆
        extra05_bodyAndNeckSlabObs Qv ∪ ⋃ k, (boxSpec k).B_box := by
  refine ⟨cdx24P2_retainedGuardUnion_closed S1 A hA,?_,?_⟩
  · rw [Set.disjoint_left]
    rintro y hy hs
    obtain ⟨k,⟨_,⟨p,hp,rfl⟩,rfl⟩⟩ := Set.mem_iUnion.mp hy
    exact (hCover k p.1.1 hp.1 p.2.1 (mem_closedBall_zero_iff.mp p.2.2)).2 hs
  · intro y hy
    obtain ⟨k,⟨_,⟨p,hp,rfl⟩,rfl⟩⟩ := Set.mem_iUnion.mp hy
    rcases (hCover k p.1.1 hp.1 p.2.1 (mem_closedBall_zero_iff.mp p.2.2)).1 with hc|hb
    · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k,hc⟩)))
    · exact Or.inr (Set.mem_iUnion.mpr ⟨k,hb⟩)

end
#print axioms cdx24P2_retainedGuard_compact
#print axioms cdx24P2_retainedGuardUnion_closed
#print axioms cdx24P2_retainedGuard_fibre_avoid
#print axioms cdx24P2_retainedGuardUnion_clear
end Poincare4DModern.Core
