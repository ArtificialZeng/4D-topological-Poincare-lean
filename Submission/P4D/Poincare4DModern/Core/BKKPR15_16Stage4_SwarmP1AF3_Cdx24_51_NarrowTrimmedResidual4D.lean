import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_50_TrimmedParTorEmpty4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06C4_ParShellObstructionAndPostGuard4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06A_NarrowShellAndAudit4D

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
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

def Cdx24TrimmedFullTorProtected
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (T : Cdx24TrimmedLocalFamily S1) (K_par : Set M) : Prop :=
  ∀ l (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
    ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
      swarmFullThickTorus4D) ⊆ cdx24Stage1ObsTrim S1 T K_par

theorem cdx24_trimmedFullTorProtected_imp_original
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (T : Cdx24TrimmedLocalFamily S1) {K_par : Set M}
    (h : Cdx24TrimmedFullTorProtected S1 T K_par) : Cdx24FullTorProtected S1 K_par :=
  fun l sgn _ _ hα0 hα hρ0 hρ => (h l sgn hα0 hα hρ0 hρ).trans (cdx24_stage1ObsTrim_sub S1 T K_par)

/-- The upstream connectedness obstruction also rules out the predeclared
guard solution for the smaller trimmed Stage-1 obstacle. This is not a
refutation of the frozen V3 leaf. -/
theorem cdx24_trimmed_predeclared_guard_obstruction
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift) (l : Qv.Q.S.κ)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra Z_punc K_par : Set M}
    (hPunc_sub : Z_punc ⊆ Z_extra)
    (hPunc_cov : Cdx24PuncturedShellCover Qv hLift Z_punc)
    (hPar_sub : K_par ⊆ Z_extra)
    (hKcl : IsClosed K_par)
    (hKw : Disjoint (Set.range (Qv.Q.S.whitney l).core) K_par)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (T : Cdx24TrimmedLocalFamily S1) :
    ¬ Cdx24TrimmedFullTorProtected S1 T K_par := by
  intro h
  exact s24c_06c4_not_fullTorProtected_of_predeclared_punctured Qv hLift hFull l
    hPunc_sub hPunc_cov hPar_sub hKcl hKw S1 hClear
    (cdx24_trimmedFullTorProtected_imp_original S1 T h)

/-- The entire uniform narrow closed shell is a valid exact all-parameter
protection guard also for the smaller trimmed obstacle. -/
theorem cdx24_narrowClosedShell_protects_trimmed
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (T : Cdx24TrimmedLocalFamily S1) :
    Cdx24TrimmedFullTorProtected S1 T (sub24NarrowClosedShellUnion Qv) := by
  intro l sgn α ρ hα0 hα hρ0 hρ y hy
  exact Or.inl (Or.inl (Or.inr
    (sub24_lifted_parTorus_subset_narrowClosedShellUnion Qv hLift l sgn hα0 hα hρ0 hρ hy)))

def cdx24TrimmedNeckResidual (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (T : Cdx24TrimmedLocalFamily S1) : Set M :=
  T.union ∪ (⋃ l, S1.B.swarmRetainedBase S1.ρ l) ∪ cdx24Neck516Union S1

/-- With this exact narrow-shell guard, the trimmed Stage-1 obstacle is
literally the union of the base obstacle and the smaller residual. The
high-angle sector is already protected. No body-clearance hypothesis
on X and no strengthened closed-local-face handoff is used. -/
theorem cdx24_trimmed_narrowShell_eq_residual
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (T : Cdx24TrimmedLocalFamily S1)
    {Z_extra : Set M}
    (hKindClear : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hSplit : V0Stage1NeckSplit516 Z_extra S1) :
    cdx24Stage1ObsTrim S1 T (sub24NarrowClosedShellUnion Qv) =
      s24cBaseObs Qv (sub24NarrowClosedShellUnion Qv) ∪ cdx24TrimmedNeckResidual S1 T := by
  ext y
  constructor
  · rintro ((hb | ht) | hl)
    · exact Or.inl hb
    · obtain ⟨l,hl⟩ := Set.mem_iUnion.mp ht
      rw [S1.stage1_thickening_eq l] at hl
      rcases hl with hret | htor
      · exact Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l,hret⟩)))
      · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp htor
        by_cases hp : S1.isParTorus l j
        · obtain ⟨z,hz,rfl⟩ := hj
          by_cases hn : z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16
          · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨⟨l,⟨j,hp⟩⟩,z,⟨hz,hn⟩,rfl⟩))
          · have hs := hSplit l j
            cases hk : S1.kind l j with
            | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk] at hp
            | parallelTorus m sgn α ρ hα hρ0 hρ hA hB =>
              rw [hk] at hs
              obtain ⟨Kn,_,_,hKn⟩ := hs
              have hKind := hKindClear l j
              rw [hk] at hKind
              exact Or.inl (Or.inr (sub24_lifted_parTorus_subset_narrowClosedShellUnion Qv hLift
                m sgn hKind.1 hKind.2.1 hρ0 hKind.2.2.1 ((hKn z hz).2 hn)))
        · exact Or.inr (Or.inl (Or.inl (T.torus_sub_union l j hp hj)))
    · exact Or.inr (Or.inl (Or.inl hl))
  · rintro (hb | ((hl | hr) | hn))
    · exact Or.inl (Or.inl hb)
    · exact Or.inr hl
    · obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hr
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l,(S1.stage1_thickening_eq l).symm ▸ Or.inl hl⟩))
    · obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hn
      obtain ⟨z,hz,rfl⟩ := hc
      refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨c.1,?_⟩))
      rw [S1.stage1_thickening_eq c.1]
      exact Or.inr (Set.mem_iUnion.mpr ⟨c.2.1,z,hz.1,rfl⟩)

end
#print axioms cdx24_trimmedFullTorProtected_imp_original
#print axioms cdx24_trimmed_predeclared_guard_obstruction
#print axioms cdx24_narrowClosedShell_protects_trimmed
#print axioms cdx24_trimmed_narrowShell_eq_residual
end Poincare4DModern.Core
