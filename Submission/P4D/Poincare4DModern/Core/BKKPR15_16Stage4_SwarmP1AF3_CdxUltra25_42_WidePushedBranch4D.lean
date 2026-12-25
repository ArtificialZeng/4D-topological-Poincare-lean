import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_27_WideBodyInterface4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
Direct pushed-branch construction from the internal wide body and supplied
top caps. Unlike the conversion through Extra05ESub25BodyBranch, the actual
pushed-branch constructor requires no clearance of the entire closed local
fill balls. The envelopes and exact child-cap transfer are retained.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor η_branch η_arm η_body : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W}
  {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
  (B : CdxUltra25WideBranchBodyDataGen η_body GN x)

private lemma widePush_empty (hg : B.g = 0) : IsEmpty (Fin B.g) :=
  ⟨fun j => Nat.not_lt_zero j.1 (hg ▸ j.2)⟩

theorem cdxUltra25_wide_bodyEnv_zero (hg : B.g = 0) :
    B.bodyEnv = Set.range B.C'.disc.framing := by
  have hempty := widePush_empty B hg
  rw [B.hBody_eq]
  ext y
  constructor
  · rintro (⟨q,_,rfl⟩ | hy)
    · exact ⟨q,rfl⟩
    · obtain ⟨j,_⟩ := mem_iUnion.mp hy
      exact (hempty.false j).elim
  · rintro ⟨q,rfl⟩
    exact Or.inl ⟨q,fun j => (hempty.false j).elim,rfl⟩

private lemma widePush_injective_zero (hg : B.g = 0) :
    Function.Injective B.C'.disc.framing := by
  have hempty := widePush_empty B hg
  intro q₁ q₂ h
  apply isEmbedding_handleToEuc4.injective
  exact B.hC_inj ⟨q₁,fun j => (hempty.false j).elim,rfl⟩
    ⟨q₂,fun j => (hempty.false j).elim,rfl⟩
    ((B.C'.disc.extMap_eq q₁).trans (h.trans (B.C'.disc.extMap_eq q₂).symm))

private lemma widePush_open_lower_zero (hg : B.g = 0) :
    Disjoint (B.C'.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
      (S1.T x.1).stage.toThickened.thickening := by
  have hempty := widePush_empty B hg
  have hSub : B.C'.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2} ⊆
      B.C'.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2 ∧
        ∀ j : Fin B.g, (GN.glued ⟨x,B.puncEquiv j⟩).r ≤ ‖(q.1 : Euc 2)-((B.puncEquiv j).1 : Euc 2)‖} :=
    Set.image_mono (fun _ h => ⟨h,fun j => (hempty.false j).elim⟩)
  exact B.hC_open_lower.mono_left hSub

private lemma widePush_base_eq :
    B.C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin B.g,
      (GN.glued ⟨x,B.puncEquiv l⟩).r ≤ ‖(p.1 : Euc 2) - ((B.puncEquiv l).1 : Euc 2)‖}) =
    B.C'.disc.framing '' {p : StandardHandle | ∀ l : Fin B.g,
      (GN.glued ⟨x,B.puncEquiv l⟩).r ≤ ‖(p.1 : Euc 2) - ((B.puncEquiv l).1 : Euc 2)‖} := by
  ext y
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨p,hp,(B.C'.disc.extMap_eq p).symm⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨handleToEuc4 p,⟨p,hp,rfl⟩,B.C'.disc.extMap_eq p⟩

/-- The genuine open body, after subtracting its actual attaching seam,
avoids the entire full B attaching region in the internal wide model. -/
theorem cdxUltra25_wide_openBody_clear_full_bB (m : Qv.Q.S.κ) :
    Disjoint (B.bodyEnv \ Set.range (extra05E_sub25_parBdry x).map)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) := by
  have hSub : B.bodyEnv \ Set.range (extra05E_sub25_parBdry x).map ⊆
      B.C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
        ∀ j : Fin B.g, (GN.glued ⟨x,B.puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2)-((B.puncEquiv j).1 : Euc 2)‖} ∪
      ⋃ j : Fin B.g, (GN.glued ⟨x,B.puncEquiv j⟩).torusMap B.ρ_x '' modelPuncturedTorus4D := by
    rw [B.hBody_eq]
    rintro y ⟨hyEnv,hyNotBdy⟩
    rcases hyEnv with ⟨p,hp,rfl⟩ | hTor
    · refine Or.inl ⟨p,⟨?_,hp⟩,rfl⟩
      by_contra hnot
      have h1 : ‖(p.1 : Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (le_of_not_gt fun h => hnot (mem_ball_zero_iff.mpr h))
      exact hyNotBdy ⟨⟨p,mem_sphere_zero_iff_norm.mpr h1⟩,(B.C'.disc.agrees_boundary _).symm⟩
    · exact Or.inr hTor
  exact B.hOpenBody_clear_bB.mono hSub (fun _ h => mem_iUnion.mpr ⟨m,h⟩)

theorem cdxUltra25_wide_zero_openCaps_disj_lower (hg : B.g = 0) :
    Disjoint (B.C'.disc.framing '' handleInterior)
      (S1.T x.1).stage.toThickened.thickening :=
  (widePush_open_lower_zero B hg).mono_left (Set.image_mono (by exact fun _ hp => hp.1))

variable (CA : ∀ j : Fin B.g, SmoothCap4D (B.bA j))
    (CB : ∀ j : Fin B.g, SmoothCap4D (B.bB j))
    (hCA_disj : ∀ j, Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      B.bodyEnv)
    (hCB_disj : ∀ j, Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      B.bodyEnv)
    (hCA_fin : ∀ j, (CA j).disc.doublePoints.Finite)
    (hCB_fin : ∀ j, (CB j).disc.doublePoints.Finite)

/-- The actual constructor; its hypotheses only prescribe the two top-cap
families and their self-body clearance and finite double points. -/
def cdxUltra25_widePush :
    SwarmV5.SwarmOblig2BPushedCapBranchData (extra05E_sub25_parBdry x)
      (S1.T x.1).stage.toThickened.thickening := by
  classical
  by_cases hg : B.g = 0
  · exact .embedded B.C' (widePush_injective_zero B hg) (widePush_open_lower_zero B hg)
  · let p (j : Fin B.g) : S2BPuncIdx Sel := ⟨x,B.puncEquiv j⟩
    have hρ (j : Fin B.g) : B.ρ_x ≤ (GN.glued (p j)).ρ_max :=
      (B.hρx_le j).trans (GN.hρcap_le_max _)
    exact .punctured B.C' B.g (Nat.one_le_iff_ne_zero.mpr hg)
      (fun j => (B.puncEquiv j).1.1) (fun j => (GN.glued (p j)).r)
      (fun j => (GN.glued (p j)).hr_pos) B.hu_in B.hu_disj B.hC_inj
      (fun j => (GN.glued (p j)).torusMap B.ρ_x)
      (fun j => (GN.glued (p j)).torusOpenDom B.ρ_x)
      (fun j => (GN.glued (p j)).htor_open B.hρx0 (hρ j))
      (fun j => (GN.glued (p j)).htor_cd B.hρx0 (hρ j))
      (fun j => (GN.glued (p j)).htor_bij B.hρx0 (hρ j))
      (fun j => (GN.glued (p j)).htor_dom B.hρx0 (hρ j))
      (fun j => (GN.glued (p j)).htor_inj B.hρx0 (hρ j))
      B.htor_pw B.htor_K (fun j => (GN.glued (p j)).seamParam)
      B.hseam_glue B.hbase_inter_torus B.hseam_open B.bA B.bB B.hbA_eq B.hbB_eq
      CA CB
      (fun j => by rw [widePush_base_eq B, ← B.hBody_eq]; exact hCA_disj j)
      (fun j => by rw [widePush_base_eq B, ← B.hBody_eq]; exact hCB_disj j)
      hCA_fin hCB_fin B.hC_open_lower B.htor_lower

/-- Exact preservation of internal wide body envelope, independently of
the genus case. -/
theorem cdxUltra25_widePush_bodyEnv :
    (cdxUltra25_widePush B CA CB hCA_disj hCB_disj hCA_fin hCB_fin).bodyEnv = B.bodyEnv := by
  by_cases hg : B.g = 0
  · rw [cdxUltra25_widePush, dite_eq_left hg]
    exact (cdxUltra25_wide_bodyEnv_zero B hg).symm
  · rw [cdxUltra25_widePush, dite_eq_right hg]
    exact B.hBody_eq.symm

/-- Exact envelope for the embedded constructor. -/
theorem cdxUltra25_widePush_openCapsEnv_zero (hg : B.g = 0) :
    (cdxUltra25_widePush B CA CB hCA_disj hCB_disj hCA_fin hCB_fin).openCapsEnv =
      B.C'.disc.framing '' handleInterior := by
  rw [cdxUltra25_widePush, dite_eq_left hg]
  rfl

/-- Exact open-cap envelope for the punctured constructor. -/
theorem cdxUltra25_widePush_openCapsEnv_pos (hg : B.g ≠ 0) :
    (cdxUltra25_widePush B CA CB hCA_disj hCB_disj hCA_fin hCB_fin).openCapsEnv =
      (⋃ j : Fin B.g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
      (⋃ j : Fin B.g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) := by
  rw [cdxUltra25_widePush, dite_eq_right hg]
  rfl

/-- In the zero-genus case, every child-preserving build has its carrier
inside the supplied embedded framing. -/
theorem cdxUltra25_widePush_children_zero (hg : B.g = 0)
    (G_br : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1)
    (hCh : Extra05EBranchChildrenMatch
      (cdxUltra25_widePush B CA CB hCA_disj hCB_disj hCA_fin hCB_fin) G_br) :
    G_br.carrier ⊆ Set.range B.C'.disc.framing := by
  rw [cdxUltra25_widePush, dite_eq_left hg] at hCh
  exact hCh

/-- In the positive-genus case, both child families are precisely the
supplied top caps, up to the canonical genus transport. -/
theorem cdxUltra25_widePush_children_pos (hg : B.g ≠ 0)
    (G_br : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1)
    (hCh : Extra05EBranchChildrenMatch
      (cdxUltra25_widePush B CA CB hCA_disj hCB_disj hCA_fin hCB_fin) G_br) :
    ∃ hG : G_br.stage.toThickened.genus = B.g,
      (∀ i : Fin G_br.stage.toThickened.genus,
        (G_br.childA i).disc.framing = (CA (i.cast hG)).disc.framing ∧
        (G_br.childA i).disc.extMap = (CA (i.cast hG)).disc.extMap) ∧
      (∀ i : Fin G_br.stage.toThickened.genus,
        (G_br.childB i).disc.framing = (CB (i.cast hG)).disc.framing ∧
        (G_br.childB i).disc.extMap = (CB (i.cast hG)).disc.extMap) := by
  rw [cdxUltra25_widePush, dite_eq_right hg] at hCh
  exact hCh

#print axioms cdxUltra25_wide_bodyEnv_zero
#print axioms cdxUltra25_wide_openBody_clear_full_bB
#print axioms cdxUltra25_wide_zero_openCaps_disj_lower
#print axioms cdxUltra25_widePush
#print axioms cdxUltra25_widePush_bodyEnv
#print axioms cdxUltra25_widePush_openCapsEnv_zero
#print axioms cdxUltra25_widePush_openCapsEnv_pos
#print axioms cdxUltra25_widePush_children_zero
#print axioms cdxUltra25_widePush_children_pos
end Poincare4DModern.Core
