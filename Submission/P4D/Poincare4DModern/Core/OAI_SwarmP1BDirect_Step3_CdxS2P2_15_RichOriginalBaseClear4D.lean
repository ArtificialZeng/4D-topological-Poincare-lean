import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_13_RichProtectedCaps4D
import Batteries.Tactic.OpenPrivate
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_08_Step1P2CapThin4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

open private step1_tower_attach_inj from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_03_Step1Assembly4D

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}

/-- The original plus cap interiors avoid the entire newly grafted base family. -/
theorem cdxS2P2_rich_original_open_core_clear
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (k : OG.κ) (t : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true})
    (u : ClosedD2) (hu : (u : Euc2) ∈ OpenD2) (l : OG.κ) :
    (P1.cap7_pos k t).disc.disc.core u ∉ (P1.T6₁ l).baseCarrier := by
  intro hb
  let t₀ := P1.ePlusTerm k t
  have hpt := P1.hcap7_pos_core k t u
  have hx : (P1.cap7_pos k t).disc.disc.core u ∈
      (S0.cap7_gp k t₀.1).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, hpt.symm⟩
  rcases P1.hbase_sub l hb with hOld | hNew
  · exact disjoint_left.mp (S0.cap7_open_base k t₀.1 l) hx hOld
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hNew
    have hc : (P1.cap7_pos k t).disc.disc.core u ∈ range (S0.cap7_gp k t₀.1).disc.disc.core := ⟨u,hpt.symm⟩
    by_cases he : k = l
    · subst l
      exact disjoint_left.mp (P0.U_clean_disj_own_plus_cap7 k i t₀.1 t₀.2) (subset_closure hi) hc
    · exact disjoint_left.mp (P0.U_clean_disj_for_cap7 l i k (Ne.symm he) t₀.1) (subset_closure hi) hc

/-- The original collar and L shrink survives the rich minus-side graft. -/
theorem cdxS2P2_rich_collar_clear
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hCol : P1BStep3CollarAndLShrunk C1) (k : OG.κ)
    (i : (P1.dec₁ k).r₁.Outlet) :
    Disjoint (range (P1.T6₁ k).collar.collarMap ∪ (P1.T6₁ k).Φ '' (P1.T6₁ k).L)
      ((P1.T6₁ k).Φ '' ((P1.dec₁ k).h₁ i).support) := by
  have hCL_sub :
      range (P1.T6₁ k).collar.collarMap ∪ (P1.T6₁ k).Φ '' (P1.T6₁ k).L ⊆
        range (C1.T6 k).collar.collarMap ∪ (C1.T6 k).Φ '' (C1.T6 k).L :=
    union_subset (P1.hCol_eq k ▸ subset_union_left) ((P1.hL_img_sub k).trans subset_union_right)
  have hUclean_disj (i₁ : (S0.dec k).r₁.Outlet) :
      Disjoint (range (P1.T6₁ k).collar.collarMap ∪ (P1.T6₁ k).Φ '' (P1.T6₁ k).L)
        (P0.U_clean k i₁) := by
    refine Disjoint.mono_left hCL_sub ((P0.U_clean_disj_r1_L_col k i₁).symm.mono ?_ subset_closure)
    rintro x (hxC | hxL); exact Or.inr hxC; exact Or.inl (image_mono subset_union_right hxL)
  exact Disjoint.mono_right (P1.h1_sub k i)
    (Disjoint.union_right (Disjoint.mono_left hCL_sub (hCol k (S0.dec k) _)) (hUclean_disj _))

/-- Terminal circle in a plus subtree lies in its strict interior, rather
than at the attachment to stage two. -/
theorem cdxS2P2_plus_terminal_interior
    {T : Tower} (dec : SixLevelTowerDecomp T) (hAdm : T.Admissible)
    (t : T.Terminal) :
    let j := (dec.terminalToSigma t).1
    (T.terminalBoundary t).support ⊆ (dec.h₂ j.1 j.2.1).interiorSupport := by
  have hA₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hAdm
  have hA₂ (i₁ : dec.r₁.Outlet) : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible :=
    dec.eq₂ i₁ ▸ hA₁.sub i₁
  have hA₃ (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
      (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible :=
    dec.eq₃ i₁ i₂ ▸ (hA₂ i₁).sub i₂
  dsimp only
  have ht : t = dec.terminalToSigma.symm (dec.terminalToSigma t) := (dec.terminalToSigma.symm_apply_apply t).symm
  conv_lhs => rw [ht]
  rcases dec.terminalToSigma t with ⟨⟨a,b,c,d,e⟩,o⟩
  rw [dec.terminalBoundary_symm]
  have h6 : (dec.h₆ a b c d e o).attachingBoundary.support ⊆ (dec.h₅ a b c d e).support :=
    (Tower.inlet_subset _).trans (congrArg Tower.support (dec.eq₆ a b c d e) ▸ Tower.child_subset _ o)
  have h5 : (dec.h₅ a b c d e).support ⊆ (dec.h₄ a b c d).support :=
    congrArg Tower.support (dec.eq₅ a b c d) ▸ Tower.child_subset _ e
  have h4 : (dec.h₄ a b c d).support ⊆ (dec.h₃ a b c).support :=
    congrArg Tower.support (dec.eq₄ a b c) ▸ Tower.child_subset _ d
  have h3 : (dec.h₃ a b c).support ⊆ (dec.h₂ a b).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₃ a b) ▸ (hA₃ a b).inside c
  exact ((h6.trans h5).trans h4).trans h3

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_rich_original_open_core_clear
#print axioms Poincare4DModern.Core.cdxS2P2_rich_collar_clear
#print axioms Poincare4DModern.Core.cdxS2P2_plus_terminal_interior
