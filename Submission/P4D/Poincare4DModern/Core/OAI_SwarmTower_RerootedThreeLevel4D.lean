import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_ExtendedCapSep4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_FixedCollarReindex4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_Level4CoreCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual terminal-sector separation for the recovered two-level chart.
This keeps the signed classification, which the first cap-family wrapper
discarded. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff Manifold

section Terminal
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K}

def swarmCapSector (G : SmoothModelHeight2Grope4D b) (i : Height2CapIndex G)
    (closed : Bool) : Set M :=
  match i.2 with
  | .inl j => swarmTerminalSector (height2BranchStage G i.1) j .first closed
  | .inr j => swarmTerminalSector (height2BranchStage G i.1) j .second closed

theorem swarm_capSector_sub_branch (G : SmoothModelHeight2Grope4D b)
    (i : Height2CapIndex G) (closed : Bool) :
    swarmCapSector G i closed ⊆ (height2BranchStage G i.1).toThickened.thickening := by
  rcases i with ⟨i,j⟩
  cases j <;> exact swarm_terminalSector_sub_thickening _ _ _ _

theorem swarm_capSector_sub_body (G : SmoothModelHeight2Grope4D b)
    (i : Height2CapIndex G) (closed : Bool) :
    swarmCapSector G i closed ⊆ G.toEmbeddedCappedGrope4D.bodyCarrier := by
  apply (swarm_capSector_sub_branch G i closed).trans
  rcases i with ⟨i,j⟩
  cases i with
  | inl l =>
    exact (subset_iUnion (fun q => (G.stage2A q).toThickened.thickening) l).trans
      (subset_union_right.trans subset_union_left)
  | inr l =>
    exact (subset_iUnion (fun q => (G.stage2B q).toThickened.thickening) l).trans subset_union_right

theorem swarm_capSector_closed_compact (G : SmoothModelHeight2Grope4D b)
    (i : Height2CapIndex G) : IsCompact (swarmCapSector G i true) := by
  rcases i with ⟨i,j⟩
  cases j <;> exact swarm_terminalSector_closed_compact _ _ _

theorem swarm_capSector_strict_sub_closed (G : SmoothModelHeight2Grope4D b)
    (i : Height2CapIndex G) : swarmCapSector G i false ⊆ swarmCapSector G i true := by
  rcases i with ⟨i,j⟩
  cases j <;> exact swarm_terminalSector_strict_sub_closed _ _ _

theorem swarm_capSector_boundary (G : SmoothModelHeight2Grope4D b)
    (i : Height2CapIndex G) : range (height2CapBoundary G i).map ⊆ swarmCapSector G i true := by
  rcases i with ⟨i,j⟩
  cases j with
  | inl l => exact swarm_basis_sub_terminalSector (height2BranchStage G i) l .first
  | inr l => exact swarm_basis_sub_terminalSector (height2BranchStage G i) l .second

theorem swarm_capSector_disjoint_other_closed (G : SmoothModelHeight2Grope4D b)
    (i j : Height2CapIndex G) (hne : i ≠ j) :
    Disjoint (swarmCapSector G i false) (swarmCapSector G j true) := by
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,c⟩
  by_cases hij : i = j
  · subst j
    have hac : a ≠ c := fun h => hne (by subst c; rfl)
    cases a with
    | inl l =>
      cases c with
      | inl m =>
        exact swarm_terminalSector_disjoint_other_closed _ _ _ _ _
          (Or.inl (fun h => hac (congrArg Sum.inl h)))
      | inr m =>
        exact swarm_terminalSector_disjoint_other_closed _ _ _ _ _ (Or.inr (by decide))
    | inr l =>
      cases c with
      | inl m =>
        exact swarm_terminalSector_disjoint_other_closed _ _ _ _ _ (Or.inr (by decide))
      | inr m =>
        exact swarm_terminalSector_disjoint_other_closed _ _ _ _ _
          (Or.inl (fun h => hac (congrArg Sum.inr h)))
  · refine Disjoint.mono (swarm_capSector_sub_branch G ⟨i,a⟩ false)
      (swarm_capSector_sub_branch G ⟨j,c⟩ true) ?_
    cases i <;> cases j <;> exact G.stage2_pw_disjoint hij


/-- An upper-stage incoming boundary is part of its punctured base,
not a far terminal torus sector. -/
theorem swarm_stage_boundary_sub_base (S : SmoothModelSurfaceStage4D b) :
    range b.map ⊆ S.baseMap '' (handleToEuc4 '' puncturedDiscBase
      S.toThickened.genus S.genus_pos) := by
  rintro _ ⟨p,rfl⟩
  rw [← S.agrees_b p]
  refine ⟨_,⟨p.1,?_,rfl⟩,rfl⟩
  intro j
  have h := punctureCenter_norm_add_radius_lt_quarter S.genus_pos j
  have hn := mem_sphere_zero_iff_norm.mp p.2
  have hp := norm_sub_norm_le p.1.1.1 (punctureCenter S.toThickened.genus j)
  linarith

theorem swarm_capSector_disjoint_stage1 (G : SmoothModelHeight2Grope4D b)
    (i : Height2CapIndex G) :
    Disjoint (swarmCapSector G i false) G.stage1.toThickened.thickening := by
  rcases i with ⟨i,j⟩
  have hInter : (height2BranchStage G i).toThickened.thickening ∩ G.stage1.toThickened.thickening =
      range (height2BranchBoundary G i).map := by
    cases i with
    | inl l => exact G.stage2A_inter_stage1 l
    | inr l => exact G.stage2B_inter_stage1 l
  rw [Set.disjoint_left]
  intro x hx hy
  have hbd : x ∈ range (height2BranchBoundary G i).map :=
    hInter ▸ ⟨swarm_capSector_sub_branch G ⟨i,j⟩ false hx,hy⟩
  have hb := swarm_stage_boundary_sub_base (height2BranchStage G i) hbd
  cases j with
  | inl l => exact disjoint_left.mp (swarm_terminalSector_disjoint_base (height2BranchStage G i) l .first) hx hb
  | inr l => exact disjoint_left.mp (swarm_terminalSector_disjoint_base (height2BranchStage G i) l .second) hx hb

theorem swarm_capSector_disjoint_other_branch (G : SmoothModelHeight2Grope4D b)
    (i : Height2CapIndex G) (j : Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus)
    (hne : i.1 ≠ j) :
    Disjoint (swarmCapSector G i false) (height2BranchStage G j).toThickened.thickening := by
  refine Disjoint.mono_left (swarm_capSector_sub_branch G i false) ?_
  rcases i with ⟨i,a⟩
  cases i <;> cases j <;> exact G.stage2_pw_disjoint hne

end Terminal

#print axioms swarm_capSector_sub_branch
#print axioms swarm_capSector_sub_body
#print axioms swarm_capSector_closed_compact
#print axioms swarm_capSector_strict_sub_closed
#print axioms swarm_capSector_boundary
#print axioms swarm_capSector_disjoint_other_closed

section ActualCap

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}

theorem swarm_actual_stage3_signed_cap
    (E : V3BalancedCoreCaps_v2 Q N_sep) (k : OG.κ)
    {U_body : Set M} (B : BodyStagesChart_ST (G_W k) U_body)
    (j : Fin (G_W k).stage1.toThickened.genus) (f : TorusFactor)
    (l : Fin (stage2SurfaceOf_ST (G_W k) j f).toThickened.genus) (a : TorusFactor) :
    let t := B.terminalOfFactors j f l a
    let i := swarmCapIndex_ST k j f l a
    let S := stage2SurfaceOf_ST (G_W k) j f
    ∃ (K_col : Set M) (b_col : FramedDiskBoundary M K_col) (D : CInfFramedDisc b_col),
      (B.Φ ∘ (B.bodyTower.terminalBoundary t).chart) =ᶠ[𝓝ˢ attachingCircle]
        (D.extMap ∘ complexTwoToEuc4CLE_A8) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D D u = discCoreMap4D D v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D D u = discCoreMap4D D v →
        IsManifoldTransverseAt 4 (discCoreMap4D D) (discCoreMap4D D) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D D u = discCoreMap4D D v →
        discCoreMap4D D u = discCoreMap4D D w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum P.orient D = 0 ∧
      (orderedDPSet4D (discCoreMap4D D)).ncard =
        (orderedDPSet4D (discCoreMap4D (E.cap k i).disc)).ncard ∧
      range D.core ⊆
        (E.cap k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪
          (S.torusMap l '' modelPuncturedTorus4D) ∧
      (D.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2)))) ⊆
        (E.cap k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪
          swarmCapSector (G_W k) i false := by
  intro t i S
  let C : SmoothCap4D (match a with | .first => S.toThickened.basisA l | .second => S.toThickened.basisB l) :=
    by cases f <;> cases a <;> exact E.cap k i
  have hC : C.disc.extMap = (E.cap k i).disc.extMap := by cases f <;> cases a <;> rfl
  have hCframe : (C.disc.framing : StandardHandle → M) = (E.cap k i).disc.framing := by
    cases f <;> cases a <;> rfl
  have hCbal : discSelfInterSignSum P.orient C.disc = discSelfInterSignSum P.orient (E.cap k i).disc := by
    cases f <;> cases a <;> rfl
  have hdisj : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (S.torusMap l '' modelPuncturedTorus4D) := by
    rw [hCframe]
    exact (E.cap_open_body k i k).mono_right (swarm_actual_stage2_torus_sub_body k j f l)
  obtain ⟨htr,hno⟩ := E.cap_transverse_tripleFree_ST k i
  have hMap : discCoreMap4D C.disc = discCoreMap4D (E.cap k i).disc := by
    unfold discCoreMap4D
    rw [hC]
  obtain ⟨K_col,b_col,D,hg,hreg,_,hopen,htrans,htriple,hbal,hcard,hsub,hclass⟩ :=
    extend_cap_across_torus_collar_ST S (B.E₂_atlas j f) l a C hdisj P.orient
      (by rw [hMap]; exact htr) (by rw [hMap]; exact hno)
  have hgerm := B.outlet_germ_atlas j f l a
  refine ⟨K_col,b_col,D,hgerm.trans hg,hreg,hopen,htrans,htriple,
    hbal.trans (hCbal.trans (E.cap_balance k i)),?_,?_,?_⟩
  · rwa [hMap] at hcard
  · rwa [hCframe] at hsub
  · rw [← hCframe]
    rintro _ ⟨_,⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩,rfl⟩
    have hv0 : v = 0 := hv
    subst v
    rcases hclass u (mem_ball_zero_iff.mp hu) with h | ⟨θφ,v,hθ,hd,hv,hsg,hEq⟩
    · exact Or.inl h
    · apply Or.inr
      cases f <;> cases a <;> exact ⟨θφ,v,hd,hv,hsg,hEq⟩

theorem swarm_actual_stage3_signed_cap_family
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (k : OG.κ) {U_body : Set M} (B : BodyStagesChart_ST (G_W k) U_body) :
    ∃ C : ∀ t : B.bodyTower.Terminal, SwarmStage3ExtendedCap_ST P.orient B t,
      (∀ t, range (C t).disc.core ⊆ N_sep k) ∧
      (∀ t, (orderedDPSet4D (discCoreMap4D (C t).disc)).ncard =
        (orderedDPSet4D (discCoreMap4D (E.cap k (B.capIndexEquiv t)).disc)).ncard) ∧
      (∀ t, (C t).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))) ⊆
        (E.cap k (B.capIndexEquiv t)).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪
          swarmCapSector (G_W k) (B.capIndexEquiv t) false) := by
  have hlocal (j : Fin (G_W k).stage1.toThickened.genus) (f : TorusFactor)
      (l : Fin (stage2SurfaceOf_ST (G_W k) j f).toThickened.genus) (a : TorusFactor) :
      ∃ C : SwarmStage3ExtendedCap_ST P.orient B (B.terminalOfFactors j f l a),
        range C.disc.core ⊆ N_sep k ∧
        (orderedDPSet4D (discCoreMap4D C.disc)).ncard =
          (orderedDPSet4D (discCoreMap4D (E.cap k
            (B.capIndexEquiv (B.terminalOfFactors j f l a))).disc)).ncard ∧
        C.disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))) ⊆
          (E.cap k (B.capIndexEquiv (B.terminalOfFactors j f l a))).disc.framing ''
            {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪
          swarmCapSector (G_W k) (B.capIndexEquiv (B.terminalOfFactors j f l a)) false := by
    obtain ⟨K_col,b_col,D,hg,hreg,hopen,htr,hn,hbal,hcard,hsub,hclass⟩ :=
      swarm_actual_stage3_signed_cap E k B j f l a
    refine ⟨⟨K_col,b_col,D,hg,hreg,hopen,htr,hn,hbal⟩,?_,?_,?_⟩
    · apply hsub.trans
      exact union_subset ((image_subset_range _ _).trans (E.cap_sub k _))
        ((swarm_actual_stage2_torus_sub_body k j f l).trans
          ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans
            ((hGW k).trans (E.N_sep_sup k))))
    · rw [B.capIndexEquiv_terminalOfFactors]
      exact hcard
    · rw [B.capIndexEquiv_terminalOfFactors]
      exact hclass
  have aux (t : B.bodyTower.Terminal) :
      ∃ C : SwarmStage3ExtendedCap_ST P.orient B t, range C.disc.core ⊆ N_sep k ∧
        (orderedDPSet4D (discCoreMap4D C.disc)).ncard =
          (orderedDPSet4D (discCoreMap4D (E.cap k (B.capIndexEquiv t)).disc)).ncard ∧
        C.disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))) ⊆
          (E.cap k (B.capIndexEquiv t)).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪
          swarmCapSector (G_W k) (B.capIndexEquiv t) false := by
    let i := B.capIndexEquiv t
    have hi : B.capIndexEquiv t = i := rfl
    rcases i with ⟨j,l⟩
    cases j with
    | inl j =>
      cases l with
      | inl l =>
        have ht : t = B.terminalOfFactors j .first l .first :=
          B.capIndexEquiv.injective (hi.trans (B.capIndexEquiv_terminalOfFactors j .first l .first).symm)
        rw [ht]
        exact hlocal j .first l .first
      | inr l =>
        have ht : t = B.terminalOfFactors j .first l .second :=
          B.capIndexEquiv.injective (hi.trans (B.capIndexEquiv_terminalOfFactors j .first l .second).symm)
        rw [ht]
        exact hlocal j .first l .second
    | inr j =>
      cases l with
      | inl l =>
        have ht : t = B.terminalOfFactors j .second l .first :=
          B.capIndexEquiv.injective (hi.trans (B.capIndexEquiv_terminalOfFactors j .second l .first).symm)
        rw [ht]
        exact hlocal j .second l .first
      | inr l =>
        have ht : t = B.terminalOfFactors j .second l .second :=
          B.capIndexEquiv.injective (hi.trans (B.capIndexEquiv_terminalOfFactors j .second l .second).symm)
        rw [ht]
        exact hlocal j .second l .second
  choose C hC hCard hClass using aux
  exact ⟨C,hC,hCard,hClass⟩


/-- All actual cap open cores are disjoint from the closure of every
other open core. The signed torus envelopes make this independent of
smallness of the original normal widths. -/
theorem swarm_actual_stage3_signed_cap_family_separated
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hPair : Pairwise (fun i j : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap i.1 i.2).disc.framing) (range (E.cap j.1 j.2).disc.framing)))
    (k : OG.κ) {U_body : Set M} (B : BodyStagesChart_ST (G_W k) U_body) :
    ∃ C : ∀ t : B.bodyTower.Terminal, SwarmStage3ExtendedCap_ST P.orient B t,
      (∀ t, range (C t).disc.core ⊆ N_sep k) ∧
      (∀ t, (orderedDPSet4D (discCoreMap4D (C t).disc)).ncard =
        (orderedDPSet4D (discCoreMap4D (E.cap k (B.capIndexEquiv t)).disc)).ncard) ∧
      (∀ t, (C t).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))) ⊆
        (E.cap k (B.capIndexEquiv t)).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪
          swarmCapSector (G_W k) (B.capIndexEquiv t) false) ∧
      (∀ t s, t ≠ s → Disjoint
        (closure ((C t).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2)))))
        ((C s).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))))) := by
  obtain ⟨C,hC,hCard,hClass⟩ := swarm_actual_stage3_signed_cap_family E hGW k B
  refine ⟨C,hC,hCard,hClass,?_⟩
  intro t s hne
  let i := B.capIndexEquiv s
  let j := B.capIndexEquiv t
  have hij : i ≠ j := fun h => hne (B.capIndexEquiv.injective h).symm
  have HPair : Disjoint (range (E.cap k i).disc.framing) (range (E.cap k j).disc.framing) :=
    hPair (show (⟨k,i⟩ : Σ k, Height2CapIndex (G_W k)) ≠ ⟨k,j⟩ by
      intro h; apply hij; simpa using h)
  exact (swarm_cap_envelopes_disjoint_closure (E.cap k i).disc (E.cap k j).disc
    (hClass s) (hClass t)
    (swarm_capSector_strict_sub_closed (G_W k) i)
    (swarm_capSector_strict_sub_closed (G_W k) j)
    (swarm_capSector_sub_body (G_W k) i true)
    (swarm_capSector_sub_body (G_W k) j true)
    (swarm_capSector_closed_compact (G_W k) j).isClosed
    (swarm_capSector_boundary (G_W k) j)
    HPair (E.cap_open_body k i k) (E.cap_open_body k j k)
    (swarm_capSector_disjoint_other_closed (G_W k) i j hij)).symm

#print axioms swarm_stage_boundary_sub_base
#print axioms swarm_capSector_disjoint_stage1
#print axioms swarm_capSector_disjoint_other_branch
#print axioms swarm_actual_stage3_signed_cap_family_separated

#print axioms swarm_actual_stage3_signed_cap
#print axioms swarm_actual_stage3_signed_cap_family
end ActualCap
end Poincare4DModern.Core
