import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_BodyStagesRecovery4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_Level3Graft4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_RouteB4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual top-cap extensions matched to the recovered common body chart.
The balance and regularity are inherited from the separated V2 caps.
The remaining all-outlets compact-room gluing must separate the actual
extended cap interiors (including the torus collar sectors). -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff Manifold

section ActualCap

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}

def swarmBranchIndex_ST (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus)
    (f : TorusFactor) : Fin (G_W k).stage1.toThickened.genus ⊕ Fin (G_W k).stage1.toThickened.genus :=
  match f with | .first => .inl j | .second => .inr j

def swarmCapIndex_ST (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus)
    (f : TorusFactor) (l : Fin (stage2SurfaceOf_ST (G_W k) j f).toThickened.genus)
    (a : TorusFactor) : Height2CapIndex (G_W k) :=
  match f with
  | .first => ⟨.inl j, match a with | .first => .inl l | .second => .inr l⟩
  | .second => ⟨.inr j, match a with | .first => .inl l | .second => .inr l⟩

/-- The exact upper torus carrier is contained in the old body. -/
theorem swarm_actual_stage2_torus_sub_body
    (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus) (f : TorusFactor)
    (l : Fin (stage2SurfaceOf_ST (G_W k) j f).toThickened.genus) :
    (stage2SurfaceOf_ST (G_W k) j f).torusMap l '' modelPuncturedTorus4D ⊆
      (G_W k).toEmbeddedCappedGrope4D.bodyCarrier := by
  have hsub : (stage2SurfaceOf_ST (G_W k) j f).torusMap l '' modelPuncturedTorus4D ⊆
      (stage2SurfaceOf_ST (G_W k) j f).toThickened.thickening := by
    rw [(stage2SurfaceOf_ST (G_W k) j f).thickening_eq]
    exact fun x hx => Or.inr (mem_iUnion.mpr ⟨l,hx⟩)
  intro x hx
  have h := hsub hx
  cases f with
  | first => exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j,h⟩))
  | second => exact Or.inr (mem_iUnion.mpr ⟨j,h⟩)

def BodyStagesChart_ST.terminalOfFactors
    {k : OG.κ} {U_body : Set M} (B : BodyStagesChart_ST (G_W k) U_body)
    (j : Fin (G_W k).stage1.toThickened.genus) (f : TorusFactor)
    (l : Fin (stage2SurfaceOf_ST (G_W k) j f).toThickened.genus) (a : TorusFactor) :
    B.bodyTower.Terminal :=
  let o₁ := uncappedOutlet_A8 B.r₁ (B.siteEquiv₁ j) f
  let o₂ := uncappedOutlet_A8 (B.r₂ o₁) (B.siteEquiv₂ j f l) a
  ⟨o₁,o₂,()⟩

/-- For every actual top-cap label, build the smooth collared balanced
immersed disk with its *literal* attaching germ in the recovered common
body chart. No unconstrained ambient chart around the cap is assumed. -/
theorem swarm_actual_stage3_extended_cap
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
      (∀ u : Euc2, ‖u‖ < 1 →
        D.extMap (euc2ProdToEuc4 (u, 0)) ∈
          (E.cap k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∨
        ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
          θφ ∈ torusPunctured2D ∧
          1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ∧
          ‖v‖ ≤ 1 ∧
          v 0 ≠ 0 ∧
          D.extMap (euc2ProdToEuc4 (u, 0)) = S.torusMap l (torusThickMap θφ.1.1 θφ.2.1 v)) := by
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
    intro u hu
    rcases hclass u hu with h | ⟨θφ,v,hθ,hd,hv,hsg,hEq⟩
    · exact Or.inl h
    · refine Or.inr ⟨θφ,v,hθ,hd,hv,?_,hEq⟩
      split_ifs at hsg <;> linarith

/-- The recovered body chart labels its terminal outlets by the actual
height-two cap labels, in both directions. -/
theorem BodyStagesChart_ST.capIndexEquiv_terminalOfFactors
    {k : OG.κ} {U_body : Set M} (B : BodyStagesChart_ST (G_W k) U_body)
    (j : Fin (G_W k).stage1.toThickened.genus) (f : TorusFactor)
    (l : Fin (stage2SurfaceOf_ST (G_W k) j f).toThickened.genus) (a : TorusFactor) :
    B.capIndexEquiv (B.terminalOfFactors j f l a) = swarmCapIndex_ST k j f l a := by
  apply B.capIndexEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  cases f <;> cases a <;> rfl

/-- Exact packet of the third-level cap extension on a given body
terminal. The packet is not yet an embedded third-level tower stage. -/
structure SwarmStage3ExtendedCap_ST (orient : SmoothOrientation4D M)
    {k : OG.κ} {U_body : Set M} (B : BodyStagesChart_ST (G_W k) U_body)
    (t : B.bodyTower.Terminal) where
  K_col : Set M
  b_col : FramedDiskBoundary M K_col
  disc : CInfFramedDisc b_col
  germ : (B.Φ ∘ (B.bodyTower.terminalBoundary t).chart) =ᶠ[𝓝ˢ attachingCircle]
    (disc.extMap ∘ complexTwoToEuc4CLE_A8)
  regular : ∀ p : StandardHandle, Function.Bijective
    (fderiv ℝ (chartAt Euc4 (disc.extMap (handleToEuc4 p)) ∘ disc.extMap) (handleToEuc4 p))
  dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
    discCoreMap4D disc u = discCoreMap4D disc v → ‖u‖ < 1 ∧ ‖v‖ < 1
  transverse : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
    discCoreMap4D disc u = discCoreMap4D disc v →
    IsManifoldTransverseAt 4 (discCoreMap4D disc) (discCoreMap4D disc) u v
  no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
    discCoreMap4D disc u = discCoreMap4D disc v →
    discCoreMap4D disc u = discCoreMap4D disc w → u = v ∨ u = w ∨ v = w
  balance : discSelfInterSignSum orient disc = 0

/-- Choose the actual collared balanced regular cap extension on every
terminal of the recovered common two-level chart. Exact cap count and
control are retained. -/
theorem swarm_actual_stage3_extended_cap_family
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (k : OG.κ) {U_body : Set M} (B : BodyStagesChart_ST (G_W k) U_body) :
    ∃ C : ∀ t : B.bodyTower.Terminal, SwarmStage3ExtendedCap_ST P.orient B t,
      (∀ t, range (C t).disc.core ⊆ N_sep k) ∧
      (∀ t, (orderedDPSet4D (discCoreMap4D (C t).disc)).ncard =
        (orderedDPSet4D (discCoreMap4D (E.cap k (B.capIndexEquiv t)).disc)).ncard) := by
  have hlocal (j : Fin (G_W k).stage1.toThickened.genus) (f : TorusFactor)
      (l : Fin (stage2SurfaceOf_ST (G_W k) j f).toThickened.genus) (a : TorusFactor) :
      ∃ C : SwarmStage3ExtendedCap_ST P.orient B (B.terminalOfFactors j f l a),
        range C.disc.core ⊆ N_sep k ∧
        (orderedDPSet4D (discCoreMap4D C.disc)).ncard =
          (orderedDPSet4D (discCoreMap4D (E.cap k
            (B.capIndexEquiv (B.terminalOfFactors j f l a))).disc)).ncard := by
    obtain ⟨K_col,b_col,D,hg,hreg,hopen,htr,hn,hbal,hcard,hsub,_⟩ :=
      swarm_actual_stage3_extended_cap E k B j f l a
    refine ⟨⟨K_col,b_col,D,hg,hreg,hopen,htr,hn,hbal⟩,?_,?_⟩
    · apply hsub.trans
      exact union_subset ((image_subset_range _ _).trans (E.cap_sub k _))
        ((swarm_actual_stage2_torus_sub_body k j f l).trans
          ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans
            ((hGW k).trans (E.N_sep_sup k))))
    · rw [B.capIndexEquiv_terminalOfFactors]
      exact hcard
  have aux (t : B.bodyTower.Terminal) :
      ∃ C : SwarmStage3ExtendedCap_ST P.orient B t, range C.disc.core ⊆ N_sep k ∧
        (orderedDPSet4D (discCoreMap4D C.disc)).ncard =
          (orderedDPSet4D (discCoreMap4D (E.cap k (B.capIndexEquiv t)).disc)).ncard := by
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
  choose C hC hCard using aux
  exact ⟨C,hC,hCard⟩

/-- Actual three-level chart from the recovered intrinsic body and
the actual extended-cap family. Only the stated interior separation
and guard-placement obligations are left; the smooth local stage charts,
the model outlet neighborhoods, and their global graft are constructed. -/
theorem swarm_actual_threeLevel_of_extended_core_separation
    (orient : SmoothOrientation4D M)
    {k : OG.κ} {U_body : Set M} (B : BodyStagesChart_ST (G_W k) U_body)
    (C : ∀ t : B.bodyTower.Terminal, SwarmStage3ExtendedCap_ST orient B t)
    (L : Set complexTwoSpace) (hLc : IsCompact L) (hLW : L ⊆ B.W)
    (hLmod : ∀ t, Disjoint (B.outletDisk t '' zeroSlice (ball (0 : ℂ) 1)) L)
    {Ω Ω_int : Set M} (hΩ : IsOpen Ω) (hΩint : IsOpen Ω_int)
    (hBΩ : B.Φ '' B.W ⊆ Ω)
    (hCore : ∀ t, range (C t).disc.core ⊆ Ω)
    (hInt : ∀ t u, ‖u‖ < 1 → (C t).disc.extMap (euc2ProdToEuc4 (u,0)) ∈ Ω_int)
    (hIntClear : ∀ t, Disjoint
      ((C t).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))))
      (B.Φ '' (B.bodyTower.support ∪ L)))
    (hIntPair : ∀ t s, t ≠ s → Disjoint
      (closure ((C t).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2)))))
      ((C s).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))))) :
    ∃ (T₃ : Tower) (W : Set complexTwoSpace) (Φ : complexTwoSpace → M)
      (φ : (Φ '' W) ≃ₜ W),
      T₃.Admissible ∧ T₃.HasLevels [.uncapped,.uncapped,.partiallyCapped] ∧
      T₃.attachingBoundary = B.bodyTower.attachingBoundary ∧
      B.bodyTower.support ⊆ T₃.support ∧
      IsOpen W ∧ IsOpen (Φ '' W) ∧ T₃.support ∪ L ⊆ W ∧ Φ '' W ⊆ Ω ∧
      (∀ z : W, Φ z.1 = (φ.symm z).1) ∧
      ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W ∧
      (∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)) ∧
      (∃ Ξ : M → complexTwoSpace,
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Ξ (Φ '' W) ∧
        ∀ y : Φ '' W, Ξ y.1 = (φ y).1) ∧
      EqOn Φ B.Φ (B.bodyTower.support ∪ L) ∧
      (∀ x ∈ B.bodyTower.support ∪ L, Φ =ᶠ[𝓝 x] B.Φ) ∧
      Φ '' (T₃.interiorSupport \ B.bodyTower.interiorSupport) ⊆ Ω_int := by
  classical
  let T := B.bodyTower.Terminal
  let K_base := B.bodyTower.support ∪ L
  have hKcompact : IsCompact K_base := B.bodyTower.compact_support.union hLc
  have hKsub : K_base ⊆ B.W := union_subset B.support_sub_W hLW
  let A_mod : T → Set complexTwoSpace := fun t => B.outletDisk t '' zeroSlice (ball (0 : ℂ) 1)
  have hA_mod_B : ∀ t, Disjoint (A_mod t) K_base := fun t =>
    disjoint_union_right.mpr ⟨B.outletDisk_disj_body t,hLmod t⟩
  have hA_mod_cl : ∀ t, closure (A_mod t) ⊆ B.outletDisk t '' zeroSlice closedUnitDisk := by
    intro t
    have hc : IsCompact (B.outletDisk t '' zeroSlice closedUnitDisk) :=
      (isCompact_closedUnitDisk.prod isCompact_singleton).image_of_continuousOn
        (B.outletDisk_diffeo t).cont
    exact closure_minimal (image_mono (prod_mono ball_subset_closedBall Subset.rfl)) hc.isClosed
  have hA_mod_AA : ∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (closure (A_mod t₁)) (A_mod t₂) := by
    intro t₁ t₂ hne
    refine (disjoint_left.mpr ?_).mono_left (hA_mod_cl t₁)
    rintro y ⟨⟨z,w⟩,⟨hz,hw⟩,rfl⟩ hy₂
    have hw0 : w = 0 := hw; subst hw0
    have hz_le : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz
    rcases hz_le.eq_or_lt with hz1 | hzlt
    · have hatt : (z,(0:ℂ)) ∈ attachingCircle := attachingCircle_iff.mpr ⟨hz1,rfl⟩
      have hmem : B.outletDisk t₁ (z,0) ∈ (B.bodyTower.terminalBoundary t₁).support := by
        rw [(B.outletDisk_germ t₁).eqOn_attachingCircle hatt]
        exact mem_image_of_mem _ hatt
      exact disjoint_left.mp (B.outletDisk_disj_body t₂) hy₂ (B.bodyTower.outlet_subset t₁ hmem)
    · exact disjoint_left.mp (B.outletDisk_pw_disjoint hne)
        (mem_image_of_mem _ (⟨mem_ball_zero_iff.mpr hzlt,rfl⟩ : (z,(0:ℂ)) ∈ zeroSlice (ball 0 1))) hy₂
  obtain ⟨Umod,hUmod,hUsub,hUavoid,hUpair⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 hKcompact.isClosed A_mod hA_mod_B hA_mod_AA
  have hKMclosed : IsClosed (B.Φ '' K_base) :=
    (hKcompact.image_of_continuousOn (B.Φ_smooth.continuousOn.mono hKsub)).isClosed
  let A_M : T → Set M := fun t =>
    (C t).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2)))
  obtain ⟨Vraw,hVraw,hVrawsub,hVrawavoid,hVrawpair⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 hKMclosed A_M hIntClear hIntPair
  let Vt (t : T) := Vraw t ∩ Ω_int
  have hVopen : ∀ t, IsOpen (Vt t) := fun t => (hVraw t).inter hΩint
  have hVcore : ∀ t u, ‖u‖ < 1 → (C t).disc.extMap (euc2ProdToEuc4 (u,0)) ∈ Vt t :=
    fun t u hu => ⟨hVrawsub t ⟨_,⟨(u,0),⟨mem_ball_zero_iff.mpr hu,rfl⟩,rfl⟩,rfl⟩,hInt t u hu⟩
  have hVavoid : ∀ t, Disjoint (Vt t) (B.Φ '' K_base) :=
    fun t => (hVrawavoid t).mono_left inter_subset_left
  have hVpair : Pairwise fun t s => Disjoint (Vt t) (Vt s) :=
    fun _ _ hne => (hVrawpair hne).mono inter_subset_left inter_subset_left
  have hex (t : T) :
      Nonempty (SwarmLevel4StageChart (B.bodyTower.terminalBoundary t) B.Φ
        (B.outletDisk t) (Umod t) Ω (Vt t) 1 1) := by
    obtain ⟨stage,W,Φ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩ :=
      kinkyDisc_oai_stage_in_outletDisk_open_A8 orient (C t).disc
        (fun u hu => (C t).regular (⟨u,hu⟩,⟨0,mem_closedBall_self zero_le_one⟩))
        (C t).dp_open (C t).transverse (C t).no_triple (C t).balance hΩ (hCore t)
        (hVopen t) (hVcore t) (B.bodyTower.terminalBoundary t) B.Φ (C t).germ
        (B.outletDisk t) (B.outletDisk_diffeo t) (B.outletDisk_germ t)
        zero_lt_one zero_lt_one (hUmod t) (hUsub t)
    exact ⟨⟨stage,W,Φ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩⟩
  let S (t : T) := Classical.choice (hex t)
  obtain ⟨T₃,W,Φ,φ,ha,hl,hat,hsupp,hint,hWo,hVo,hWsub,hΩsub,hφ,hcd,hbij,hinv,hEq,hGerm,hStages⟩ :=
    exists_swarm_level3_graft_chart_ST B.bodyTower B.bodyTower_admissible B.bodyTower_hasLevels
      B.openW B.Φ B.Φ_smooth B.Φ_bij B.injOn_Φ L hLc hKsub Ω hBΩ
      B.outletDisk Umod Vt hUmod hUavoid hUpair hVopen hVavoid hVpair
      (fun _ => 1) (fun _ => 1) S
  refine ⟨T₃,W,Φ,φ,ha,hl,hat,?_,hWo,hVo,hWsub,hΩsub,hφ,hcd,hbij,hinv,hEq,hGerm,?_⟩
  · rw [hsupp]; exact subset_union_left
  · rintro _ ⟨x,hx,rfl⟩
    rw [hint] at hx
    obtain ⟨t,ht⟩ := mem_iUnion.mp (hx.1.resolve_left hx.2)
    rw [hStages t ((S t).stage.nostrict ht)]
    exact ((S t).interior_room (mem_image_of_mem _ ht)).2

#print axioms swarm_actual_stage2_torus_sub_body
#print axioms swarm_actual_stage3_extended_cap
#print axioms BodyStagesChart_ST.capIndexEquiv_terminalOfFactors
#print axioms swarm_actual_stage3_extended_cap_family
#print axioms swarm_actual_threeLevel_of_extended_core_separation

end ActualCap
end Poincare4DModern.Core
