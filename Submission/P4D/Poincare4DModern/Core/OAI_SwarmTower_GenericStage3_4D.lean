import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_RerootedHeight2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The signed cap extension and third-level graft depend only on the
actual height-two body and its balanced cap family, not on the original
root label of the frozen V2 handoff. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff Manifold
section Generic
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    {G : SmoothModelHeight2Grope4D b}

def swarmGenericCapIndex (G : SmoothModelHeight2Grope4D b) (j : Fin G.stage1.toThickened.genus)
    (f : TorusFactor) (l : Fin (stage2SurfaceOf_ST G j f).toThickened.genus)
    (a : TorusFactor) : Height2CapIndex G :=
  match f with
  | .first => ⟨.inl j, match a with | .first => .inl l | .second => .inr l⟩
  | .second => ⟨.inr j, match a with | .first => .inl l | .second => .inr l⟩

omit [SecondCountableTopology M] in
theorem swarm_generic_stage2_torus_sub_body
    (G : SmoothModelHeight2Grope4D b) (j : Fin G.stage1.toThickened.genus) (f : TorusFactor)
    (l : Fin (stage2SurfaceOf_ST G j f).toThickened.genus) :
    (stage2SurfaceOf_ST G j f).torusMap l '' modelPuncturedTorus4D ⊆
      G.toEmbeddedCappedGrope4D.bodyCarrier := by
  have hsub : (stage2SurfaceOf_ST G j f).torusMap l '' modelPuncturedTorus4D ⊆
      (stage2SurfaceOf_ST G j f).toThickened.thickening := by
    rw [(stage2SurfaceOf_ST G j f).thickening_eq]
    exact fun x hx => Or.inr (mem_iUnion.mpr ⟨l,hx⟩)
  intro x hx
  have h := hsub hx
  cases f with
  | first => exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j,h⟩))
  | second => exact Or.inr (mem_iUnion.mpr ⟨j,h⟩)

def BodyStagesChart_ST.genericTerminalOfFactors
    {U_body : Set M} (B : BodyStagesChart_ST G U_body)
    (j : Fin G.stage1.toThickened.genus) (f : TorusFactor)
    (l : Fin (stage2SurfaceOf_ST G j f).toThickened.genus) (a : TorusFactor) :
    B.bodyTower.Terminal :=
  let o₁ := uncappedOutlet_A8 B.r₁ (B.siteEquiv₁ j) f
  let o₂ := uncappedOutlet_A8 (B.r₂ o₁) (B.siteEquiv₂ j f l) a
  ⟨o₁,o₂,()⟩

theorem BodyStagesChart_ST.capIndexEquiv_genericTerminalOfFactors
    {U_body : Set M} (B : BodyStagesChart_ST G U_body)
    (j : Fin G.stage1.toThickened.genus) (f : TorusFactor)
    (l : Fin (stage2SurfaceOf_ST G j f).toThickened.genus) (a : TorusFactor) :
    B.capIndexEquiv (B.genericTerminalOfFactors j f l a) = swarmGenericCapIndex G j f l a := by
  apply B.capIndexEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  cases f <;> cases a <;> rfl

structure SwarmGenericStage3Cap (orient : SmoothOrientation4D M)
    {U_body : Set M} (B : BodyStagesChart_ST G U_body)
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

structure SwarmBalancedCapFamily (G : SmoothModelHeight2Grope4D b)
    (orient : SmoothOrientation4D M) (Ω Ω_int : Set M) where
  cap : ∀ i : Height2CapIndex G, SmoothCap4D (height2CapBoundary G i)
  cap_sub : ∀ i, range (cap i).disc.framing ⊆ Ω
  cap_open_int : ∀ i, (cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ Ω_int
  cap_open_body : ∀ i, Disjoint ((cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    G.toEmbeddedCappedGrope4D.bodyCarrier
  cap_transverse_tripleFree : ∀ i,
    (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → discCoreMap4D (cap i).disc u = discCoreMap4D (cap i).disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D (cap i).disc) (discCoreMap4D (cap i).disc) u v) ∧
    (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2, discCoreMap4D (cap i).disc u = discCoreMap4D (cap i).disc v →
      discCoreMap4D (cap i).disc u = discCoreMap4D (cap i).disc w → u = v ∨ u = w ∨ v = w)
  cap_balance : ∀ i, discSelfInterSignSum orient (cap i).disc = 0
  frame_pair : Pairwise fun i j => Disjoint (range (cap i).disc.framing) (range (cap j).disc.framing)
  body_sub : G.toEmbeddedCappedGrope4D.bodyCarrier ⊆ Ω
  sector_int : ∀ i, swarmCapSector G i false ⊆ Ω_int

theorem swarm_generic_stage3_signed_cap
    {orient : SmoothOrientation4D M} {Ω Ω_int : Set M} (E : SwarmBalancedCapFamily G orient Ω Ω_int)
    {U_body : Set M} (B : BodyStagesChart_ST G U_body)
    (j : Fin G.stage1.toThickened.genus) (f : TorusFactor)
    (l : Fin (stage2SurfaceOf_ST G j f).toThickened.genus) (a : TorusFactor) :
    let t := B.genericTerminalOfFactors j f l a
    let i := swarmGenericCapIndex G j f l a
    let S := stage2SurfaceOf_ST G j f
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
      discSelfInterSignSum orient D = 0 ∧
      (orderedDPSet4D (discCoreMap4D D)).ncard =
        (orderedDPSet4D (discCoreMap4D (E.cap i).disc)).ncard ∧
      range D.core ⊆
        (E.cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪
          (S.torusMap l '' modelPuncturedTorus4D) ∧
      (D.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2)))) ⊆
        (E.cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪
          swarmCapSector G i false := by
  intro t i S
  let C : SmoothCap4D (match a with | .first => S.toThickened.basisA l | .second => S.toThickened.basisB l) :=
    by cases f <;> cases a <;> exact E.cap i
  have hC : C.disc.extMap = (E.cap i).disc.extMap := by cases f <;> cases a <;> rfl
  have hCframe : (C.disc.framing : StandardHandle → M) = (E.cap i).disc.framing := by
    cases f <;> cases a <;> rfl
  have hCbal : discSelfInterSignSum orient C.disc = discSelfInterSignSum orient (E.cap i).disc := by
    cases f <;> cases a <;> rfl
  have hdisj : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (S.torusMap l '' modelPuncturedTorus4D) := by
    rw [hCframe]
    exact (E.cap_open_body i).mono_right (swarm_generic_stage2_torus_sub_body G j f l)
  obtain ⟨htr,hno⟩ := E.cap_transverse_tripleFree i
  have hMap : discCoreMap4D C.disc = discCoreMap4D (E.cap i).disc := by
    unfold discCoreMap4D
    rw [hC]
  obtain ⟨K_col,b_col,D,hg,hreg,_,hopen,htrans,htriple,hbal,hcard,hsub,hclass⟩ :=
    extend_cap_across_torus_collar_ST S (B.E₂_atlas j f) l a C hdisj orient
      (by rw [hMap]; exact htr) (by rw [hMap]; exact hno)
  have hgerm := B.outlet_germ_atlas j f l a
  refine ⟨K_col,b_col,D,hgerm.trans hg,hreg,hopen,htrans,htriple,
    hbal.trans (hCbal.trans (E.cap_balance i)),?_,?_,?_⟩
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

theorem swarm_generic_stage3_signed_cap_family
    {orient : SmoothOrientation4D M} {Ω Ω_int : Set M} (E : SwarmBalancedCapFamily G orient Ω Ω_int) {U_body : Set M} (B : BodyStagesChart_ST G U_body) :
    ∃ C : ∀ t : B.bodyTower.Terminal, SwarmGenericStage3Cap orient B t,
      (∀ t, range (C t).disc.core ⊆ Ω) ∧
      (∀ t, (orderedDPSet4D (discCoreMap4D (C t).disc)).ncard =
        (orderedDPSet4D (discCoreMap4D (E.cap (B.capIndexEquiv t)).disc)).ncard) ∧
      (∀ t, (C t).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))) ⊆
        (E.cap (B.capIndexEquiv t)).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪
          swarmCapSector G (B.capIndexEquiv t) false) := by
  have hlocal (j : Fin G.stage1.toThickened.genus) (f : TorusFactor)
      (l : Fin (stage2SurfaceOf_ST G j f).toThickened.genus) (a : TorusFactor) :
      ∃ C : SwarmGenericStage3Cap orient B (B.genericTerminalOfFactors j f l a),
        range C.disc.core ⊆ Ω ∧
        (orderedDPSet4D (discCoreMap4D C.disc)).ncard =
          (orderedDPSet4D (discCoreMap4D (E.cap
            (B.capIndexEquiv (B.genericTerminalOfFactors j f l a))).disc)).ncard ∧
        C.disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))) ⊆
          (E.cap (B.capIndexEquiv (B.genericTerminalOfFactors j f l a))).disc.framing ''
            {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪
          swarmCapSector G (B.capIndexEquiv (B.genericTerminalOfFactors j f l a)) false := by
    obtain ⟨K_col,b_col,D,hg,hreg,hopen,htr,hn,hbal,hcard,hsub,hclass⟩ :=
      swarm_generic_stage3_signed_cap E B j f l a
    refine ⟨⟨K_col,b_col,D,hg,hreg,hopen,htr,hn,hbal⟩,?_,?_,?_⟩
    · apply hsub.trans
      exact union_subset ((image_subset_range _ _).trans (E.cap_sub _))
        ((swarm_generic_stage2_torus_sub_body G j f l).trans
          E.body_sub)
    · rw [B.capIndexEquiv_genericTerminalOfFactors]
      exact hcard
    · rw [B.capIndexEquiv_genericTerminalOfFactors]
      exact hclass
  have aux (t : B.bodyTower.Terminal) :
      ∃ C : SwarmGenericStage3Cap orient B t, range C.disc.core ⊆ Ω ∧
        (orderedDPSet4D (discCoreMap4D C.disc)).ncard =
          (orderedDPSet4D (discCoreMap4D (E.cap (B.capIndexEquiv t)).disc)).ncard ∧
        C.disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))) ⊆
          (E.cap (B.capIndexEquiv t)).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪
          swarmCapSector G (B.capIndexEquiv t) false := by
    let i := B.capIndexEquiv t
    have hi : B.capIndexEquiv t = i := rfl
    rcases i with ⟨j,l⟩
    cases j with
    | inl j =>
      cases l with
      | inl l =>
        have ht : t = B.genericTerminalOfFactors j .first l .first :=
          B.capIndexEquiv.injective (hi.trans (B.capIndexEquiv_genericTerminalOfFactors j .first l .first).symm)
        rw [ht]
        exact hlocal j .first l .first
      | inr l =>
        have ht : t = B.genericTerminalOfFactors j .first l .second :=
          B.capIndexEquiv.injective (hi.trans (B.capIndexEquiv_genericTerminalOfFactors j .first l .second).symm)
        rw [ht]
        exact hlocal j .first l .second
    | inr j =>
      cases l with
      | inl l =>
        have ht : t = B.genericTerminalOfFactors j .second l .first :=
          B.capIndexEquiv.injective (hi.trans (B.capIndexEquiv_genericTerminalOfFactors j .second l .first).symm)
        rw [ht]
        exact hlocal j .second l .first
      | inr l =>
        have ht : t = B.genericTerminalOfFactors j .second l .second :=
          B.capIndexEquiv.injective (hi.trans (B.capIndexEquiv_genericTerminalOfFactors j .second l .second).symm)
        rw [ht]
        exact hlocal j .second l .second
  choose C hC hCard hClass using aux
  exact ⟨C,hC,hCard,hClass⟩


theorem swarm_generic_threeLevel_controlled_of_extended_core_separation
    (orient : SmoothOrientation4D M)
    {U_body : Set M} (B : BodyStagesChart_ST G U_body)
    (C : ∀ t : B.bodyTower.Terminal, SwarmGenericStage3Cap orient B t)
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
      Φ '' (T₃.interiorSupport \ B.bodyTower.interiorSupport) ⊆ Ω_int ∧
      (∀ j : T₃.Terminal, Φ '' (T₃.terminalBoundary j).support ⊆ Ω_int) := by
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
  obtain ⟨T₃,W,Φ,φ,ha,hl,hat,hsupp,hint,hWo,hVo,hWsub,hΩsub,hφ,hcd,hbij,hinv,hEq,hGerm,hStages,hTerm⟩ :=
    exists_swarm_level3_controlled_graft_chart_ST B.bodyTower B.bodyTower_admissible B.bodyTower_hasLevels
      B.openW B.Φ B.Φ_smooth B.Φ_bij B.injOn_Φ L hLc hKsub Ω hBΩ
      B.outletDisk Umod Vt hUmod hUavoid hUpair hVopen hVavoid hVpair
      (fun _ => 1) (fun _ => 1) S
  refine ⟨T₃,W,Φ,φ,ha,hl,hat,?_,hWo,hVo,hWsub,hΩsub,hφ,hcd,hbij,hinv,hEq,hGerm,?_,?_⟩
  · rw [hsupp]; exact subset_union_left
  · rintro _ ⟨x,hx,rfl⟩
    rw [hint] at hx
    obtain ⟨t,ht⟩ := mem_iUnion.mp (hx.1.resolve_left hx.2)
    rw [hStages t ((S t).stage.nostrict ht)]
    exact ((S t).interior_room (mem_image_of_mem _ ht)).2

  · intro j
    exact (hTerm j).trans (iUnion_subset fun t => inter_subset_right)


theorem swarm_exists_generic_actual_threeLevel
    {orient : SmoothOrientation4D M} {Ω Ω_int : Set M}
    (E : SwarmBalancedCapFamily G orient Ω Ω_int)
    (hΩ : IsOpen Ω) (hΩint : IsOpen Ω_int) :
    ∃ (B : BodyStagesChart_ST G Ω) (t R : ℝ)
      (T₃ : Tower) (W : Set complexTwoSpace) (Φ : complexTwoSpace → M)
      (φ : (Φ '' W) ≃ₜ W),
      3/4 < t ∧ t < 1 ∧ 0 < R ∧ R ≤ B.R_in ∧
      T₃.Admissible ∧ T₃.HasLevels [.uncapped,.uncapped,.partiallyCapped] ∧
      T₃.attachingBoundary = B.bodyTower.attachingBoundary ∧
      B.bodyTower.support ⊆ T₃.support ∧
      IsOpen W ∧ IsOpen (Φ '' W) ∧ T₃.support ∪ swarmIncomingGuard t R ⊆ W ∧ Φ '' W ⊆ Ω ∧
      (∀ z : W, Φ z.1 = (φ.symm z).1) ∧
      ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W ∧
      (∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)) ∧
      (∃ Ξ : M → complexTwoSpace,
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Ξ (Φ '' W) ∧
        ∀ y : Φ '' W, Ξ y.1 = (φ y).1) ∧
      (∀ u v : Euc2, t ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        let z : complexTwoSpace := (oaiEuc2Iso u, R • oaiEuc2Iso v)
        z ∈ swarmIncomingGuard t R ∧ T₃.attachingBoundary.chart z = z ∧
          Φ z = G.stage1.baseMap (euc2ProdToEuc4 (u,(2*R) • v))) ∧
      (∀ x ∈ B.bodyTower.support ∪ swarmIncomingGuard t R, Φ =ᶠ[𝓝 x] B.Φ) ∧
      Φ '' (T₃.interiorSupport \ B.bodyTower.interiorSupport) ⊆ Ω_int ∧
      (∀ j : T₃.Terminal, Φ '' (T₃.terminalBoundary j).support ⊆ Ω_int) := by
  obtain ⟨B,hBodySector⟩ := exists_bodyStagesChart_sector_ST G hΩ E.body_sub
  obtain ⟨t,R,htq,ht,hR,hRle,_,hLW,hLmod,hLroot,hProd⟩ := swarm_body_exists_incoming_guard B
  let L := swarmIncomingGuard t R
  obtain ⟨C,hCore,_,hClass⟩ := swarm_generic_stage3_signed_cap_family E B
  have hPairCore : ∀ t s, t ≠ s → Disjoint
        (closure ((C t).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2)))))
        ((C s).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2)))) := by
    intro t s hne
    let i := B.capIndexEquiv s
    let j := B.capIndexEquiv t
    have hij : i ≠ j := fun h => hne (B.capIndexEquiv.injective h).symm
    exact (swarm_cap_envelopes_disjoint_closure (E.cap i).disc (E.cap j).disc
      (hClass s) (hClass t)
      (swarm_capSector_strict_sub_closed G i) (swarm_capSector_strict_sub_closed G j)
      (swarm_capSector_sub_body G i true) (swarm_capSector_sub_body G j true)
      (swarm_capSector_closed_compact G j).isClosed (swarm_capSector_boundary G j)
      (E.frame_pair hij) (E.cap_open_body i) (E.cap_open_body j)
      (swarm_capSector_disjoint_other_closed G i j hij)).symm
  have hBΩ : B.Φ '' B.W ⊆ Ω := by
    rintro _ ⟨z,hz,rfl⟩
    exact B.V_sub_U (B.Φ_mapsTo_V hz)
  have hInt : ∀ j u, ‖u‖ < 1 → (C j).disc.extMap (euc2ProdToEuc4 (u,0)) ∈ Ω_int := by
    intro j u hu
    rcases hClass j ⟨_,⟨(u,0),⟨mem_ball_zero_iff.mpr hu,rfl⟩,rfl⟩,rfl⟩ with h | h
    · exact E.cap_open_int _ h
    · exact E.sector_int _ h
  have hLbody : B.Φ '' L ⊆ G.toEmbeddedCappedGrope4D.bodyCarrier :=
    hLroot.trans (subset_union_left.trans subset_union_left)
  have hClear : ∀ j, Disjoint
      ((C j).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))))
      (B.Φ '' (B.bodyTower.support ∪ L)) := by
    intro j
    rw [image_union]
    apply Disjoint.mono_left (hClass j)
    apply disjoint_union_left.mpr
    refine ⟨(E.cap_open_body _).mono_right (union_subset B.body_image_sub hLbody),?_⟩
    exact disjoint_union_right.mpr ⟨hBodySector _,(swarm_capSector_disjoint_stage1 G _).mono_right hLroot⟩
  obtain ⟨T,W,Φ,φ,ha,hl,hatt,hsub,hWo,hVo,hWL,hVΩ,hφ,hcd,hbij,hinv,hEq,hGerm,hInt3,hTerm⟩ :=
    swarm_generic_threeLevel_controlled_of_extended_core_separation orient B C L
      (swarmIncomingGuard_compact t R) hLW hLmod hΩ hΩint
      hBΩ hCore hInt hClear hPairCore
  refine ⟨B,t,R,T,W,Φ,φ,htq,ht,hR,hRle,ha,hl,hatt,hsub,hWo,hVo,hWL,hVΩ,hφ,hcd,hbij,hinv,?_,hGerm,hInt3,hTerm⟩
  intro u v hu hu1 hv
  obtain ⟨hz,hchart,hΦ⟩ := hProd u v hu hu1 hv
  refine ⟨hz,?_,?_⟩
  · rw [hatt]; exact hchart
  · rw [hEq (Or.inr hz)]; exact hΦ


#print axioms swarm_exists_generic_actual_threeLevel
#print axioms swarm_generic_stage2_torus_sub_body
#print axioms BodyStagesChart_ST.capIndexEquiv_genericTerminalOfFactors
#print axioms swarm_generic_stage3_signed_cap
#print axioms swarm_generic_stage3_signed_cap_family
#print axioms swarm_generic_threeLevel_controlled_of_extended_core_separation
end Generic
end Poincare4DModern.Core
