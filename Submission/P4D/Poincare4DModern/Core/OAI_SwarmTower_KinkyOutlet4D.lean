import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_CapCollarExtend4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_V2Interface4D
import Submission.P4D.Poincare4DModern.Core.OAI_A8_LocalStageAttach4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Route (b) local assembly of a Level-3 outlet. The torus-collar
extension is performed before invoking the A8 local stage construction;
the extended cap retains its balance and ordered double-point count. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology
open OAI.DifferentialTopology.Handles
open scoped Manifold ContDiff Topology

/-- Every actual separated cap has the transversality and multiplicity
conditions required by the collar extension, in unrestricted Euc2
coordinates rather than in the subtype of the closed disk. -/
theorem V3BalancedCoreCaps_v2.cap_transverse_tripleFree_ST
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W} (E : V3BalancedCoreCaps_v2 Q N_sep)
    (k : OG.κ) (i : Height2CapIndex (G_W k)) :
    let f := (E.cap k i).disc
    (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D f u = discCoreMap4D f v →
        IsManifoldTransverseAt 4 (discCoreMap4D f) (discCoreMap4D f) u v) ∧
    (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D f u = discCoreMap4D f v →
        discCoreMap4D f u = discCoreMap4D f w → u = v ∨ u = w ∨ v = w) := by
  intro f
  have hcore (u : Euc2) (hu : u ∈ ClosedD2) : discCoreMap4D f u = f.core ⟨u,hu⟩ :=
    f.extMap_eq (⟨u,hu⟩,⟨0,mem_closedBall_self zero_le_one⟩)
  constructor
  · intro u hu v hv hne hEq
    apply (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp
    exact E.cap_sign k i ⟨u,hu⟩ ⟨v,hv⟩
      (fun h => hne (congrArg Subtype.val h)) ((hcore u hu).symm.trans (hEq.trans (hcore v hv)))
  · intro u hu v hv w hw huv huw
    by_cases h1 : u = v
    · exact Or.inl h1
    by_cases h2 : u = w
    · exact Or.inr (Or.inl h2)
    by_cases h3 : v = w
    · exact Or.inr (Or.inr h3)
    exact (E.cap_no_triple k i ⟨u,hu⟩ ⟨v,hv⟩ ⟨w,hw⟩
      (fun h => h1 (congrArg Subtype.val h))
      (fun h => h2 (congrArg Subtype.val h))
      (fun h => h3 (congrArg Subtype.val h))
      ((hcore u hu).symm.trans (huv.trans (hcore v hv)))
      ((hcore u hu).symm.trans (huw.trans (hcore w hw)))).elim

/-- Local balanced-kinky attachment with an explicit torus-seam collar.
The two open rooms are chosen on the manifold side. They must contain
the indicated original cap and torus collar loci; no extension of an
already chosen three-level chart over a meridian filling is asserted. -/
theorem exists_kinkyOutletStage_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) {s_im : Bool}
    (E : IntrinsicStageAtlas_ST S (1 / 8) (by norm_num) (by norm_num) s_im)
    (j : Fin S.toThickened.genus) (f : TorusFactor)
    (C : SmoothCap4D (match f with
      | .first => S.toThickened.basisA j
      | .second => S.toThickened.basisB j))
    (hdisj : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (S.torusMap j '' modelPuncturedTorus4D))
    (orient : SmoothOrientation4D M)
    (htrans : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (htriple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w)
    (hbalance : discSelfInterSignSum orient C.disc = 0)
    {Ω Ω_int : Set M} (hΩ : IsOpen Ω) (hΩint : IsOpen Ω_int)
    (hcap : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ Ω)
    (htor : S.torusMap j '' modelPuncturedTorus4D ⊆ Ω)
    (hcapInt : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ Ω_int)
    (htorInt : ∀ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
      θφ ∈ torusPunctured2D →
      1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 →
      ‖v‖ ≤ 1 → (if (match f with | .first => false | .second => true) then v 0 < 0 else 0 < v 0) →
      S.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) ∈ Ω_int)
    (g : FramedCircle) (ψ : complexTwoSpace → M)
    (hgerm : ψ ∘ g.chart =ᶠ[𝓝ˢ attachingCircle]
      E.Ψ ∘ (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8)
        (by norm_num) (by norm_num)).outletChart
        (oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos (1 / 8) (by norm_num) j) f 1)
    (D_o : ambientSelfMap) (hD : DiffeoOn D_o (zeroSlice closedUnitDisk))
    (hDgerm : SameBoundaryGerm D_o g.chart)
    {δ_box ε_box : ℝ} (hδ : 0 < δ_box) (hε : 0 < ε_box)
    {U_int : Set complexTwoSpace} (hU : IsOpen U_int)
    (hUdisk : D_o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_int) :
    ∃ (stage : TowerStage .partiallyCapped) (W : Set complexTwoSpace) (Φ : complexTwoSpace → M),
      IsOpen W ∧ stage.support ⊆ W ∧
      stage.interiorSupport ⊆ D_o '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_box) ∧
      stage.interiorSupport ⊆ U_int ∧
      W ⊆ D_o '' (ball (0 : ℂ) (1 + δ_box) ×ˢ ball (0 : ℂ) ε_box) ∧
      ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W ∧
      InjOn Φ W ∧
      (∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y)) ∧
      (∀ U ⊆ W, IsOpen U → IsOpen (Φ '' U)) ∧
      Φ '' W ⊆ Ω ∧ Φ '' stage.interiorSupport ⊆ Ω_int ∧
      Φ =ᶠ[𝓝ˢ g.support] ψ ∧
      SameBoundaryGerm stage.surface.attachingBoundary.chart g.chart ∧
      stage.surface.attachingBoundary.support = g.support ∧
      2 * stage.surface.sites.sites.ncard = (orderedDPSet4D (discCoreMap4D C.disc)).ncard := by
  obtain ⟨K_col, b_col, F, hcol, hreg, _, hopen, htr, hno, hsign, hcard, hsub, hclass⟩ :=
    extend_cap_across_torus_collar_ST S E j f C hdisj orient htrans htriple
  have hFint : ∀ u : Euc2, ‖u‖ < 1 → F.extMap (euc2ProdToEuc4 (u,0)) ∈ Ω_int := by
    intro u hu
    rcases hclass u hu with h | ⟨θφ,v,hθ,hd,hv,hs,he⟩
    · exact hcapInt h
    · rw [he]
      exact htorInt θφ v hθ hd hv (by cases f <;> exact hs)
  obtain ⟨stage,W,Φ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ :=
    kinkyDisc_oai_stage_in_outletDisk_open_A8 orient F
      (fun u hu => hreg (⟨u,hu⟩,⟨0,mem_closedBall_self zero_le_one⟩))
      hopen htr hno (hsign.trans hbalance) hΩ
      (hsub.trans (union_subset hcap htor)) hΩint hFint
      g ψ (hgerm.trans hcol) D_o hD hDgerm hδ hε hU hUdisk
  exact ⟨stage,W,Φ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15.trans hcard⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.V3BalancedCoreCaps_v2.cap_transverse_tripleFree_ST
#print axioms Poincare4DModern.Core.exists_kinkyOutletStage_ST
