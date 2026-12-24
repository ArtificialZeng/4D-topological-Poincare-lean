import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1B_Level4DualResolve4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Route (b) last-level separation in the actual manifold, using the
A8 local stage construction independently at each selected .second
outlet. No common chart of the manifold or of the second-layer fillers
is asserted. The input is the genuine smooth already core-separated
balanced disk family with compatible attaching germs; its construction
from the V3 duals and the three-level tower is a separate geometric seam. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Function Filter Topology
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Locally finite compact separated cores have locally finite open
rooms with pairwise disjoint closures, inside any prescribed open rooms.
In particular control-diameter and obstacle constraints on those rooms
are not lost. This also handles an infinite locally finite index set. -/
theorem swarm_level4_separate_rooms
    {M J : Type*} [MetricSpace M] (L U : J → Set M)
    (hc : ∀ j, IsCompact (L j)) (hlf : LocallyFinite L)
    (hpw : Pairwise (fun j l => Disjoint (L j) (L l)))
    (ho : ∀ j, IsOpen (U j)) (hsub : ∀ j, L j ⊆ U j) :
    ∃ A : J → Set M, (∀ j, IsOpen (A j)) ∧
      (∀ j, L j ⊆ A j) ∧ (∀ j, A j ⊆ U j) ∧
      Pairwise (fun j l => Disjoint (closure (A j)) (closure (A l))) ∧
      LocallyFinite (fun j => closure (A j)) := by
  obtain ⟨V,hVo,hLV,hVp,hVlf,_,_,_⟩ :=
    exists_locallyFinite_disjoint_controlled_thickenings
      (r := fun _ : M => (0 : HalfLine)) continuous_const
      (K := ∅) isClosed_empty L hc (fun _ => disjoint_empty _) hpw hlf
      (fun _ => 1) (fun _ => zero_lt_one)
  let A (j : J) := V j ∩ U j
  have hcl (j : J) : closure (A j) ⊆ closure (V j) :=
    closure_mono inter_subset_left
  exact ⟨A,fun j => (hVo j).inter (ho j),fun j x hx => ⟨hLV j hx,hsub j hx⟩,
    fun _ => inter_subset_right,fun _ _ h => (hVp h).mono (hcl _) (hcl _),
    hVlf.subset hcl⟩

section Manifold

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Data at one Level-3 outlet in the model preferred by the tower
grafting code. The disk itself lives in M. Both the full and open
disk core requirements are explicit to keep a legal attaching collar
while forbidding interior contacts with old levels. -/
structure SwarmLevel4OutletDisk
    (orient : SmoothOrientation4D M) (K : Set M)
    (g : FramedCircle) (ψ : complexTwoSpace → M)
    (D_o : ambientSelfMap) (U_int_model : Set complexTwoSpace) where
  b : FramedDiskBoundary M K
  disc : SmoothCap4D b
  dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
    discCoreMap4D disc.disc u = discCoreMap4D disc.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1
  transverse : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
    discCoreMap4D disc.disc u = discCoreMap4D disc.disc v →
    IsManifoldTransverseAt 4 (discCoreMap4D disc.disc) (discCoreMap4D disc.disc) u v
  no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
    discCoreMap4D disc.disc u = discCoreMap4D disc.disc v →
    discCoreMap4D disc.disc u = discCoreMap4D disc.disc w → u = v ∨ u = w ∨ v = w
  balanced : discSelfInterSignSum orient disc.disc = 0
  collar : ψ ∘ g.chart =ᶠ[𝓝ˢ attachingCircle]
    disc.disc.extMap ∘ complexTwoToEuc4CLE_A8
  D_diffeo : DiffeoOn D_o (zeroSlice closedUnitDisk)
  D_germ : SameBoundaryGerm D_o g.chart
  model_open : IsOpen U_int_model
  model_disk : D_o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_int_model

/-- Precisely the smooth chart handoff of a resolved, partially capped
last stage, including the actual attaching germ in the manifold and in
the model. All .first caps belong to stage.interiorSupport. -/
structure SwarmLevel4StageChart (g : FramedCircle)
    (ψ : complexTwoSpace → M) (D_o : ambientSelfMap) (U_int_model : Set complexTwoSpace)
    (A V : Set M) (δ ε : ℝ) where
  stage : TowerStage .partiallyCapped
  W : Set complexTwoSpace
  Φ : complexTwoSpace → M
  open_W : IsOpen W
  support_subset : stage.support ⊆ W
  interior_box : stage.interiorSupport ⊆ D_o '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε)
  interior_model : stage.interiorSupport ⊆ U_int_model
  W_box : W ⊆ D_o '' (ball (0 : ℂ) (1 + δ) ×ˢ ball (0 : ℂ) ε)
  smooth : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W
  injective : InjOn Φ W
  regular : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y)
  open_image : ∀ U ⊆ W, IsOpen U → IsOpen (Φ '' U)
  room : Φ '' W ⊆ A
  interior_room : Φ '' stage.interiorSupport ⊆ V
  manifold_germ : Φ =ᶠ[𝓝ˢ g.support] ψ
  model_germ : SameBoundaryGerm stage.surface.attachingBoundary.chart g.chart
  boundary_support : stage.surface.attachingBoundary.support = g.support

/-- Resolve a balanced smooth manifold-side disk into the actual A8
partially capped stage, with exact germ and double-point count. All
charts are obtained in the manifold, not by assuming a chart around
the full three-level tower plus the filling. -/
theorem swarm_level4_resolve_outlet
    {orient : SmoothOrientation4D M} {K : Set M}
    {g : FramedCircle} {ψ : complexTwoSpace → M} {D_o : ambientSelfMap}
    {U_int_model : Set complexTwoSpace}
    (F : SwarmLevel4OutletDisk orient K g ψ D_o U_int_model)
    {A V : Set M} (hA : IsOpen A) (hV : IsOpen V)
    (hCore : range F.disc.disc.core ⊆ A)
    (hInt : ∀ u : Euc2, ‖u‖ < 1 → F.disc.disc.extMap (euc2ProdToEuc4 (u,0)) ∈ V)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ C : SwarmLevel4StageChart g ψ D_o U_int_model A V δ ε,
      2 * C.stage.surface.sites.sites.ncard =
        (orderedDPSet4D (discCoreMap4D F.disc.disc)).ncard := by
  obtain ⟨stage,W,Φ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ :=
    kinkyDisc_oai_stage_in_outletDisk_open_A8 orient F.disc.disc
      (fun u hu => F.disc.bij_fderiv (⟨u,hu⟩,⟨0,mem_closedBall_self zero_le_one⟩))
      F.dp_open F.transverse F.no_triple F.balanced
      hA hCore hV hInt g ψ F.collar D_o F.D_diffeo F.D_germ hδ hε F.model_open F.model_disk
  exact ⟨⟨stage,W,Φ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩,h15⟩

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- All second outlets of the obtained model stage have null *full*
frame loops and no extra outlet rotation. This is the existing OAI
notion, distinct from the integer normal Euler obstruction. -/
theorem swarm_level4_stage_freeOutlet
    {g : FramedCircle} {ψ : complexTwoSpace → M} {D_o : ambientSelfMap}
    {U : Set complexTwoSpace} {A V : Set M} {δ ε : ℝ}
    (C : SwarmLevel4StageChart g ψ D_o U A V δ ε)
    (p : C.stage.surface.sites.sites) :
    HasNullFrameLoop (C.stage.surface.outgoingBoundary (p,.second)).chart ∧
      C.stage.surface.outletRotation (p,.second) = 1 :=
  ⟨(C.stage.surface.outgoingBoundary (p,.second)).nullFrameLoop,
    C.stage.freeFactorUntwisted (p,.second) (Or.inr rfl)⟩

/-- Parallel last-level realization. The input disks are already
core-separated (they may have self-double-points). From this genuinely
weaker requirement than separated stage charts, obtain disjoint FULL
open chart rooms and all resolved partial caps via the local A8 theorem.
Both the control bound and all specified old-body exclusions survive. -/
theorem swarm_level4_separatedStages
    {J : Type} (orient : SmoothOrientation4D M) (K Old : Set M)
    (g : J → FramedCircle) (ψ : J → complexTwoSpace → M)
    (D_o : J → ambientSelfMap) (U_mod : J → Set complexTwoSpace)
    (F : ∀ j, SwarmLevel4OutletDisk orient K (g j) (ψ j) (D_o j) (U_mod j))
    (U V : J → Set M) (hU : ∀ j, IsOpen (U j)) (hV : ∀ j, IsOpen (V j))
    (hUK : ∀ j, Disjoint (U j) K)
    (hVOld : ∀ j, Disjoint (V j) Old)
    {r : M → HalfLine} {ε_int : ControlRadius}
    (hsmall : ∀ j, HasControlDiameter r ε_int (U j))
    (hCore : ∀ j, range (F j).disc.disc.core ⊆ U j)
    (hInt : ∀ j u, ‖u‖ < 1 → (F j).disc.disc.extMap (euc2ProdToEuc4 (u,0)) ∈ V j)
    (hLF : LocallyFinite (fun j => range (F j).disc.disc.core))
    (hPw : Pairwise (fun j l => Disjoint (range (F j).disc.disc.core) (range (F l).disc.disc.core)))
    (δ ε : J → ℝ) (hδ : ∀ j, 0 < δ j) (hε : ∀ j, 0 < ε j) :
    ∃ (A : J → Set M)
      (C : ∀ j, SwarmLevel4StageChart (g j) (ψ j) (D_o j) (U_mod j)
        (A j) (V j ∩ A j) (δ j) (ε j)),
      (∀ j, IsOpen (A j)) ∧
      (∀ j, A j ⊆ U j) ∧
      (∀ j, HasControlDiameter r ε_int (A j)) ∧
      (∀ j, Disjoint (A j) K) ∧
      Pairwise (fun j l => Disjoint (closure (A j)) (closure (A l))) ∧
      LocallyFinite (fun j => closure (A j)) ∧
      Pairwise (fun j l => Disjoint ((C j).Φ '' (C j).stage.support)
        ((C l).Φ '' (C l).stage.support)) ∧
      (∀ j, Disjoint ((C j).Φ '' (C j).stage.interiorSupport) Old) ∧
      (∀ j, 2 * (C j).stage.surface.sites.sites.ncard =
        (orderedDPSet4D (discCoreMap4D (F j).disc.disc)).ncard) := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨A,hAo,hCA,hAU,hAp,hALF⟩ :=
    swarm_level4_separate_rooms (fun j => range (F j).disc.disc.core) U
      (fun j => isCompact_range (F j).disc.disc.core.continuous) hLF hPw hU hCore
  have hi (j : J) (u : Euc2) (hu : ‖u‖ < 1) :
      (F j).disc.disc.extMap (euc2ProdToEuc4 (u,0)) ∈ V j ∩ A j := by
    refine ⟨hInt j u hu,hCA j ?_⟩
    let p : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu.le⟩
    exact ⟨p,((F j).disc.disc.extMap_eq (p,⟨0,mem_closedBall_self zero_le_one⟩)).symm⟩
  choose C hcount using fun j =>
    swarm_level4_resolve_outlet (F j) (hAo j) ((hV j).inter (hAo j))
      (hCA j) (hi j) (hδ j) (hε j)
  have hCS (j : J) : (C j).Φ '' (C j).stage.support ⊆ A j :=
    (image_mono (C j).support_subset).trans (C j).room
  exact ⟨A,C,hAo,hAU,fun j => (hsmall j).mono (hAU j),
    fun j => (hUK j).mono_left (hAU j),hAp,hALF,
    fun j l h => (hAp h).mono ((hCS j).trans subset_closure) ((hCS l).trans subset_closure),
    fun j => (hVOld j).mono_left ((C j).interior_room.trans inter_subset_left),
    hcount⟩

end Manifold

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarm_level4_separate_rooms
#print axioms Poincare4DModern.Core.swarm_level4_resolve_outlet
#print axioms Poincare4DModern.Core.swarm_level4_stage_freeOutlet
#print axioms Poincare4DModern.Core.swarm_level4_separatedStages
