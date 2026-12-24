import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_SeamRelativeAssembly4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The remaining preparation is now entirely Level-4 disk data on
the actual re-rooted three-level chart. It does not ask for Item 1
again. The open room contains the compact chart and disk cores, not
the excluded old outer seam of the fixed collar. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff Manifold

section Prep
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}

structure SwarmRouteBLevel4Only_ST {k : OG.κ}
    (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k) (Ω : Set M) where
  openΩ : IsOpen Ω
  chart_carrier_sub : T.Φ '' (T.tower.support ∪ T.L) ⊆ Ω
  D_o : T.tower.Terminal → ambientSelfMap
  U_mod : T.tower.Terminal → Set complexTwoSpace
  V_t : T.tower.Terminal → Set M
  model_open : ∀ t, IsOpen (U_mod t)
  model_avoid : ∀ t, Disjoint (U_mod t) (T.tower.support ∪ T.L)
  model_pair : Pairwise fun t s => Disjoint (U_mod t) (U_mod s)
  room_open : ∀ t, IsOpen (V_t t)
  room_avoid : ∀ t, Disjoint (V_t t) (T.Φ '' (T.tower.support ∪ T.L))
  room_pair : Pairwise fun t s => Disjoint (V_t t) (V_t s)
  room_collar : ∀ t, Disjoint (V_t t) (T.collar.collarMap '' outerCollarClosedHalf)
  room_obstacle : ∀ t, Disjoint (V_t t) OG.obstacleWExt
  F : ∀ t, SwarmLevel4OutletDisk P.orient OG.obstacleWExt (T.tower.terminalBoundary t) T.Φ (D_o t) (U_mod t)
  disk_core : ∀ t, range (F t).disc.disc.core ⊆ Ω
  disk_interior : ∀ t u, ‖u‖ < 1 → (F t).disc.disc.extMap (euc2ProdToEuc4 (u,0)) ∈ V_t t
  δ : T.tower.Terminal → ℝ
  ε : T.tower.Terminal → ℝ
  δ_pos : ∀ t, 0 < δ t
  ε_pos : ∀ t, 0 < ε t

def SwarmRouteBLevel4Only_ST.toUniv {k : OG.κ}
    {T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k} {Ω : Set M}
    (F : SwarmRouteBLevel4Only_ST T Ω) :
    SwarmRouteBLocalPreparation P.orient (OG.b_W k)
      ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) univ OG.obstacleWExt where
  tower := T.tower
  admissible := T.admissible
  levels := T.levels
  W₀ := T.W
  ψ := T.Φ
  openW := T.openW
  smooth := T.smooth
  regular := T.regular
  inj := T.injective
  L := T.L
  compactL := T.compactL
  base_sub := T.base_sub
  image_sub := subset_univ _
  openA := isOpen_univ
  innerBoundary := T.innerBoundary
  collar := T.collar
  collar_sub := subset_univ _
  R := T.R
  R_pos := T.R_pos
  t₀ := T.t₀
  t₀_lt := T.t₀_lt
  product_eq := T.product_eq
  old_inner_far := T.old_inner_far
  base_clear := T.base_clear
  D_o := F.D_o
  U_mod := F.U_mod
  V_t := F.V_t
  model_open := F.model_open
  model_avoid := F.model_avoid
  model_pair := F.model_pair
  room_open := F.room_open
  room_avoid := F.room_avoid
  room_pair := F.room_pair
  room_collar := F.room_collar
  room_obstacle := F.room_obstacle
  F := F.F
  disk_core := fun _ => subset_univ _
  disk_interior := F.disk_interior
  δ := F.δ
  ε := F.ε
  δ_pos := F.δ_pos
  ε_pos := F.ε_pos

theorem swarm_level4_only_assembly
    (T : ∀ k, SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    (Ω : OG.κ → Set M)
    (F : ∀ k, SwarmRouteBLevel4Only_ST (T k) (Ω k))
    (hΩ_sub : ∀ k, Ω k ∪ range (T k).collar.collarMap ⊆ N₀ k ∪ OG.obstacleWExtᶜ)
    (ε_int : ControlRadius)
    (hΩ_small : ∀ k, HasControlDiameter r ε_int (Ω k ∪ range (T k).collar.collarMap))
    (hΩ_lf : LocallyFinite fun k => Ω k ∪ range (T k).collar.collarMap)
    (hPair : Pairwise fun k l => Disjoint (F k).toUniv.carrier (F l).toUniv.carrier) :
    ∃ A : OG.κ → Set M,
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ k, A k ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
      (∀ k, HasControlDiameter r ε_int (A k)) ∧
      ∃ C : OG.κ → OAIInwardTowerChart M,
        (∀ k, (C k).V ⊆ A k) ∧
        (∀ k, Nonempty (OAIWhitneyFixedCollar (OG.b_W k) (A k)
          ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) (C k))) := by
  exact swarm_routeB_assembly_of_seamRelative_carriers P.orient OG.b_W
    (fun k => (OG.outerCollar k).collarMap '' outerCollarInnerOpen) N₀ Ω
      (fun k => (F k).toUniv) (fun k => (F k).openΩ)
      (fun k => (F k).chart_carrier_sub) (fun k => (F k).disk_core)
      hΩ_sub hΩ_small hΩ_lf hPair

end Prep
#print axioms swarm_level4_only_assembly
end Poincare4DModern.Core
