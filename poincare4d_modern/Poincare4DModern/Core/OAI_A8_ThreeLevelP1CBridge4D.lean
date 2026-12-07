import Poincare4DModern.Core.OAI_A8_ThreeLevelTowerChart4D
import Poincare4DModern.Core.OAIControlledMeridianFills4D
import Poincare4DModern.Core.OAI_P1C_SecondLayer4D
import Poincare4DModern.Core.OAI_P1C_PreparedRootTori4D
import OAI.DifferentialTopology.Handles.TowerCoordinates
import OAI.DifferentialTopology.Handles.DiskFillingCriterion

/-!
# W2-A8 Continuation 1 — Module 3: 3-Level P1C Input Producer & Exact Composition

Defines and proves W2-A8's claimed Prop `Poincare4DModern.Core.A8ThreeLevelTowerFamilyProducer`
(announced in `coord_lead/W2/INTERFACE_NOTES.md:2386`, SIGNED by W2-P1C at 14:28Z):

From:
- (a) A9's 2-level body-stage realizations (`OAIBodyStagesWithOutletDisks_A8`),
- (b) P1B's item-3 balanced separated first-layer caps (`V3BalancedCoreCaps Q`),
- (c) A8's 3-level gluing (`exists_threeLevel_collaredTower_chart_of_V3BalancedCoreCaps_A8`),
- (d) P1B's compiled second-layer controlled fills (`exists_secondLayer_controlledFills`) and
      root dual spheres (`Q.dual k`) transported into a common open model region `V ⊆ complexTwoSpace`
      via the Decision-15-honest chart extension `A8SecondLayerFillChartExtension`,

produces `G : TowerFamily I V` satisfying ALL FIVE exact hypotheses of `P1CSecondLayerSeparated`
(`Poincare4DModern/Core/OAI_P1C_SecondLayer4D.lean:25`), inside the `ε_T`-control-small region.

Also proves exact type-level composition with BOTH P1C consumers:
- `exists_inwardTowerCharts_of_threeLevel_and_p1c_A8` (composing with `P1CSecondLayerSeparated`), and
- `exists_inwardTowerCharts_of_preparedRootTori_A8` (composing with P1C's compiled Decision-15
  `P1CPreparedRootTorusGeometry.exists_cappingPattern`, zero extra assumptions),
yielding pairwise-disjoint 4-level `OAIInwardTowerChart M`s (`HasLevels Tower.cappingPattern`).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology
open OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold

/-! ## Section 1: Pushing forward `Tower` and `annularCollar_A8` along global diffeomorphisms -/

section PushforwardHelpers

/-- Explicit equivalence between `(x.map h).Terminal` and `x.Terminal`. -/
def towerMapTerminalEquiv_A8 {f : ambientSelfMap} (h : IsDiffeomorphism f) :
    ∀ x : Tower, (x.map h).Terminal ≃ x.Terminal
  | .terminal _ => Equiv.refl Unit
  | .attach _ a => Equiv.sigmaCongrRight fun i => towerMapTerminalEquiv_A8 h (a i)

lemma towerMap_terminalCircle_A8 {f : ambientSelfMap} (h : IsDiffeomorphism f) :
    ∀ (x : Tower) (j : (x.map h).Terminal),
      ((x.map h).terminalBoundary j).circle = f ∘ (x.terminalBoundary (towerMapTerminalEquiv_A8 h x j)).circle
  | .terminal _, _ => rfl
  | .attach _ a, ⟨i, j⟩ => towerMap_terminalCircle_A8 h (a i) j

/-- Push forward the standard annular collar `annularCollar_A8` by a global diffeomorphism `e`
into any open `V ⊆ complexTwoSpace` containing `e '' annularCollarSet_A8 R` and avoiding
`e '' annularCollarRim_A8 R`. -/
def annularCollarMap_A8 {e : ambientSelfMap} (he : IsDiffeomorphism e)
    {V : Set complexTwoSpace} {R : ℝ} (hR : 1 < R)
    (hV_open : IsOpen V)
    (h_sub : e '' annularCollarSet_A8 R ⊆ V)
    (h_rim : Disjoint V (e '' annularCollarRim_A8 R)) : Collar V where
  boundary := standardFramedCircle_A8.map he
  support := e '' annularCollarSet_A8 R
  containsBoundary := by
    change (e ∘ id) '' attachingCircle ⊆ e '' annularCollarSet_A8 R
    rw [Function.comp_id]
    refine image_mono ?_
    rintro ⟨z, w⟩ hp
    rw [attachingCircle_iff] at hp
    exact ⟨hp.1.ge, hp.1.symm ▸ hR, hp.2⟩
  subset := h_sub
  openComplement := by
    have heq : V \ (e '' annularCollarSet_A8 R) = V \ (e '' closedAnnularCollarSet_A8 R) := by
      ext y
      simp only [Set.mem_sdiff]
      constructor
      · rintro ⟨hV, hnot⟩
        refine ⟨hV, ?_⟩
        rintro ⟨⟨z, w⟩, ⟨h1, hle, hw⟩, rfl⟩
        rcases hle.eq_or_lt with heqR | hltR
        · exact disjoint_left.mp h_rim hV ⟨(z, w), ⟨heqR, hw⟩, rfl⟩
        · exact hnot ⟨(z, w), ⟨h1, hltR, hw⟩, rfl⟩
      · rintro ⟨hV, hnot⟩
        refine ⟨hV, ?_⟩
        rintro ⟨⟨z, w⟩, ⟨h1, hlt, hw⟩, rfl⟩
        exact hnot ⟨(z, w), ⟨h1, hlt.le, hw⟩, rfl⟩
    rw [heq]
    have he_cont : Continuous e :=
      continuous_iff_continuousAt.mpr fun x => (he.localDiffeoAt x).smoothAt.continuousAt
    have hcomp : IsCompact (e '' closedAnnularCollarSet_A8 R) :=
      (isCompact_closedAnnularCollarSet_A8 R).image he_cont
    exact hV_open.sdiff hcomp.isClosed
  boundaryModel := by
    intro x hx
    have hx_att := attachingCircle_iff.mp hx
    have hop : IsOpen {p : complexTwoSpace | ‖p.1‖ < R} :=
      isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
    have hx_mem : x ∈ {p : complexTwoSpace | ‖p.1‖ < R} := by
      change ‖x.1‖ < R; linarith [hx_att.1]
    filter_upwards [hop.mem_nhds hx_mem] with y hy
    change e y ∈ e '' annularCollarSet_A8 R ↔ y ∈ zeroSlice {z : ℂ | 1 ≤ ‖z‖}
    rw [he.bijective.1.mem_set_image]
    simp only [annularCollarSet_A8, zeroSlice, mem_prod, Set.mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hy, h2⟩⟩
  regularInterior := by
    intro y hy
    have hbdy : (standardFramedCircle_A8.map he).support = e '' attachingCircle := by
      change (e ∘ id) '' attachingCircle = _; simp
    rw [hbdy, ← image_sdiff he.bijective.1, annularCollarSet_A8_sdiff_attaching] at hy
    rcases hy with ⟨x, hx, rfl⟩
    refine ⟨e, x, rfl, he.localDiffeoAt x, hx.2.2, ?_⟩
    have hop : IsOpen {p : complexTwoSpace | 1 < ‖p.1‖ ∧ ‖p.1‖ < R} :=
      (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
        (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)
    filter_upwards [hop.mem_nhds ⟨hx.1, hx.2.1⟩] with z hz
    rw [he.bijective.1.mem_set_image]
    simp only [annularCollarSet_A8, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2.2, fun h2 => ⟨hz.1.le, hz.2, h2⟩⟩
  connected := by
    have hbdy : (standardFramedCircle_A8.map he).support = e '' attachingCircle := by
      change (e ∘ id) '' attachingCircle = _; simp
    rw [hbdy, ← image_sdiff he.bijective.1]
    have hbase : IsPreconnected (annularCollarSet_A8 R \ attachingCircle) := by
      have hc := (annularCollar_A8 hR (isClosed_annularCollarRim_A8 R).isOpen_compl
        (fun x hx hrim => hx.2.1.ne hrim.1) disjoint_compl_left).connected
      change IsPreconnected (annularCollarSet_A8 R \ standardFramedCircle_A8.support) at hc
      rwa [standardFramedCircle_A8_support] at hc
    have he_cont : Continuous e :=
      continuous_iff_continuousAt.mpr fun x => (he.localDiffeoAt x).smoothAt.continuousAt
    exact hbase.image e he_cont.continuousOn

lemma annularCollarMap_A8_interiorSupport {e : ambientSelfMap} (he : IsDiffeomorphism e)
    {V : Set complexTwoSpace} {R : ℝ} (hR : 1 < R)
    (hV_open : IsOpen V)
    (h_sub : e '' annularCollarSet_A8 R ⊆ V)
    (h_rim : Disjoint V (e '' annularCollarRim_A8 R)) :
    (annularCollarMap_A8 he hR hV_open h_sub h_rim).interiorSupport =
      e '' (annularCollarSet_A8 R \ attachingCircle) := by
  change e '' annularCollarSet_A8 R \ (e ∘ id) '' attachingCircle = _
  rw [Function.comp_id, image_sdiff he.bijective.1]

/-- Canonical homeomorphism `ClosedD2 ≃ₜ closedUnitDisk` via `oaiEuc2Iso`. -/
def closedD2ToComplexDisk_A8 : ClosedD2 → ℂ := fun u => oaiEuc2Iso u.1

/-- Inverse map `ℂ → ClosedD2` (sending points outside `closedUnitDisk` to `0`). -/
def complexDiskToClosedD2_A8 (z : ℂ) : ClosedD2 :=
  if h : ‖z‖ ≤ 1 then ⟨oaiEuc2Iso.symm z, by simpa [mem_closedBall_zero_iff] using h⟩
  else ⟨0, mem_closedBall_self zero_le_one⟩

lemma continuousOn_complexDiskToClosedD2_A8 :
    ContinuousOn complexDiskToClosedD2_A8 closedUnitDisk := by
  refine IsEmbedding.subtypeVal.continuousOn_iff.mpr ?_
  refine (oaiEuc2Iso.symm.continuous.continuousOn).congr fun z hz => ?_
  have hle : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz
  change (complexDiskToClosedD2_A8 z).1 = oaiEuc2Iso.symm z
  simp [complexDiskToClosedD2_A8, hle]

lemma complexDiskToClosedD2_A8_unitCircle (t : unitCircle) :
    complexDiskToClosedD2_A8 t.1 =
      boundaryS1ToD2 ⟨oaiEuc2Iso.symm t.1, by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact unitSphere.unit t⟩ := by
  have hle : ‖t.1‖ ≤ 1 := (unitSphere.unit t).le
  unfold complexDiskToClosedD2_A8
  rw [dite_eq_left hle]
  rfl

/-- Convert a continuous loop `γ : unitCircle → M` into `C(BoundaryS1, M)` via `oaiEuc2Iso`. -/
def unitCircleLoopToBoundaryS1_A8 {M : Type} [TopologicalSpace M]
    (γ : unitCircle → M) (hγ : Continuous γ) : C(BoundaryS1, M) :=
  ⟨fun z => γ ⟨oaiEuc2Iso z.1, by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.mp z.2⟩,
    hγ.comp ((oaiEuc2Iso.continuous.comp continuous_subtype_val).subtype_mk _)⟩

/-- Pull back a continuous disk filling `F : C(ClosedD2, M)` (whose range lies in `V_M`) along
`chart : V_M ≃ₜ V_mod` to an OAI `SpanningDisk V_mod γ_mod d`. -/
theorem spanningDisk_of_controlledFill_A8
    {M : Type} [TopologicalSpace M]
    {V_M : Set M} {V_mod : Set complexTwoSpace}
    (chart : V_M ≃ₜ V_mod)
    {γ_mod : unitCircle → complexTwoSpace} (_hγ_cont : Continuous γ_mod)
    (hγ_sub : ∀ t : unitCircle, γ_mod t ∈ V_mod)
    (F : C(ClosedD2, M))
    (hF_bdy : ∀ z : BoundaryS1,
      F (boundaryS1ToD2 z) = (chart.symm ⟨γ_mod ⟨oaiEuc2Iso z.1, by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp z.2⟩, hγ_sub _⟩).1)
    (hF_sub : Set.range F ⊆ V_M) :
    ∃ d : ℂ → complexTwoSpace, SpanningDisk V_mod γ_mod d := by
  let d : ℂ → complexTwoSpace := fun z =>
    (chart ⟨F (complexDiskToClosedD2_A8 z), hF_sub ⟨_, rfl⟩⟩).1
  refine ⟨d, ?_, ?_, ?_⟩
  · have hc1 : ContinuousOn (fun z => F (complexDiskToClosedD2_A8 z)) closedUnitDisk :=
      F.continuous.comp_continuousOn continuousOn_complexDiskToClosedD2_A8
    have hc2 : ContinuousOn (fun z => (⟨F (complexDiskToClosedD2_A8 z), hF_sub ⟨_, rfl⟩⟩ : V_M)) closedUnitDisk :=
      IsEmbedding.subtypeVal.continuousOn_iff.mpr hc1
    exact (continuous_subtype_val.comp chart.continuous).comp_continuousOn hc2
  · intro z _
    exact (chart ⟨F (complexDiskToClosedD2_A8 z), hF_sub ⟨_, rfl⟩⟩).2
  · funext t
    change (chart ⟨F (complexDiskToClosedD2_A8 t.1), hF_sub ⟨_, rfl⟩⟩).1 = γ_mod t
    let z : BoundaryS1 := ⟨oaiEuc2Iso.symm t.1, by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact unitSphere.unit t⟩
    have hsub : F (complexDiskToClosedD2_A8 t.1) = (chart.symm ⟨γ_mod t, hγ_sub t⟩).1 := by
      rw [complexDiskToClosedD2_A8_unitCircle t, hF_bdy z]
      congr 1; apply congrArg chart.symm; apply Subtype.ext; apply congrArg γ_mod
      apply Subtype.ext; exact oaiEuc2Iso.apply_symm_apply t.1
    have hpt : (⟨F (complexDiskToClosedD2_A8 t.1), hF_sub ⟨_, rfl⟩⟩ : V_M) =
        chart.symm ⟨γ_mod t, hγ_sub t⟩ := Subtype.ext hsub
    rw [hpt, chart.apply_symm_apply]

end PushforwardHelpers

/-! ## Section 2: Decision-15-Honest Chart Extension & `A8ThreeLevelTowerFamilyProducer` -/

section P1CInputProducer

/-- **Decision-15-honest chart extension for a finite family of 3-level collared tower charts**:
Takes a finite sub-family `I` of 3-level collared charts `C i` (`A8ThreeLevelCollaredChart`) and
places them (via ambient diffeomorphisms `e i`), together with the controlled second-layer fills
`F i` (produced unconditionally by P1B's `exists_secondLayer_controlledFills`) and the actual root
dual spheres `Q.dual (idx i)` (with their transverse squares and regular root paths to the collar),
inside ONE common open model region `V_mod ⊆ complexTwoSpace` with open chart `chart : V_M ≃ₜ V_mod`.

Honors Lead Decision 15: does NOT assume that an arbitrary control-small region of `M` embeds in `ℂ²`;
explicitly isolates the common-chart embeddability of the selected fills and root dual spheres. -/
structure A8SecondLayerFillChartExtension
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    {I : Type} [Finite I] (idx : I → OG.κ)
    {U_body Ω : I → Set M}
    {B : ∀ i : I, OAIBodyStagesWithOutletDisks_A8 (G_W (idx i)) (U_body i)}
    (C : ∀ i : I, A8ThreeLevelCollaredChart (G_W (idx i)) (U_body i) (Ω i)
      (interior (N₀ (idx i)) ∩ OG.obstacleWExtᶜ) (B i))
    (F : ∀ i : I, (C i).ct.tower.Terminal → C(ClosedD2, M)) where
  V_mod : Set complexTwoSpace
  V_M : Set M
  openV_mod : IsOpen V_mod
  openV_M : IsOpen V_M
  chart : V_M ≃ₜ V_mod
  -- Global diffeomorphisms embedding each 3-level chart `(C i)` into disjoint locations of `V_mod`
  e : I → ambientSelfMap
  e_diffeo : ∀ i, IsDiffeomorphism (e i)
  e_W_sub : ∀ i, e i '' (C i).W ⊆ V_mod
  e_rim_disj : ∀ i, Disjoint V_mod (e i '' annularCollarRim_A8 (C i).R_col')
  e_compat : ∀ i (x : complexTwoSpace) (hx : x ∈ (C i).W),
    (chart.symm ⟨e i x, e_W_sub i (mem_image_of_mem _ hx)⟩).1 = (C i).Φ x
  e_support_pw : Pairwise fun i₁ i₂ =>
    Disjoint (e i₁ '' (C i₁).ct.support) (e i₂ '' (C i₂).ct.support)
  -- Controlled second-layer fills `F i j` lie inside `V_M`
  fills_sub_VM : ∀ i j, Set.range (F i j) ⊆ V_M
  -- Actual geometric dual spheres `Q.dual (idx i)` lie inside `V_M`, hit only at `x_hit`,
  -- transversely along a `TransverseSquare`, connected to the exterior collar along `regularLocus`
  dual_sub_VM : ∀ i, Set.range (Q.dual (idx i)).core ⊆ V_M
  dual_hit_unique : ∀ i (u : SphereS2),
    (chart ⟨(Q.dual (idx i)).core u, dual_sub_VM i ⟨u, rfl⟩⟩).1 ∈
      (⋃ l : I, e l '' (C l).ct.support) → u = Q.hitSphere (idx i)
  dual_hit_reg : ∀ i, RegularSheetPoint (⋃ l : I, e l '' (C l).ct.support)
    (chart ⟨(Q.dual (idx i)).core (Q.hitSphere (idx i)), dual_sub_VM i ⟨_, rfl⟩⟩).1
  dual_sq_map : I → coordinatePlane → complexTwoSpace
  dual_sq : ∀ i, TransverseSquare (⋃ l : I, e l '' (C l).ct.support)
    (chart ⟨(Q.dual (idx i)).core (Q.hitSphere (idx i)), dual_sub_VM i ⟨_, rfl⟩⟩).1
    (dual_sq_map i)
  dual_patch : I → coordinatePlane → SphereS2
  dual_patch_cont : ∀ i, ContinuousOn (dual_patch i) centeredSquare
  dual_patch_eq : ∀ i, EqOn (dual_sq_map i)
    (fun q => (chart ⟨(Q.dual (idx i)).core (dual_patch i q), dual_sub_VM i ⟨_, rfl⟩⟩).1)
    centeredSquare
  dual_root_path : I → Set complexTwoSpace
  dual_root_path_conn : ∀ i, IsPreconnected (dual_root_path i)
  dual_root_path_sub : ∀ i,
    dual_root_path i ⊆ V_mod ∩ regularLocus (⋃ l : I, e l '' (C l).ct.support)
  dual_root_path_hit : ∀ i,
    (chart ⟨(Q.dual (idx i)).core (Q.hitSphere (idx i)), dual_sub_VM i ⟨_, rfl⟩⟩).1 ∈ dual_root_path i
  dual_root_path_collar : ∀ i,
    ∃ x_col ∈ e i '' (annularCollarSet_A8 (C i).R_col' \ attachingCircle), x_col ∈ dual_root_path i

/-- **W2-A8 Claimed Prop (`A8ThreeLevelTowerFamilyProducer`)**:
Produces the exact 5-hypothesis input of `P1CSecondLayerSeparated` (`TowerFamily I V` with
`IsOpen V`, `G.PairwiseDisjoint`, `HasLevels [.uncapped, .uncapped, .partiallyCapped]`,
`SpanningDisk` for every terminal boundary, and `HasTrivialMeridian` on every root collar)
inside the `ε_T`-control-small region from:
- (a) A9's 2-level body realizations with disjoint outlet disks (`OAIBodyStagesWithOutletDisks_A8`),
- (b) P1B's item-3 balanced separated first-layer caps (`V3BalancedCoreCaps Q`),
- (c) A8's local kinky-stage gluing (`exists_threeLevel_collaredTower_chart_of_V3BalancedCoreCaps_A8`),
- (d) P1B's compiled `exists_secondLayer_controlledFills` and `Q.dual` transported into `V` via
      `A8SecondLayerFillChartExtension`. -/
def A8ThreeLevelTowerFamilyProducer : Prop :=
  ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (ε_T : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P
      (chainControlRadius
        (chainControlRadius (chainControlRadius
          (chainControlRadius (chainControlRadius ε_T 3 (by omega)) 4 (by omega)) 3 (by omega))
          5 (by omega)) 2 (by omega))
      (chainControlRadius (chainControlRadius ε_T 3 (by omega)) 4 (by omega)))
    (N₀ : OG.κ → Set M)
    (_hN₀_small : ∀ k, HasControlDiameter r
      (gropeHeightRaisingRadius
        (chainControlRadius
          (chainControlRadius (chainControlRadius
            (chainControlRadius (chainControlRadius ε_T 3 (by omega)) 4 (by omega)) 3 (by omega))
            5 (by omega)) 2 (by omega))) (N₀ k))
    (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (E : V3BalancedCoreCaps Q)
    (_hE_pair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)))
    {I : Type} [Finite I] (idx : I → OG.κ)
    {U_body Ω : I → Set M}
    (_hΩ_open : ∀ i, IsOpen (Ω i))
    (_hU_sub_Ω : ∀ i, U_body i ⊆ Ω i)
    (_hN₀_sub_Ω : ∀ i, N₀ (idx i) ⊆ Ω i)
    (B : ∀ i : I, OAIBodyStagesWithOutletDisks_A8 (G_W (idx i)) (U_body i))
    (_h_collar_disj_caps : ∀ i (t : (B i).bodyTower.Terminal),
      Disjoint ((E.cap (idx i) ((B i).capIndexEquiv t)).disc.extMap ''
          (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))))
        ((B i).Φ '' closedAnnularCollarSet_A8 ((1 + (B i).R_col) / 2)))
    (_h_collar_match : ∀ i (t : (B i).bodyTower.Terminal),
      ((B i).Φ ∘ ((B i).bodyTower.terminalBoundary t).chart) =ᶠ[𝓝ˢ attachingCircle]
        ((E.cap (idx i) ((B i).capIndexEquiv t)).disc.extMap ∘ complexTwoToEuc4CLE_A8))
    (_hExt : ∀ (C : ∀ i : I, A8ThreeLevelCollaredChart (G_W (idx i)) (U_body i) (Ω i)
        (interior (N₀ (idx i)) ∩ OG.obstacleWExtᶜ) (B i))
      (F : ∀ i : I, (C i).ct.tower.Terminal → C(ClosedD2, M)),
      (∀ i j z, F i j (boundaryS1ToD2 z) =
        unitCircleLoopToBoundaryS1_A8 ((C i).Φ ∘ ((C i).ct.tower.terminalBoundary j).circle)
          (((C i).Φ_smooth.continuousOn.comp_continuous
            ((C i).ct.tower.terminalBoundary j).continuous_circle
            (fun t => (C i).ct.support_subset_ambient ((C i).ct.outlet_subset j
              (FramedCircle.circle_mem_image _ t))))) z) →
      (∀ i j, Set.range (F i j) ⊆ OG.obstacleWExtᶜ) →
      (∀ i, HasControlDiameter r ε_T (N₀ (idx i) ∪ ⋃ j, Set.range (F i j))) →
      Nonempty (A8SecondLayerFillChartExtension Q idx C F)),
    ∃ (V : Set complexTwoSpace) (V_M : Set M) (G : TowerFamily I V)
      (_chart : V_M ≃ₜ V),
      IsOpen V ∧
      IsOpen V_M ∧
      G.PairwiseDisjoint ∧
      (∀ i, (G i).tower.HasLevels [.uncapped, .uncapped, .partiallyCapped]) ∧
      (∀ j : G.Terminal, ∃ d, SpanningDisk V (G.terminalBoundary j).circle d) ∧
      (∀ i, ∃ x ∈ (G i).collar.interiorSupport, HasTrivialMeridian V G.support x)

/-- **Proof of W2-A8's Claimed Prop (`a8_threeLevelTowerFamilyProducer`)**:
Glues all 3-level collared tower charts via `exists_threeLevel_collaredTower_chart_of_V3BalancedCoreCaps_A8`,
generates all `ε_T`-controlled second-layer disk fills via P1B's compiled `exists_secondLayer_controlledFills`,
transports them into the common open model region `V` via `A8SecondLayerFillChartExtension`,
and derives `SpanningDisk` and `HasTrivialMeridian` on every root collar! -/
theorem a8_threeLevelTowerFamilyProducer : A8ThreeLevelTowerFamilyProducer := by
  intro M _ _ _ _ r δ_geom K ι ε_T P OG N₀ hN₀_small G_W Q E hE_pair I _ idx
    U_body Ω hΩ_open hU_sub_Ω hN₀_sub_Ω B h_collar_disj_caps h_collar_match hExt
  -- Step 1: Build the 3-level collared tower chart `C i` for every `i : I`!
  have hexC (i : I) :
      Nonempty (A8ThreeLevelCollaredChart (G_W (idx i)) (U_body i) (Ω i)
        (interior (N₀ (idx i)) ∩ OG.obstacleWExtᶜ) (B i)) :=
    exists_threeLevel_collaredTower_chart_of_V3BalancedCoreCaps_A8 E hE_pair (idx i)
      (hΩ_open i) (hU_sub_Ω i) (hN₀_sub_Ω i) (B i) (h_collar_disj_caps i) (h_collar_match i)
  let C (i : I) := Classical.choice (hexC i)
  -- Step 2: Apply P1B's compiled `exists_secondLayer_controlledFills` to every `(C i)`'s terminal outlets!
  have hγ_cont (i : I) (j : (C i).ct.tower.Terminal) :
      Continuous ((C i).Φ ∘ ((C i).ct.tower.terminalBoundary j).circle) :=
    (C i).Φ_smooth.continuousOn.comp_continuous
      ((C i).ct.tower.terminalBoundary j).continuous_circle
      (fun t => (C i).ct.support_subset_ambient ((C i).ct.outlet_subset j
        (FramedCircle.circle_mem_image _ t)))
  let γ (i : I) (j : (C i).ct.tower.Terminal) : C(BoundaryS1, M) :=
    unitCircleLoopToBoundaryS1_A8 ((C i).Φ ∘ ((C i).ct.tower.terminalBoundary j).circle) (hγ_cont i j)
  have hexF (i : I) :
      ∃ F_i : (C i).ct.tower.Terminal → C(ClosedD2, M),
        (∀ j z, F_i j (boundaryS1ToD2 z) = γ i j z) ∧
        (∀ j, Set.range (F_i j) ⊆ OG.obstacleWExtᶜ) ∧
        HasControlDiameter r ε_T (N₀ (idx i) ∪ ⋃ j, Set.range (F_i j)) := by
    refine exists_secondLayer_controlledFills ε_T P OG N₀ hN₀_small (idx i) (γ i) ?_ ?_
    · intro j
      rintro _ ⟨z, rfl⟩
      let tz : unitCircle := ⟨oaiEuc2Iso z.1, by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp z.2⟩
      have hmem := (C i).terminal_outlets_sub j (mem_image_of_mem _ (FramedCircle.circle_mem_image _ tz))
      exact interior_subset hmem.1
    · intro j
      rintro _ ⟨z, rfl⟩
      let tz : unitCircle := ⟨oaiEuc2Iso z.1, by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp z.2⟩
      exact ((C i).terminal_outlets_sub j (mem_image_of_mem _ (FramedCircle.circle_mem_image _ tz))).2
  choose F hF_bdy hF_ext hF_diam using hexF
  -- Step 3: Obtain the common-model chart extension `X : A8SecondLayerFillChartExtension`.
  obtain ⟨X⟩ := hExt C F hF_bdy hF_ext hF_diam
  -- Step 4: Push forward every 3-level `CollaredTower` `(C i).ct` along `X.e i` into `X.V_mod`!
  let col (i : I) : Collar X.V_mod :=
    annularCollarMap_A8 (X.e_diffeo i) (C i).R_col'_gt_one X.openV_mod
      ((image_mono ((C i).collar_eq ▸ (C i).ct.collar.subset)).trans (X.e_W_sub i))
      (X.e_rim_disj i)
  let G : TowerFamily I X.V_mod := fun i =>
    { collar := col i
      tower := (C i).ct.tower.map (X.e_diffeo i)
      admissible := (C i).ct.admissible.admissible_image (X.e_diffeo i)
      sameBoundary := by
        change SameBoundaryGerm (((C i).ct.tower.map (X.e_diffeo i)).attachingBoundary.chart)
          ((standardFramedCircle_A8.map (X.e_diffeo i)).chart)
        rw [Tower.map_attachingBoundary]
        exact EventuallyEq.fun_comp (C i).attaching_germ (X.e i)
      occupiesExterior := by
        rw [Tower.map_interiorSupport]
        rintro _ ⟨x, hx, rfl⟩
        have hxW := (C i).ct.occupiesExterior hx
        refine ⟨X.e_W_sub i (mem_image_of_mem _ hxW.1), ?_⟩
        intro hmem
        have hcol_eq : (col i).support = X.e i '' (C i).ct.collar.support := by
          change X.e i '' annularCollarSet_A8 (C i).R_col' = _
          rw [(C i).collar_eq]
        rw [hcol_eq, (X.e_diffeo i).bijective.1.mem_set_image] at hmem
        exact hxW.2 hmem }
  have hGi_supp (i : I) : (G i).support = X.e i '' (C i).ct.support := by
    change (col i).support ∪ ((C i).ct.tower.map (X.e_diffeo i)).support = _
    rw [Tower.map_W]
    have hcol_eq : (col i).support = X.e i '' (C i).ct.collar.support := by
      change X.e i '' annularCollarSet_A8 (C i).R_col' = _; rw [(C i).collar_eq]
    rw [hcol_eq, ← image_union]; rfl
  have hG_supp : G.support = ⋃ l : I, X.e l '' (C l).ct.support := by
    unfold TowerFamily.support
    exact iUnion_congr hGi_supp
  -- Step 5: Verify all 5 exact hypotheses of `P1CSecondLayerSeparated`!
  refine ⟨X.V_mod, X.V_M, G, X.chart, X.openV_mod, X.openV_M, ?_, ?_, ?_, ?_⟩
  · -- (1) `G.PairwiseDisjoint`
    intro i₁ i₂ hne
    rw [hGi_supp i₁, hGi_supp i₂]
    exact X.e_support_pw hne
  · -- (2) `∀ i, (G i).tower.HasLevels [.uncapped, .uncapped, .partiallyCapped]`
    intro i
    exact Tower.hasLevels_map (C i).levels (X.e_diffeo i)
  · -- (3) `∀ j : G.Terminal, ∃ d, SpanningDisk X.V_mod (G.terminalBoundary j).circle d`
    rintro ⟨i, j⟩
    let j₀ : (C i).ct.tower.Terminal := towerMapTerminalEquiv_A8 (X.e_diffeo i) (C i).ct.tower j
    have hcirc_eq : (G.terminalBoundary ⟨i, j⟩).circle =
        X.e i ∘ ((C i).ct.tower.terminalBoundary j₀).circle :=
      towerMap_terminalCircle_A8 (X.e_diffeo i) (C i).ct.tower j
    have hγ_sub : ∀ t : unitCircle, (G.terminalBoundary ⟨i, j⟩).circle t ∈ X.V_mod := fun t =>
      X.e_W_sub i (by
        rw [hcirc_eq]
        exact mem_image_of_mem _ ((C i).ct.support_subset_ambient
          ((C i).ct.outlet_subset j₀ (FramedCircle.circle_mem_image _ t))))
    refine spanningDisk_of_controlledFill_A8 X.chart (G.terminalBoundary ⟨i, j⟩).continuous_circle
      hγ_sub (F i j₀) ?_ (X.fills_sub_VM i j₀)
    intro z
    rw [hF_bdy i j₀ z]
    dsimp only [γ, unitCircleLoopToBoundaryS1_A8, ContinuousMap.coe_mk, Function.comp_apply]
    let t : unitCircle := ⟨oaiEuc2Iso z.1, by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.mp z.2⟩
    have hxW : ((C i).ct.tower.terminalBoundary j₀).circle t ∈ (C i).W :=
      (C i).ct.support_subset_ambient ((C i).ct.outlet_subset j₀ (FramedCircle.circle_mem_image _ t))
    have hEq := X.e_compat i (((C i).ct.tower.terminalBoundary j₀).circle t) hxW
    rw [← hEq]
    congr 1; apply congrArg X.chart.symm; apply Subtype.ext
    exact (congrFun hcirc_eq t).symm
  · -- (4) `∀ i, ∃ x ∈ (G i).collar.interiorSupport, HasTrivialMeridian X.V_mod G.support x`
    intro i
    obtain ⟨x_col, hx_col_mem, hx_col_path⟩ := X.dual_root_path_collar i
    have hx_col_int : x_col ∈ (G i).collar.interiorSupport := by
      change x_col ∈ (col i).interiorSupport
      rw [annularCollarMap_A8_interiorSupport]
      exact hx_col_mem
    refine ⟨x_col, hx_col_int, ?_⟩
    let s_i : C(SphereS2, complexTwoSpace) :=
      ⟨fun u => (X.chart ⟨(Q.dual (idx i)).core u, X.dual_sub_VM i ⟨u, rfl⟩⟩).1,
        continuous_subtype_val.comp (X.chart.continuous.comp
          ((Q.dual (idx i)).core.continuous.subtype_mk _))⟩
    have hs_sub : Set.range s_i ⊆ X.V_mod := by
      rintro _ ⟨u, rfl⟩; exact (X.chart _).2
    rw [hG_supp]
    exact hasTrivialMeridian_of_dualSphere_and_rootPath_A8 X.openV_mod s_i (Q.hitSphere (idx i))
      hs_sub rfl (X.dual_hit_unique i) (X.dual_hit_reg i) (X.dual_sq i)
      (X.dual_patch i) (X.dual_patch_cont i) (X.dual_patch_eq i)
      (X.dual_root_path_conn i) (X.dual_root_path_sub i)
      (X.dual_root_path_hit i) hx_col_path

end P1CInputProducer

/-! ## Section 3: Exact Type-Level Composition with P1C → Pairwise-Disjoint `OAIInwardTowerChart M` -/

section P1CComposition

/-- Helper: extract pairwise-disjoint 4-level `OAIInwardTowerChart M`s inside `V_M` from ANY
4-level `Tower.cappingPattern` pairwise-disjoint `TowerFamily I V` and chart `V_M ≃ₜ V`. -/
theorem exists_inwardTowerCharts_of_cappingPatternFamily_A8
    {M : Type} [TopologicalSpace M]
    {I : Type} [Finite I] {V : Set complexTwoSpace} {V_M : Set M}
    (chart : V_M ≃ₜ V) (hV_open : IsOpen V) (hVM_open : IsOpen V_M)
    (R : TowerFamily I V)
    (hR_pw : R.PairwiseDisjoint)
    (hR_lev : ∀ i, (R i).tower.HasLevels Tower.cappingPattern) :
    ∃ C : I → OAIInwardTowerChart M,
      Pairwise (fun i₁ i₂ => Disjoint (C i₁).V (C i₂).V) ∧
      (∀ i, (C i).V ⊆ V_M) ∧
      (∀ i, (C i).tower = (R i).tower) ∧
      (∀ i, (C i).tower.HasLevels Tower.cappingPattern) := by
  obtain ⟨N, hN_pw, hN_prop⟩ := hR_pw.exists_separated_tower_neighborhoods hV_open
  have hexC (i : I) :
      ∃ C_i : OAIInwardTowerChart M,
        C_i.V = (Subtype.val ∘ chart.symm) '' {z : V | z.1 ∈ N i} ∧
        C_i.W = N i ∧ C_i.tower = (R i).tower := by
    have hNi_open : IsOpen (N i) := (hN_prop i).1
    have hNi_sub : N i ⊆ V := (hN_prop i).2.1
    have hTi_sub : (R i).tower.support ⊆ N i := (hN_prop i).2.2.1
    let S_i : Set V := {z : V | z.1 ∈ N i}
    have hSi_open : IsOpen S_i := hNi_open.preimage continuous_subtype_val
    let V_i : Set M := (Subtype.val ∘ chart.symm) '' S_i
    have hVi_open : IsOpen V_i :=
      (hVM_open.isOpenEmbedding_subtypeVal.comp chart.symm.isOpenEmbedding).isOpenMap _ hSi_open
    have hVi_sub : V_i ⊆ V_M := by
      rintro _ ⟨z, _, rfl⟩; exact (chart.symm z).2
    let φ_i : V_i ≃ₜ N i :=
      { toFun := fun y => ⟨(chart ⟨y.1, hVi_sub y.2⟩).1, by
          rcases y.2 with ⟨z, hz, hEq⟩
          have hpt : (⟨y.1, hVi_sub y.2⟩ : V_M) = chart.symm z := Subtype.ext hEq.symm
          rw [hpt, chart.apply_symm_apply]; exact hz⟩
        invFun := fun w => ⟨(chart.symm ⟨w.1, hNi_sub w.2⟩).1, ⟨⟨w.1, hNi_sub w.2⟩, w.2, rfl⟩⟩
        left_inv := fun y => Subtype.ext (by simp)
        right_inv := fun w => Subtype.ext (by simp)
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact continuous_subtype_val.comp (chart.continuous.comp (continuous_subtype_val.subtype_mk _))
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          exact continuous_subtype_val.comp (chart.symm.continuous.comp (continuous_subtype_val.subtype_mk _)) }
    -- Restrict `(R i)` to a `CollaredTower (N i)` (using `N i ⊆ V` and `(R i).tower.support ⊆ N i`)!
    -- Wait: `(R i).collar.support` may extend outside `N i`, so instead restrict to `N i ∩ (R i).collar.support`?
    -- NO! `OAIInwardTowerChart.exists_ofCollaredTower` only uses `t.exists_inward_neighborhood`!
    -- Better: directly apply `(R i).exists_inward_neighborhood hNi_open hNi_sub hTi_sub`!!
    obtain ⟨U_i, hUi_sub, hUi_open, hUi_int, hUi_inw⟩ :=
      (R i).exists_inward_neighborhood hNi_open hNi_sub hTi_sub
    refine ⟨{
      V := V_i
      W := N i
      U := U_i
      chart := φ_i
      openV := hVi_open
      openW := hNi_open
      openU := hUi_open
      U_sub := hUi_sub.trans sdiff_subset
      tower := (R i).tower
      admissible := (R i).admissible
      levels := hR_lev i
      inward := hUi_inw
      interior_sub := hUi_int
      boundary_sub := fun p hp => hTi_sub ((R i).tower.inlet_subset (mem_image_of_mem _ hp))
    }, rfl, rfl, rfl⟩
  choose C hCV hCW hCT using hexC
  refine ⟨C, ?_, ?_, hCT, fun i => hCT i ▸ hR_lev i⟩
  · intro i₁ i₂ hne
    rw [hCV i₁, hCV i₂, disjoint_left]
    rintro y ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hz_eq : z₁ = z₂ := chart.symm.injective (Subtype.ext hEq.symm)
    subst hz_eq
    exact disjoint_left.mp (hN_pw hne) hz₁ hz₂
  · intro i
    rw [hCV i]
    rintro _ ⟨z, _, rfl⟩
    exact (chart.symm z).2

/-- **Exact Composition #1 (with `P1CSecondLayerSeparated`)**:
Takes ANY `(V, V_M, G, chart)` produced by `a8_threeLevelTowerFamilyProducer` (satisfying the 5 exact
hypotheses of `P1CSecondLayerSeparated`) together with `hP1C : P1CSecondLayerSeparated`, and produces
pairwise-disjoint 4-level `OAIInwardTowerChart M`s (`HasLevels Tower.cappingPattern`) inside `V_M`! -/
theorem exists_inwardTowerCharts_of_threeLevel_and_p1c_A8
    {M : Type} [TopologicalSpace M]
    {I : Type} [Finite I] {V : Set complexTwoSpace} {V_M : Set M}
    (chart : V_M ≃ₜ V) (hV_open : IsOpen V) (hVM_open : IsOpen V_M)
    (G : TowerFamily I V)
    (hG_pw : G.PairwiseDisjoint)
    (hG_lev : ∀ i, (G i).tower.HasLevels [.uncapped, .uncapped, .partiallyCapped])
    (hG_span : ∀ j : G.Terminal, ∃ d, SpanningDisk V (G.terminalBoundary j).circle d)
    (hG_mer : ∀ i, ∃ x ∈ (G i).collar.interiorSupport, HasTrivialMeridian V G.support x)
    (hP1C : P1CSecondLayerSeparated) :
    ∃ C : I → OAIInwardTowerChart M,
      Pairwise (fun i₁ i₂ => Disjoint (C i₁).V (C i₂).V) ∧
      (∀ i, (C i).V ⊆ V_M) ∧
      (∀ i, (C i).tower.HasLevels Tower.cappingPattern) ∧
      (∀ i, SameBoundaryGerm (C i).tower.attachingBoundary.chart (G i).collar.boundary.chart) := by
  obtain ⟨z, b, hz⟩ := hP1C G hV_open hG_pw hG_lev hG_span hG_mer
  have hR_lev : ∀ i, (b.extend i).tower.HasLevels Tower.cappingPattern :=
    fun i => b.grade i (hG_lev i) hz
  obtain ⟨C, hpw, hsub, hT, hlev⟩ :=
    exists_inwardTowerCharts_of_cappingPatternFamily_A8 chart hV_open hVM_open b.extend b.fits hR_lev
  refine ⟨C, hpw, hsub, hlev, fun i => ?_⟩
  rw [hT i]
  exact (b.extend i).sameBoundary

/-- **Exact Composition #2 (with P1C's UNCONDITIONAL Decision-15 `P1CPreparedRootTorusGeometry.exists_cappingPattern`)**:
Takes ANY `P_tori : P1CPreparedRootTorusGeometry G` and chart `V_M ≃ₜ V`, and UNCONDITIONALLY produces
pairwise-disjoint 4-level `OAIInwardTowerChart M`s (`HasLevels Tower.cappingPattern`) inside `V_M`! -/
theorem exists_inwardTowerCharts_of_preparedRootTori_A8
    {M : Type} [TopologicalSpace M]
    {I : Type} [Finite I] {V : Set complexTwoSpace} {V_M : Set M}
    (chart : V_M ≃ₜ V) (hVM_open : IsOpen V_M)
    {G : TowerFamily I V} (P_tori : P1CPreparedRootTorusGeometry G) :
    ∃ C : I → OAIInwardTowerChart M,
      Pairwise (fun i₁ i₂ => Disjoint (C i₁).V (C i₂).V) ∧
      (∀ i, (C i).V ⊆ V_M) ∧
      (∀ i, (C i).tower.HasLevels Tower.cappingPattern) ∧
      (∀ i, SameBoundaryGerm (C i).tower.attachingBoundary.chart (G i).collar.boundary.chart) := by
  obtain ⟨R, hR_pw, hR_lev, hR_col, _⟩ := P_tori.exists_cappingPattern
  obtain ⟨C, hpw, hsub, hT, hlev⟩ :=
    exists_inwardTowerCharts_of_cappingPatternFamily_A8 chart P_tori.ambientOpen hVM_open R hR_pw hR_lev
  refine ⟨C, hpw, hsub, hlev, fun i => ?_⟩
  rw [hT i, ← hR_col i]
  exact (R i).sameBoundary

end P1CComposition

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.a8_threeLevelTowerFamilyProducer
#print axioms Poincare4DModern.Core.exists_inwardTowerCharts_of_threeLevel_and_p1c_A8
#print axioms Poincare4DModern.Core.exists_inwardTowerCharts_of_preparedRootTori_A8
