import Poincare4DModern.Core.OAI_A8_ThreeLevelP1CBridge4D
import Poincare4DModern.Core.OAI_P1C_PreparedRootTori4D
import Poincare4DModern.Core.P1BFAB2_GermRefutation4D
import OAI.AlgebraicTopology.VanKampen.Winding

/-!
# Swarm Adversarial Audit — Decision 15 / Frontier #5 Route (a) Obstructions

Machine-checked obstructions supporting the **NO-GO on Route (a)** and **GO on Route (b)**
ruling for Frontier #5 (`P1BSeparatedGeometricTowerAssemblyV3` / `_v2`, Decision 15):

1. **`A8SecondLayerFillChartExtension` obstructions**:
   - `not_a8SecondLayerFillChartExtension_of_no_C2_chart_on_fill`: if any controlled second-layer
     fill `F i j : C(ClosedD2, M)` covers a subset admitting no open neighborhood homeomorphic to
     an open subset of `ℂ²` (e.g., an embedded `ℂP¹ ⊂ ℂP²` or `S² ∨ S² ⊂ S² × S²`, whose nonzero
     intersection form cannot embed in any open `V_mod ⊆ ℂ²`), then
     `¬ Nonempty (A8SecondLayerFillChartExtension Q idx C F)`.
   - `not_a8SecondLayerFillChartExtension_of_no_C2_chart_on_dual`: same when a root dual sphere
     `Q.dual (idx i)` admits no open `ℂ²`-embeddable neighborhood.
   - `not_a8SecondLayerFillChartExtension_of_compact_open_cover`: if any fill `F i j` covers a
     nonempty compact open subset `U ⊆ M` (in particular, a surjective continuous fill onto a
     compact connected 4-manifold component), then `V_mod` contains a nonempty compact clopen
     subset of `ℂ²`, contradicting connectedness and noncompactness of `ℂ²`.

2. **`P1CPreparedRootTorusGeometry` & `TorusFillings` simple-connectivity obstruction**:
   - `not_inessentialIn_puncturedComplexTwoSpace`: on the open non-simply-connected subset
     `V_punc := {p : complexTwoSpace | p.2 ≠ 0} ⊆ ℂ²` (modeling any finite-stage regular
     neighborhood with a double point), `¬ InessentialIn V_punc V_punc`, proved directly via
     OAI's `loopClass_isPathTransport`, `IsPathTransport.pullback`, and `punct_positive`.
   - `not_torusFillings_of_not_inessential` and `not_p1cPreparedRootTorusGeometry_of_not_inessential`:
     on ANY open `V ⊆ ℂ²` with `¬ InessentialIn V V` (in particular `V_punc`), BOTH
     `TorusFillings V W D` and `P1CPreparedRootTorusGeometry G` are **uninhabitable** (even for
     empty `I`!).

3. **FAB2 vacuity confirmation**:
   - Re-exports `Poincare4DModern.Core.FAB2AssemblyData_inhabitation_refuted` confirming that
     `FAB2AssemblyData b` is unconditionally uninhabitable.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Final

open Set Function Filter Topology Metric
open Poincare4DModern.Core Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open OAI.AlgebraicTopology.VanKampen
open scoped Topology ContDiff Manifold

/-! ## Section 1: Obstructions to `A8SecondLayerFillChartExtension` -/

/-- If a controlled second-layer fill `F i j` has no open neighborhood in `M` homeomorphic to
an open subset of `ℂ²`, then `A8SecondLayerFillChartExtension Q idx C F` is uninhabitable. -/
theorem not_a8SecondLayerFillChartExtension_of_no_C2_chart_on_fill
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
    (F : ∀ i : I, (C i).ct.tower.Terminal → C(ClosedD2, M))
    (i : I) (j : (C i).ct.tower.Terminal)
    (hNoChart : ¬ ∃ (V_M : Set M) (V_mod : Set complexTwoSpace),
      IsOpen V_M ∧ IsOpen V_mod ∧ Set.range (F i j) ⊆ V_M ∧ Nonempty (V_M ≃ₜ V_mod)) :
    ¬ Nonempty (A8SecondLayerFillChartExtension Q idx C F) := by
  rintro ⟨E⟩
  exact hNoChart ⟨E.V_M, E.V_mod, E.openV_M, E.openV_mod, E.fills_sub_VM i j, ⟨E.chart⟩⟩

/-- If a root dual sphere core `Q.dual (idx i)` has no open neighborhood in `M` homeomorphic
to an open subset of `ℂ²`, then `A8SecondLayerFillChartExtension Q idx C F` is uninhabitable. -/
theorem not_a8SecondLayerFillChartExtension_of_no_C2_chart_on_dual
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
    (F : ∀ i : I, (C i).ct.tower.Terminal → C(ClosedD2, M))
    (i : I)
    (hNoChart : ¬ ∃ (V_M : Set M) (V_mod : Set complexTwoSpace),
      IsOpen V_M ∧ IsOpen V_mod ∧ Set.range (Q.dual (idx i)).core ⊆ V_M ∧ Nonempty (V_M ≃ₜ V_mod)) :
    ¬ Nonempty (A8SecondLayerFillChartExtension Q idx C F) := by
  rintro ⟨E⟩
  exact hNoChart ⟨E.V_M, E.V_mod, E.openV_M, E.openV_mod, E.dual_sub_VM i, ⟨E.chart⟩⟩

/-- `complexTwoSpace` (`ℂ × ℂ`) is not compact. -/
private lemma not_isCompact_univ_complexTwoSpace :
    ¬ IsCompact (Set.univ : Set complexTwoSpace) := by
  intro hc
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : complexTwoSpace)
  let z : complexTwoSpace := (((max R 0 + 1 : ℝ) : ℂ), 0)
  have hmem : z ∈ Metric.closedBall (0 : complexTwoSpace) R := hR (mem_univ z)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have hge : max R 0 + 1 ≤ ‖z‖ := by
    have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
    have h2 : ‖z.1‖ = max R 0 + 1 := by
      dsimp only [z]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  linarith [le_max_left R 0]

/-- No nonempty compact open subset `U ⊆ M` can lie inside an open `V_M ⊆ M` homeomorphic to
an open subset `V_mod ⊆ ℂ²`, because its image would be a nonempty compact clopen subset of
the connected noncompact space `ℂ²`. -/
theorem not_open_C2_chart_containing_compact_open
    {M : Type} [TopologicalSpace M]
    {U V_M : Set M} {V_mod : Set complexTwoSpace}
    (hU_ne : U.Nonempty) (hU_open : IsOpen U) (hU_comp : IsCompact U)
    (hU_sub : U ⊆ V_M) (hV_mod_open : IsOpen V_mod)
    (e : V_M ≃ₜ V_mod) : False := by
  let U_sub : Set V_M := (Subtype.val : V_M → M) ⁻¹' U
  have hU_sub_open : IsOpen U_sub := hU_open.preimage continuous_subtype_val
  have hU_sub_comp : IsCompact U_sub :=
    IsInducing.subtypeVal.isCompact_preimage' hU_comp (by rwa [Subtype.range_coe_subtype])
  let W : Set complexTwoSpace := (Subtype.val : V_mod → complexTwoSpace) '' (e '' U_sub)
  have hW_ne : W.Nonempty := by
    obtain ⟨x, hx⟩ := hU_ne
    exact ⟨(e ⟨x, hU_sub hx⟩).1, ⟨e ⟨x, hU_sub hx⟩, ⟨⟨x, hU_sub hx⟩, hx, rfl⟩, rfl⟩⟩
  have hW_comp : IsCompact W :=
    (hU_sub_comp.image e.continuous).image continuous_subtype_val
  have hW_closed : IsClosed W := hW_comp.isClosed
  have hW_open : IsOpen W :=
    hV_mod_open.isOpenMap_subtype_val _ (e.isOpenMap _ hU_sub_open)
  have hW_univ : W = Set.univ :=
    IsClopen.eq_univ ⟨hW_closed, hW_open⟩ hW_ne
  exact not_isCompact_univ_complexTwoSpace (hW_univ ▸ hW_comp)

/-- If a controlled second-layer fill `F i j` covers a nonempty compact open subset `U ⊆ M`
(for example, a surjective continuous fill onto a compact connected component of `M`), then
`A8SecondLayerFillChartExtension Q idx C F` is uninhabitable. -/
theorem not_a8SecondLayerFillChartExtension_of_compact_open_cover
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
    (F : ∀ i : I, (C i).ct.tower.Terminal → C(ClosedD2, M))
    (i : I) (j : (C i).ct.tower.Terminal)
    {U : Set M} (hU_ne : U.Nonempty) (hU_open : IsOpen U) (hU_comp : IsCompact U)
    (hU_sub : U ⊆ Set.range (F i j)) :
    ¬ Nonempty (A8SecondLayerFillChartExtension Q idx C F) := by
  rintro ⟨E⟩
  exact not_open_C2_chart_containing_compact_open hU_ne hU_open hU_comp
    (hU_sub.trans (E.fills_sub_VM i j)) E.openV_mod E.chart

/-! ## Section 2: `InessentialIn V V` Obstruction for `TorusFillings` & `P1CPreparedRootTorusGeometry` -/

/-- The open non-simply-connected subset `ℂ × (ℂ \ {0}) ⊆ ℂ²`, modeling a finite-stage regular
neighborhood carrying a single non-trivial loop (e.g., from a double point of a cap or disc). -/
def puncturedComplexTwoSpace : Set complexTwoSpace :=
  {p : complexTwoSpace | p.2 ≠ 0}

lemma isOpen_puncturedComplexTwoSpace : IsOpen puncturedComplexTwoSpace :=
  isOpen_ne.preimage continuous_snd

/-- `InessentialIn V V` fails on `puncturedComplexTwoSpace = ℂ × (ℂ \ {0})`: the coordinate
loop `(0, exp(2πit))` has winding number `1 ≠ 0` under the pulled-back fundamental-group path
transport of `ℂ \ {0}`. -/
theorem not_inessentialIn_puncturedComplexTwoSpace :
    ¬ InessentialIn puncturedComplexTwoSpace puncturedComplexTwoSpace := by
  intro hIness
  let proj : complexTwoSpace → PuncturedPlane :=
    fun p => if h : p.2 ≠ 0 then ⟨p.2, h⟩ else unitPoint
  have hproj_cont : ContinuousOn proj puncturedComplexTwoSpace := by
    rw [IsEmbedding.subtypeVal.continuousOn_iff]
    exact continuous_snd.continuousOn.congr fun p hp => by
      change (proj p).1 = p.2
      have hne : p.2 ≠ 0 := hp
      simp only [proj, dite_eq_left hne]
  let H : (timeParameter → complexTwoSpace) → BasedLoopClass unitPoint :=
    fun p => loopTransport unitPoint (proj ∘ p)
  have hH_trans : IsPathTransport puncturedComplexTwoSpace H :=
    (loopClass_isPathTransport unitPoint).pullback hproj_cont (mapsTo_univ proj _)
  let γ : timeParameter → complexTwoSpace := fun t => (0, (punctGen t).1)
  have hγ_cont : ContinuousInto γ puncturedComplexTwoSpace :=
    ⟨continuous_const.prodMk (continuous_subtype_val.comp punctGen.continuous),
      fun t => (punctGen t).2⟩
  have hγ_ends : γ 0 = γ 1 := by
    change ((0 : ℂ), (punctGen 0).1) = ((0 : ℂ), (punctGen 1).1)
    rw [punctGen.source, punctGen.target]
  have htriv : H γ = 1 := hIness H hH_trans hγ_cont hγ_ends
  have hcomp : proj ∘ γ = (punctGen : timeParameter → PuncturedPlane) := by
    funext t
    change proj (0, (punctGen t).1) = punctGen t
    simp only [proj, dite_eq_left (punctGen t).2, Subtype.coe_eta]
  have hloop : loopTransport unitPoint (punctGen : timeParameter → PuncturedPlane) = 1 := by
    simpa only [H, hcomp] using htriv
  rw [loopClass_eq unitPoint punctGen] at hloop
  have hrefl : pathToLoopClass unitPoint punctGen = pathToLoopClass unitPoint (Path.refl unitPoint) :=
    hloop.trans (pathToLoopClass_refl unitPoint unitPoint).symm
  have hmk : Path.Homotopic.Quotient.mk punctGen =
      Path.Homotopic.Quotient.mk (Path.refl unitPoint) :=
    (pathToLoopClass_detect unitPoint (Joined.refl unitPoint) _ _).mp hrefl
  have hwind : punctIso (toLoop (Path.Homotopic.Quotient.mk punctGen)) =
      punctIso (toLoop (Path.Homotopic.Quotient.mk (Path.refl unitPoint))) :=
    congrArg (fun q => punctIso (toLoop q)) hmk
  rw [punct_positive] at hwind
  have h1 : toLoop (Path.Homotopic.Quotient.mk (Path.refl unitPoint)) = 1 := toLoop_refl
  rw [h1, map_one] at hwind
  have h01 : (1 : ℤ) = 0 := Multiplicative.ofAdd.injective hwind
  exact one_ne_zero h01

/-- On any `V ⊆ ℂ²` with `¬ InessentialIn V V`, `TorusFillings V W D` is uninhabitable. -/
theorem not_torusFillings_of_not_inessential
    {V W : Set complexTwoSpace} {J : Type} {D : J → twoTorus → complexTwoSpace}
    (hNotIness : ¬ InessentialIn V V) :
    ¬ TorusFillings V W D :=
  fun hT => hNotIness hT.inessential

/-- In particular, `TorusFillings puncturedComplexTwoSpace W D` is unconditionally false. -/
theorem not_torusFillings_puncturedComplexTwoSpace
    {W : Set complexTwoSpace} {J : Type} {D : J → twoTorus → complexTwoSpace} :
    ¬ TorusFillings puncturedComplexTwoSpace W D :=
  not_torusFillings_of_not_inessential not_inessentialIn_puncturedComplexTwoSpace

/-- On ANY `V ⊆ ℂ²` with `¬ InessentialIn V V` (for example `puncturedComplexTwoSpace`, or
any finite-stage regular neighborhood containing a double point), `P1CPreparedRootTorusGeometry G`
is unconditionally **uninhabitable** (even for empty `I`!). -/
theorem not_p1cPreparedRootTorusGeometry_of_not_inessential
    {I : Type} [Finite I] {V : Set complexTwoSpace}
    (G : TowerFamily I V)
    (hNotIness : ¬ InessentialIn V V) :
    ¬ Nonempty (P1CPreparedRootTorusGeometry G) := by
  rintro ⟨P⟩
  obtain ⟨D, hD, _⟩ := P.rootTori (J := Empty) Empty.elim
  exact hNotIness hD.inessential

/-- Concrete corollary: `P1CPreparedRootTorusGeometry G` is uninhabitable on
`puncturedComplexTwoSpace = ℂ × (ℂ \ {0})`. -/
theorem not_p1cPreparedRootTorusGeometry_puncturedComplexTwoSpace
    {I : Type} [Finite I] (G : TowerFamily I puncturedComplexTwoSpace) :
    ¬ Nonempty (P1CPreparedRootTorusGeometry G) :=
  not_p1cPreparedRootTorusGeometry_of_not_inessential G not_inessentialIn_puncturedComplexTwoSpace

/-! ## Section 3: Re-verification of FAB2 `FAB2AssemblyData` Uninhabitability -/

/-- Re-exports the unconditional refutation of `FAB2AssemblyData b`. -/
theorem not_fab2AssemblyData_swarm
    {M : Type} [TopologicalSpace M] {K : Set M} (b : FramedDiskBoundary M K) :
    ¬ Nonempty (FAB2AssemblyData b) :=
  FAB2AssemblyData_inhabitation_refuted b

end Poincare4DModern.Final

#print axioms Poincare4DModern.Final.not_a8SecondLayerFillChartExtension_of_no_C2_chart_on_fill
#print axioms Poincare4DModern.Final.not_a8SecondLayerFillChartExtension_of_no_C2_chart_on_dual
#print axioms Poincare4DModern.Final.not_a8SecondLayerFillChartExtension_of_compact_open_cover
#print axioms Poincare4DModern.Final.not_inessentialIn_puncturedComplexTwoSpace
#print axioms Poincare4DModern.Final.not_torusFillings_puncturedComplexTwoSpace
#print axioms Poincare4DModern.Final.not_p1cPreparedRootTorusGeometry_of_not_inessential
#print axioms Poincare4DModern.Final.not_p1cPreparedRootTorusGeometry_puncturedComplexTwoSpace
#print axioms Poincare4DModern.Final.not_fab2AssemblyData_swarm
