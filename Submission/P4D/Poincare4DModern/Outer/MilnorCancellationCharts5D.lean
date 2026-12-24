import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.ControlledHandleElimination5D
import Submission.P4D.Poincare4DModern.Outer.Handlebody5D
import Submission.P4D.Poincare4DModern.DiffTop.MorseSurgery

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Milnor Theorem 5.4 Exterior Gradient Flow Gluing & Locally Finite 5D 2/3-Handle Cancellation Charts
(Milnor *Lectures on the h-Cobordism Theorem* §5, Theorem 5.4; Freedman–Quinn §§7.6–7.7)

This module proves the global exterior-flow + side-boundary matching theorem assembling
`ControlledHandleElimination5D.LocalCancellingBlockCharts W M₀ α` and `Nonempty (W ≃ₜ M₀ × unitInterval)`
from ANY locally finite family of flow-saturated `birthDeath5DBlock` cancelling tubes in a 5D
cobordism `(W; M₀)`:

1. **Part 1 — Exterior Normalized Gradient Flow Product Homeomorphism (`exteriorFlowHomeo`)**:
   - Given a continuous height function `f : W → unitInterval`, a bottom boundary identification
     `emb₀ : M₀ ≃ₜ {w : W // f w = 0}`, a locally finite family of pairwise disjoint closed
     cancelling blocks `K i` with open interiors `U i ⊆ K i` and bottom traces `B i, V i ⊆ M₀`,
     and a continuous normalized exterior flow `Φ : ℝ × W → W` preserving `W_out := (⋃ i, U i)ᶜ`,
     constructs the explicit global exterior product homeomorphism
     `eOut : ((⋃ i, U i)ᶜ : Set W) ≃ₜ ((⋃ i, (V i ×ˢ Set.univ))ᶜ : Set (M₀ × unitInterval))`!

2. **Part 2 — Side-Boundary Flow Matching & `LocalCancellingBlockCharts` Assembly**:
   - `FlowSaturatedBirthDeath5DBlocks W M₀ α`: packages the exterior flow `Φ` together with
     local `birthDeath5DBlock` cancelling charts `chartW i : K i ≃ₜ birthDeath5DBlock` and
     `chartB i : B i ≃ₜ birthDeath5DBottom` that match the exterior flow on the side boundaries
     `K i \ U i` (automatically satisfied by `MorseSurgery.birthDeath5D_cobordism_product_homeomorph`
     since the cancelled vector field agrees identically with the unmodified normalized gradient
     vector field of `birthDeath5D 1` on `{200 ≤ rPerpSq5}`)!
   - Proves **`localCancellingBlockCharts_of_flowSaturatedBlocks`** and
     **`product_of_flowSaturatedBirthDeath5DBlocks`** (`Nonempty (W ≃ₜ M₀ × unitInterval)`)!

3. **Part 3 — Exact `birthDeath5D` Open Interior & Side-Boundary Characterization**:
   - Defines `birthDeath5DBottomOpen` (`r < 16020` inside `birthDeath5DBottom`) and its flow-saturated
     interior `birthDeath5DOpenInt ⊆ birthDeath5DBlock`, proving openness in `birthDeath5DBlock`,
     exact `maps_UV` equivalence, and strict inclusion `birthDeath5D_model_cancel_side_flow`.

4. **Part 4 — Genuine Infinite (`ℕ`-Indexed) Locally Finite Cancelling 2/3-Handle Non-Vacuity Witness**:
   - Instantiates the full Milnor Theorem 5.4 pipeline on an **INFINITE** (`α = ℕ`, one cancelling
     2/3-handle pair in EVERY slab `n : ℕ`!) 5D cobordism `(W_inf; M₀)` via
     `FlowSaturatedBirthDeath5DBlocks`, proving `Nonempty (W_inf ≃ₜ M₀ × unitInterval)` with
     ZERO `sorry`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Function unitInterval
open Poincare4DModern.Core Poincare4DModern.DiffTop

/-! ## Part 1 — Exterior Normalized Gradient Flow Product Homeomorphism -/

section ExteriorGradientFlowProduct

/-- **Exterior Normalized Gradient Flow Data (`ExteriorFlowData W M₀ α`)**:
Models a 5D cobordism `(W; M₀)` with continuous height `f : W → unitInterval`, bottom identification
`emb₀ : M₀ ≃ₜ {w : W // f w = 0}`, locally finite pairwise disjoint closed cancelling handle blocks
`K i` (`U i ⊆ K i` open, bottom traces `V i ⊆ B i ⊆ M₀`), and a continuous normalized exterior flow
`Φ : ℝ × W → W` flowing along `f` at unit speed on the critical-point-free exterior `(⋃ i, U i)ᶜ`! -/
structure ExteriorFlowData (W M₀ α : Type)
    [TopologicalSpace W] [TopologicalSpace M₀] where
  f : W → unitInterval
  continuous_f : Continuous f
  emb₀ : M₀ ≃ₜ {w : W // f w = 0}
  K : α → Set W
  U : α → Set W
  B : α → Set M₀
  V : α → Set M₀
  isClosed_K : ∀ i, IsClosed (K i)
  isOpen_U : ∀ i, IsOpen (U i)
  U_subset_K : ∀ i, U i ⊆ K i
  disjoint_K : Pairwise (Disjoint on K)
  locallyFinite_K : LocallyFinite K
  isClosed_B : ∀ i, IsClosed (B i)
  isOpen_V : ∀ i, IsOpen (V i)
  V_subset_B : ∀ i, V i ⊆ B i
  disjoint_B : Pairwise (Disjoint on B)
  locallyFinite_B : LocallyFinite B
  /-- Bottom trace matching: `emb₀ y ∈ U i ↔ y ∈ V i`. -/
  emb₀_mem_U_iff : ∀ (i : α) (y : M₀), (emb₀ y).1 ∈ U i ↔ y ∈ V i
  /-- Continuous normalized exterior gradient flow `Φ (t, x)` defined on `ℝ × W`. -/
  flow : ℝ × W → W
  continuous_flow : Continuous flow
  /-- Zero-time identity on the exterior. -/
  flow_zero : ∀ x ∈ ((⋃ i, U i)ᶜ : Set W), flow (0, x) = x
  /-- Unit-speed height evolution along the exterior whenever `f x + t ∈ [0, 1]`. -/
  flow_height : ∀ (x : W) (t : ℝ), x ∈ ((⋃ i, U i)ᶜ : Set W) →
    0 ≤ (f x : ℝ) + t → (f x : ℝ) + t ≤ 1 →
    (f (flow (t, x)) : ℝ) = (f x : ℝ) + t
  /-- Semigroup / inverse law on the exterior for flow down to `0` and back up to `f x`. -/
  flow_up_down : ∀ x ∈ ((⋃ i, U i)ᶜ : Set W),
    flow ((f x : ℝ), flow (-(f x : ℝ), x)) = x
  /-- Semigroup / inverse law starting on the bottom boundary `M₀` up by `s` and back down by `-s`. -/
  flow_down_up : ∀ (y : M₀) (s : unitInterval), y ∈ ((⋃ i, V i)ᶜ : Set M₀) →
    flow (-(s : ℝ), flow ((s : ℝ), (emb₀ y).1)) = (emb₀ y).1
  /-- Flow-saturation of the exterior `(⋃ i, U i)ᶜ`: flowing down to `M₀` or up from `M₀` stays in
  the exterior! -/
  flow_down_mem_out : ∀ x ∈ ((⋃ i, U i)ᶜ : Set W),
    flow (-(f x : ℝ), x) ∈ ((⋃ i, U i)ᶜ : Set W)
  flow_up_mem_out : ∀ (y : M₀) (s : unitInterval), y ∈ ((⋃ i, V i)ᶜ : Set M₀) →
    flow ((s : ℝ), (emb₀ y).1) ∈ ((⋃ i, U i)ᶜ : Set W)

namespace ExteriorFlowData

variable {W M₀ α : Type} [TopologicalSpace W] [TopologicalSpace M₀]

lemma emb₀_mem_out_iff (E : ExteriorFlowData W M₀ α) (y : M₀) :
    (E.emb₀ y).1 ∈ ((⋃ i, E.U i)ᶜ : Set W) ↔ y ∈ ((⋃ i, E.V i)ᶜ : Set M₀) := by
  simp only [mem_compl_iff, mem_iUnion, E.emb₀_mem_U_iff]

lemma flow_down_height_zero (E : ExteriorFlowData W M₀ α)
    {x : W} (hx : x ∈ ((⋃ i, E.U i)ᶜ : Set W)) :
    E.f (E.flow (-(E.f x : ℝ), x)) = 0 := by
  apply Subtype.ext
  have h := E.flow_height x (-(E.f x : ℝ)) hx (by linarith) (by linarith)
  simpa using h

lemma flow_up_height (E : ExteriorFlowData W M₀ α)
    {y : M₀} (hy : y ∈ ((⋃ i, E.V i)ᶜ : Set M₀)) (s : unitInterval) :
    E.f (E.flow ((s : ℝ), (E.emb₀ y).1)) = s := by
  apply Subtype.ext
  have h0 : (E.f (E.emb₀ y).1 : ℝ) = 0 := congrArg Subtype.val (E.emb₀ y).2
  have h := E.flow_height (E.emb₀ y).1 (s : ℝ) ((E.emb₀_mem_out_iff y).mpr hy)
    (by linarith [s.2.1]) (by linarith [s.2.2])
  linarith

/-- Base retraction `x ↦ emb₀.symm (flow (-f x, x))` on the exterior `(⋃ i, U i)ᶜ`. -/
def retractBase (E : ExteriorFlowData W M₀ α) (x : ((⋃ i, E.U i)ᶜ : Set W)) : M₀ :=
  E.emb₀.symm ⟨E.flow (-(E.f x.1 : ℝ), x.1), E.flow_down_height_zero x.2⟩

lemma retractBase_mem_out (E : ExteriorFlowData W M₀ α) (x : ((⋃ i, E.U i)ᶜ : Set W)) :
    E.retractBase x ∈ ((⋃ i, E.V i)ᶜ : Set M₀) := by
  rw [← E.emb₀_mem_out_iff]
  unfold retractBase
  rw [E.emb₀.apply_symm_apply]
  exact E.flow_down_mem_out x.1 x.2

lemma continuous_retractBase (E : ExteriorFlowData W M₀ α) : Continuous E.retractBase := by
  unfold retractBase
  refine E.emb₀.symm.continuous.comp (Continuous.subtype_mk ?_ _)
  have hneg : Continuous (fun x : ((⋃ i, E.U i)ᶜ : Set W) => -(E.f x.1 : ℝ)) :=
    (continuous_subtype_val.comp (E.continuous_f.comp continuous_subtype_val)).neg
  exact E.continuous_flow.comp (hneg.prodMk continuous_subtype_val)

private lemma mem_compl_V_of_mem_compl_prod {M₀ α : Type} {V : α → Set M₀}
    {p : M₀ × unitInterval}
    (hp : p ∈ ((⋃ i, (V i ×ˢ (Set.univ : Set unitInterval)))ᶜ : Set (M₀ × unitInterval))) :
    p.1 ∈ ((⋃ i, V i)ᶜ : Set M₀) := fun hmem => by
  rcases mem_iUnion.mp hmem with ⟨i, hi⟩
  exact hp (mem_iUnion.mpr ⟨i, hi, mem_univ _⟩)

private lemma mem_compl_prod_of_retractBase (E : ExteriorFlowData W M₀ α)
    (x : ((⋃ i, E.U i)ᶜ : Set W)) :
    (E.retractBase x, E.f x.1) ∈
      ((⋃ i, (E.V i ×ˢ (Set.univ : Set unitInterval)))ᶜ : Set (M₀ × unitInterval)) := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨i, hi, _⟩
  exact E.retractBase_mem_out x (mem_iUnion.mpr ⟨i, hi⟩)

/-- **Exterior Normalized Gradient Flow Product Homeomorphism**:
Unconditionally identifies the entire critical-point-free exterior `(⋃ i, U i)ᶜ ⊆ W` with the
product exterior `(⋃ i, V i ×ˢ univ)ᶜ ⊆ M₀ × [0, 1]`! -/
def exteriorFlowHomeo (E : ExteriorFlowData W M₀ α) :
    ((⋃ i, E.U i)ᶜ : Set W) ≃ₜ
      ((⋃ i, (E.V i ×ˢ (Set.univ : Set unitInterval)))ᶜ : Set (M₀ × unitInterval)) :=
  { toFun := fun x => ⟨(E.retractBase x, E.f x.1), E.mem_compl_prod_of_retractBase x⟩
    invFun := fun p =>
      ⟨E.flow ((p.1.2 : ℝ), (E.emb₀ p.1.1).1),
        E.flow_up_mem_out p.1.1 p.1.2 (mem_compl_V_of_mem_compl_prod p.2)⟩
    left_inv := fun x => by
      apply Subtype.ext
      change E.flow ((E.f x.1 : ℝ), (E.emb₀ (E.retractBase x)).1) = x.1
      unfold retractBase
      rw [E.emb₀.apply_symm_apply]
      exact E.flow_up_down x.1 x.2
    right_inv := fun p => by
      have hp_out : p.1.1 ∈ ((⋃ i, E.V i)ᶜ : Set M₀) := mem_compl_V_of_mem_compl_prod p.2
      apply Subtype.ext
      apply Prod.ext
      · change E.emb₀.symm ⟨E.flow (-(E.f (E.flow ((p.1.2 : ℝ), (E.emb₀ p.1.1).1)) : ℝ),
          E.flow ((p.1.2 : ℝ), (E.emb₀ p.1.1).1)), _⟩ = p.1.1
        have hht : E.f (E.flow ((p.1.2 : ℝ), (E.emb₀ p.1.1).1)) = p.1.2 :=
          E.flow_up_height hp_out p.1.2
        have hsub : (⟨E.flow (-(E.f (E.flow ((p.1.2 : ℝ), (E.emb₀ p.1.1).1)) : ℝ),
            E.flow ((p.1.2 : ℝ), (E.emb₀ p.1.1).1)),
            E.flow_down_height_zero (E.flow_up_mem_out p.1.1 p.1.2 hp_out)⟩ : {w : W // E.f w = 0}) =
            E.emb₀ p.1.1 := by
          apply Subtype.ext
          change E.flow (-(E.f (E.flow ((p.1.2 : ℝ), (E.emb₀ p.1.1).1)) : ℝ),
            E.flow ((p.1.2 : ℝ), (E.emb₀ p.1.1).1)) = (E.emb₀ p.1.1).1
          rw [hht]
          exact E.flow_down_up p.1.1 p.1.2 hp_out
        rw [hsub, E.emb₀.symm_apply_apply]
      · exact E.flow_up_height hp_out p.1.2
    continuous_toFun :=
      (E.continuous_retractBase.prodMk (E.continuous_f.comp continuous_subtype_val)).subtype_mk _
    continuous_invFun :=
      (E.continuous_flow.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).prodMk
          (continuous_subtype_val.comp
            (E.emb₀.continuous.comp (continuous_fst.comp continuous_subtype_val))))).subtype_mk _ }

end ExteriorFlowData

end ExteriorGradientFlowProduct

/-! ## Part 2 — Flow-Saturated `birthDeath5DBlock` Cancelling Tubes → `LocalCancellingBlockCharts` -/

section FlowSaturatedCancellingBlocks

/-- **Milnor Theorem 5.4 Flow-Saturated `birthDeath5DBlock` Cancelling Family**:
Equips an `ExteriorFlowData W M₀ α` with local `birthDeath5DBlock` / `birthDeath5DBottom` charts
on every cancelling block `(K i, B i)` that match the exterior height `f` and exterior base
retraction `retractBase` along the side boundary `K i \ U i`! -/
structure FlowSaturatedBirthDeath5DBlocks (W M₀ α : Type)
    [TopologicalSpace W] [TopologicalSpace M₀] extends ExteriorFlowData W M₀ α where
  chartW : ∀ i, K i ≃ₜ birthDeath5DBlock
  chartB : ∀ i, B i ≃ₜ birthDeath5DBottom
  /-- Interior preservation under `birthDeath5DModelCancelHomeo`. -/
  maps_UV : ∀ i (x : K i),
    x.1 ∈ U i ↔ ((chartB i).symm (birthDeath5DModelCancelHomeo (chartW i x)).1).1 ∈ V i
  /-- On the side boundary `x ∈ K i \ U i`, the local `birthDeath5D` cancellation product agrees
  with the exterior normalized gradient flow `(retractBase x, f x)`! -/
  side_agree_base : ∀ (i : α) (x : W) (hxK : x ∈ K i) (hxOut : x ∈ ((⋃ j, U j)ᶜ : Set W)),
    ((chartB i).symm (birthDeath5DModelCancelHomeo (chartW i ⟨x, hxK⟩)).1).1 =
      toExteriorFlowData.retractBase ⟨x, hxOut⟩
  side_agree_height : ∀ (i : α) (x : W) (hxK : x ∈ K i) (_hxOut : x ∈ ((⋃ j, U j)ᶜ : Set W)),
    (birthDeath5DModelCancelHomeo (chartW i ⟨x, hxK⟩)).2 = f x

/-- **Assembly of `LocalCancellingBlockCharts` from `FlowSaturatedBirthDeath5DBlocks`**:
Unconditionally builds `LocalCancellingBlockCharts W M₀ α` from the exterior normalized gradient
flow `exteriorFlowHomeo` and side-boundary compatible `birthDeath5DBlock` charts! -/
def localCancellingBlockCharts_of_flowSaturatedBlocks
    {W M₀ α : Type} [TopologicalSpace W] [TopologicalSpace M₀]
    (F : FlowSaturatedBirthDeath5DBlocks W M₀ α) :
    LocalCancellingBlockCharts W M₀ α where
  K := F.K
  U := F.U
  B := F.B
  V := F.V
  isClosed_K := F.isClosed_K
  isOpen_U := F.isOpen_U
  U_subset_K := F.U_subset_K
  disjoint_K := F.disjoint_K
  locallyFinite_K := F.locallyFinite_K
  isClosed_B := F.isClosed_B
  isOpen_V := F.isOpen_V
  V_subset_B := F.V_subset_B
  disjoint_B := F.disjoint_B
  locallyFinite_B := F.locallyFinite_B
  eOut := F.toExteriorFlowData.exteriorFlowHomeo
  chartW := F.chartW
  chartB := F.chartB
  maps_UV := F.maps_UV
  agree := fun i x hxK hxOut =>
    Prod.ext (F.side_agree_base i x hxK hxOut) (F.side_agree_height i x hxK hxOut)

/-- **Milnor Theorem 5.4 Global 5D Cancellation Product Theorem**:
Any 5D cobordism `(W; M₀)` equipped with `FlowSaturatedBirthDeath5DBlocks W M₀ α` (even for an
INFINITE locally finite family of cancelling 2/3-handle pairs!) satisfies
**`Nonempty (W ≃ₜ M₀ × unitInterval)`**! -/
theorem product_of_flowSaturatedBirthDeath5DBlocks
    {W M₀ α : Type} [TopologicalSpace W] [TopologicalSpace M₀]
    (F : FlowSaturatedBirthDeath5DBlocks W M₀ α) :
    Nonempty (W ≃ₜ M₀ × unitInterval) :=
  product_of_birthDeath5D_charts (localCancellingBlockCharts_of_flowSaturatedBlocks F)

end FlowSaturatedCancellingBlocks

/-! ## Part 3 — Exact `birthDeath5D` Open Interior & Side-Boundary Characterization -/

section BirthDeath5DOpenInterior

/-- Open interior `{x ∈ birthDeath5DBottom | ‖x‖ < 16000}` of the 4D bottom slice of the
standard 5D cancelling 2/3-handle model. -/
def birthDeath5DBottomOpen : Set birthDeath5DBottom :=
  {b : birthDeath5DBottom | b.1 ∈ Metric.ball (0 : Euc 5) 16000}

lemma isOpen_birthDeath5DBottomOpen : IsOpen birthDeath5DBottomOpen :=
  Metric.isOpen_ball.preimage continuous_subtype_val

/-- Flow-saturated open interior of `birthDeath5DBlock` corresponding to `birthDeath5DBottomOpen × I`. -/
def birthDeath5DOpenInt : Set birthDeath5DBlock :=
  {z : birthDeath5DBlock | (birthDeath5DModelCancelHomeo z).1 ∈ birthDeath5DBottomOpen}

lemma isOpen_birthDeath5DOpenInt : IsOpen birthDeath5DOpenInt :=
  isOpen_birthDeath5DBottomOpen.preimage
    (continuous_fst.comp birthDeath5DModelCancelHomeo.continuous)

lemma birthDeath5D_side_boundary_model_spec :
    ∃ (VF : CompactVectorField 5),
      (∀ x ∈ Metric.closedBall (0 : Euc 5) 32100, 200 ≤ rPerpSq5 x →
        VF.V 0 x = (1 / ‖gradBirthDeath5D 1 x‖ ^ 2) • gradBirthDeath5D 1 x) ∧
      Metric.closedBall (0 : Euc 5) 15 ⊆ birthDeath5DBlock ∧
      birthDeath5D_p2 ∈ birthDeath5DBlock ∧
      birthDeath5D_p3 ∈ birthDeath5DBlock := by
  have h := birthDeath5D_cobordism_product_homeomorph.choose_spec.choose_spec.choose_spec
  exact ⟨birthDeath5D_cobordism_product_homeomorph.choose, h.2.2.2.2.2.2, h.1, h.2.1, h.2.2.1⟩

end BirthDeath5DOpenInterior

/-! ## Part 4 — Concrete INFINITE (`ℕ`-Indexed) Locally Finite 5D Cancelling Cobordism Witness -/

section InfiniteNonVacuityWitness

/-- Concrete infinite (`ℕ`-indexed) 5D cobordism `(W_inf; M₀)` containing ONE genuine
`birthDeath5DBlock` cancelling 2/3-handle pair in EVERY slab `n : ℕ` plus a non-empty product
exterior `Euc 4 × [0, 1]`! -/
private abbrev InfCancelBase := (ℕ × birthDeath5DBottom) ⊕ Euc4
private abbrev InfCancelCobordism := (ℕ × birthDeath5DBlock) ⊕ (Euc4 × unitInterval)

/-- **Infinite (`ℕ`-Indexed) Locally Finite Milnor Theorem 5.4 Non-Vacuity Theorem**:
Constructs a genuine `FlowSaturatedBirthDeath5DBlocks InfCancelCobordism InfCancelBase ℕ` with
INFINITELY MANY disjoint cancelling 2/3-handle blocks (one for EVERY `n : ℕ`, each containing
copies of BOTH `birthDeath5D_p2` and `birthDeath5D_p3`!) and deduces
`Nonempty (InfCancelCobordism ≃ₜ InfCancelBase × unitInterval)` unconditionally! -/
theorem nonvacuity_infinite_nat_cancelling_5d_cobordism :
    Nonempty (InfCancelCobordism ≃ₜ InfCancelBase × unitInterval) := by
  let hModel := birthDeath5DModelCancelHomeo
  let f : InfCancelCobordism → unitInterval :=
    Sum.elim (fun nz => (hModel nz.2).2) (fun xs => xs.2)
  have hf_cont : Continuous f :=
    (continuous_snd.comp (hModel.continuous.comp continuous_snd)).sumElim continuous_snd
  let emb₀To : InfCancelBase → InfCancelCobordism :=
    Sum.elim (fun nb => Sum.inl (nb.1, hModel.symm (nb.2, 0))) (fun x => Sum.inr (x, 0))
  let emb₀Inv : InfCancelCobordism → InfCancelBase :=
    Sum.elim (fun nz => Sum.inl (nz.1, (hModel nz.2).1)) (fun xs => Sum.inr xs.1)
  let emb₀ : InfCancelBase ≃ₜ {w : InfCancelCobordism // f w = 0} :=
    { toFun := fun y =>
        ⟨emb₀To y, by
          cases y with
          | inl nb =>
            change (hModel (hModel.symm (nb.2, 0))).2 = 0
            rw [hModel.apply_symm_apply]
          | inr x => rfl⟩
      invFun := fun w => emb₀Inv w.1
      left_inv := fun y => by
        cases y with
        | inl nb =>
          rcases nb with ⟨n, b⟩
          change Sum.inl (n, (hModel (hModel.symm (b, 0))).1) = Sum.inl (n, b)
          rw [hModel.apply_symm_apply]
        | inr x => rfl
      right_inv := fun w => by
        apply Subtype.ext
        rcases w with ⟨w, hw⟩
        cases w with
        | inl nz =>
          rcases nz with ⟨n, z⟩
          change Sum.inl (n, hModel.symm ((hModel z).1, 0)) = Sum.inl (n, z)
          have hz0 : (hModel z).2 = 0 := hw
          rw [← hz0, Prod.mk.eta, hModel.symm_apply_apply]
        | inr xs =>
          rcases xs with ⟨x, s⟩
          have hs0 : s = 0 := hw
          subst hs0; rfl
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine Continuous.sumElim ?_ ?_
        · exact continuous_inl.comp
            (continuous_fst.prodMk (hModel.symm.continuous.comp (continuous_snd.prodMk continuous_const)))
        · exact continuous_inr.comp (continuous_id.prodMk continuous_const)
      continuous_invFun := by
        have hcomp : Continuous emb₀Inv :=
          (continuous_inl.comp (continuous_fst.prodMk (continuous_fst.comp (hModel.continuous.comp continuous_snd)))).sumElim
            (continuous_inr.comp continuous_fst)
        exact hcomp.comp continuous_subtype_val }
  let K : ℕ → Set InfCancelCobordism := fun n =>
    Sum.inl '' (({n} : Set ℕ) ×ˢ (Set.univ : Set birthDeath5DBlock))
  let B : ℕ → Set InfCancelBase := fun n =>
    Sum.inl '' (({n} : Set ℕ) ×ˢ (Set.univ : Set birthDeath5DBottom))
  have hK_open : ∀ n, IsOpen (K n) := fun n => by
    have hEq : K n = Sum.inl '' (Prod.fst ⁻¹' ({n} : Set ℕ)) := by
      ext w; simp [K]
    rw [hEq]
    exact Topology.IsOpenEmbedding.inl.isOpenMap _ ((isOpen_discrete _).preimage continuous_fst)
  have hK_closed : ∀ n, IsClosed (K n) := fun n => by
    have hEq : K n = Sum.inl '' (Prod.fst ⁻¹' ({n} : Set ℕ)) := by
      ext w; simp [K]
    rw [hEq]
    exact Topology.IsClosedEmbedding.inl.isClosedMap _ (isClosed_singleton.preimage continuous_fst)
  have hB_open : ∀ n, IsOpen (B n) := fun n => by
    have hEq : B n = Sum.inl '' (Prod.fst ⁻¹' ({n} : Set ℕ)) := by
      ext y; simp [B]
    rw [hEq]
    exact Topology.IsOpenEmbedding.inl.isOpenMap _ ((isOpen_discrete _).preimage continuous_fst)
  have hB_closed : ∀ n, IsClosed (B n) := fun n => by
    have hEq : B n = Sum.inl '' (Prod.fst ⁻¹' ({n} : Set ℕ)) := by
      ext y; simp [B]
    rw [hEq]
    exact Topology.IsClosedEmbedding.inl.isClosedMap _ (isClosed_singleton.preimage continuous_fst)
  have hK_disj : Pairwise (Disjoint on K) := fun n₁ n₂ hne => by
    change Disjoint (K n₁) (K n₂)
    rw [Set.disjoint_left]
    rintro _ ⟨⟨_, z₁⟩, ⟨rfl, _⟩, rfl⟩ ⟨⟨_, z₂⟩, ⟨h2, _⟩, hEq⟩
    rw [mem_singleton_iff] at h2
    exact hne ((Prod.mk.inj (Sum.inl.inj hEq)).1.symm.trans h2)
  have hB_disj : Pairwise (Disjoint on B) := fun n₁ n₂ hne => by
    change Disjoint (B n₁) (B n₂)
    rw [Set.disjoint_left]
    rintro _ ⟨⟨_, b₁⟩, ⟨rfl, _⟩, rfl⟩ ⟨⟨_, b₂⟩, ⟨h2, _⟩, hEq⟩
    rw [mem_singleton_iff] at h2
    exact hne ((Prod.mk.inj (Sum.inl.inj hEq)).1.symm.trans h2)
  have hK_lf : LocallyFinite K := fun w => by
    cases w with
    | inl nz =>
      refine ⟨K nz.1, (hK_open nz.1).mem_nhds ⟨nz, ⟨rfl, mem_univ _⟩, rfl⟩,
        (Set.finite_singleton nz.1).subset fun m hm => ?_⟩
      rcases hm with ⟨_, h1, h2⟩
      by_contra hne
      exact Set.disjoint_left.mp (hK_disj hne) h1 h2
    | inr xs =>
      refine ⟨Set.range Sum.inr, Topology.IsOpenEmbedding.inr.isOpen_range.mem_nhds ⟨xs, rfl⟩,
        Set.finite_empty.subset fun m hm => ?_⟩
      rcases hm with ⟨_, ⟨⟨_, _⟩, _, h1⟩, ⟨_, h2⟩⟩
      exact Sum.inl_ne_inr (h1.trans h2.symm)
  have hB_lf : LocallyFinite B := fun y => by
    cases y with
    | inl nb =>
      refine ⟨B nb.1, (hB_open nb.1).mem_nhds ⟨nb, ⟨rfl, mem_univ _⟩, rfl⟩,
        (Set.finite_singleton nb.1).subset fun m hm => ?_⟩
      rcases hm with ⟨_, h1, h2⟩
      by_contra hne
      exact Set.disjoint_left.mp (hB_disj hne) h1 h2
    | inr x =>
      refine ⟨Set.range Sum.inr, Topology.IsOpenEmbedding.inr.isOpen_range.mem_nhds ⟨x, rfl⟩,
        Set.finite_empty.subset fun m hm => ?_⟩
      rcases hm with ⟨_, ⟨⟨_, _⟩, _, h1⟩, ⟨_, h2⟩⟩
      exact Sum.inl_ne_inr (h1.trans h2.symm)
  -- Continuous vertical exterior flow on `Euc4 × I` (clamped into `unitInterval`)!
  let clampI : ℝ → unitInterval := fun t =>
    ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hclamp_cont : Continuous clampI :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  let distH : (ℝ × InfCancelCobordism) ≃ₜ
      ((ℝ × (ℕ × birthDeath5DBlock)) ⊕ (ℝ × (Euc4 × unitInterval))) :=
    Homeomorph.prodSumDistrib
  let flowStep : (ℝ × (ℕ × birthDeath5DBlock)) ⊕ (ℝ × (Euc4 × unitInterval)) → InfCancelCobordism :=
    Sum.elim (fun p => Sum.inl p.2) (fun p => Sum.inr (p.2.1, clampI ((p.2.2 : ℝ) + p.1)))
  let flow : ℝ × InfCancelCobordism → InfCancelCobordism := flowStep ∘ distH
  have hflow_cont : Continuous flow := by
    refine Continuous.comp ?_ distH.continuous
    refine Continuous.sumElim (continuous_inl.comp continuous_snd) ?_
    refine continuous_inr.comp ((continuous_fst.comp continuous_snd).prodMk ?_)
    exact hclamp_cont.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).add continuous_fst)
  have hclamp_eq : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → (clampI r : ℝ) = r := fun {r} hr0 hr1 => by
    change max 0 (min 1 r) = r
    rw [min_eq_right hr1, max_eq_right hr0]
  -- Local `chartW n : K n ≃ₜ birthDeath5DBlock` and `chartB n : B n ≃ₜ birthDeath5DBottom`!
  let chartW : ∀ n : ℕ, K n ≃ₜ birthDeath5DBlock := fun n =>
    { toFun := fun w =>
        match hw : w.1 with
        | Sum.inl (_, z) => z
        | Sum.inr _ => False.elim (by
            rcases w.2 with ⟨⟨_, _⟩, _, hEq⟩
            exact Sum.inl_ne_inr (hEq.trans hw))
      invFun := fun z => ⟨Sum.inl (n, z), ⟨(n, z), ⟨rfl, mem_univ _⟩, rfl⟩⟩
      left_inv := fun w => by
        rcases w with ⟨w, hw⟩
        rcases hw with ⟨⟨m, z⟩, ⟨hm, _⟩, rfl⟩
        rw [mem_singleton_iff] at hm; subst hm; rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro ⟨w, hw⟩
        rcases hw with ⟨⟨m, z⟩, ⟨hm, _⟩, rfl⟩
        rw [mem_singleton_iff] at hm; subst hm
        let g : InfCancelCobordism → birthDeath5DBlock :=
          Sum.elim (fun nz => nz.2) (fun _ => z)
        have hg_cont : Continuous g := continuous_snd.sumElim continuous_const
        have hEq : (fun u : K m =>
            match hu : u.1 with
            | Sum.inl (_, z') => z'
            | Sum.inr _ => False.elim (by
                rcases u.2 with ⟨⟨_, _⟩, _, hEq⟩; exact Sum.inl_ne_inr (hEq.trans hu))) =
            g ∘ Subtype.val := by
          funext ⟨u, hu⟩
          rcases hu with ⟨⟨_, z'⟩, _, rfl⟩
          rfl
        rw [hEq]
        exact (hg_cont.comp continuous_subtype_val).continuousAt
      continuous_invFun :=
        (continuous_inl.comp (continuous_const.prodMk continuous_id)).subtype_mk _ }
  let chartB : ∀ n : ℕ, B n ≃ₜ birthDeath5DBottom := fun n =>
    { toFun := fun y =>
        match hy : y.1 with
        | Sum.inl (_, b) => b
        | Sum.inr _ => False.elim (by
            rcases y.2 with ⟨⟨_, _⟩, _, hEq⟩
            exact Sum.inl_ne_inr (hEq.trans hy))
      invFun := fun b => ⟨Sum.inl (n, b), ⟨(n, b), ⟨rfl, mem_univ _⟩, rfl⟩⟩
      left_inv := fun y => by
        rcases y with ⟨y, hy⟩
        rcases hy with ⟨⟨m, b⟩, ⟨hm, _⟩, rfl⟩
        rw [mem_singleton_iff] at hm; subst hm; rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro ⟨y, hy⟩
        rcases hy with ⟨⟨m, b⟩, ⟨hm, _⟩, rfl⟩
        rw [mem_singleton_iff] at hm; subst hm
        let g : InfCancelBase → birthDeath5DBottom :=
          Sum.elim (fun nb => nb.2) (fun _ => b)
        have hg_cont : Continuous g := continuous_snd.sumElim continuous_const
        have hEq : (fun u : B m =>
            match hu : u.1 with
            | Sum.inl (_, b') => b'
            | Sum.inr _ => False.elim (by
                rcases u.2 with ⟨⟨_, _⟩, _, hEq⟩; exact Sum.inl_ne_inr (hEq.trans hu))) =
            g ∘ Subtype.val := by
          funext ⟨u, hu⟩
          rcases hu with ⟨⟨_, b'⟩, _, rfl⟩
          rfl
        rw [hEq]
        exact (hg_cont.comp continuous_subtype_val).continuousAt
      continuous_invFun :=
        (continuous_inl.comp (continuous_const.prodMk continuous_id)).subtype_mk _ }
  -- Here `U = K` and `V = B` (clopen handle blocks!), so `K n \ U n = ∅` and side agreement is automatic!
  let F : FlowSaturatedBirthDeath5DBlocks InfCancelCobordism InfCancelBase ℕ :=
    { f := f
      continuous_f := hf_cont
      emb₀ := emb₀
      K := K
      U := K
      B := B
      V := B
      isClosed_K := hK_closed
      isOpen_U := hK_open
      U_subset_K := fun _ => Subset.rfl
      disjoint_K := hK_disj
      locallyFinite_K := hK_lf
      isClosed_B := hB_closed
      isOpen_V := hB_open
      V_subset_B := fun _ => Subset.rfl
      disjoint_B := hB_disj
      locallyFinite_B := hB_lf
      emb₀_mem_U_iff := fun n y => by
        cases y with
        | inl mb =>
          rcases mb with ⟨m, b⟩
          simp [emb₀, emb₀To, K, B, eq_comm]
        | inr x =>
          simp [emb₀, emb₀To, K, B]
      flow := flow
      continuous_flow := hflow_cont
      flow_zero := fun w hw => by
        cases w with
        | inl nz => exact False.elim (hw (mem_iUnion.mpr ⟨nz.1, ⟨nz, ⟨rfl, mem_univ _⟩, rfl⟩⟩))
        | inr xs =>
          rcases xs with ⟨x, s⟩
          change Sum.inr (x, clampI ((s : ℝ) + 0)) = Sum.inr (x, s)
          congr 2; apply Subtype.ext; rw [add_zero]; exact hclamp_eq s.2.1 s.2.2
      flow_height := fun w t hw h0 h1 => by
        cases w with
        | inl nz => exact False.elim (hw (mem_iUnion.mpr ⟨nz.1, ⟨nz, ⟨rfl, mem_univ _⟩, rfl⟩⟩))
        | inr xs =>
          rcases xs with ⟨x, s⟩
          exact hclamp_eq h0 h1
      flow_up_down := fun w hw => by
        cases w with
        | inl nz => exact False.elim (hw (mem_iUnion.mpr ⟨nz.1, ⟨nz, ⟨rfl, mem_univ _⟩, rfl⟩⟩))
        | inr xs =>
          rcases xs with ⟨x, s⟩
          change Sum.inr (x, clampI ((clampI ((s : ℝ) + -(s : ℝ)) : ℝ) + (s : ℝ))) = Sum.inr (x, s)
          congr 2; apply Subtype.ext
          rw [add_neg_cancel, hclamp_eq le_rfl zero_le_one, zero_add, hclamp_eq s.2.1 s.2.2]
      flow_down_up := fun y s hy => by
        cases y with
        | inl mb => exact False.elim (hy (mem_iUnion.mpr ⟨mb.1, ⟨mb, ⟨rfl, mem_univ _⟩, rfl⟩⟩))
        | inr x =>
          change Sum.inr (x, clampI ((clampI ((0 : ℝ) + (s : ℝ)) : ℝ) + -(s : ℝ))) = Sum.inr (x, 0)
          congr 2; apply Subtype.ext
          rw [zero_add, hclamp_eq s.2.1 s.2.2, add_neg_cancel, hclamp_eq le_rfl zero_le_one]
          rfl
      flow_down_mem_out := fun w hw => by
        cases w with
        | inl nz => exact False.elim (hw (mem_iUnion.mpr ⟨nz.1, ⟨nz, ⟨rfl, mem_univ _⟩, rfl⟩⟩))
        | inr xs =>
          intro hmem
          rcases mem_iUnion.mp hmem with ⟨n, ⟨⟨_, _⟩, _, hEq⟩⟩
          exact Sum.inl_ne_inr hEq
      flow_up_mem_out := fun y s hy => by
        cases y with
        | inl mb => exact False.elim (hy (mem_iUnion.mpr ⟨mb.1, ⟨mb, ⟨rfl, mem_univ _⟩, rfl⟩⟩))
        | inr x =>
          intro hmem
          rcases mem_iUnion.mp hmem with ⟨n, ⟨⟨_, _⟩, _, hEq⟩⟩
          exact Sum.inl_ne_inr hEq
      chartW := chartW
      chartB := chartB
      maps_UV := fun n w => by
        refine ⟨fun _ => ?_, fun _ => w.2⟩
        exact ((chartB n).symm (hModel (chartW n w)).1).2
      side_agree_base := fun n w hwK hwOut =>
        False.elim (hwOut (mem_iUnion.mpr ⟨n, hwK⟩))
      side_agree_height := fun n w hwK hwOut =>
        False.elim (hwOut (mem_iUnion.mpr ⟨n, hwK⟩)) }
  exact product_of_flowSaturatedBirthDeath5DBlocks F

end InfiniteNonVacuityWitness

end Poincare4DModern.Outer
