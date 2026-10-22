import GermTarget

/-!
# CL-ACTUAL-RELATIVE-MARKED-NORMAL-CORRECTION (N4d.3): frozen raw targets

The actual relative correction of the measured normal germ of N4d.1, and the conditional whole selected-tube overlap.

ONE N4d.1 witness package `R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε` is retained with ALL its laws (`straighteningLaws`,
`germLaws`). Write:
- `B₀ = normalBlock Γ 0`, which is measured; either sign of `det B₀` is retained and nothing is asserted about it;
- `K(w) = (w.1, B₀ (Γ⁻¹ w).2)`, the actual correction built from the actual inverse;
- `α(m) = Ψ 1 (Ts(0, m))`, the straightened attaching core;
- `x₀ = σ m₀`, the meeting point.

For EVERY prescribed open room `W₀ ∋ x₀`, `correctionLaws` gives:
- **The room.** An open `V ⊆ W₀ ∩ c.source ∩ Os` containing `x₀`, which meets `α` only on its horizontal germ.
- **The isotopy.** A genuine native C∞ isotopy `J` from the identity, with C∞ inverse, supported in a compact
  `P ⊆ V`. It satisfies:
  - it fixes the WHOLE straightened core `α` pointwise;
  - it preserves `O₂` and the literal first `T₂` normal coordinate, so the belt zero sphere is kept only as a SET;
  - it preserves the first chart coordinate and fixes the horizontal chart plane;
  - near `0`, `J 1 = c⁻¹ ∘ K ∘ c`.
- **`K` itself.** `DK(0) = id`, and `K` fixes the core.
- **The endpoint law.** For output radii `ρ < a₁, δ`:
  `J 1 (Ψ 1 (Ts(z, m(n)))) = T₂(Γ(n, z).1, ξ⁻¹(B₀ z))`, with all memberships.
- **The source reparametrization.** `H = diag(id, B₀⁻¹) ∘ K ∘ Γ`, an actual `PartialDiffeomorph`, with
  `H(n, z) = (Γ(n, z).1, z)` and `(H⁻¹(N, z)).2 = z`: the ORIGINAL normal parameter survives.

**N5, visibly separate.** Only UNDER the explicit global zero-section singleton premise
`∀ y m, β y = σ m → y = y₀ ∧ m = m₀`, `overlapLaws` gives output radii `e₂, e₃`. For EVERY `y, m` on the whole
spheres and `‖N‖ ≤ e₂`, `‖z‖ ≤ e₃`:

`T₂(N, y) = J 1 (Ψ 1 (Ts(z, m)))  ↔  y = ξ⁻¹(B₀ z) ∧ m = m((H⁻¹(N, z)).1)`.

The raw consumer feeds the SAME N3/N4a witnesses. It retains every N4d.1 mark equation and adds the literal
underlying-`W` equation

`J₁ Ψ₁ [H₂(L⁻¹⟨allCellMap(Θ₃⁻¹(m, z))⟩)] = H₂(cellCopy(Θ₂⁻¹(N, ξ⁻¹(B₀ z))))`,

locally at every small `(n, z)`, and, under N5, at every small `(N, z)` with `n = (H⁻¹(N, z)).1`.

NOT claimed:
- N5 itself;
- old fixed radii (`ρ, η, e₂, e₃` are OUTPUTS);
- that `Ψ` protects any other original cell (the composite is supported in `Q ∪ P`);
- old-handle resizing, `W` reinsertion, framing extension or cancellation.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRelativeMarkedNormalCorrection
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary ActualCommonLevelPair RelativeMarkedTrace ActualTubeCorrection
open FiniteCommonCriticalAttachments ActualPointwiseMarkedCrossing ActualIndexThreeIncomingMarking
open ActualTwoCriticalComposition FramedSphereTransport NormalTubeParallelTransversality
open TransverseSphereIntersections ActualMeridianLocalNormalForm ActualSupportedMeridianStraightening
open ActualMarkedTubeGerm (straighteningLaws germLaws normalBlock couplingBlock)
open ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  beltTubeOpen actualIndexTwoBeltTubeDiffeomorph)

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- **N4d.3 local laws** of the actual relative normal correction `J`, its room `V`, and the source
reparametrization `H`, for the SAME N4d.1 package. -/
def correctionLaws {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {r₂ r₃ : ℝ} (O₂ : Opens X) (T₂ : NormalSphereProduct r₂ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O₂)
    (Os : Opens X) (Ts : NormalSphereProduct r₃ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os)
    (h0 : ‖(0 : E2)‖ < r₂) (h03 : ‖(0 : E2)‖ < r₃)
    (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val))
    (m₀ : CellBoundary 3) (κ₂ κ₃ : ℝ)
    (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2)
      (normalDomain O₂ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) hσ) E2 ∞)
    (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞)
    (Ψ : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X))
    (c : PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ, E2 × E2) X (E2 × E2) ∞)
    (Γ : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞) (a₁ δ : ℝ)
    (J : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (P V : Set X) (r₁ ρ η : ℝ)
    (H : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞) : Prop :=
  -- the measured block `B₀`, retained with its actual inverse; either sign
  (normalBlock Γ 0).comp (normalBlock Γ.symm 0) = ContinuousLinearMap.id ℝ E2 ∧
  (normalBlock Γ.symm 0).comp (normalBlock Γ 0) = ContinuousLinearMap.id ℝ E2 ∧
  LinearMap.det (normalBlock Γ 0 : E2 →ₗ[ℝ] E2) ≠ 0 ∧
  -- the actual correction `K(w) = (w.1, B₀ (Γ⁻¹ w).2)`: tangent to the identity, fixing the core
  HasFDerivAt (fun w : E2 × E2 => (w.1, normalBlock Γ 0 (Γ.symm w).2)) (ContinuousLinearMap.id ℝ (E2 × E2)) 0 ∧
  (∀ n : E2, ‖n‖ < a₁ → (n, (0 : E2)) ∈ Γ.target ∧ normalBlock Γ 0 (Γ.symm (n, 0)).2 = 0) ∧
  -- (1) the actual room and the compact support
  IsOpen V ∧ (Ts (⟨0, h03⟩, m₀)).val ∈ V ∧ V ⊆ c.source ∧ V ⊆ (Os : Set X) ∧ IsCompact P ∧ P ⊆ V ∧
  J 0 = Diffeomorph.refl (𝓡∂ 4) X ∞ ∧
  ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun z : ℝ × X => J z.1 z.2) ∧
  ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun z : ℝ × X => (J z.1).symm z.2) ∧
  (∀ (t : ℝ) (x : X), x ∉ P → J t x = x ∧ (J t).symm x = x) ∧
  -- the room meets the straightened attaching core only on its horizontal germ
  (∀ m : CellBoundary 3, Ψ 1 (Ts (⟨0, h03⟩, m)).val ∈ V →
    ∃ n : E2, ‖n‖ < a₁ ∧ n ∈ R.target ∧ (R.symm n).val = m ∧ c (Ψ 1 (Ts (⟨0, h03⟩, m)).val) = (n, 0)) ∧
  -- (2) the WHOLE straightened attaching core is fixed pointwise
  (∀ (t : ℝ) (m : CellBoundary 3), J t (Ψ 1 (Ts (⟨0, h03⟩, m)).val) = Ψ 1 (Ts (⟨0, h03⟩, m)).val ∧
    (J t).symm (Ψ 1 (Ts (⟨0, h03⟩, m)).val) = Ψ 1 (Ts (⟨0, h03⟩, m)).val) ∧
  -- `O₂` and its literal first normal coordinate are preserved; the belt zero sphere only as a SET
  (∀ (t : ℝ) (x : X) (hx : x ∈ O₂), ∃ hx' : J t x ∈ O₂, (T₂.symm ⟨J t x, hx'⟩).1 = (T₂.symm ⟨x, hx⟩).1) ∧
  (∀ (t : ℝ) (x : X) (hx : x ∈ O₂), ∃ hx' : (J t).symm x ∈ O₂,
    (T₂.symm ⟨(J t).symm x, hx'⟩).1 = (T₂.symm ⟨x, hx⟩).1) ∧
  (∀ (t : ℝ) (y : CellBoundary 3), ∃ y' : CellBoundary 3,
    J t (normalSlice O₂ T₂ ⟨0, h0⟩ y) = normalSlice O₂ T₂ ⟨0, h0⟩ y') ∧
  -- in the chart: the first coordinate is preserved and the horizontal plane is fixed
  (∀ (t : ℝ) (x : X), x ∈ V → J t x ∈ V ∧ (c (J t x)).1 = (c x).1 ∧ ((c x).2 = 0 → J t x = x)) ∧
  -- `J 1` IS the correction `K` near `0`
  0 < r₁ ∧ (∀ w ∈ Metric.ball (0 : E2 × E2) r₁, w ∈ Γ.target ∧ w ∈ c.target ∧ c.symm w ∈ V ∧
    J 1 (c.symm w) = c.symm (w.1, normalBlock Γ 0 (Γ.symm w).2)) ∧
  -- (3) output radii and the exact native endpoint law
  0 < ρ ∧ ρ < a₁ ∧ ρ < δ ∧ 0 < η ∧
  Metric.closedBall (0 : E2) ρ ×ˢ Metric.closedBall (0 : E2) ρ ⊆ Γ.source ∧
  (∀ n z : E2, ‖n‖ ≤ ρ → ‖z‖ ≤ ρ → Γ (n, z) ∈ Metric.ball (0 : E2 × E2) r₁) ∧
  (∀ n z : E2, ‖n‖ ≤ ρ → ‖z‖ ≤ ρ → ∃ (hz : ‖z‖ < r₃) (hN : ‖(Γ (n, z)).1‖ < r₂),
    ‖z‖ < κ₃ ∧ ‖(Γ (n, z)).1‖ < κ₂ ∧ n ∈ R.target ∧ normalBlock Γ 0 z ∈ ξ.target ∧
    Ψ 1 (Ts (⟨z, hz⟩, (R.symm n).val)).val ∈ V ∧
    J 1 (Ψ 1 (Ts (⟨z, hz⟩, (R.symm n).val)).val) =
      (T₂ (⟨(Γ (n, z)).1, hN⟩, ξ.symm (normalBlock Γ 0 z))).val ∧
    (J 1).symm (T₂ (⟨(Γ (n, z)).1, hN⟩, ξ.symm (normalBlock Γ 0 z))).val =
      Ψ 1 (Ts (⟨z, hz⟩, (R.symm n).val)).val) ∧
  -- (4) the source reparametrization `H = diag(id, B₀⁻¹) ∘ K ∘ Γ` and its exact inverse
  (∀ p ∈ H.source, p ∈ Γ.source ∧ p.1 ∈ R.target ∧ Γ p ∈ Metric.ball (0 : E2 × E2) r₁ ∧
    H p = ((Γ p).1, normalBlock Γ.symm 0 (normalBlock Γ 0 (Γ.symm (Γ p)).2)) ∧ H p = ((Γ p).1, p.2)) ∧
  Metric.closedBall (0 : E2) ρ ×ˢ Metric.closedBall (0 : E2) ρ ⊆ H.source ∧
  Metric.closedBall (0 : E2) η ×ˢ Metric.closedBall (0 : E2) η ⊆ H.target ∧
  (∀ N z : E2, ‖N‖ ≤ η → ‖z‖ ≤ η → ‖(H.symm (N, z)).1‖ ≤ ρ ∧ ‖(H.symm (N, z)).2‖ ≤ ρ) ∧
  (∀ p ∈ H.source, H p ∈ H.target ∧ H.symm (H p) = p) ∧
  (∀ w ∈ H.target, H.symm w ∈ H.source ∧ H (H.symm w) = w ∧ (H.symm w).2 = w.2 ∧ (Γ (H.symm w)).1 = w.1)

/-- **N4d.3 conditional overlap laws**: the exact overlap formula of BOTH entire output-small selected tubes. -/
def overlapLaws {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {r₂ r₃ : ℝ} (O₂ : Opens X) (T₂ : NormalSphereProduct r₂ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O₂)
    (Os : Opens X) (Ts : NormalSphereProduct r₃ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os) (h03 : ‖(0 : E2)‖ < r₃)
    (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val))
    (κ₂ κ₃ : ℝ)
    (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2)
      (normalDomain O₂ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) hσ) E2 ∞)
    (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞)
    (Ψ : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X))
    (Γ : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞)
    (J : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (η : ℝ)
    (H : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞) (e₂ e₃ : ℝ) : Prop :=
  0 < e₂ ∧ e₂ < r₂ ∧ e₂ < κ₂ ∧ e₂ < η ∧ 0 < e₃ ∧ e₃ < r₃ ∧ e₃ < κ₃ ∧ e₃ < η ∧
  ∀ N z : E2, ‖N‖ ≤ e₂ → ‖z‖ ≤ e₃ → ∃ (hN : ‖N‖ < r₂) (hz : ‖z‖ < r₃),
    (N, z) ∈ H.target ∧ H.symm (N, z) ∈ H.source ∧ (H.symm (N, z)).2 = z ∧ (Γ (H.symm (N, z))).1 = N ∧
    (H.symm (N, z)).1 ∈ R.target ∧ normalBlock Γ 0 z ∈ ξ.target ∧
    ∀ y m : CellBoundary 3, (T₂ (⟨N, hN⟩, y)).val = J 1 (Ψ 1 (Ts (⟨z, hz⟩, m)).val) ↔
      y = ξ.symm (normalBlock Γ 0 z) ∧ m = (R.symm (H.symm (N, z)).1).val

/-- **N4d.3 (generic).** The SAME N4d.1 package, the actual relative correction for every prescribed room, and the
whole-overlap formula under the visibly separate N5 premise. -/
def normalCorrectionTarget : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] [T2Space X]
    {r₂ r₃ : ℝ} (O₂ : Opens X) (T₂ : NormalSphereProduct r₂ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O₂)
    (Os : Opens X) (Ts : NormalSphereProduct r₃ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os)
    (h0 : ‖(0 : E2)‖ < r₂) (h03 : ‖(0 : E2)‖ < r₃)
    (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val))
    (y₀ m₀ : CellBoundary 3) (h₀ : normalSlice O₂ T₂ ⟨0, h0⟩ y₀ = (Ts (⟨0, h03⟩, m₀)).val)
    (κ₂ κ₃ : ℝ), 0 < κ₂ → 0 < κ₃ →
    MeetTransverseAt (normalSlice O₂ T₂ ⟨0, h0⟩) (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) y₀ m₀ h₀ →
    ∃ (hv₀ : (Ts (⟨0, h03⟩, m₀)).val ∈ O₂)
      (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2)
        (normalDomain O₂ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) hσ) E2 ∞)
      (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞) (a b : ℝ)
      (Ψ : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (Q : Set X)
      (c : PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ, E2 × E2) X (E2 × E2) ∞)
      (Γ : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞) (a₁ δ ε : ℝ),
      straighteningLaws O₂ T₂ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) hσ Os h0 y₀ m₀ κ₂ hv₀
        R ξ a b Ψ Q ∧
      germLaws O₂ T₂ Os Ts h03 hσ κ₂ κ₃ a b R ξ Ψ c Γ a₁ δ ε ∧
      ∀ W₀ : Set X, IsOpen W₀ → (Ts (⟨0, h03⟩, m₀)).val ∈ W₀ →
      ∃ (J : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (P V : Set X) (r₁ ρ η : ℝ)
        (H : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞),
        V ⊆ W₀ ∧
        correctionLaws O₂ T₂ Os Ts h0 h03 hσ m₀ κ₂ κ₃ R ξ Ψ c Γ a₁ δ J P V r₁ ρ η H ∧
        -- N5, visibly separate: the GLOBAL zero-section singleton is a PREMISE, never produced here
        ((∀ y m : CellBoundary 3, normalSlice O₂ T₂ ⟨0, h0⟩ y = (Ts (⟨0, h03⟩, m)).val → y = y₀ ∧ m = m₀) →
          ∃ e₂ e₃ : ℝ, overlapLaws O₂ T₂ Os Ts h03 hσ κ₂ κ₃ R ξ Ψ Γ J η H e₂ e₃)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **N4d.3 raw consumer** on the SAME original N3/N4a witnesses: every N4d.1 mark equation retained, the local
corrected marks, and the conditional whole overlap of the ORIGINAL `Θ₂`/`Θ₃` marks. -/
def normalCorrectionRawTarget : Prop :=
  ∀ (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N)
    (_ : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c₂ : ℝ) (_ : c₂ ∈ allCriticalValues F) (c₃ : ℝ) (_ : c₃ ∈ allCriticalValues F)
    (_ : AdjacentGap U g f₀ f₁ c₂ c₃)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk2 : F.interior.k p₂.val = 2)
    (_ : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 < c₃)
    (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃) (hk3 : F.interior.k p₃.val = 3)
    (η₂ : ℝ) (_ : 0 < η₂) (η₃ : ℝ) (_ : 0 < η₃),
  ∃ (C₂ : CommonCrossing F c₂ η₂)
    (C₃ : CommonCrossing F c₃ (min η₃ (c₃ - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))))
    (H₂ : C₂.scales.cut.adjunction ≃ₜ
      ({x | g x ≤ c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2} : Set (CappedCylinder (U:Set P))))
    (lo₃ hi₃ : ℝ) (R₃ : RegularBand U g lo₃ hi₃) (B₃ : SmoothTransportFamily U g A₀.smooth lo₃ hi₃ R₃)
    (L : C₂.scales.cut.adjunction ≃ₜ C₃.scales.cut.lowerSet)
    (Θ₂ : cutFreeFace F c₂ p₂ ≃ₜ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) × CellBoundary (5-2)))
    (Θ₃ : incomingFace F c₃ p₃ ≃ₜ (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)))
    (hs : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 ∈ Icc lo₃ hi₃),
    letI := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
    letI : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) :=
      ActualRegularMiddleLevelSmooth.actualFullLevel_isManifold U g A₀.smooth _
        (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
    ∃ (Os : Opens (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
      (Ts : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)) ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os)
      (h0 : ‖(0 : E2)‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3))
      (h02 : ‖(0 : E2)‖ < handleRadius (indexTwoChart F p₂ hk2))
      (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val)),
      -- RETAINED from N4d.1: the SAME N4a tube through the SAME `B₃`, and the strict radius margin
      (∀ z : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)), (Ts z).val.val =
        B₃.dynamics.flow ((F.interior.D p₃.val).χ (attachingModelPoint ActualSmoothMorseNormalProducts.three_le_five
          (Real.sqrt (2*C₃.scales.cut.δ)) z.1.val z.2))
          (c₃ - C₃.scales.cut.δ - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))) ∧
      handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s <
        9/8 * handleRadius (indexThreeChart F p₃ hk3) ∧
      -- RETAINED: the FULL N3 incoming marking at every closed original `(m, z)`, nonzero `z` included
      (∀ (m : CellBoundary 3) (z : E2) (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
          (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)),
        C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet) ∧
      (∀ (m : CellBoundary 3) (z : E2) (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
          (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
        (hzr : ‖z‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3))
        (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
        (H₂ (L.symm ⟨_, h⟩)).val = (Ts (⟨z, hzr⟩, m)).val.val) ∧
      -- RETAINED: the N1 outgoing marking of the SAME belt tube `T₂`
      (∀ (n : E2) (y : CellBoundary 3)
        (hκ : n ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)))
        (hn : ‖n‖ < handleRadius (indexTwoChart F p₂ hk2)),
        (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨n, hκ⟩, y)).val⟩)).val =
          (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
            (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
            (⟨n, hn⟩, y)).val.val) ∧
      -- RETAINED: `Os` is physically interior
      (∀ y : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2), y ∈ Os →
        y.val ∉ range (bottom (U:Set P)) ∧ y.val ∉ range (top (U:Set P))) ∧
      -- at EVERY actual transverse meeting (explicit LOCAL premise; GLOBAL N5 NOT assumed here)
      ∀ (y₀ m₀ : CellBoundary 3)
        (h₀ : normalSlice (beltTubeOpen U g (indexTwoChart F p₂ hk2))
          (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
            (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) ⟨0, h02⟩ y₀ =
          (Ts (⟨0, h0⟩, m₀)).val),
        MeetTransverseAt (normalSlice (beltTubeOpen U g (indexTwoChart F p₂ hk2))
          (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
            (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) ⟨0, h02⟩)
          (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) y₀ m₀ h₀ →
        ∃ (hv₀ : (Ts (⟨0, h0⟩, m₀)).val ∈ beltTubeOpen U g (indexTwoChart F p₂ hk2))
          (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2)
            (normalDomain (beltTubeOpen U g (indexTwoChart F p₂ hk2))
              (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) hσ) E2 ∞)
          (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞) (a b : ℝ)
          (Ψ : ℝ → (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯
            FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
          (Q : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
          (c : PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ, E2 × E2)
            (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) (E2 × E2) ∞)
          (Γ : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞) (a₁ δ ε : ℝ),
          straighteningLaws (beltTubeOpen U g (indexTwoChart F p₂ hk2))
            (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
              (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
            (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) hσ Os h02 y₀ m₀ (Real.sqrt (3*C₂.scales.b/4)) hv₀
            R ξ a b Ψ Q ∧
          germLaws (beltTubeOpen U g (indexTwoChart F p₂ hk2))
            (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
              (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
            Os Ts h0 hσ (Real.sqrt (3*C₂.scales.b/4))
            (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) a b R ξ Ψ c Γ a₁ δ ε ∧
          -- RETAINED: `Ψ` fixes both physical ends
          (∀ t (x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)),
            (x.val ∈ range (bottom (U:Set P)) ∨ x.val ∈ range (top (U:Set P))) → Ψ t x = x ∧ (Ψ t).symm x = x) ∧
          -- RETAINED: BOTH original markings through `Γ`
          (∀ n z : E2, ‖n‖ ≤ a₁ → ‖z‖ ≤ δ →
            ∃ (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
                (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
              (hzr : ‖z‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3))
              (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm ((R.symm n).val, ⟨z, hz⟩)).val⟩ ∈
                C₃.scales.cut.lowerSet)
              (hκ : (Γ (n, z)).1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)))
              (hN : ‖(Γ (n, z)).1‖ < handleRadius (indexTwoChart F p₂ hk2)),
              (H₂ (L.symm ⟨_, h⟩)).val = (Ts (⟨z, hzr⟩, (R.symm n).val)).val.val ∧
              Ψ 1 (Ts (⟨z, hzr⟩, (R.symm n).val)).val =
                (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                  (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
                  (⟨(Γ (n, z)).1, hN⟩, ξ.symm (Γ (n, z)).2)).val ∧
              (Ψ 1).symm (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                  (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
                  (⟨(Γ (n, z)).1, hN⟩, ξ.symm (Γ (n, z)).2)).val = (Ts (⟨z, hzr⟩, (R.symm n).val)).val ∧
              (Ψ 1 (Ts (⟨z, hzr⟩, (R.symm n).val)).val).val =
                (H₂ (C₂.scales.cut.cellCopy
                  ⟨.inl p₂, (Θ₂.symm (⟨(Γ (n, z)).1, hκ⟩, ξ.symm (Γ (n, z)).2)).val⟩)).val) ∧
          -- N4d.3 for EVERY prescribed open room
          ∀ W₀ : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)), IsOpen W₀ →
            (Ts (⟨0, h0⟩, m₀)).val ∈ W₀ →
          ∃ (J : ℝ → (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯
              FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
            (P' V : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))) (r₁ ρ η : ℝ)
            (H : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞),
            V ⊆ W₀ ∧
            correctionLaws (beltTubeOpen U g (indexTwoChart F p₂ hk2))
              (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
              Os Ts h02 h0 hσ m₀ (Real.sqrt (3*C₂.scales.b/4))
              (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) R ξ Ψ c Γ a₁ δ
              J P' V r₁ ρ η H ∧
            -- `J` fixes both physical ends
            (∀ t (x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)),
              (x.val ∈ range (bottom (U:Set P)) ∨ x.val ∈ range (top (U:Set P))) →
                J t x = x ∧ (J t).symm x = x) ∧
            -- the LOCAL corrected original marks at every small `(n, z)` (no N5)
            (∀ n z : E2, ‖n‖ ≤ ρ → ‖z‖ ≤ ρ →
              ∃ (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
                  (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
                (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm ((R.symm n).val, ⟨z, hz⟩)).val⟩ ∈
                  C₃.scales.cut.lowerSet)
                (hκ : (Γ (n, z)).1 ∈
                  Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)))
                (hlev : g (H₂ (L.symm ⟨_, h⟩)).val = c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
                (J 1 (Ψ 1 (⟨(H₂ (L.symm ⟨_, h⟩)).val, hlev⟩ :
                    FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))).val =
                  (H₂ (C₂.scales.cut.cellCopy
                    ⟨.inl p₂, (Θ₂.symm (⟨(Γ (n, z)).1, hκ⟩, ξ.symm (normalBlock Γ 0 z))).val⟩)).val) ∧
            -- N5, visibly separate: the whole overlap and the ORIGINAL marks at every small `(N, z)`
            ((∀ y m : CellBoundary 3, normalSlice (beltTubeOpen U g (indexTwoChart F p₂ hk2))
                (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                  (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
                ⟨0, h02⟩ y = (Ts (⟨0, h0⟩, m)).val → y = y₀ ∧ m = m₀) →
              ∃ e₂ e₃ : ℝ,
                overlapLaws (beltTubeOpen U g (indexTwoChart F p₂ hk2))
                  (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                    (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
                  Os Ts h0 hσ (Real.sqrt (3*C₂.scales.b/4))
                  (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) R ξ Ψ Γ J η H e₂ e₃ ∧
                ∀ N' z : E2, ‖N'‖ ≤ e₂ → ‖z‖ ≤ e₃ →
                  ∃ (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
                      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
                    (h : C₃.scales.cut.allCellMap
                      ⟨.inl p₃, (Θ₃.symm ((R.symm (H.symm (N', z)).1).val, ⟨z, hz⟩)).val⟩ ∈
                      C₃.scales.cut.lowerSet)
                    (hκ : N' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)))
                    (hlev : g (H₂ (L.symm ⟨_, h⟩)).val = c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
                    (J 1 (Ψ 1 (⟨(H₂ (L.symm ⟨_, h⟩)).val, hlev⟩ :
                        FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))).val =
                      (H₂ (C₂.scales.cut.cellCopy
                        ⟨.inl p₂, (Θ₂.symm (⟨N', hκ⟩, ξ.symm (normalBlock Γ 0 z))).val⟩)).val)

end Poincare4D.ActualRelativeMarkedNormalCorrection

#print Poincare4D.ActualRelativeMarkedNormalCorrection.correctionLaws
#print Poincare4D.ActualRelativeMarkedNormalCorrection.overlapLaws
#print Poincare4D.ActualRelativeMarkedNormalCorrection.normalCorrectionTarget
#print Poincare4D.ActualRelativeMarkedNormalCorrection.normalCorrectionRawTarget
