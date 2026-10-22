import StraighteningTarget

/-!
# CL-ACTUAL-MARKED-TUBE-GERM (N4d.1): frozen raw targets

The actual full attaching-tube transition on the SAME native level, its exact inverse, and the MEASURED normal
frame. N4c straightened only the attaching SPHERE (the zero normal slice). Here the NONZERO original incoming normal
parameter `z` of the attaching tube is followed through the SAME N4c isotopy into the SAME belt coordinates.

Notation (all literal in the statements below):
- `T₂ : NormalSphereProduct r₂ ≃ₘ O₂` is the belt tube, and `Ts : NormalSphereProduct r₃ ≃ₘ Os` is the attaching
  tube. `σ m = Ts(0, m)` is the attaching zero section.
- `R, ξ, a, b, Ψ, Q` are the outputs of ONE call of the generic N4c producer, with ALL of its laws retained
  (`straighteningLaws` is literally the body of `supportedStraighteningTarget`; the gate checks this by `Iff.rfl`).
- `m(n) = (R⁻¹ n).val`; `A(n, z) = Ts(z, m(n))`; `q(N) = ξ(meridianGraph … R N)`.
- `c` is the native belt-coordinate patch `x ↦ ((T₂⁻¹ x).1, ξ (T₂⁻¹ x).2)`, with `c⁻¹(N, Y) = T₂(N, ξ⁻¹ Y)`.

`germLaws` packages these laws:
1. Output radii `a₁ < a, κ₂` and `δ < κ₃, r₃`. The closed product `B̄(a₁) × B̄(δ)` lies in `Γ.source`, and a closed
   ball of radius `ε` lies in `Γ.target`.
2. `Γ = c ∘ Ψ 1 ∘ A` on its EXACT natural domain, as a genuine C∞ `PartialDiffeomorph` of `E2 × E2`.
3. The exact target and inverse. `Γ⁻¹ w = (R(m), z)`, with `(z, m) = Ts⁻¹((Ψ 1)⁻¹(c⁻¹ w))`; the literal ORIGINAL
   normal coordinate `z` and `R(m)` are recovered.
4. The all-time supported-shear readout. With `N, Y` the belt coordinates of `A(n, z)`:
   `c(Ψ t A(n, z)) = (N, Y − t • q N)` and `Γ(n, z) = (N, Y − q N)`.
5. `Γ(n, 0) = (n, 0)`: the horizontal core is fixed.
6. The measured normal frame at `(n, 0)`, for `‖n‖ < a₁`:
   - `DΓ(n,0)(u, v) = (u + A₁(n) v, B(n) v)`, with `A₁ = couplingBlock` and `B = normalBlock`;
   - `DΓ` is invertible with inverse `DΓ⁻¹(n, 0)`;
   - `B(n)` is invertible with the EXPLICIT inverse `normalBlock Γ⁻¹ n`;
   - `det B(n) ≠ 0` and `det B(n) · det B(0) > 0`; B is C∞ on the open disk.

   No determinant is asserted positive. `B` is NOT asserted to be the identity, and no prescribed framing is asserted
   or used.
7. The straightened original tube point in the SAME belt coordinates: `Ψ 1 (Ts(z, m(n))) = T₂(Γ(n, z).1, ξ⁻¹ Γ(n, z).2)`,
   and the reverse.

The raw consumer feeds the SAME N3/N4a witnesses (`H₂, L, B₃, Θ₂, Θ₃`, the SAME `Ts`) and adds:
- the FULL N3 incoming `Θ₃` readout at every nonzero normal parameter;
- the N1 outgoing `Θ₂` reading of the SAME belt tube;
- at every actual transverse meeting (explicit LOCAL premise; the GLOBAL N5 singleton is NOT assumed), `Ψ 1` maps the
  ORIGINAL incoming point `Θ₃⁻¹(m(n), z)` to the ORIGINAL outgoing point `Θ₂⁻¹(Γ(n, z).1, ξ⁻¹ Γ(n, z).2)`.

No desired matching, framing or chart certificate is an input. Old fixed radii, other-cell protection, collar
reinsertion, framing comparison, N5 and N6 remain open successors.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMarkedTubeGerm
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
open ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  beltTubeOpen actualIndexTwoBeltTubeDiffeomorph)

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The N4c output laws: LITERALLY the body of `supportedStraighteningTarget` (audited by `Iff.rfl` in the gate). -/
def straighteningLaws {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {r : ℝ} (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O)
    (σ : CellBoundary 3 → X) (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ σ) (Os : Opens X)
    (h0 : ‖(0 : E2)‖ < r) (y₀ m₀ : CellBoundary 3) (κ : ℝ) (hv₀ : σ m₀ ∈ O)
    (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (normalDomain O σ hσ) E2 ∞)
    (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞) (a b : ℝ)
    (Ψ : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (Q : Set X) : Prop :=
  -- N4b retained: the SAME local inverse of the actual normal reading
  (⟨m₀, hv₀⟩ : normalDomain O σ hσ) ∈ R.source ∧
  (∀ v ∈ R.source, R v = normalReading O T σ hσ v) ∧ R ⟨m₀, hv₀⟩ = 0 ∧
  (∀ n ∈ R.target, normalReading O T σ hσ (R.symm n) = n) ∧
  (∀ v ∈ R.source, R.symm (normalReading O T σ hσ v) = v) ∧
  (∀ n ∈ R.target, ∀ hn : ‖n‖ < r,
    (T (⟨n, hn⟩, meridianGraph O T σ hσ R n)).val = σ (R.symm n).val) ∧
  (R.symm 0).val = m₀ ∧ meridianGraph O T σ hσ R 0 = y₀ ∧
  ContMDiffOn 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ (fun n => (R.symm n).val) R.target ∧
  ContMDiffOn 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ (meridianGraph O T σ hσ R) R.target ∧
  -- the centered sphere chart and the output radii
  y₀ ∈ ξ.source ∧ ξ y₀ = 0 ∧
  0 < a ∧ a < κ ∧ a < r ∧ 0 < b ∧ Metric.closedBall (0 : E2) a ⊆ R.target ∧
  (∀ n ∈ Metric.closedBall (0 : E2) a, meridianGraph O T σ hσ R n ∈ ξ.source) ∧
  -- ONE all-real native C∞ isotopy from the identity, with one compact support in `O ∩ Os`
  Ψ 0 = Diffeomorph.refl (𝓡∂ 4) X ∞ ∧
  ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun z : ℝ × X => Ψ z.1 z.2) ∧
  ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun z : ℝ × X => (Ψ z.1).symm z.2) ∧
  IsCompact Q ∧ Q ⊆ (O : Set X) ∧ Q ⊆ (Os : Set X) ∧
  (∀ (t : ℝ) (x : X), x ∉ Q → Ψ t x = x ∧ (Ψ t).symm x = x) ∧
  -- the WHOLE belt zero slice is fixed
  (∀ (t : ℝ) (y : CellBoundary 3), Ψ t (normalSlice O T ⟨0, h0⟩ y) = normalSlice O T ⟨0, h0⟩ y ∧
    (Ψ t).symm (normalSlice O T ⟨0, h0⟩ y) = normalSlice O T ⟨0, h0⟩ y) ∧
  -- `O` and its literal first normal coordinate are preserved
  (∀ (t : ℝ) (x : X) (hx : x ∈ O), ∃ hx' : Ψ t x ∈ O, (T.symm ⟨Ψ t x, hx'⟩).1 = (T.symm ⟨x, hx⟩).1) ∧
  (∀ (t : ℝ) (x : X) (hx : x ∈ O), ∃ hx' : (Ψ t).symm x ∈ O,
    (T.symm ⟨(Ψ t).symm x, hx'⟩).1 = (T.symm ⟨x, hx⟩).1) ∧
  -- the exact local straightening law, with the chart memberships
  (∀ (n z : E2) (t : ℝ), ‖n‖ ≤ a → ‖z‖ ≤ b → t ∈ Icc (0:ℝ) 1 → ∀ hn : ‖n‖ < r,
    ξ (meridianGraph O T σ hσ R n) + z ∈ ξ.target ∧
    (1 - t) • ξ (meridianGraph O T σ hσ R n) + z ∈ ξ.target ∧
    Ψ t (T (⟨n, hn⟩, ξ.symm (ξ (meridianGraph O T σ hσ R n) + z))).val =
      (T (⟨n, hn⟩, ξ.symm ((1 - t) • ξ (meridianGraph O T σ hσ R n) + z))).val ∧
    (Ψ t).symm (T (⟨n, hn⟩, ξ.symm ((1 - t) • ξ (meridianGraph O T σ hσ R n) + z))).val =
      (T (⟨n, hn⟩, ξ.symm (ξ (meridianGraph O T σ hσ R n) + z))).val) ∧
  -- the SAME `σ(m(n))` is straightened onto `T(n, y₀)`
  (∀ n : E2, ‖n‖ ≤ a → ∀ hn : ‖n‖ < r,
    Ψ 1 (σ (R.symm n).val) = (T (⟨n, hn⟩, y₀)).val ∧ (Ψ 1).symm (T (⟨n, hn⟩, y₀)).val = σ (R.symm n).val) ∧
  -- and for every ORIGINAL attaching parameter in the source, through its exact normal reading
  (∀ v ∈ R.source, ‖normalReading O T σ hσ v‖ ≤ a → ∀ hn : ‖normalReading O T σ hσ v‖ < r,
    Ψ 1 (σ v.val) = (T (⟨normalReading O T σ hσ v, hn⟩, y₀)).val ∧
    (Ψ 1).symm (T (⟨normalReading O T σ hσ v, hn⟩, y₀)).val = σ v.val)

/-- The measured normal block `B(n) = snd ∘ DΓ(n, 0) ∘ inr` of a map `Γ` of `E2 × E2`. -/
def normalBlock (Γ : E2 × E2 → E2 × E2) (n : E2) : E2 →L[ℝ] E2 :=
  (ContinuousLinearMap.snd ℝ E2 E2).comp ((fderiv ℝ Γ (n, 0)).comp (ContinuousLinearMap.inr ℝ E2 E2))

/-- The coupling block `A₁(n) = fst ∘ DΓ(n, 0) ∘ inr` of a map `Γ` of `E2 × E2`. -/
def couplingBlock (Γ : E2 × E2 → E2 × E2) (n : E2) : E2 →L[ℝ] E2 :=
  (ContinuousLinearMap.fst ℝ E2 E2).comp ((fderiv ℝ Γ (n, 0)).comp (ContinuousLinearMap.inr ℝ E2 E2))

/-- **N4d.1 laws** of the actual tube transition `Γ = c ∘ Ψ 1 ∘ A`, `A(n, z) = Ts(z, m(n))`. -/
def germLaws {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {r₂ r₃ : ℝ} (O₂ : Opens X) (T₂ : NormalSphereProduct r₂ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O₂)
    (Os : Opens X) (Ts : NormalSphereProduct r₃ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os) (h03 : ‖(0 : E2)‖ < r₃)
    (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val))
    (κ₂ κ₃ a b : ℝ)
    (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2)
      (normalDomain O₂ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) hσ) E2 ∞)
    (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞)
    (Ψ : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X))
    (c : PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ, E2 × E2) X (E2 × E2) ∞)
    (Γ : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞) (a₁ δ ε : ℝ) : Prop :=
  -- (1) output radii and output products
  0 < a₁ ∧ a₁ < a ∧ a₁ < κ₂ ∧ 0 < δ ∧ δ < κ₃ ∧ δ < r₃ ∧ 0 < ε ∧
  Metric.closedBall (0 : E2) a₁ ×ˢ Metric.closedBall (0 : E2) δ ⊆ Γ.source ∧
  Metric.closedBall (0 : E2 × E2) ε ⊆ Γ.target ∧
  -- the native belt-coordinate patch `c`, exactly
  (∀ x : X, x ∈ c.source ↔ ∃ hx : x ∈ O₂, (T₂.symm ⟨x, hx⟩).2 ∈ ξ.source) ∧
  (∀ (x : X) (hx : x ∈ O₂), (T₂.symm ⟨x, hx⟩).2 ∈ ξ.source →
    c x = ((T₂.symm ⟨x, hx⟩).1.val, ξ (T₂.symm ⟨x, hx⟩).2)) ∧
  (∀ N Y : E2, (N, Y) ∈ c.target ↔ ‖N‖ < r₂ ∧ Y ∈ ξ.target) ∧
  (∀ (N Y : E2) (hN : ‖N‖ < r₂), c.symm (N, Y) = (T₂ (⟨N, hN⟩, ξ.symm Y)).val) ∧
  -- (2) `Γ = c ∘ Ψ 1 ∘ A` on its EXACT natural domain
  (∀ p : E2 × E2, p ∈ Γ.source ↔ ∃ hz : ‖p.2‖ < r₃, p.1 ∈ R.target ∧
    Ψ 1 (Ts (⟨p.2, hz⟩, (R.symm p.1).val)).val ∈ c.source) ∧
  (∀ p ∈ Γ.source, ∀ hz : ‖p.2‖ < r₃, Γ p = c (Ψ 1 (Ts (⟨p.2, hz⟩, (R.symm p.1).val)).val) ∧
    (Ψ 1).symm (c.symm (Γ p)) = (Ts (⟨p.2, hz⟩, (R.symm p.1).val)).val) ∧
  -- (3) the exact target and the exact inverse, recovering the ORIGINAL `z` and `R(m)`
  (∀ w : E2 × E2, w ∈ Γ.target ↔ w ∈ c.target ∧ ∃ hx : (Ψ 1).symm (c.symm w) ∈ Os,
    ∃ hm : (Ts.symm ⟨(Ψ 1).symm (c.symm w), hx⟩).2 ∈
      normalDomain O₂ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) hσ,
    (⟨(Ts.symm ⟨(Ψ 1).symm (c.symm w), hx⟩).2, hm⟩ :
      normalDomain O₂ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) hσ) ∈ R.source) ∧
  (∀ w ∈ Γ.target, ∀ (hx : (Ψ 1).symm (c.symm w) ∈ Os)
    (hm : (Ts.symm ⟨(Ψ 1).symm (c.symm w), hx⟩).2 ∈
      normalDomain O₂ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) hσ),
    Γ.symm w = (R ⟨(Ts.symm ⟨(Ψ 1).symm (c.symm w), hx⟩).2, hm⟩,
      (Ts.symm ⟨(Ψ 1).symm (c.symm w), hx⟩).1.val)) ∧
  (∀ w ∈ Γ.target, ∃ hz : ‖(Γ.symm w).2‖ < r₃, (Γ.symm w).1 ∈ R.target ∧
    (Ts (⟨(Γ.symm w).2, hz⟩, (R.symm (Γ.symm w).1).val)).val = (Ψ 1).symm (c.symm w)) ∧
  (∀ p ∈ Γ.source, Γ p ∈ Γ.target ∧ Γ.symm (Γ p) = p) ∧
  (∀ w ∈ Γ.target, Γ.symm w ∈ Γ.source ∧ Γ (Γ.symm w) = w) ∧
  ContDiffOn ℝ ∞ Γ Γ.source ∧ ContDiffOn ℝ ∞ Γ.symm Γ.target ∧
  -- (4) the all-time supported-shear readout on the closed output product
  (∀ (n z : E2) (t : ℝ), ‖n‖ ≤ a₁ → ‖z‖ ≤ δ → t ∈ Icc (0:ℝ) 1 →
    ∃ (hz : ‖z‖ < r₃) (hA : (Ts (⟨z, hz⟩, (R.symm n).val)).val ∈ O₂),
      n ∈ R.target ∧ (T₂.symm ⟨(Ts (⟨z, hz⟩, (R.symm n).val)).val, hA⟩).2 ∈ ξ.source ∧
      ‖(T₂.symm ⟨(Ts (⟨z, hz⟩, (R.symm n).val)).val, hA⟩).1.val‖ ≤ a ∧
      ‖ξ (T₂.symm ⟨(Ts (⟨z, hz⟩, (R.symm n).val)).val, hA⟩).2 -
        ξ (meridianGraph O₂ T₂ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) hσ R
          (T₂.symm ⟨(Ts (⟨z, hz⟩, (R.symm n).val)).val, hA⟩).1.val)‖ ≤ b ∧
      Ψ t (Ts (⟨z, hz⟩, (R.symm n).val)).val ∈ c.source ∧
      c (Ψ t (Ts (⟨z, hz⟩, (R.symm n).val)).val) =
        ((T₂.symm ⟨(Ts (⟨z, hz⟩, (R.symm n).val)).val, hA⟩).1.val,
          ξ (T₂.symm ⟨(Ts (⟨z, hz⟩, (R.symm n).val)).val, hA⟩).2 -
          t • ξ (meridianGraph O₂ T₂ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) hσ R
            (T₂.symm ⟨(Ts (⟨z, hz⟩, (R.symm n).val)).val, hA⟩).1.val)) ∧
      Γ (n, z) = ((T₂.symm ⟨(Ts (⟨z, hz⟩, (R.symm n).val)).val, hA⟩).1.val,
          ξ (T₂.symm ⟨(Ts (⟨z, hz⟩, (R.symm n).val)).val, hA⟩).2 -
          ξ (meridianGraph O₂ T₂ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) hσ R
            (T₂.symm ⟨(Ts (⟨z, hz⟩, (R.symm n).val)).val, hA⟩).1.val))) ∧
  -- (5) the horizontal core is fixed
  (∀ n : E2, ‖n‖ ≤ a₁ → Γ (n, 0) = (n, 0)) ∧
  -- (6) the measured normal frame at `(n, 0)`; its sign is retained, never asserted positive
  (∀ n : E2, ‖n‖ < a₁ →
    DifferentiableAt ℝ Γ (n, 0) ∧ DifferentiableAt ℝ Γ.symm (n, 0) ∧
    (fderiv ℝ Γ (n, 0)).comp (fderiv ℝ Γ.symm (n, 0)) = ContinuousLinearMap.id ℝ (E2 × E2) ∧
    (fderiv ℝ Γ.symm (n, 0)).comp (fderiv ℝ Γ (n, 0)) = ContinuousLinearMap.id ℝ (E2 × E2) ∧
    (fderiv ℝ Γ (n, 0)).IsInvertible ∧
    (∀ u v : E2, fderiv ℝ Γ (n, 0) (u, v) = (u + couplingBlock Γ n v, normalBlock Γ n v)) ∧
    (∀ u v : E2, fderiv ℝ Γ.symm (n, 0) (u, v) = (u + couplingBlock Γ.symm n v, normalBlock Γ.symm n v)) ∧
    (normalBlock Γ n).comp (normalBlock Γ.symm n) = ContinuousLinearMap.id ℝ E2 ∧
    (normalBlock Γ.symm n).comp (normalBlock Γ n) = ContinuousLinearMap.id ℝ E2 ∧
    (normalBlock Γ n).IsInvertible ∧
    LinearMap.det (normalBlock Γ n : E2 →ₗ[ℝ] E2) ≠ 0 ∧
    0 < LinearMap.det (normalBlock Γ n : E2 →ₗ[ℝ] E2) * LinearMap.det (normalBlock Γ 0 : E2 →ₗ[ℝ] E2)) ∧
  ContDiffOn ℝ ∞ (normalBlock Γ) (Metric.ball (0 : E2) a₁) ∧
  ContDiffOn ℝ ∞ (couplingBlock Γ) (Metric.ball (0 : E2) a₁) ∧
  -- (7) the straightened ORIGINAL tube point, in the SAME belt coordinates
  (∀ n z : E2, ‖n‖ ≤ a₁ → ‖z‖ ≤ δ → ∃ (hz : ‖z‖ < r₃) (hN : ‖(Γ (n, z)).1‖ < r₂),
    Ψ 1 (Ts (⟨z, hz⟩, (R.symm n).val)).val = (T₂ (⟨(Γ (n, z)).1, hN⟩, ξ.symm (Γ (n, z)).2)).val ∧
    (Ψ 1).symm (T₂ (⟨(Γ (n, z)).1, hN⟩, ξ.symm (Γ (n, z)).2)).val = (Ts (⟨z, hz⟩, (R.symm n).val)).val)

/-- **N4d.1 (generic).** The actual tube transition, from ONE call of the generic N4c producer. -/
def markedTubeGermTarget : Prop :=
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
      germLaws O₂ T₂ Os Ts h03 hσ κ₂ κ₃ a b R ξ Ψ c Γ a₁ δ ε

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **N4d.1 raw consumer** on the SAME original N3/N4a witnesses, under the explicit LOCAL transverse premise. -/
def markedTubeGermRawTarget : Prop :=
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
      -- the SAME N4a tube through the SAME `B₃`, and the strict radius margin
      (∀ z : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)), (Ts z).val.val =
        B₃.dynamics.flow ((F.interior.D p₃.val).χ (attachingModelPoint ActualSmoothMorseNormalProducts.three_le_five
          (Real.sqrt (2*C₃.scales.cut.δ)) z.1.val z.2))
          (c₃ - C₃.scales.cut.δ - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))) ∧
      handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s <
        9/8 * handleRadius (indexThreeChart F p₃ hk3) ∧
      -- the FULL N3 incoming marking, at EVERY closed original parameter `(m, z)`, nonzero `z` included
      (∀ (m : CellBoundary 3) (z : E2) (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
          (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)),
        C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet) ∧
      (∀ (m : CellBoundary 3) (z : E2) (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
          (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
        (hzr : ‖z‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3))
        (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
        (H₂ (L.symm ⟨_, h⟩)).val = (Ts (⟨z, hzr⟩, m)).val.val) ∧
      -- the N1 outgoing marking of the SAME belt tube `T₂`, in its actual (normal, sphere) coordinates
      (∀ (n : E2) (y : CellBoundary 3)
        (hκ : n ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)))
        (hn : ‖n‖ < handleRadius (indexTwoChart F p₂ hk2)),
        (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨n, hκ⟩, y)).val⟩)).val =
          (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
            (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
            (⟨n, hn⟩, y)).val.val) ∧
      -- `Os` is physically interior: it avoids both ends
      (∀ y : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2), y ∈ Os →
        y.val ∉ range (bottom (U:Set P)) ∧ y.val ∉ range (top (U:Set P))) ∧
      -- N4d.1 at EVERY actual transverse meeting (explicit LOCAL premise; GLOBAL N5 not assumed)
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
          -- both physical ends of `X` are fixed
          (∀ t (x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)),
            (x.val ∈ range (bottom (U:Set P)) ∨ x.val ∈ range (top (U:Set P))) → Ψ t x = x ∧ (Ψ t).symm x = x) ∧
          -- BOTH original markings through the actual transition `Γ`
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
                  ⟨.inl p₂, (Θ₂.symm (⟨(Γ (n, z)).1, hκ⟩, ξ.symm (Γ (n, z)).2)).val⟩)).val)

end Poincare4D.ActualMarkedTubeGerm

#print Poincare4D.ActualMarkedTubeGerm.straighteningLaws
#print Poincare4D.ActualMarkedTubeGerm.germLaws
#print Poincare4D.ActualMarkedTubeGerm.markedTubeGermTarget
#print Poincare4D.ActualMarkedTubeGerm.markedTubeGermRawTarget
