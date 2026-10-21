import NativeTwistedSpheres

/-!
# Native relative flows: agreement on invariant sets, and uniqueness for a fixed strip

This is a small self-initiated supplier (Claude). It is not a lane of the finite equal-index stage and does not
start it.

Codex's frozen native API (`ff37ddebe`) has two relevant tools.
- `relative_flow_eq_of_agree` compares two actual flows on a forward time window, inside an OPEN set where the
  fields agree.
- My `EqualIndex.flow_eq_on_ends_of_V_eq` (`b37b1d9cb`) handles the special set "the two physical ends".

What is missing is the general statement behind both, and its main corollary: a strip `D` has only ONE actual
relative flow. A native finite stage must carry an explicit `RelativeGradientFlow` for each strip (there is no built-in
`D.flow`), so its invariant needs this to be well defined. Suppliers that take flows as explicit inputs, such as
DeepSeek's `arm_avoids_of_tube` port, can then be fed whatever flow the stage built.

* **`flow_eq_of_V_eq_on_invariant`.** Let `S` be `F₂`-invariant, `F₂.flow t x ∈ S` for all `t` and all `x ∈ S`.
  If `D₂.V = D₁.V` POINTWISE on `S`, then `F₂.flow t x = F₁.flow t x` for every `x ∈ S` and every real `t`.
  - Proof: native local uniqueness `NativeFlow.integralCurveAt_eventuallyEq`, plus continuity and the connectedness
    of `ℝ`. The agreement set is clopen.
  - No openness of `S` is needed.
* **`flow_eq_of_V_eq`.** If `D₂.V = D₁.V` everywhere, the flows agree everywhere.
* **`flow_unique`.** Any two `RelativeGradientFlow D` for the SAME `D` have the same `flow`.
* **`leftSphere_eq_of_same` / `rightSphere_eq_of_same`.** The actual spheres do not depend on the chosen flow.
* **`flow_eq_on_ends_of_V_eq'`.** The physical-end case, re-derived from the general statement.

Not claimed: the finite stage, arm avoidance, all-pairs, cancellation, Poincaré.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.FlowUniqueness
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- **Agreement of two actual relative flows on an invariant set.** Let `S` be invariant under `F₂` for ALL real
times, and let the two fields agree POINTWISE on `S`. Then the two flows agree on `S` for ALL real times. -/
theorem flow_eq_of_V_eq_on_invariant {D₁ D₂ : GradientLikeStrip fiveModel g a b crit}
    (F₁ : RelativeGradientFlow D₁) (F₂ : RelativeGradientFlow D₂) {S : Set (CappedCylinder (U:Set P))}
    (hS : ∀ x ∈ S, ∀ t, F₂.flow t x ∈ S) (hV : ∀ x ∈ S, D₂.V x = D₁.V x)
    {x : CappedCylinder (U:Set P)} (hx : x ∈ S) (t : ℝ) : F₂.flow t x = F₁.flow t x := by
  have hγ₂ : IsMIntegralCurve (fun s => F₂.flow s x) (toNativeField D₁.V) := by
    intro s
    have heq : toNativeField D₂.V (F₂.flow s x) = toNativeField D₁.V (F₂.flow s x) :=
      congrArg (mfderiv fiveModel nativeModel (modelChange U).symm (F₂.flow s x)) (hV _ (hS x hx s))
    exact (F₂.native_integral x s).congr_mfderiv (congrArg ((1:ℝ→L[ℝ]ℝ).smulRight) heq)
  have hC : IsClopen {s : ℝ | F₂.flow s x = F₁.flow s x} := by
    refine ⟨isClosed_eq (F₂.native_integral x).continuous (F₁.native_integral x).continuous, ?_⟩
    refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    have heq := NativeFlow.integralCurveAt_eventuallyEq
      ((toNativeField_smooth D₁.V D₁.smooth).of_le (by simp : (1:ℕ∞ω)≤∞)).contMDiffAt
      ((F₁.native_integral x).isMIntegralCurveAt s) (hγ₂.isMIntegralCurveAt s)
      (show F₂.flow s x = F₁.flow s x from hs).symm
    exact heq.mono fun _ h => h.symm
  have h0 : (0:ℝ) ∈ {s : ℝ | F₂.flow s x = F₁.flow s x} := by
    show F₂.flow 0 x = F₁.flow 0 x
    rw [F₁.initial, F₂.initial]
  exact Set.eq_univ_iff_forall.1 (hC.eq_univ ⟨0, h0⟩) t

/-- Two actual relative flows whose gradient fields agree everywhere are equal. -/
theorem flow_eq_of_V_eq {D₁ D₂ : GradientLikeStrip fiveModel g a b crit}
    (F₁ : RelativeGradientFlow D₁) (F₂ : RelativeGradientFlow D₂) (hV : ∀ x, D₂.V x = D₁.V x) :
    F₂.flow = F₁.flow := by
  funext t x
  exact flow_eq_of_V_eq_on_invariant F₁ F₂ (S := univ) (fun _ _ _ => mem_univ _) (fun y _ => hV y)
    (mem_univ x) t

/-- **Uniqueness of the actual relative flow of a fixed strip.** -/
theorem flow_unique {D : GradientLikeStrip fiveModel g a b crit} (F₁ F₂ : RelativeGradientFlow D) :
    F₁.flow = F₂.flow :=
  flow_eq_of_V_eq F₂ F₁ fun _ => rfl

/-- The actual left sphere of a fixed strip does not depend on the chosen relative flow. -/
theorem leftSphere_eq_of_same {D : GradientLikeStrip fiveModel g a b crit} (F₁ F₂ : RelativeGradientFlow D)
    (q : CappedCylinder (U:Set P)) (hq : q ∈ crit) (ε c : ℝ) :
    F₁.leftSphere q hq ε c = F₂.leftSphere q hq ε c := by
  unfold RelativeGradientFlow.leftSphere
  rw [flow_unique F₁ F₂]

/-- The actual right sphere of a fixed strip does not depend on the chosen relative flow. -/
theorem rightSphere_eq_of_same {D : GradientLikeStrip fiveModel g a b crit} (F₁ F₂ : RelativeGradientFlow D)
    (p : CappedCylinder (U:Set P)) (hp : p ∈ crit) (ε c : ℝ) :
    F₁.rightSphere p hp ε c = F₂.rightSphere p hp ε c := by
  unfold RelativeGradientFlow.rightSphere
  rw [flow_unique F₁ F₂]

/-- The physical-end case, re-derived from the general statement. The ends are invariant by the structure field
`ends`. -/
theorem flow_eq_on_ends_of_V_eq' {D₁ D₂ : GradientLikeStrip fiveModel g a b crit}
    (F₁ : RelativeGradientFlow D₁) (F₂ : RelativeGradientFlow D₂)
    (hV : ∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), D₂.V x = D₁.V x)
    {x : CappedCylinder (U:Set P)} (hx : x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)))
    (t : ℝ) : F₂.flow t x = F₁.flow t x :=
  flow_eq_of_V_eq_on_invariant F₁ F₂ (fun y hy s => by
    rcases hy with h | h
    · exact Or.inl ((F₂.ends y s).1.2 h)
    · exact Or.inr ((F₂.ends y s).2.2 h)) hV hx t

end Poincare4D.NativeRelativeCriticalSwap.FlowUniqueness
