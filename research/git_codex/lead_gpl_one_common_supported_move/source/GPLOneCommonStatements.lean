import GPLCommonCapture
import GPLDiskRegular
import GPLSupported

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2 ActualSupportedTranslation ActualCompactSupportedAvoidance

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {T : ImmersedSurface M g}
  {P : Problem D S T} {x : M.Space}

/-- The original atlas chart named by the two actual capture families. -/
def CommonCapture.chart (C : CommonCapture P x) : OpenPartialHomeomorph M.Space E :=
  M.charts.chart (D.atlas.anchor C.slot)

def CommonCapture.moveNeighborhood (C : CommonCapture P x) (r : ℝ) : Set M.Space :=
  C.chart.source ∩ C.chart ⁻¹' ball (C.chart x) r

def CommonCapture.moveSupport (C : CommonCapture P x) (r : ℝ) : Set M.Space :=
  C.chart.symm '' closedBall (C.chart x) (4 * r)

/-- Actual terminal-coordinate germs, with the single cutoff evaluated on each
first extension, at every native post-move incidence in the inner neighborhood. -/
def ActiveCapturedPairs (C : CommonCapture P x) (r : ℝ) (ρ : E → ℝ) (v : E)
    (k : X ≃ₜ X) : Prop :=
  ∀ a b, moved k f a = g b → M.into (g b) ∈ C.moveNeighborhood r →
    a ∈ P.first.window ∧ b ∈ P.second.window ∧
    ∃ (i : ↥(P.first.captureIndices x)) (j : ↥(P.second.captureIndices x)),
      let p := C.first.piece i
      let q := C.second.piece j
      let u := S.source.chart p.center
      let w := T.source.chart q.center
      let F := movedSheet p.extension (ρ ∘ p.extension) v
      a ∈ p.compactSet ∧ b ∈ q.compactSet ∧ ρ (p.extension (u a)) = 1 ∧
      F (u a) = q.extension (w b) ∧ SheetTransverse F q.extension (u a) (w b) ∧
      F =ᶠ[nhds (u a)] C.chart ∘ M.into ∘ moved k f ∘ u.symm ∧
      q.extension =ᶠ[nhds (w b)] C.chart ∘ M.into ∘ g ∘ w.symm

/-- One supported ambient and native move for the original captured families. -/
structure OneCommonMove (C : CommonCapture P x) (ε : ℝ) where
  r : ℝ
  radius_pos : 0 < r
  neighborhood_open : IsOpen (C.moveNeighborhood r)
  center_mem : x ∈ C.moveNeighborhood r
  support_region : C.moveSupport r ⊆
    (P.region \ P.fixedSet) ∩ {y | D.metric.dist y x < C.η}
  ρ : E → ℝ
  cutoff : Cutoff ρ (closedBall (C.chart x) (2 * r)) (ball (C.chart x) (4 * r))
  v : E
  coordinate_size : ‖v‖ < min r ε
  localFamily : ℝ → E ≃ₜ E
  formula : ∀ t z, localFamily t z = z + ρ z • (Real.smoothTransition t • v)
  pasted : PastedFamily M (D.atlas.anchor C.slot) (closedBall (C.chart x) (4 * r)) localFamily
  lift : ℝ → X ≃ₜ X
  marking : ∀ t x, M.into (lift t x) = pasted.H t (M.into x)
  lift_joint : Continuous (fun p : ℝ × X => lift p.1 p.2)
  lift_joint_inverse : Continuous (fun p : ℝ × X => (lift p.1).symm p.2)
  initial : ∀ t ≤ 0, pasted.H t = Homeomorph.refl M.Space
  terminal : ∀ t, 1 ≤ t → pasted.H t = pasted.H 1
  lift_initial : ∀ t ≤ 0, lift t = Homeomorph.refl X
  lift_terminal : ∀ t, 1 ≤ t → lift t = lift 1
  small : ∀ t y,
    D.metric.dist (pasted.H t y) y < min C.η (min (P.buffer / 2) ε) ∧
    D.metric.dist ((pasted.H t).symm y) y < min C.η (min (P.buffer / 2) ε)
  chart_small : ChartSmall D pasted.H ε
  chart_small_inverse : ChartSmall D (fun t => (pasted.H t).symm) ε
  immersion : ImmersedSurface M (moved (lift 1) f)
  same_source : immersion.source = S.source
  active : ActiveCapturedPairs C r ρ v (lift 1)

def oneCommonMoveTarget (P : Problem D S T) (x : M.Space) (ε : ℝ) : Prop :=
  x ∈ P.region \ P.fixedSet →
  (∃ a ∈ P.first.window, M.into (f a) = x) →
  (∃ b ∈ P.second.window, M.into (g b) = x) →
  0 < ε → ∃ C : CommonCapture P x, Nonempty (OneCommonMove C ε)

def oneCommonNativeTarget (P : Problem D S T) (x : M.Space) (ε : ℝ) : Prop :=
  x ∈ P.region \ P.fixedSet →
  (∃ a ∈ P.first.window, M.into (f a) = x) →
  (∃ b ∈ P.second.window, M.into (g b) = x) →
  0 < ε → ∃ (C : CommonCapture P x) (W : OneCommonMove C ε),
    ∀ a b, moved (W.lift 1) f a = g b → M.into (g b) ∈ C.moveNeighborhood W.r →
      TransverseAt W.immersion T a b

end Poincare4D.GPL.Global
