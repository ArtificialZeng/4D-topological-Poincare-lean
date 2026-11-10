import ThreadingTransport

/-! LEAD-CX-COLLAR: full and shrunk collar endpoints, with the extension
obligation exposed. These definitions prove no geometric admissibility. The
original theorem is INCOMPLETE. The older frozen threading files are unchanged. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.CollarEndpoint
open ThreadingContract FiniteBranchingPlumbingTower Consumers GlobalSelfPlumbing
universe u
variable {N : Type u} [TopologicalSpace N] {Q : LevelTree}

/-- Equality on the ENTIRE original collar, including every open normal coordinate. -/
def FullCollarEquation {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) (e : X ≃ₜ OpenHandle Q) : Prop :=
  ∀ x : OpenCollar Q F.cut, e (P.collar x) = x.val

/-- A controlled smaller collar around a compact normal disk of radius ρ.
The new radial cut may be larger; the normal bound is strictly smaller than
the original open normal radius and strictly larger than the compact radius. -/
structure CollarWindow (F : FramedTower N Q) (ρ : ℝ) where
  cut : ℝ
  cut_ge : F.cut ≤ cut
  cut_lt : cut < FiniteKinkPorts.outerRadius (rootKinks Q)
  normalBound : ℝ
  normal_pos : 0 < normalBound
  compact_lt : ρ < normalBound
  normal_lt : normalBound < normalRadius

abbrev WindowDomain {F : FramedTower N Q} {ρ : ℝ} (w : CollarWindow F ρ) :=
  {z : OpenHandle Q | w.cut < ‖(z.1 : ℂ)‖ ∧ ‖(z.2 : ℂ)‖ < w.normalBound}

/-- The smaller collar is the restriction of the SAME prescribed P.collar. -/
def windowInCollar {F : FramedTower N Q} {ρ : ℝ} (w : CollarWindow F ρ) :
    C(WindowDomain w, OpenCollar Q F.cut) :=
  ⟨fun z => ⟨z.val, w.cut_ge.trans_lt z.property.1⟩,
    continuous_subtype_val.subtype_mk _⟩

def ShrunkCollarEquation {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) {ρ : ℝ} (w : CollarWindow F ρ)
    (e : X ≃ₜ OpenHandle Q) : Prop :=
  ∀ x : WindowDomain w, e (P.collar (windowInCollar w x)) = x.val

/-- Still a whole-X homeomorphism, but its equation is only on this window.
This is NOT RelativeOpenStandard on the original full collar. -/
structure RelativeOnWindow {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) {ρ : ℝ} (w : CollarWindow F ρ) where
  e : X ≃ₜ OpenHandle Q
  collar_eq : ShrunkCollarEquation P w e

/-- The prescribed transition must extend to a homeomorphism of the WHOLE H.
This includes the attaching framing transition, not merely a core-circle equation. -/
def FullTransitionEquation {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) (e₀ : X ≃ₜ OpenHandle Q)
    (A : OpenHandle Q ≃ₜ OpenHandle Q) : Prop :=
  ∀ x : OpenCollar Q F.cut, A x.val = e₀ (P.collar x)

/-- UNPROVED per-instance geometric output obligation (full collar).
No theorem here infers this from an arbitrary collar, a setwise pair theorem,
or merely pointwise attaching agreement. -/
def RelativeCollarNormalization {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) (e₀ : X ≃ₜ OpenHandle Q) : Prop :=
  ∃ A : OpenHandle Q ≃ₜ OpenHandle Q, FullTransitionEquation P e₀ A

def WindowTransitionEquation {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) (e₀ : X ≃ₜ OpenHandle Q)
    {ρ : ℝ} (w : CollarWindow F ρ) (A : OpenHandle Q ≃ₜ OpenHandle Q) : Prop :=
  ∀ x : WindowDomain w, A x.val = e₀ (P.collar (windowInCollar w x))

/-- The corresponding fixed-window extension requirement. -/
def WindowAdmissible {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) (e₀ : X ≃ₜ OpenHandle Q)
    {ρ : ℝ} (w : CollarWindow F ρ) : Prop :=
  ∃ A : OpenHandle Q ≃ₜ OpenHandle Q, WindowTransitionEquation P e₀ w A

/-- UNPROVED geometric output: choose a smaller collar with uniform normal room
around the given compact disk AND prove its transition extends. It is not a
universal collar-uniqueness or arbitrary-extendability assertion. -/
def ShrunkRelativeCollarNormalization {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) (e₀ : X ≃ₜ OpenHandle Q)
    (ρ : ℝ) (_hρ : 0 < ρ ∧ ρ < normalRadius) : Prop :=
  ∃ w : CollarWindow F ρ, WindowAdmissible P e₀ w

/-- A frozen conditional consumer statement; existence of the extension remains
an input to the elementary normalization, not a conclusion about arbitrary P. -/
def normalizationStatement {F : FramedTower N Q} {X : Type u} [TopologicalSpace X]
    (P : OpenCassonPlacement F X) (e₀ : X ≃ₜ OpenHandle Q) : Prop :=
  Nonempty (RelativeOpenStandard P) ↔ RelativeCollarNormalization P e₀

end Poincare4D.CollarEndpoint
