import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.WhiskeredWhitney
universe u v w

/-- Only original points and actual paths. No group equality, disk, or
nullhomotopy is stored in the whisker data. -/
structure SheetWhiskers {X : Type u} {Y : Type v} {V : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace V]
    (f : C(X,V)) (g : C(Y,V)) where
  base : V
  leftAnchor : X
  rightAnchor : Y
  left : Path base (f leftAnchor)
  right : Path base (g rightAnchor)

variable {X : Type u} {Y : Type v} {V : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace V]
  {f : C(X,V)} {g : C(Y,V)}

def leftApproach (W : SheetWhiskers f g) {a : X} (p : Path W.leftAnchor a) :
    Path W.base (f a) := W.left.trans (p.map f.continuous)

def rightApproach (W : SheetWhiskers f g) {a : X} {b : Y} (h : f a = g b)
    (q : Path W.rightAnchor b) : Path W.base (f a) :=
  (W.right.trans (q.map g.continuous)).cast rfl h

/-- The actual based fundamental-group intersection label at ONE common
point: alpha * f(p) * (g(q))^-1 * beta^-1 in chronological path order.
The definition contains no chosen Whitney arc and no second intersection. -/
def whiskeredIntersectionLabel (W : SheetWhiskers f g) {a : X} {b : Y}
    (h : f a = g b) (p : Path W.leftAnchor a) (q : Path W.rightAnchor b) :
    FundamentalGroup V W.base :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((leftApproach W p).trans (rightApproach W h q).symm))

def sourceWhitneyLoop {aₓ aᵧ : X} {bₓ bᵧ : Y}
    (hₓ : f aₓ = g bₓ) (hᵧ : f aᵧ = g bᵧ)
    (p : Path aₓ aᵧ) (q : Path bₓ bᵧ) : Path (f aₓ) (f aₓ) :=
  (p.map f.continuous).trans ((q.map g.continuous).cast hₓ hᵧ).symm

def conjugateLoop {b x : V} (r : Path b x) (p : Path x x) : Path b b :=
  (r.trans p).trans r.symm

/-- Frozen generic producer: source simple connectivity and equality of two
actual labels imply the actual mapped-sheet loop and its whiskered conjugate
are nullhomotopic. The target V has no simple-connectivity premise. -/
def genericWhiskeredSourceTarget : Prop :=
  ∀ (X : Type u) (Y : Type v) (V : Type w)
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace V]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X,V)) (g : C(Y,V)) (W : SheetWhiskers f g)
    (aₓ aᵧ : X) (bₓ bᵧ : Y) (hₓ : f aₓ = g bₓ) (hᵧ : f aᵧ = g bᵧ)
    (pₓ : Path W.leftAnchor aₓ) (pᵧ : Path W.leftAnchor aᵧ)
    (qₓ : Path W.rightAnchor bₓ) (qᵧ : Path W.rightAnchor bᵧ)
    (p : Path aₓ aᵧ) (q : Path bₓ bᵧ),
    whiskeredIntersectionLabel W hₓ pₓ qₓ = whiskeredIntersectionLabel W hᵧ pᵧ qᵧ →
    (p.map f.continuous).Homotopic ((q.map g.continuous).cast hₓ hᵧ) ∧
    (sourceWhitneyLoop hₓ hᵧ p q).Homotopic (Path.refl (f aₓ)) ∧
    (conjugateLoop (leftApproach W pₓ) (sourceWhitneyLoop hₓ hᵧ p q)).Homotopic
      (Path.refl W.base)

end Poincare4D.WhiskeredWhitney
