import BoundaryInverse
import FiniteBoundaryRegularCover
import ClosedSeamHalfspaceTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteRegularBoundaryAtlas
open Set Topology GlobalSelfPlumbing
open scoped ContDiff
abbrev E := ActualFiniteOutsideSheetPS.E
abbrev H := ActualFiniteOutsideSheetPS.H
abbrev raw := ActualFiniteOutsideSheetPS.raw

/-- Literal physical representatives of a point of the original finite quotient. -/
def PhysicalReadout {n : ℕ} (sign : Fin n → Bool)
    (x : FiniteKinkPlumbing.Space sign) (v : ℂ × ℂ) : Prop :=
  (∃ (k : Fin n) (q : LocalPatch (sign k)),
    FiniteKinkPlumbing.localInclusion sign k q = x ∧
    KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) q = v) ∨
  (∃ q : FiniteKinkPorts.Outside n, FiniteKinkPlumbing.outsideInclusion sign q = x ∧
    ((q.1:ℂ),(q.2:ℂ)) = v)

/-- A halfspace chart with at most two closed regular physical pieces.
This record does not assert compatibility between different charts. -/
structure RegularChart {n : ℕ} (sign : Fin n → Bool) where
  domain : Set H
  open_domain : IsOpen domain
  map : domain → FiniteKinkPlumbing.Space sign
  open_map : IsOpenEmbedding map
  boundary_iff : ∀ p, map p ∈ FiniteKinkBoundary.boundarySet sign ↔ p.val.1.val = 0
  piece : Bool → Set H
  closed_piece : ∀ b, IsClosed (piece b)
  pieces_cover : ∀ p ∈ domain, ∃ b, p ∈ piece b
  extension : Bool → E → ℂ × ℂ
  smooth : ∀ b, ContDiff ℝ ∞ (extension b)
  physical : ∀ b (p : domain), p.val ∈ piece b → PhysicalReadout sign (map p) (extension b (raw p.val))
  rank : ∀ b (p : domain), p.val ∈ piece b → Function.Injective (fderiv ℝ (extension b) (raw p.val))

def regularBoundaryAtlasTarget : Prop :=
  (∀ (n : ℕ) (sign : Fin n → Bool) (x : FiniteKinkPlumbing.Space sign),
    x ∈ FiniteKinkBoundary.boundarySet sign → ∃ (C : RegularChart sign) (p : C.domain),
      C.map p = x ∧ p.val.1.val = 0) ∧
  (∀ (n : ℕ) (sign : Fin n → Bool) (C : RegularChart sign) (b : Bool) (p : C.domain),
    p.val ∈ C.piece b → ActualBoundaryPieceInverses.SmoothInverseAt (C.extension b) (raw p.val))
end Poincare4D.ActualFiniteRegularBoundaryAtlas
