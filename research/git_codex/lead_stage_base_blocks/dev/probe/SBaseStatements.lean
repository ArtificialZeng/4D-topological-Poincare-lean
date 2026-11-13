import SmoothStageTargets
import RevCollarOutside
import HalfCollarAlgebra

/-! Exact local obligations for A4/A1. No target inhabitant is supplied here.
A1 is in the raw finite block; A5 must transport and restrict these charts to
Stage off closed tubes and (except at the root) off the outer face.
Compatibility with blockFamily alone is not childChart_base. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.SBase
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open SmoothStageLead (H4 Compat childCoord eArg argNear phaseWindow childPiece)
open ThreeStageSmoothAtlas (collarRadius1 collarRadius2)
open FiniteKinkPorts (outerRadius)
variable {n : ℕ}
abbrev Block (sign : Fin n → Bool) := FiniteKinkPlumbing.Space sign
abbrev Chart (sign : Fin n → Bool) := OpenPartialHomeomorph (Block sign) H4

/-- The literal blockFamily map followed by the open interior inclusion. -/
def blockPatch (sign : Fin n → Bool) (i : Option (FiniteKinkPorts.Label n)) :
    SmoothStageLead.AmbientPatch (Block sign) where
  src := ThreeStageSmoothAtlas.blockSrc i
  map := fun p => (ThreeStageSmoothAtlas.blockMap sign i p).val
  isOpen_src := (ThreeStageSmoothAtlas.blockFamily sign).isOpen_src i
  nonempty := (ThreeStageSmoothAtlas.blockFamily sign).nonempty i
  emb := (ThreeStageSmoothAtlas.isOpen_blockInterior sign).isOpenEmbedding_subtypeVal.comp
    ((ThreeStageSmoothAtlas.blockFamily sign).emb i)

/-- Raw-block version of StageBase.reads/canon. -/
def GoodChart (sign : Fin n → Bool) (e : Chart sign) : Prop :=
  (∀ x ∈ e.source, x ∈ FiniteKinkBoundary.boundarySet sign ↔ (e x).val 0 = 0) ∧
  ∀ i, Compat e ((blockPatch sign i).half)

def OutsideRep (sign : Fin n → Bool) (y : Ambient) (x : Block sign) : Prop :=
  ∃ o : FiniteKinkPorts.Outside n, ((o.1 : ℂ), (o.2 : ℂ)) = y ∧
    x = FiniteKinkPlumbing.outsideInclusion sign o

def LocalRep (sign : Fin n → Bool) (k : Fin n) (y : Ambient) (x : Block sign) : Prop :=
  ∃ p : GlobalSelfPlumbing.LocalPatch (sign k),
    KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) p = y ∧
    x = FiniteKinkPlumbing.localInclusion sign k p

/-- Port coordinates extend the same disk coordinates through the closed port. -/
def PortRep (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n)
    (y : Ambient) (x : Block sign) : Prop :=
  OutsideRep sign y x ∨ ∃ p : GlobalSelfPlumbing.LocalPatch (sign a.1),
    ThreeStageSmoothAtlas.diskPoint sign a p = y ∧
    x = FiniteKinkPlumbing.localInclusion sign a.1 p

def Formula (sign : Fin n → Bool) (V : Set H4) (F : H4 → Ambient)
    (rep : Ambient → Block sign → Prop) (e : Chart sign) : Prop :=
  e.target = V ∧ (∀ u ∈ V, rep (F u) (e.symm u)) ∧ GoodChart sign e

def cis (θ : ℝ) : ℂ := Circle.exp θ

def normalDomain (c : ℂ) (η : ℝ) : Set H4 :=
  {u | u.val 0 < η ∧ (⟨u.val 1, u.val 2⟩ : ℂ) ∈ ball c η ∧
    (⟨u.val 1, u.val 2⟩ : ℂ) ∈ FiniteKinkAtlas.freeBase n ∧ |u.val 3| < Real.pi}

def normalCoord (θ : ℝ) (u : H4) : Ambient :=
  (⟨u.val 1, u.val 2⟩, (normalRadius - u.val 0) • cis (θ + u.val 3))

def NormalChart (sign : Fin n → Bool) (c : ℂ) (θ η : ℝ) (e : Chart sign) : Prop :=
  Formula sign (normalDomain (n := n) c η) (normalCoord θ) (OutsideRep sign) e

/-- A1 outside normal sheet; target is explicit, including height zero. -/
def A1OutsideNormal : Prop :=
  ∀ n (sign : Fin n → Bool) (c : ℂ), c ∈ FiniteKinkAtlas.freeBase n → ∀ θ : ℝ,
    ∃ η : ℝ, 0 < η ∧ η < normalRadius ∧ ∃ e : Chart sign, NormalChart sign c θ η e

def plumbingDomain (σ η : ℝ) : Set H4 :=
  {u | u.val 0 < η ∧ |u.val 1 - σ| < η ∧ |u.val 2| < Real.pi ∧ |u.val 3| < Real.pi ∧
    0 < collarRadius1 (u.val 0) (u.val 1) ∧ collarRadius1 (u.val 0) (u.val 1) < portRadius ∧
    0 < collarRadius2 (u.val 0) (u.val 1) ∧ collarRadius2 (u.val 0) (u.val 1) < portRadius}

def plumbingCoord (α β : ℝ) (u : H4) : Ambient :=
  (collarRadius1 (u.val 0) (u.val 1) • cis (α + u.val 2),
   collarRadius2 (u.val 0) (u.val 1) • cis (β + u.val 3))

/-- A1 both plumbing sheets and their concave corner torus in (D,sigma,alpha1,alpha2). -/
def A1Plumbing : Prop :=
  ∀ n (sign : Fin n → Bool) (k : Fin n) (σ α β : ℝ), |σ| < portRadius - normalRadius →
    ∃ η : ℝ, 0 < η ∧ ∃ e : Chart sign,
      Formula sign (plumbingDomain σ η) (plumbingCoord α β) (LocalRep sign k) e

def outerDomain (η : ℝ) : Set H4 :=
  {u | u.val 0 < η ∧ |u.val 1| < Real.pi ∧ ‖(⟨u.val 2, u.val 3⟩ : ℂ)‖ < normalRadius}

def outerCoord (n : ℕ) (α : ℝ) (u : H4) : Ambient :=
  ((outerRadius n - u.val 0) • cis (α + u.val 1), ⟨u.val 2, u.val 3⟩)

/-- A1 root outer face away from the rim. -/
def A1RootOuter : Prop :=
  ∀ n (sign : Fin n → Bool) (α : ℝ), ∃ η : ℝ, 0 < η ∧ η < 1 / 16 ∧ ∃ e : Chart sign,
    Formula sign (outerDomain η) (outerCoord n α) (OutsideRep sign) e

/-- Inverse of (a,b) -> (2ab,a^2-b^2) from the quadrant to the half-plane. -/
def rimDepths (u : H4) : ℝ × ℝ :=
  (Real.sqrt ((Real.sqrt ((u.val 1)^2 + (u.val 0)^2) + u.val 1) / 2),
   Real.sqrt ((Real.sqrt ((u.val 1)^2 + (u.val 0)^2) - u.val 1) / 2))

def rimDomain (η : ℝ) : Set H4 :=
  {u | (rimDepths u).1 < η ∧ (rimDepths u).2 < η ∧
    |u.val 2| < Real.pi ∧ |u.val 3| < Real.pi}

def rimCoord (n : ℕ) (α β : ℝ) (u : H4) : Ambient :=
  ((outerRadius n - (rimDepths u).1) • cis (α + u.val 2),
   (normalRadius - (rimDepths u).2) • cis (β + u.val 3))

/-- A1 root convex rim; boundary height zero is the union of the two original faces. -/
def A1RootRim : Prop :=
  ∀ n (sign : Fin n → Bool) (α β : ℝ), ∃ η : ℝ, 0 < η ∧ η < normalRadius ∧ ∃ e : Chart sign,
    Formula sign (rimDomain η) (rimCoord n α β) (OutsideRep sign) e

def portDomain (a : FiniteKinkPorts.Label n) (c : ℂ) (η : ℝ) : Set H4 :=
  {u | u.val 0 < η ∧ (⟨u.val 1, u.val 2⟩ : ℂ) ∈ ball c η ∧
    normalRadius < dist (⟨u.val 1, u.val 2⟩ : ℂ) (FiniteKinkPorts.center a) ∧
    dist (⟨u.val 1, u.val 2⟩ : ℂ) (FiniteKinkPorts.center a) < 1 / 2 ∧ |u.val 3| < Real.pi}

/-- A1 closed port: an explicit disk-coordinate continuation of the outside normal sheet. -/
def A1Port : Prop :=
  ∀ n (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) (c : ℂ),
    dist c (FiniteKinkPorts.center a) = portRadius → ∀ θ : ℝ,
    ∃ η : ℝ, 0 < η ∧ η < normalRadius ∧ ∃ e : Chart sign,
      Formula sign (portDomain a c η) (normalCoord θ) (PortRep sign a) e

/-- Pairwise compatibility and actual coverage are separate from individual chart existence.
This is the raw-block precursor of StageBase.cover/reads/compat/canon.
Every source is fixed by one of the explicit inverse-chart domains above. -/
def A1BlockFamily : Prop :=
  ∀ n (sign : Fin n → Bool), ∃ (I : Type) (e : I → Chart sign),
    (∀ i, GoodChart sign (e i)) ∧ (∀ i j, Compat (e i) (e j)) ∧
    (∀ x ∈ FiniteKinkBoundary.boundarySet sign, ∃ i, x ∈ (e i).source) ∧
    (∀ i, (∃ c θ η, 0 < η ∧ η < normalRadius ∧ NormalChart sign c θ η (e i)) ∨
      (∃ k σ α β η, 0 < η ∧ Formula sign (plumbingDomain σ η) (plumbingCoord α β) (LocalRep sign k) (e i)) ∨
      (∃ α η, 0 < η ∧ η < 1 / 16 ∧ Formula sign (outerDomain η) (outerCoord n α) (OutsideRep sign) (e i)) ∨
      (∃ α β η, 0 < η ∧ η < normalRadius ∧ Formula sign (rimDomain η) (rimCoord n α β) (OutsideRep sign) (e i)) ∨
      (∃ a c θ η, 0 < η ∧ η < normalRadius ∧ Formula sign (portDomain a c η) (normalCoord θ) (PortRep sign a) (e i)))

def A1 : Prop := A1OutsideNormal ∧ A1Plumbing ∧ A1RootOuter ∧ A1RootRim ∧ A1Port ∧ A1BlockFamily

/-- Closed-disk domain, zero depth retained for the corrected-mark trace. -/
def childClosed (δ ε : ℝ) : Set Ambient := {q | 0 ≤ q.1.im ∧ q.1.im < ε ∧ ‖q.2‖ ≤ δ}
def childPositive (δ ε τ : ℝ) : Set Ambient :=
  childClosed δ ε ∩ {q | 0 < q.1.im} ∩ phaseWindow τ

/-- Exact coordinate part of SeamCollar.child and child_interior, before A5. -/
def ChildCoordinates (sign : Fin n → Bool) (δ ε : ℝ) (Γ : Ambient → Block sign) : Prop :=
  (∀ q ∈ childClosed δ ε, OutsideRep sign (childCoord n (FiniteCorrectedOuterMark.correction sign) δ q) (Γ q)) ∧
  (∀ q ∈ childClosed δ ε, 0 < q.1.im → ‖q.2‖ < δ →
    ∃ h : childCoord n (FiniteCorrectedOuterMark.correction sign) δ q ∈
        ThreeStageSmoothAtlas.blockSrc (none : Option (FiniteKinkPorts.Label n)),
      Γ q = (ThreeStageSmoothAtlas.blockMap sign none ⟨_, h⟩).val)

/-- A4 closed-disk coordinate/membership sub-obligation. -/
def A4ClosedCoordinates : Prop :=
  ∀ n (sign : Fin n → Bool) (δ : ℝ), 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ε < 1 / 16 ∧
    ∃ Γ : Ambient → Block sign, ChildCoordinates sign δ ε Γ

/-- Exact raw-block precursor of SeamCollar.seam. -/
def ChildTrace (sign : Fin n → Bool) (δ ε : ℝ) (Γ : Ambient → Block sign) : Prop :=
  ∀ q ∈ childClosed δ ε, q.1.im = 0 → ∃ a : FiniteKinkPorts.OuterTorus n,
    a.1 = (FiniteOuterCoordinates.circleCoordinate n).symm ((q.1.re : ℝ) : DifferentialGeometry.Topology.loopCircle) ∧
    (a.2 : ℂ) = (normalRadius / δ) • q.2 ∧ Γ q = FiniteCorrectedOuterMark.correctedMark sign a

/-- Positive-depth child half of SeamCollar.boundary, normal sheet retained. -/
def ChildBoundary (sign : Fin n → Bool) (δ ε : ℝ) (Γ : Ambient → Block sign) : Prop :=
  ∀ q ∈ childClosed δ ε, 0 < q.1.im →
    (Γ q ∈ FiniteKinkBoundary.boundarySet sign ↔ ‖q.2‖ = δ)

def A4ClosedGeometry : Prop :=
  ∀ n (sign : Fin n → Bool) (δ : ℝ), 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ε < 1 / 16 ∧
    ∃ Γ : Ambient → Block sign, ChildCoordinates sign δ ε Γ ∧ ChildTrace sign δ ε Γ ∧
      ChildBoundary sign δ ε Γ

/-- A4: positive-depth open embedding, normal sheet included; exact frozen
childChart_source/apply, GoodChart, and compatibility with every A1 outside
normal chart. Transport of the latter by A5 gives childChart_base for the
constructed base, not for an arbitrary StageBase. Zero-depth trace is explicit. -/
def A4 : Prop :=
  ∀ n (sign : Fin n → Bool) (δ : ℝ), 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ε < 1 / 16 ∧
    ∃ Γ : Ambient → Block sign, ChildCoordinates sign δ ε Γ ∧
    (∀ τ, IsOpenEmbedding (fun q : childPositive δ ε τ => Γ q)) ∧
    ChildTrace sign δ ε Γ ∧ ChildBoundary sign δ ε Γ ∧
    (∀ τ θ, ∃ e : Chart sign,
      e.source = Γ '' (childPiece δ ε θ ∩ phaseWindow τ) ∧
      (∀ q ∈ childPiece δ ε θ ∩ phaseWindow τ,
        (e (Γ q)).val = !₂[δ - ‖q.2‖, q.1.re, q.1.im, argNear θ q.2]) ∧
      GoodChart sign e ∧
      ∀ c θ' η (e' : Chart sign), 0 < η → η < normalRadius →
        NormalChart sign c θ' η e' → Compat e e')
end Poincare4D.SBase
