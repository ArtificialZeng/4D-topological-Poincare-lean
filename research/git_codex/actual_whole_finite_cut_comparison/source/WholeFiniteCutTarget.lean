import RealizedCutTarget
import LocalSignedFinite
import OutsideTransportTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualWholeFiniteCutComparison
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualLocalSignedQuotient
open ActualRealizedPlumbingCut ActualPlumbingCollisionClassification DifferentialGeometry.Topology

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}

/-- Literal realization in the ORIGINAL ambient X, with the SAME actual cut R. -/
def realizedMap {G : CompatiblePlumbingData d S P} {a r : ℝ} {ha : CutRadius G a}
    {n : ℕ} {sign : Fin n → Bool} (R : RealizedCut G a r ha)
    (E : ActualCutAdjunction G r ha ≃ₜ FiniteKinkPlumbing.Space sign) :
    FiniteKinkPlumbing.Space sign → X := R.realization ∘ R.cut ∘ E.symm

/-- Both whole components and every original source frontier parameter survive
actual gluing. No standard outer solid-torus identification is asserted here. -/
structure WholeFiniteCutComparison (G : CompatiblePlumbingData d S P)
    (a r : ℝ) (ha : CutRadius G a) (n : ℕ) (sign : Fin n → Bool)
    (L : LocalPieces G a r ≃ₜ FiniteKinkPlumbing.LocalPatches sign)
    (O : Outside G a r ≃ₜ FiniteKinkPorts.Outside n) (R : RealizedCut G a r ha) where
  equiv : ActualCutAdjunction G r ha ≃ₜ FiniteKinkPlumbing.Space sign
  outside_eq : ∀ p, equiv (adjunctionLower (i:=localPort G ha) (outsidePort G ha) p)=
    FiniteKinkPlumbing.outsideInclusion sign (O p)
  local_eq : ∀ p, equiv (adjunctionCell (localPort G ha) (outsidePort G ha) p)=
    FiniteKinkPlumbing.localsInclusion sign (L p)
  realization_closed : IsClosedEmbedding (realizedMap R equiv)
  realized_outside : ∀ p : Outside G a r,
    realizedMap R equiv (FiniteKinkPlumbing.outsideInclusion sign (O p))=
      G.H (outsideParameter G p).val
  realized_local : ∀ (i : P.representatives) (p : LocalDomain G i a r),
    realizedMap R equiv (FiniteKinkPlumbing.localsInclusion sign (L ⟨i,Quotient.mk _ p⟩))=
      G.H p.val.val
  frontier : ∀ (p : CompactParameters S r) (hp : p.val.1∈frontier S),
    realizedMap R equiv (FiniteKinkPlumbing.outsideInclusion sign
      (O (originalBoundaryOutside G ha p hp)))=G.H p.val

def wholeFiniteCutTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P) (a r : ℝ) (ha : CutRadius G a)
    (n : ℕ) (sign : Fin n → Bool)
    (T : Trace P a r ≃ₜ FiniteKinkPorts.Trace n)
    (L : LocalPieces G a r ≃ₜ FiniteKinkPlumbing.LocalPatches sign)
    (O : Outside G a r ≃ₜ FiniteKinkPorts.Outside n),
    (∀ t, L (localPort G ha t)=FiniteKinkPlumbing.localPorts sign (T t)) →
    (∀ t, O (outsidePort G ha t)=FiniteKinkPorts.outsidePort (T t)) →
    ∀ R : RealizedCut G a r ha, Nonempty (WholeFiniteCutComparison G a r ha n sign L O R)

/-- Actual outside and local producers are consumed internally. Only real
intermediate base/component geometry and the actual original realized cut remain. -/
def transportedWholeFiniteCutTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P) (n : ℕ) (κ : P.representatives ≃ Fin n)
    (a r : ℝ) (ha : CutRadius G a) (hr : 0<r) (hra : r/2<a)
    (h : S ≃ₜ closedBall (0:ℂ) (FiniteKinkPorts.outerRadius n))
    (B : OutsideBase G a ≃ₜ FiniteKinkPorts.Base n)
    (hBmap : ∀ z, (B z).val=(h z.val).val)
    (χ : ℂ ≃ₜ ℂ) (hχ0 : χ 0=0)
    (hA : χ '' closedBall (0:ℂ) a=closedBall 0 GlobalSelfPlumbing.portRadius)
    (hB : χ '' closedBall (0:ℂ) (r/2)=closedBall 0 GlobalSelfPlumbing.normalRadius)
    (hc : ∀ z, χ (Complex.conjCLE z)=Complex.conjCLE (χ z)),
    (∀ u, ‖u‖=a → χ u=(GlobalSelfPlumbing.portRadius/a) • star u) →
    (∀ (i : P.representatives) (side : Bool) (u : ℂ) (hu : ‖u‖≤a),
      (h ⟨center (i,side)+u,interior_subset (source_interior_radius G ha (i,side)
        (by simpa [dist_eq_norm] using hu))⟩).val=
      FiniteKinkPorts.center (κ i,side)+(GlobalSelfPlumbing.portRadius/a) • star u) →
    ∀ (sign : Fin n → Bool),
    (∀ i, plumbingTransition (G.jets.left i).change (G.jets.right i).change=
      KinkyPlumbing.signedSwap (sign (κ i))) →
    ∀ R : RealizedCut G a r ha,
    ∃ (O : Outside G a r ≃ₜ FiniteKinkPorts.Outside n)
      (T : Trace P a r ≃ₜ FiniteKinkPorts.Trace n)
      (L : LocalPieces G a r ≃ₜ FiniteKinkPlumbing.LocalPatches sign),
      (∀ p, (O p).1=B p.1 ∧ (O p).2.val=χ p.2.val) ∧
      (∀ (i : P.representatives) (side : Bool) (u : sphere (0:ℂ) a)
        (w : closedBall (0:ℂ) (r/2)),
        T ⟨(i,side),(u,w)⟩=⟨(κ i,side),(sphereTransport χ a _ hA u,setTransport χ _ _ hB w)⟩) ∧
      Nonempty (WholeFiniteCutComparison G a r ha n sign L O R)

#check @wholeFiniteCutTarget
#check @transportedWholeFiniteCutTarget
end Poincare4D.ActualWholeFiniteCutComparison
