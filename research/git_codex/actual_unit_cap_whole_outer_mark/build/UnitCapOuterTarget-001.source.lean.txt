import OriginalUnitWholeCutConsumer

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapWholeOuterMark
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualPlumbingCutPresentation
open ActualRealizedPlumbingCut ActualPlumbingCollisionClassification
open ActualWholeFiniteCutComparison ActualLocalSignedQuotient
open ActualOriginalFiniteSourceFootNormalization

def unitBoundaryParameter {r : ℝ} (θ : Circle)
    (w : closedBall (0:ℂ) (r/2)) : CompactParameters disk r :=
  ⟨((θ:ℂ),w.val),sphere_subset_closedBall θ.property,w.property⟩

/-- The actual planar normalization reverses the exterior circle. Its base
parameter is conjugated; the whole normal disk is transported by the SAME χ. -/
def reflectedStandardOuter (n : ℕ) {r : ℝ} (χ : ℂ ≃ₜ ℂ)
    (hB : χ '' closedBall (0:ℂ) (r/2)=closedBall 0 GlobalSelfPlumbing.normalRadius)
    (θ : Circle) (w : closedBall (0:ℂ) (r/2)) : FiniteKinkPorts.OuterTorus n :=
  (⟨FiniteKinkPorts.outerRadius n • star (θ:ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul,Real.norm_of_nonneg (FiniteKinkPorts.outerRadius_pos n).le,
      norm_star,mem_sphere_zero_iff_norm.mp θ.property]
    simp⟩,setTransport χ _ _ hB w)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- SAME existing cut and all whole-cut fields, strengthened to a literal
all-parameter physical outer marking. This is the free G mark, not an independent
prescribed Whitney Gamma and not an assertion of zero framing. -/
structure UnitWholeOuterMarkData (cap : ℂ → X)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (a r : ℝ) (ha : CutRadius G a) (n : ℕ) (κ : P.representatives ≃ Fin n)
    (sign : Fin n → Bool) (R : RealizedCut G a r ha)
    extends UnitWholeCutData cap P G a r ha n κ sign R where
  outer_eq : ∀ (θ : Circle) (w : closedBall (0:ℂ) (r/2)),
    realizedMap R comparison.equiv
      (FiniteKinkPlumbing.outerMark sign (reflectedStandardOuter n χ normal_radius θ w))=
      G.H (unitBoundaryParameter θ w).val

def unitWholeOuterMarkTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (P : IsolatedDoublePointPacket cap disk)
    (G : CompatiblePlumbingData cap disk P) (n : ℕ) (κ : P.representatives ≃ Fin n)
    (a r : ℝ) (ha : CutRadius G a) (_hr : 0<r) (_hra : r/2<a)
    (sign : Fin n → Bool)
    (_hSwap : ∀ i,plumbingTransition (G.jets.left i).change (G.jets.right i).change=
      KinkyPlumbing.signedSwap (sign (κ i))) (R : RealizedCut G a r ha),
      Nonempty (UnitWholeOuterMarkData cap P G a r ha n κ sign R)

def unitWholeOuterInsideOpenTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (P : IsolatedDoublePointPacket cap disk)
    (G : CompatiblePlumbingData cap disk P) (U : Set X)
    (_hU : IsOpen U) (_hImage : cap '' disk ⊆ U)
    (n : ℕ) (κ : P.representatives ≃ Fin n) (sign : Fin n → Bool)
    (_hSwap : ∀ i,plumbingTransition (G.jets.left i).change (G.jets.right i).change=
      KinkyPlumbing.signedSwap (sign (κ i))) (rmax : ℝ), 0<rmax →
    ∃ (a r : ℝ) (ha : CutRadius G a),
      0<r ∧ r<min rmax G.rho ∧ r/2<a ∧
      ∃ R : RealizedCut G a r ha,
        range R.realization ⊆ U ∧ Nonempty (UnitWholeOuterMarkData cap P G a r ha n κ sign R)

end Poincare4D.ActualUnitCapWholeOuterMark
