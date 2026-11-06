import MatchedAtFromCleanTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMatchedWhitneyCircle
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary loopCircle)
open Poincare4D.WhitneyBoundaryCircle
open ActualOriginalCleanBoundaryArcs (repairedSphereAtWithCleanArcsProperty cleanArcPairProperty)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel NativeMixedSurjectiveOn)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualSelectedSphereRelativeSelfCleaning (NativeSphereSelfTransverse)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualOriginalResidualGroupLabels (retainedUnitWhiskers selectedResidualWhiskerClause)
open WhiskeredWhitney
open ActualOriginalRepairedSphereLedger (repairedSphereAtProperty)

def matchedAtFromCleanLiteralTarget : Prop :=
  ∀ (X J : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] [Fintype J]
    (S : C(CellBoundary 3,X)) (g : ℂ → X) (R : ℝ)
    (hg : Continuous (fun y : closedBall (0:ℂ) R => g y.val))
    (E : Option (Sum J J) ≃ expandedSphereHits S g R)
    (qUnit : CellBoundary 3) (y0 : closedBall (0:ℂ) R) (hu : S qUnit = g (y0:ℂ))
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (mu : J → ℤ) (sigmaUnit : ℤ),
    0 < R → ContMDiff IPlane JFour ∞ g →
    (∀ y ∈ closedBall (0:ℂ) R, Injective (mfderiv IPlane JFour g y)) →
    (let f : C(closedBall (0:ℂ) R,X) := ⟨fun y => g y.val,hg⟩
  ∃ S' : C(CellBoundary 3,X), ContMDiff SphereModel JFour ∞ S' ∧
    (∀ p, Injective (mfderiv SphereModel JFour S' p)) ∧
    (∀ p, JFour.IsInteriorPoint (S' p)) ∧ NativeSphereSelfTransverse S' ∧
    ({pq : CellBoundary 3 × CellBoundary 3 | pq.1 ≠ pq.2 ∧ S' pq.1 = S' pq.2}).Finite ∧
    ∃ H : C(unitInterval × CellBoundary 3,X),
      (∀ p, H (0,p) = S p ∧ H (1,p) = S' p) ∧
      ∃ V : Set (CellBoundary 3), IsOpen V ∧
        (∀ i, (E i).val.1 ∈ V) ∧ qUnit ∈ V ∧
        (∀ t p, p ∈ V → H (t,p) = S p) ∧
        (∀ t p, JFour.IsInteriorPoint (H (t,p))) ∧
        (∀ t p (y : closedBall (0:ℂ) R), H (t,p) = g (y:ℂ) ↔
          ∃ i, (p,y) = (E i).val) ∧
        ∃ E' : Option (Sum J J) ≃ expandedSphereHits S' g R,
          (∀ i, (E' i).val = (E i).val) ∧
          (E' none).val = (qUnit,y0) ∧
          (∀ i, S' (E' i).val.1 = S (E i).val.1) ∧
          Injective (fun i => S' (E' i).val.1) ∧
          (∀ p ∈ V, S' =ᶠ[𝓝 p] S) ∧
          (∀ p ∈ V, mfderiv SphereModel JFour S' p = mfderiv SphereModel JFour S p) ∧
          (∀ (i : Option (Sum J J)) (u wFrame : EuclideanSpace ℝ (Fin 2)),
            orientedSpherePlaneCoefficient oX S' g (E' i).val.1
              (E' i).val.2 (E' i).property u wFrame =
            orientedSpherePlaneCoefficient oX S g (E i).val.1
              (E i).val.2 (E i).property u wFrame) ∧
          (∀ i j : Option (Sum J J), i ≠ j →
    let badSphere : Set (CellBoundary 3) :=
      Prod.fst '' {z : CellBoundary 3 × CellBoundary 3 | z.1 ≠ z.2 ∧ S' z.1 = S' z.2} ∪
      (fun k : Option (Sum J J) => (E' k).val.1) '' {k | k ≠ i ∧ k ≠ j}
    let badDisk : Set (closedBall (0:ℂ) R) :=
      Prod.fst '' {z : closedBall (0:ℂ) R × closedBall (0:ℂ) R |
        z.1 ≠ z.2 ∧ g (z.1:ℂ) = g (z.2:ℂ)} ∪
      (fun k : Option (Sum J J) => (E' k).val.2) '' {k | k ≠ i ∧ k ≠ j}
    ∃ (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ),
      Γ 0 = (E' i).val.1 ∧ Γ 1 = (E' j).val.1 ∧
      Δ 0 = (E' i).val.2.val ∧ Δ 1 = (E' j).val.2.val ∧
      Injective Γ ∧ Injective Δ ∧
      ContDiff ℝ ∞ (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) ∧
      ContDiff ℝ ∞ Δ ∧
      (∀ t : ℝ, deriv (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) t ≠ 0) ∧
      (∀ t : ℝ, deriv Δ t ≠ 0) ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        Γ t ∉ badSphere ∧ Δ t ∈ ball (0:ℂ) R ∧ Δ t ∉ Subtype.val '' badDisk) ∧
      InjOn (S' ∘ Γ) (Icc (0:ℝ) 1) ∧ InjOn (g ∘ Δ) (Icc (0:ℝ) 1) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        S' (Γ s) = g (Δ t) ↔ (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) ∧
          ∃ hu' : S' qUnit = g (y0:ℂ),
            NativeMixedSurjectiveOn g S' {((y0:ℂ),qUnit)} ∧
            selectedResidualWhiskerClause S' f E' qUnit y0 hu' mu sigmaUnit ∧
            ∀ L : Option (Sum J J) → FundamentalGroup X (f y0),
              (∀ i (p : Path qUnit (E i).val.1) (q : Path y0 (E i).val.2),
                L i = whiskeredIntersectionLabel (retainedUnitWhiskers S f qUnit y0 hu)
                  (E i).property p q) →
              ∀ i (p : Path qUnit (E' i).val.1) (q : Path y0 (E' i).val.2),
                L i = whiskeredIntersectionLabel (retainedUnitWhiskers S' f qUnit y0 hu')
                  (E' i).property p q) →
    let f : C(closedBall (0:ℂ) R,X) := ⟨fun y => g y.val,hg⟩
  ∃ S' : C(CellBoundary 3,X), ContMDiff SphereModel JFour ∞ S' ∧
    (∀ p, Injective (mfderiv SphereModel JFour S' p)) ∧
    (∀ p, JFour.IsInteriorPoint (S' p)) ∧ NativeSphereSelfTransverse S' ∧
    ({pq : CellBoundary 3 × CellBoundary 3 | pq.1 ≠ pq.2 ∧ S' pq.1 = S' pq.2}).Finite ∧
    ∃ H : C(unitInterval × CellBoundary 3,X),
      (∀ p, H (0,p) = S p ∧ H (1,p) = S' p) ∧
      ∃ V : Set (CellBoundary 3), IsOpen V ∧
        (∀ i, (E i).val.1 ∈ V) ∧ qUnit ∈ V ∧
        (∀ t p, p ∈ V → H (t,p) = S p) ∧
        (∀ t p, JFour.IsInteriorPoint (H (t,p))) ∧
        (∀ t p (y : closedBall (0:ℂ) R), H (t,p) = g (y:ℂ) ↔
          ∃ i, (p,y) = (E i).val) ∧
        ∃ E' : Option (Sum J J) ≃ expandedSphereHits S' g R,
          (∀ i, (E' i).val = (E i).val) ∧
          (E' none).val = (qUnit,y0) ∧
          (∀ i, S' (E' i).val.1 = S (E i).val.1) ∧
          Injective (fun i => S' (E' i).val.1) ∧
          (∀ p ∈ V, S' =ᶠ[𝓝 p] S) ∧
          (∀ p ∈ V, mfderiv SphereModel JFour S' p = mfderiv SphereModel JFour S p) ∧
          (∀ (i : Option (Sum J J)) (u wFrame : EuclideanSpace ℝ (Fin 2)),
            orientedSpherePlaneCoefficient oX S' g (E' i).val.1
              (E' i).val.2 (E' i).property u wFrame =
            orientedSpherePlaneCoefficient oX S g (E i).val.1
              (E i).val.2 (E i).property u wFrame) ∧
          (∀ i j : Option (Sum J J), i ≠ j →
    let badSphere : Set (CellBoundary 3) :=
      Prod.fst '' {z : CellBoundary 3 × CellBoundary 3 | z.1 ≠ z.2 ∧ S' z.1 = S' z.2} ∪
      (fun k : Option (Sum J J) => (E' k).val.1) '' {k | k ≠ i ∧ k ≠ j}
    let badDisk : Set (closedBall (0:ℂ) R) :=
      Prod.fst '' {z : closedBall (0:ℂ) R × closedBall (0:ℂ) R |
        z.1 ≠ z.2 ∧ g (z.1:ℂ) = g (z.2:ℂ)} ∪
      (fun k : Option (Sum J J) => (E' k).val.2) '' {k | k ≠ i ∧ k ≠ j}
    ∃ (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ),
      Γ 0 = (E' i).val.1 ∧ Γ 1 = (E' j).val.1 ∧
      Δ 0 = (E' i).val.2.val ∧ Δ 1 = (E' j).val.2.val ∧
      Injective Γ ∧ Injective Δ ∧
      ContDiff ℝ ∞ (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) ∧
      ContDiff ℝ ∞ Δ ∧
      (∀ t : ℝ, deriv (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) t ≠ 0) ∧
      (∀ t : ℝ, deriv Δ t ≠ 0) ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        Γ t ∉ badSphere ∧ Δ t ∈ ball (0:ℂ) R ∧ Δ t ∉ Subtype.val '' badDisk) ∧
      InjOn (S' ∘ Γ) (Icc (0:ℝ) 1) ∧ InjOn (g ∘ Δ) (Icc (0:ℝ) 1) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        S' (Γ s) = g (Δ t) ↔ (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) ∧
          ∃ hu' : S' qUnit = g (y0:ℂ),
            NativeMixedSurjectiveOn g S' {((y0:ℂ),qUnit)} ∧
            selectedResidualWhiskerClause S' f E' qUnit y0 hu' mu sigmaUnit ∧
            (∀ L : Option (Sum J J) → FundamentalGroup X (f y0),
              (∀ i (p : Path qUnit (E i).val.1) (q : Path y0 (E i).val.2),
                L i = whiskeredIntersectionLabel (retainedUnitWhiskers S f qUnit y0 hu)
                  (E i).property p q) →
              ∀ i (p : Path qUnit (E' i).val.1) (q : Path y0 (E' i).val.2),
                L i = whiskeredIntersectionLabel (retainedUnitWhiskers S' f qUnit y0 hu')
                  (E' i).property p q) ∧
            ∀ L : Option (Sum J J) → FundamentalGroup X (f y0),
              (∀ i (p : Path qUnit (E i).val.1) (q : Path y0 (E i).val.2),
                L i = whiskeredIntersectionLabel (retainedUnitWhiskers S f qUnit y0 hu)
                  (E i).property p q) →
              ∀ i j : Option (Sum J J), i ≠ j → L i = L j →
                (let badSphere : Set (CellBoundary 3) :=
        Prod.fst '' {z : CellBoundary 3 × CellBoundary 3 | z.1 ≠ z.2 ∧ S' z.1 = S' z.2} ∪
        (fun k : Option (Sum J J) => (E' k).val.1) '' {k | k ≠ i ∧ k ≠ j}
      let badDisk : Set (closedBall (0:ℂ) R) :=
        Prod.fst '' {z : closedBall (0:ℂ) R × closedBall (0:ℂ) R |
          z.1 ≠ z.2 ∧ g (z.1:ℂ) = g (z.2:ℂ)} ∪
        (fun k : Option (Sum J J) => (E' k).val.2) '' {k | k ≠ i ∧ k ≠ j}
      ∃ (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ),
        Γ 0 = (E' i).val.1 ∧ Γ 1 = (E' j).val.1 ∧
        Δ 0 = (E' i).val.2.val ∧ Δ 1 = (E' j).val.2.val ∧
        Injective Γ ∧ Injective Δ ∧
        ContDiff ℝ ∞ (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) ∧
        ContDiff ℝ ∞ Δ ∧
        (∀ t : ℝ, deriv (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) t ≠ 0) ∧
        (∀ t : ℝ, deriv Δ t ≠ 0) ∧
        (∀ t ∈ Icc (0:ℝ) 1,
          Γ t ∉ badSphere ∧ Δ t ∈ ball (0:ℂ) R ∧ Δ t ∉ Subtype.val '' badDisk) ∧
        InjOn (S' ∘ Γ) (Icc (0:ℝ) 1) ∧ InjOn (g ∘ Δ) (Icc (0:ℝ) 1) ∧
        (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
          S' (Γ s) = g (Δ t) ↔ (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) ∧
        let A := S' ∘ Γ
        let B := g ∘ Δ
        ContMDiff 𝓘(ℝ,ℝ) JFour ∞ A ∧ ContMDiff 𝓘(ℝ,ℝ) JFour ∞ B ∧
        (∀ t ∈ Icc (0:ℝ) 1, mfderiv 𝓘(ℝ,ℝ) JFour A t (1:ℝ) ≠ 0) ∧
        (∀ t ∈ Icc (0:ℝ) 1, mfderiv 𝓘(ℝ,ℝ) JFour B t (1:ℝ) ≠ 0) ∧
        ∃ e : C(loopCircle, X), IsClosedEmbedding e ∧
          (∀ s : unitInterval, e (firstHalf s) = A (s : ℝ)) ∧
          (∀ s : unitInterval, e (secondHalf s) = B (s : ℝ)) ∧
          Set.range e =
            Set.range (fun s : unitInterval => A (s : ℝ)) ∪
            Set.range (fun s : unitInterval => B (s : ℝ)) ∧
          (∀ t ∈ Icc (0 : ℝ) (1/2), e (t : loopCircle) = A (2*t)) ∧
          (∀ t ∈ Icc (1/2 : ℝ) 1, e (t : loopCircle) = B (2-2*t)) ∧
          ContMDiffOn 𝓘(ℝ,ℝ) JFour ∞
            (fun t : ℝ => e (t : loopCircle)) (Ioo (0 : ℝ) (1/2)) ∧
          ContMDiffOn 𝓘(ℝ,ℝ) JFour ∞
            (fun t : ℝ => e (t : loopCircle)) (Ioo (1/2 : ℝ) 1) ∧
          (∀ t ∈ Ioo (0 : ℝ) (1/2),
            mfderiv 𝓘(ℝ,ℝ) JFour
              (fun s : ℝ => e (s : loopCircle)) t (1 : ℝ) ≠ 0) ∧
          (∀ t ∈ Ioo (1/2 : ℝ) 1,
            mfderiv 𝓘(ℝ,ℝ) JFour
              (fun s : ℝ => e (s : loopCircle)) t (1 : ℝ) ≠ 0) ∧
          e.Nullhomotopic)

def matchedAtForgetLiteralTarget : Prop :=
  ∀ (X J : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] [Fintype J]
    (S : C(CellBoundary 3,X)) (g : ℂ → X) (R : ℝ)
    (hg : Continuous (fun y : closedBall (0:ℂ) R => g y.val))
    (E : Option (Sum J J) ≃ expandedSphereHits S g R)
    (qUnit : CellBoundary 3) (y0 : closedBall (0:ℂ) R) (hu : S qUnit = g (y0:ℂ))
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (mu : J → ℤ) (sigmaUnit : ℤ),
    (let f : C(closedBall (0:ℂ) R,X) := ⟨fun y => g y.val,hg⟩
  ∃ S' : C(CellBoundary 3,X), ContMDiff SphereModel JFour ∞ S' ∧
    (∀ p, Injective (mfderiv SphereModel JFour S' p)) ∧
    (∀ p, JFour.IsInteriorPoint (S' p)) ∧ NativeSphereSelfTransverse S' ∧
    ({pq : CellBoundary 3 × CellBoundary 3 | pq.1 ≠ pq.2 ∧ S' pq.1 = S' pq.2}).Finite ∧
    ∃ H : C(unitInterval × CellBoundary 3,X),
      (∀ p, H (0,p) = S p ∧ H (1,p) = S' p) ∧
      ∃ V : Set (CellBoundary 3), IsOpen V ∧
        (∀ i, (E i).val.1 ∈ V) ∧ qUnit ∈ V ∧
        (∀ t p, p ∈ V → H (t,p) = S p) ∧
        (∀ t p, JFour.IsInteriorPoint (H (t,p))) ∧
        (∀ t p (y : closedBall (0:ℂ) R), H (t,p) = g (y:ℂ) ↔
          ∃ i, (p,y) = (E i).val) ∧
        ∃ E' : Option (Sum J J) ≃ expandedSphereHits S' g R,
          (∀ i, (E' i).val = (E i).val) ∧
          (E' none).val = (qUnit,y0) ∧
          (∀ i, S' (E' i).val.1 = S (E i).val.1) ∧
          Injective (fun i => S' (E' i).val.1) ∧
          (∀ p ∈ V, S' =ᶠ[𝓝 p] S) ∧
          (∀ p ∈ V, mfderiv SphereModel JFour S' p = mfderiv SphereModel JFour S p) ∧
          (∀ (i : Option (Sum J J)) (u wFrame : EuclideanSpace ℝ (Fin 2)),
            orientedSpherePlaneCoefficient oX S' g (E' i).val.1
              (E' i).val.2 (E' i).property u wFrame =
            orientedSpherePlaneCoefficient oX S g (E i).val.1
              (E i).val.2 (E i).property u wFrame) ∧
          (∀ i j : Option (Sum J J), i ≠ j →
    let badSphere : Set (CellBoundary 3) :=
      Prod.fst '' {z : CellBoundary 3 × CellBoundary 3 | z.1 ≠ z.2 ∧ S' z.1 = S' z.2} ∪
      (fun k : Option (Sum J J) => (E' k).val.1) '' {k | k ≠ i ∧ k ≠ j}
    let badDisk : Set (closedBall (0:ℂ) R) :=
      Prod.fst '' {z : closedBall (0:ℂ) R × closedBall (0:ℂ) R |
        z.1 ≠ z.2 ∧ g (z.1:ℂ) = g (z.2:ℂ)} ∪
      (fun k : Option (Sum J J) => (E' k).val.2) '' {k | k ≠ i ∧ k ≠ j}
    ∃ (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ),
      Γ 0 = (E' i).val.1 ∧ Γ 1 = (E' j).val.1 ∧
      Δ 0 = (E' i).val.2.val ∧ Δ 1 = (E' j).val.2.val ∧
      Injective Γ ∧ Injective Δ ∧
      ContDiff ℝ ∞ (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) ∧
      ContDiff ℝ ∞ Δ ∧
      (∀ t : ℝ, deriv (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) t ≠ 0) ∧
      (∀ t : ℝ, deriv Δ t ≠ 0) ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        Γ t ∉ badSphere ∧ Δ t ∈ ball (0:ℂ) R ∧ Δ t ∉ Subtype.val '' badDisk) ∧
      InjOn (S' ∘ Γ) (Icc (0:ℝ) 1) ∧ InjOn (g ∘ Δ) (Icc (0:ℝ) 1) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        S' (Γ s) = g (Δ t) ↔ (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) ∧
          ∃ hu' : S' qUnit = g (y0:ℂ),
            NativeMixedSurjectiveOn g S' {((y0:ℂ),qUnit)} ∧
            selectedResidualWhiskerClause S' f E' qUnit y0 hu' mu sigmaUnit ∧
            (∀ L : Option (Sum J J) → FundamentalGroup X (f y0),
              (∀ i (p : Path qUnit (E i).val.1) (q : Path y0 (E i).val.2),
                L i = whiskeredIntersectionLabel (retainedUnitWhiskers S f qUnit y0 hu)
                  (E i).property p q) →
              ∀ i (p : Path qUnit (E' i).val.1) (q : Path y0 (E' i).val.2),
                L i = whiskeredIntersectionLabel (retainedUnitWhiskers S' f qUnit y0 hu')
                  (E' i).property p q) ∧
            ∀ L : Option (Sum J J) → FundamentalGroup X (f y0),
              (∀ i (p : Path qUnit (E i).val.1) (q : Path y0 (E i).val.2),
                L i = whiskeredIntersectionLabel (retainedUnitWhiskers S f qUnit y0 hu)
                  (E i).property p q) →
              ∀ i j : Option (Sum J J), i ≠ j → L i = L j →
                (let badSphere : Set (CellBoundary 3) :=
        Prod.fst '' {z : CellBoundary 3 × CellBoundary 3 | z.1 ≠ z.2 ∧ S' z.1 = S' z.2} ∪
        (fun k : Option (Sum J J) => (E' k).val.1) '' {k | k ≠ i ∧ k ≠ j}
      let badDisk : Set (closedBall (0:ℂ) R) :=
        Prod.fst '' {z : closedBall (0:ℂ) R × closedBall (0:ℂ) R |
          z.1 ≠ z.2 ∧ g (z.1:ℂ) = g (z.2:ℂ)} ∪
        (fun k : Option (Sum J J) => (E' k).val.2) '' {k | k ≠ i ∧ k ≠ j}
      ∃ (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ),
        Γ 0 = (E' i).val.1 ∧ Γ 1 = (E' j).val.1 ∧
        Δ 0 = (E' i).val.2.val ∧ Δ 1 = (E' j).val.2.val ∧
        Injective Γ ∧ Injective Δ ∧
        ContDiff ℝ ∞ (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) ∧
        ContDiff ℝ ∞ Δ ∧
        (∀ t : ℝ, deriv (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) t ≠ 0) ∧
        (∀ t : ℝ, deriv Δ t ≠ 0) ∧
        (∀ t ∈ Icc (0:ℝ) 1,
          Γ t ∉ badSphere ∧ Δ t ∈ ball (0:ℂ) R ∧ Δ t ∉ Subtype.val '' badDisk) ∧
        InjOn (S' ∘ Γ) (Icc (0:ℝ) 1) ∧ InjOn (g ∘ Δ) (Icc (0:ℝ) 1) ∧
        (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
          S' (Γ s) = g (Δ t) ↔ (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) ∧
        let A := S' ∘ Γ
        let B := g ∘ Δ
        ContMDiff 𝓘(ℝ,ℝ) JFour ∞ A ∧ ContMDiff 𝓘(ℝ,ℝ) JFour ∞ B ∧
        (∀ t ∈ Icc (0:ℝ) 1, mfderiv 𝓘(ℝ,ℝ) JFour A t (1:ℝ) ≠ 0) ∧
        (∀ t ∈ Icc (0:ℝ) 1, mfderiv 𝓘(ℝ,ℝ) JFour B t (1:ℝ) ≠ 0) ∧
        ∃ e : C(loopCircle, X), IsClosedEmbedding e ∧
          (∀ s : unitInterval, e (firstHalf s) = A (s : ℝ)) ∧
          (∀ s : unitInterval, e (secondHalf s) = B (s : ℝ)) ∧
          Set.range e =
            Set.range (fun s : unitInterval => A (s : ℝ)) ∪
            Set.range (fun s : unitInterval => B (s : ℝ)) ∧
          (∀ t ∈ Icc (0 : ℝ) (1/2), e (t : loopCircle) = A (2*t)) ∧
          (∀ t ∈ Icc (1/2 : ℝ) 1, e (t : loopCircle) = B (2-2*t)) ∧
          ContMDiffOn 𝓘(ℝ,ℝ) JFour ∞
            (fun t : ℝ => e (t : loopCircle)) (Ioo (0 : ℝ) (1/2)) ∧
          ContMDiffOn 𝓘(ℝ,ℝ) JFour ∞
            (fun t : ℝ => e (t : loopCircle)) (Ioo (1/2 : ℝ) 1) ∧
          (∀ t ∈ Ioo (0 : ℝ) (1/2),
            mfderiv 𝓘(ℝ,ℝ) JFour
              (fun s : ℝ => e (s : loopCircle)) t (1 : ℝ) ≠ 0) ∧
          (∀ t ∈ Ioo (1/2 : ℝ) 1,
            mfderiv 𝓘(ℝ,ℝ) JFour
              (fun s : ℝ => e (s : loopCircle)) t (1 : ℝ) ≠ 0) ∧
          e.Nullhomotopic)) →
    let f : C(closedBall (0:ℂ) R,X) := ⟨fun y => g y.val,hg⟩
  ∃ S' : C(CellBoundary 3,X), ContMDiff SphereModel JFour ∞ S' ∧
    (∀ p, Injective (mfderiv SphereModel JFour S' p)) ∧
    (∀ p, JFour.IsInteriorPoint (S' p)) ∧ NativeSphereSelfTransverse S' ∧
    ({pq : CellBoundary 3 × CellBoundary 3 | pq.1 ≠ pq.2 ∧ S' pq.1 = S' pq.2}).Finite ∧
    ∃ H : C(unitInterval × CellBoundary 3,X),
      (∀ p, H (0,p) = S p ∧ H (1,p) = S' p) ∧
      ∃ V : Set (CellBoundary 3), IsOpen V ∧
        (∀ i, (E i).val.1 ∈ V) ∧ qUnit ∈ V ∧
        (∀ t p, p ∈ V → H (t,p) = S p) ∧
        (∀ t p, JFour.IsInteriorPoint (H (t,p))) ∧
        (∀ t p (y : closedBall (0:ℂ) R), H (t,p) = g (y:ℂ) ↔
          ∃ i, (p,y) = (E i).val) ∧
        ∃ E' : Option (Sum J J) ≃ expandedSphereHits S' g R,
          (∀ i, (E' i).val = (E i).val) ∧
          (E' none).val = (qUnit,y0) ∧
          (∀ i, S' (E' i).val.1 = S (E i).val.1) ∧
          Injective (fun i => S' (E' i).val.1) ∧
          (∀ p ∈ V, S' =ᶠ[𝓝 p] S) ∧
          (∀ p ∈ V, mfderiv SphereModel JFour S' p = mfderiv SphereModel JFour S p) ∧
          (∀ (i : Option (Sum J J)) (u wFrame : EuclideanSpace ℝ (Fin 2)),
            orientedSpherePlaneCoefficient oX S' g (E' i).val.1
              (E' i).val.2 (E' i).property u wFrame =
            orientedSpherePlaneCoefficient oX S g (E i).val.1
              (E i).val.2 (E i).property u wFrame) ∧
          (∀ i j : Option (Sum J J), i ≠ j →
    let badSphere : Set (CellBoundary 3) :=
      Prod.fst '' {z : CellBoundary 3 × CellBoundary 3 | z.1 ≠ z.2 ∧ S' z.1 = S' z.2} ∪
      (fun k : Option (Sum J J) => (E' k).val.1) '' {k | k ≠ i ∧ k ≠ j}
    let badDisk : Set (closedBall (0:ℂ) R) :=
      Prod.fst '' {z : closedBall (0:ℂ) R × closedBall (0:ℂ) R |
        z.1 ≠ z.2 ∧ g (z.1:ℂ) = g (z.2:ℂ)} ∪
      (fun k : Option (Sum J J) => (E' k).val.2) '' {k | k ≠ i ∧ k ≠ j}
    ∃ (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ),
      Γ 0 = (E' i).val.1 ∧ Γ 1 = (E' j).val.1 ∧
      Δ 0 = (E' i).val.2.val ∧ Δ 1 = (E' j).val.2.val ∧
      Injective Γ ∧ Injective Δ ∧
      ContDiff ℝ ∞ (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) ∧
      ContDiff ℝ ∞ Δ ∧
      (∀ t : ℝ, deriv (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) t ≠ 0) ∧
      (∀ t : ℝ, deriv Δ t ≠ 0) ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        Γ t ∉ badSphere ∧ Δ t ∈ ball (0:ℂ) R ∧ Δ t ∉ Subtype.val '' badDisk) ∧
      InjOn (S' ∘ Γ) (Icc (0:ℝ) 1) ∧ InjOn (g ∘ Δ) (Icc (0:ℝ) 1) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        S' (Γ s) = g (Δ t) ↔ (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) ∧
          ∃ hu' : S' qUnit = g (y0:ℂ),
            NativeMixedSurjectiveOn g S' {((y0:ℂ),qUnit)} ∧
            selectedResidualWhiskerClause S' f E' qUnit y0 hu' mu sigmaUnit ∧
            ∀ L : Option (Sum J J) → FundamentalGroup X (f y0),
              (∀ i (p : Path qUnit (E i).val.1) (q : Path y0 (E i).val.2),
                L i = whiskeredIntersectionLabel (retainedUnitWhiskers S f qUnit y0 hu)
                  (E i).property p q) →
              ∀ i (p : Path qUnit (E' i).val.1) (q : Path y0 (E' i).val.2),
                L i = whiskeredIntersectionLabel (retainedUnitWhiskers S' f qUnit y0 hu')
                  (E' i).property p q

theorem matchedAtFromClean_exact : matchedAtFromCleanTarget ↔ matchedAtFromCleanLiteralTarget := Iff.rfl

theorem matchedAtForget_exact : matchedAtForgetTarget ↔ matchedAtForgetLiteralTarget := Iff.rfl


end Poincare4D.ActualOriginalMatchedWhitneyCircle
#print axioms Poincare4D.ActualOriginalMatchedWhitneyCircle.matchedAtFromClean_exact
#print axioms Poincare4D.ActualOriginalMatchedWhitneyCircle.matchedAtForget_exact
