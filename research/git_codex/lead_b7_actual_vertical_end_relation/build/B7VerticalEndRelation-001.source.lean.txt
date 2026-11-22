import B7VerticalEndGeometry

noncomputable section
open Set Metric Topology CategoryTheory
open scoped unitInterval
namespace Poincare4D.B7PositiveRoot
open GlobalSelfPlumbing (Plane portRadius normalRadius)
open PlacementContract (PositiveBoundary)

abbrev markedPathClass {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) :
    (FundamentalGroupoid.mk x : FundamentalGroupoid X) ⟶ FundamentalGroupoid.mk y :=
  FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)

def verticalEndLoop {n : ℕ} (s : Fin n → Bool) (k : Fin n) (e : Bool)
    {q : TorusPhases} (p : Path q q) : Path (verticalEndMap s k e q) (verticalEndMap s k e q) :=
  p.map (map_continuous (verticalEndMap s k e))

theorem verticalEndLoop_apply {n : ℕ} (s : Fin n → Bool) (k : Fin n) (e : Bool)
    {q : TorusPhases} (p : Path q q) (t : I) :
    verticalEndLoop s k e p t = outsideToPositive s (attachOutside
      ⟨(k,e),verticalEndPort (s k) e (p t)⟩) := rfl

/-- The naturality square on one actual cylinder, with both end loops read by
the original outside gluing maps. -/
theorem verticalEndSquare {n : ℕ} (s : Fin n → Bool) (k : Fin n)
    {q : TorusPhases} (p : Path q q) :
    ((verticalEndLoop s k false p).trans (actualVerticalEndPath s k q)).Homotopic
      ((actualVerticalEndPath s k q).trans (verticalEndLoop s k true p)) :=
  Path.Homotopic.map_trans_evalAt (verticalEndHomotopy s k) p

/-- The actual return path for a general cylinder basepoint. -/
def verticalOutsideConnector {n : ℕ} (s : Fin n → Bool) (k : Fin n) (q : TorusPhases) :
    Path (verticalEndMap s k false q) (verticalEndMap s k true q) :=
  (outsideMarkedPath (⟨(k,false),verticalEndPort (s k) false q⟩ : BoundaryTrace n)
    ⟨(k,true),verticalEndPort (s k) true q⟩).map (continuous_outsideToPositive s)

theorem verticalOutsideConnector_in_outside {n : ℕ} (s : Fin n → Bool) (k : Fin n)
    (q : TorusPhases) :
    range (verticalOutsideConnector s k q) ⊆ range (outsideToPositive s) := by
  rintro _ ⟨t,rfl⟩
  exact mem_range_self _

/-- At a matching phase, use the actual chosen same-normal-phase outside path. -/
def matchingVerticalOutsideConnector {n : ℕ} (s : Fin n → Bool) (k : Fin n) (z : Phase) :
    Path (verticalEndMap s k false (matchingVerticalPhase (s k) z))
      (verticalEndMap s k true (matchingVerticalPhase (s k) z)) := by
  let p := verticalEndPort (s k) false (matchingVerticalPhase (s k) z)
  apply (positiveOutsidePhaseConnector s k p.1 p.2).cast rfl
  change outsideToPositive s (attachOutside
      ⟨(k,true),verticalEndPort (s k) true (matchingVerticalPhase (s k) z)⟩) =
    outsideToPositive s (attachOutside ⟨(k,true),p⟩)
  rw [verticalEndPort_matching]

theorem matchingVerticalOutsideConnector_apply {n : ℕ} (s : Fin n → Bool) (k : Fin n)
    (z : Phase) (t : I) :
    let p := verticalEndPort (s k) false (matchingVerticalPhase (s k) z)
    matchingVerticalOutsideConnector s k z t = positiveOutsidePhaseConnector s k p.1 p.2 t :=
  rfl

theorem matchingVerticalOutsideConnector_in_outside {n : ℕ} (s : Fin n → Bool) (k : Fin n)
    (z : Phase) :
    range (matchingVerticalOutsideConnector s k z) ⊆ range (outsideToPositive s) := by
  rintro _ ⟨t,rfl⟩
  rw [matchingVerticalOutsideConnector_apply]
  exact positiveOutsidePhaseConnector_in_outside s k _ _ (mem_range_self t)

/-- Go up the actual cylinder and return by the chosen outside path. -/
def verticalReturnClass {n : ℕ} (s : Fin n → Bool) (k : Fin n) {q : TorusPhases}
    (c : Path (verticalEndMap s k false q) (verticalEndMap s k true q)) :
    (FundamentalGroupoid.mk (verticalEndMap s k false q) :
      FundamentalGroupoid (PositiveBoundary s)) ⟶ FundamentalGroupoid.mk (verticalEndMap s k false q) :=
  markedPathClass (actualVerticalEndPath s k q) ≫ inv (markedPathClass c)

/-- The transferred true-end loop has the same basepoint as the false-end loop.
They are conjugate by the actual vertical-then-outside-return loop. -/
theorem verticalEndBasedRelation {n : ℕ} (s : Fin n → Bool) (k : Fin n)
    {q : TorusPhases} (p : Path q q)
    (c : Path (verticalEndMap s k false q) (verticalEndMap s k true q)) :
    markedPathClass (verticalEndLoop s k false p) =
      verticalReturnClass s k c ≫
        (markedPathClass c ≫ markedPathClass (verticalEndLoop s k true p) ≫ inv (markedPathClass c)) ≫
        inv (verticalReturnClass s k c) := by
  let A := markedPathClass (verticalEndLoop s k false p)
  let B := markedPathClass (verticalEndLoop s k true p)
  let u := markedPathClass (actualVerticalEndPath s k q)
  let v := markedPathClass c
  have h : A ≫ u = u ≫ B := Quotient.sound (verticalEndSquare s k p)
  change A = (u ≫ inv v) ≫ (v ≫ B ≫ inv v) ≫ inv (u ≫ inv v)
  calc
    A = (A ≫ u) ≫ inv u := by simp
    _ = (u ≫ B) ≫ inv u := by rw [h]
    _ = (u ≫ inv v) ≫ (v ≫ B ≫ inv v) ≫ inv (u ≫ inv v) := by simp

/-- The two original port marks, connected through the actual outside, give the
based relator at every model torus phase and for every model based loop. -/
theorem originalVerticalEndBasedRelation {n : ℕ} (s : Fin n → Bool) (k : Fin n)
    {q : TorusPhases} (p : Path q q) :
    let c := verticalOutsideConnector s k q
    markedPathClass (verticalEndLoop s k false p) =
      verticalReturnClass s k c ≫
        (markedPathClass c ≫ markedPathClass (verticalEndLoop s k true p) ≫ inv (markedPathClass c)) ≫
        inv (verticalReturnClass s k c) :=
  verticalEndBasedRelation s k p (verticalOutsideConnector s k q)

/-- At a matching mark the same based relator uses the fixed-normal-phase connector. -/
theorem matchingVerticalEndBasedRelation {n : ℕ} (s : Fin n → Bool) (k : Fin n)
    (z : Phase) (p : Path (matchingVerticalPhase (s k) z) (matchingVerticalPhase (s k) z)) :
    let c := matchingVerticalOutsideConnector s k z
    markedPathClass (verticalEndLoop s k false p) =
      verticalReturnClass s k c ≫
        (markedPathClass c ≫ markedPathClass (verticalEndLoop s k true p) ≫ inv (markedPathClass c)) ≫
        inv (verticalReturnClass s k c) :=
  verticalEndBasedRelation s k p (matchingVerticalOutsideConnector s k z)

end Poincare4D.B7PositiveRoot
