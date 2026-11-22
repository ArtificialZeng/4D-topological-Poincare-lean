import H3XStatementsR5Final
import H3XCleanBeltPatch

/-! A continuous route in the actual bare middle for any two marked belts.
The proof uses finite physical hits to choose endpoints and the selected
middle's clearance condition to join them. Smooth thickening is separate. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X
open OriginalCountableMorseDecomposition Section10Skeleton
open H2F H2R5 H2R5PortBridge H3 Matrix

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {labels : Diagram106Labels}
  {I : AnchoredH3Input seed labels} {T : RawMiddle I.read.blueprint.core}
  {i : ℕ} {A : DMatrix (B := I.read.blueprint) i}

def PassPresentation.toBareMiddle (S : PassPresentation (B := I.read.blueprint) i A) :
    C(S.passed.middle, BareMiddleR5 I i) :=
  inc S.passed.middle (BareMiddleR5 I i) (by
    intro x hx
    change x ∈ (I.read.blueprint.core.raw.Xhandles i).middle
    rwa [← S.middle_eq])

def PassPresentation.beltInBare (S : PassPresentation (B := I.read.blueprint) i A)
    (k : DIndex (B := I.read.blueprint) i) : C(Sphere2, BareMiddleR5 I i) :=
  (S.toBareMiddle (I := I)).comp (S.beltInMiddle k)

structure BareSlidePath (S : PassPresentation (B := I.read.blueprint) i A)
    (e : TransvectionStruct (DIndex (B := I.read.blueprint) i) ℤ)
    (avoid : Set (BareMiddleR5 I i)) where
  first : Sphere2
  second : Sphere2
  route : Path (S.beltInBare (I := I) e.j first) (S.beltInBare (I := I) e.i second)
  clear : ∀ t, route t ∉ avoid

private theorem belt_point_off_bareAscending
    (S : PassPresentation (B := I.read.blueprint) i A)
    (k : DIndex (B := I.read.blueprint) i) (x : Sphere2)
    (hoff : ∀ α (y : (T.Xsystem i).domain α),
      S.beltInM2 (T := T) k x ≠ ascending T i α y) :
    S.beltInBare (I := I) k x ∉ bareAscendingR5 I T i := by
  rintro ⟨α, z, ⟨y,rfl⟩,h⟩
  exact hoff α y (Subtype.ext h.symm)

private def route_in_complement {X : Type*} [TopologicalSpace X]
    {D : Set X} [PathConnectedSpace (Dᶜ : Set X)] {x y : X}
    (hx : x ∉ D) (hy : y ∉ D) :
    {p : Path x y // ∀ t, p t ∉ D} := by
  let q := (PathConnectedSpace.joined (⟨x,hx⟩ : (Dᶜ : Set X)) ⟨y,hy⟩).somePath
  exact ⟨q.map continuous_subtype_val,fun t => (q t).property⟩

theorem selected_belts_join_away_from_ascending (M : CanonicalMiddleR5 I T)
    {S : PassPresentation (B := I.read.blueprint) i A} (H : OrientedBeltHits M.a S)
    (e : TransvectionStruct (DIndex (B := I.read.blueprint) i) ℤ) :
    Nonempty (BareSlidePath (I := I) S e (bareAscendingR5 I T i)) := by
  obtain ⟨V,_,⟨x,hx⟩,hx'⟩ := belt_has_open_region_off_A H e.j
  obtain ⟨W,_,⟨y,hy⟩,hy'⟩ := belt_has_open_region_off_A H e.i
  letI := M.bare_ascending_complement_connected i
  let q := route_in_complement
    (belt_point_off_bareAscending S e.j x (hx' x hx))
    (belt_point_off_bareAscending S e.i y (hy' y hy))
  exact ⟨⟨x,y,q.val,q.property⟩⟩

def barePushedCollars (M : CanonicalMiddleR5 I T) (i : ℕ) : Set (BareMiddleR5 I i) :=
  {x | (∃ j s, ((M.plus_pushed i j).collar s).val = x.val) ∨
       (∃ j s, ((M.minus_pushed i j).collar s).val = x.val)}

def bareBandObstacle (M : CanonicalMiddleR5 I T) (i : ℕ) : Set (BareMiddleR5 I i) :=
  bareAscendingR5 I T i ∪ barePushedCollars M i

/-- Exact additional clearance for the simultaneous protected supports. -/
def ProtectedBandComplementLeaf (M : CanonicalMiddleR5 I T) (i : ℕ) : Prop :=
  PathConnectedSpace ((bareBandObstacle M i)ᶜ : Set (BareMiddleR5 I i))

def BeltsOffPushedCollars (M : CanonicalMiddleR5 I T)
    (S : PassPresentation (B := I.read.blueprint) i A) : Prop :=
  ∀ k x, S.beltInBare (I := I) k x ∉ barePushedCollars M i

theorem selected_belts_join_away_from_protected (M : CanonicalMiddleR5 I T)
    {S : PassPresentation (B := I.read.blueprint) i A} (H : OrientedBeltHits M.a S)
    (e : TransvectionStruct (DIndex (B := I.read.blueprint) i) ℤ)
    (clear : ProtectedBandComplementLeaf M i) (off : BeltsOffPushedCollars M S) :
    Nonempty (BareSlidePath (I := I) S e (bareBandObstacle M i)) := by
  obtain ⟨V,_,⟨x,hx⟩,hx'⟩ := belt_has_open_region_off_A H e.j
  obtain ⟨W,_,⟨y,hy⟩,hy'⟩ := belt_has_open_region_off_A H e.i
  have hleft : S.beltInBare (I := I) e.j x ∉ bareBandObstacle M i :=
    fun h => h.elim (belt_point_off_bareAscending S e.j x (hx' x hx)) (off e.j x)
  have hright : S.beltInBare (I := I) e.i y ∉ bareBandObstacle M i :=
    fun h => h.elim (belt_point_off_bareAscending S e.i y (hy' y hy)) (off e.i y)
  letI : PathConnectedSpace ((bareBandObstacle M i)ᶜ : Set (BareMiddleR5 I i)) := clear
  let q := route_in_complement hleft hright
  exact ⟨⟨x,y,q.val,q.property⟩⟩

#print axioms selected_belts_join_away_from_ascending
#print axioms selected_belts_join_away_from_protected
end Poincare4D.H3X
