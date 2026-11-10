import Section10Skeleton

/-!
R2 conditional §10 pairing interface ONLY. Original theorem INCOMPLETE.
No towers, intersections, nonsingularity or exchanged boundary identification
are proved to exist. Geometric sign/main-section provenance remains DESIGN-OPEN.
Unlike R1, NO R1 MiddleTowers or its unaugmented pairing is an input.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.Section10SkeletonR2
open Section10Skeleton OriginalCountableMorseDecomposition
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- Actual component domain of the supplied geometric K subset, not a free Fin label. -/
abbrev ComponentDomain (K : Set (W U)) (c : ConnectedComponents K) :=
  {x : K | ConnectedComponents.mk x = c}

/-- Construction OUTPUT: actual K^+ and K^- subsets and chosen main sections.
Their origin by surgery/push from B is an open geometric comparison, not assumed
from a name. Finiteness is on their ACTUAL connected-component types. -/
structure KFamilyR2 (U : Opens P) where
  plus : ℕ → Set (W U)
  minus : ℕ → Set (W U)
  finitePlus : ∀ i, Fintype (ConnectedComponents (plus i))
  finiteMinus : ∀ i, Fintype (ConnectedComponents (minus i))
  mainPlus : ∀ i (c : ConnectedComponents (plus i)), Set (ComponentDomain (plus i) c)
  mainMinus : ∀ i (c : ConnectedComponents (minus i)), Set (ComponentDomain (minus i) c)

/-- The total A collection of p.449: honest X ascenders plus components of
K_i^+ and K_(i+1)^-. No equality between X's two/three handle counts is imposed. -/
abbrev AIndexR2 {Z : RelTriad U} (Q : Relative23 Z) (K : KFamilyR2 U) (i : ℕ) :=
  Fin Q.two ⊕ (ConnectedComponents (K.plus i) ⊕ ConnectedComponents (K.minus (i+1)))

/-- All component labels have their original source domains and push maps.
The inclusion of Q.middle into S transports the very honest X sphere maps. -/
structure XSystemR2 {Z : RelTriad U} (Q : Relative23 Z) (K : KFamilyR2 U)
    (i : ℕ) (S : Set (W U)) where
  middle_in : Q.middle ⊆ S
  pushPlus : C(K.plus i, S)
  pushMinus : C(K.minus (i+1), S)

namespace XSystemR2
variable {Z : RelTriad U} {Q : Relative23 Z} {K : KFamilyR2 U} {i : ℕ}
  {S : Set (W U)} (F : XSystemR2 Q K i S)

/-- Retain the component's entire domain, including its main-section label. -/
def domain (_F : XSystemR2 Q K i S) : AIndexR2 Q K i → Type
  | .inl _ => Sphere2
  | .inr (.inl c) => ComponentDomain (K.plus i) c
  | .inr (.inr c) => ComponentDomain (K.minus (i+1)) c

instance domainTopology (a : AIndexR2 Q K i) : TopologicalSpace (F.domain a) := by
  cases a with
  | inl j => exact inferInstanceAs (TopologicalSpace Sphere2)
  | inr a => cases a with
    | inl c => exact inferInstanceAs (TopologicalSpace (ComponentDomain (K.plus i) c))
    | inr c => exact inferInstanceAs (TopologicalSpace (ComponentDomain (K.minus (i+1)) c))

/-- Actual sphere/pushed-component maps, derived from the supplied maps, not new lists. -/
def ascending : (a : AIndexR2 Q K i) → C(F.domain a, S)
  | .inl j => (inc Q.middle S F.middle_in).comp (Q.ascending j)
  | .inr (.inl _) => F.pushPlus.comp ⟨Subtype.val, continuous_subtype_val⟩
  | .inr (.inr _) => F.pushMinus.comp ⟨Subtype.val, continuous_subtype_val⟩

def mainSection : (a : AIndexR2 Q K i) → Set (F.domain a)
  | .inl _ => univ
  | .inr (.inl c) => K.mainPlus i c
  | .inr (.inr c) => K.mainMinus (i+1) c

def descending (k : Fin Q.three) : C(Sphere2, S) :=
  (inc Q.middle S F.middle_in).comp (Q.descending k)

def ascendingCarrier (a : AIndexR2 Q K i) : Set S := range (F.ascending a)

@[reducible] def finiteA (_F : XSystemR2 Q K i S) : Fintype (AIndexR2 Q K i) := by
  letI := K.finitePlus i
  letI := K.finiteMinus (i+1)
  exact inferInstance

end XSystemR2

/-- Finite signed intersections on the ACTUAL images, occurring on main sections.
The sign=orientation and transverse-sheet interpretations still need geometry;
we do not call arbitrary ±1 labels an established intersection invariant. -/
structure SignedIntersectionsR2 {Z : RelTriad U} {Q : Relative23 Z}
    {K : KFamilyR2 U} {i : ℕ} {S : Set (W U)} (F : XSystemR2 Q K i S) where
  hits : Fin Q.three → AIndexR2 Q K i → Finset S
  exact_hits : ∀ k a, (↑(hits k a) : Set S) =
    range (F.descending k) ∩ F.ascendingCarrier a
  on_main : ∀ k a p, p ∈ hits k a → ∃ x ∈ F.mainSection a, F.ascending a x = p
  sign : Fin Q.three → AIndexR2 Q K i → S → ℤ
  sign_unit : ∀ k a p, p ∈ hits k a → sign k a p = 1 ∨ sign k a p = -1

namespace SignedIntersectionsR2
variable {Z : RelTriad U} {Q : Relative23 Z} {K : KFamilyR2 U} {i : ℕ}
  {S : Set (W U)} {F : XSystemR2 Q K i S} (q : SignedIntersectionsR2 F)

/-- The integral coefficient uses the retained actual signed intersection list. -/
def entry (k : Fin Q.three) (a : AIndexR2 Q K i) : ℤ :=
  ∑ p ∈ q.hits k a, q.sign k a p

/-- Explicit integral intersection homomorphism: D coordinates → TOTAL A coordinates. -/
def intersectionMap : (Fin Q.three → ℤ) →ₗ[ℤ] (AIndexR2 Q K i → ℤ) :=
  LinearMap.pi (fun a => ∑ k : Fin Q.three, (q.entry k a) • LinearMap.proj (R := ℤ) (φ := fun _ : Fin Q.three => ℤ) k)

/-- Nonsingularity is of this map, not an independently chosen square equivalence. -/
def Nonsingular : Prop := Bijective q.intersectionMap

/-- OPEN: C must be the exchanged chunk's ACTUAL relative presentation exported
by lead_triad_interface; d/a are the actual handle-generator identifications.
We refer to the EXISTING Relative23 prototype, not implement the supplier's
compact-triad contract. That supplier still owes its geometric boundary proof.
No arbitrary free map δ is substituted for the supplied presentation boundary. -/
def ExchangedBoundaryIdentificationTargetR2 {Zc : RelTriad U} (C : Relative23 Zc)
    (d : Fin C.three ≃ Fin Q.three) (a : Fin C.two ≃ AIndexR2 Q K i) : Prop :=
  ∀ (v : Fin Q.three → ℤ) (j : AIndexR2 Q K i),
    C.boundary (fun k => v (d k)) (a.symm j) = q.intersectionMap v j

end SignedIntersectionsR2
end Poincare4D.Section10SkeletonR2
