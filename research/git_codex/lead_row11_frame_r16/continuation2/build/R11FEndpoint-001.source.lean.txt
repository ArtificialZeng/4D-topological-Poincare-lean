import R11FCanonical

noncomputable section

namespace Poincare4D.R11F

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition Section10Skeleton H2R5PortBridge
open H3
open Thm51Rows34.R2 (TransverseAt intersectionSign)
open Section10SkeletonR2 (PlaneR2 StandardTransversePointR2)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}

/-- A two-sheet germ with the actual level subtype and the physical hit retained. -/
structure EndpointRead (S : Type) [TopologicalSpace S] (D A : Set S) (p : S) where
  chart : OpenPartialHomeomorph S (PlaneR2 × PlaneR2)
  source : p ∈ chart.source
  center : chart p = (0,0)
  sheets : ∀ x ∈ chart.source, (x ∈ A ↔ (chart x).2 = 0) ∧ (x ∈ D ↔ (chart x).1 = 0)

private theorem val_mem_image_iff {X : Type} {S : Set X} (A : Set S) (x : S) :
    x.val ∈ Subtype.val '' A ↔ x ∈ A :=
  ⟨fun ⟨_,hy,h⟩ => Subtype.ext h ▸ hy, fun hx => ⟨x,hx,rfl⟩⟩

def EndpointRead.ofTransverse {S : Set (W U)} {A D : Set S} {x : S}
    (T : StandardTransversePointR2 S (Subtype.val '' A) (Subtype.val '' D) x.val) :
    EndpointRead S D A x where
  chart := T.chart
  source := T.source
  center := T.center
  sheets := fun y hy => by
    obtain ⟨hA,hD⟩ := T.sheets y hy
    exact ⟨(val_mem_image_iff A y).symm.trans hA, (val_mem_image_iff D y).symm.trans hD⟩

variable (C : CanonicalReturns seed)

theorem canonicalB_endpoint_reads (i : ℕ) (j : C.BIndex i) :
    Nonempty (EndpointRead _ (range (C.bD i j)) (range (C.bA i j)) (C.bFirst i j)) ∧
    Nonempty (EndpointRead _ (range (C.bD i j)) (range (C.bA i j)) (C.bSecond i j)) := by
  let b := C.bSystem i
  let p := C.bPair i j
  obtain ⟨e₀⟩ := b.sheets.standard p.k p.j p.first
  obtain ⟨e₁⟩ := b.sheets.standard p.k p.j p.second
  exact ⟨⟨EndpointRead.ofTransverse e₀⟩, ⟨EndpointRead.ofTransverse e₁⟩⟩

theorem canonicalX_endpoint_reads (i : ℕ) (j : C.XIndex i) :
    Nonempty (EndpointRead _ (range (C.xD i j)) (range (C.xA i j)) (C.xFirst i j)) ∧
    Nonempty (EndpointRead _ (range (C.xD i j)) (range (C.xA i j)) (C.xSecond i j)) := by
  let p := C.xPair i j
  obtain ⟨e₀⟩ := C.h3.toR3.c.toHandlePassCertificate.transverse i p.k p.a p.first
  obtain ⟨e₁⟩ := C.h3.toR3.c.toHandlePassCertificate.transverse i p.k p.a p.second
  exact ⟨⟨EndpointRead.ofTransverse e₀⟩, ⟨EndpointRead.ofTransverse e₁⟩⟩

/-- Both X labels are the oriented local signs of the original passed
descending and augmented ascending sheets in the actual level. -/
theorem canonicalX_endpoint_signs (i : ℕ) (j : C.XIndex i) :
    let p := C.xPair i j
    let Pk := C.h3.toR3
    let D := Pk.c.passedD i p.k
    let A := (Pk.a.xsys i).orient.A p.a
    TransverseAt D A p.first.d p.first.ap ∧
      TransverseAt D A p.second.d p.second.ap ∧
      intersectionSign D A p.first.d p.first.ap =
        -intersectionSign D A p.second.d p.second.ap := by
  let p := C.xPair i j
  have h₀ := C.h3.toR3.prov.2 i p.k p.a p.first
  have h₁ := C.h3.toR3.prov.2 i p.k p.a p.second
  exact ⟨h₀.1,h₁.1,h₀.2.symm.trans (p.opposite.trans (congrArg Neg.neg h₁.2))⟩

/-- The old native corner chain can read this R2 system's actual maps and
exact pair by projection. Its independent native arc/germ inputs remain. -/
def canonicalOriginalBSystem (i : ℕ) : BSystem C.h3.toR3.T (i+1) where
  casson := (C.bSystem i).casson
  casson_level := (C.bSystem i).casson_level
  casson_boundary := (C.bSystem i).casson_boundary
  d := (C.bSystem i).d
  a := (C.bSystem i).a
  d_eq := (C.bSystem i).d_eq
  a_eq := (C.bSystem i).a_eq
  d_first := (C.bSystem i).d_first
  signs := (C.bSystem i).sheets.signed
  cover := (C.bSystem i).cover
  negligible := by
    convert (C.bSystem i).negligible using 1
    ext x
    simp [sheetUnion,or_assoc]

theorem canonicalOriginalBPair_same (i : ℕ) (j : C.BIndex i) :
    (canonicalOriginalBSystem C i).cover.pair j = C.bPair i j := rfl

theorem canonicalB_endpoint_signs (i : ℕ) (j : C.BIndex i) :
    let p := C.bPair i j
    let D := (C.bSystem i).sheets.D p.k
    let A := (C.bSystem i).sheets.A p.j
    TransverseAt D A p.first.x p.first.y ∧
      TransverseAt D A p.second.x p.second.y ∧
      intersectionSign D A p.first.x p.first.y =
        -intersectionSign D A p.second.x p.second.y := by
  let b := C.bSystem i
  let p := C.bPair i j
  exact ⟨b.sheets.transverse p.k p.j p.first,b.sheets.transverse p.k p.j p.second,p.opposite⟩

end Poincare4D.R11F
