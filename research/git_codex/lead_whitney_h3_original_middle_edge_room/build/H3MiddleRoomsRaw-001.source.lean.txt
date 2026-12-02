import H3OriginalCornerSignsLiteral
import Mathlib.Topology.LocalAtTarget

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.Section10Skeleton (Sphere2)
open Poincare4D.H3.OriginalSheetPair (NativeChart)

namespace Poincare4D.H3.OriginalMiddleEdge

def trim (δ : ℝ) : Set ℝ := Icc δ (1 - δ)

def sheetRead {X : Type*} [TopologicalSpace X] (f : C(Sphere2, X)) (χ : NativeChart) :
    ℂ → X := f ∘ χ.e.symm

def outsideDisk {X : Type*} [TopologicalSpace X] (f : C(Sphere2, X)) (χ : NativeChart)
    (r : ℝ) : Set X :=
  f '' (χ.e.symm '' ball (0 : ℂ) r)ᶜ

def sheetFamily {X : Type*} [TopologicalSpace X] {ι : Type*} (f : ι → C(Sphere2, X)) : Set X :=
  ⋃ i, range (f i)

def edgeTrace {X : Type*} [TopologicalSpace X] (f : C(Sphere2, X)) (χ : NativeChart)
    (γ : ℝ → ℂ) (δ : ℝ) : Set X :=
  (sheetRead f χ ∘ γ) '' trim δ

/-- The chosen disk is in the original puncture chart. The room excludes
the original full-sheet image of the compact complement of its open disk. -/
structure SheetRoom {X : Type*} [TopologicalSpace X]
    (f : C(Sphere2, X)) (χ : NativeChart) (γ : ℝ → ℂ) (δ r : ℝ) (V : Set X) : Prop where
  radius_pos : 0 < r
  curve_in_disk : γ '' trim δ ⊆ ball (0 : ℂ) r
  open_room : IsOpen V
  trace_in_room : edgeTrace f χ γ δ ⊆ V
  outside_compact : IsCompact (outsideDisk f χ r)
  avoids_outside : Disjoint V (outsideDisk f χ r)
  captures_open : ∀ z ∈ V, z ∈ range f ↔ z ∈ sheetRead f χ '' ball (0 : ℂ) r
  captures_closed : ∀ z ∈ V, z ∈ range f ↔ z ∈ sheetRead f χ '' closedBall (0 : ℂ) r
  relative_embedding : IsClosedEmbedding
    (V.restrictPreimage (fun z : closedBall (0 : ℂ) r => sheetRead f χ z.val))

end Poincare4D.H3.OriginalMiddleEdge
