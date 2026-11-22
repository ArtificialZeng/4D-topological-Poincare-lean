import H3XBandTopology

/-! A genuine annulus in a supplied open chart of the actual middle.
The round cylinder and exact endpoint identifications are explicit. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped ContinuousMap
namespace Poincare4D.H3X

abbrev BandCoordinates := EuclideanSpace ℝ (Fin 2) × ℝ × ℝ

def bandCylinder : C(SlideDisk × unitInterval, BandCoordinates) where
  toFun p := (p.1.val, p.2.val, 0)
  continuous_toFun := by fun_prop

def bandWall : C(SlideCircle × unitInterval, BandCoordinates) where
  toFun p := (p.1.val, p.2.val, 0)
  continuous_toFun := by fun_prop

theorem bandWall_injective : Injective bandWall := by
  intro x y h
  apply Prod.ext
  · exact Subtype.ext (congrArg (fun a : BandCoordinates => a.1) h)
  · exact Subtype.ext (congrArg (fun a : BandCoordinates => a.2.1) h)

variable {Y : Type*} [TopologicalSpace Y]

/-- The named geometric room for an annulus joining two prescribed circles. -/
structure StandardBandChart (left right : C(SlideCircle, Y)) where
  chart : OpenPartialHomeomorph Y BandCoordinates
  contains : ∀ p : SlideDisk × unitInterval, bandCylinder p ∈ chart.target
  left_mark : ∀ x, chart.symm (bandWall (x,0)) = left x
  right_mark : ∀ x, chart.symm (bandWall (x,1)) = right x

variable {left right : C(SlideCircle,Y)}

private theorem StandardBandChart.wall_mem (G : StandardBandChart left right)
    (p : SlideCircle × unitInterval) : bandWall p ∈ G.chart.target :=
  G.contains (⟨p.1.val, p.1.property.le⟩, p.2)

def StandardBandChart.annulus (G : StandardBandChart left right) :
    C(SlideCircle × unitInterval, Y) where
  toFun p := G.chart.symm (bandWall p)
  continuous_toFun :=
    continuousOn_univ.mp (G.chart.symm.continuousOn.comp bandWall.continuous.continuousOn
      (fun p _ => G.wall_mem p))

theorem StandardBandChart.annulus_injective (G : StandardBandChart left right) :
    Injective G.annulus := by
  intro x y h
  apply bandWall_injective
  exact G.chart.symm.injOn (G.wall_mem x) (G.wall_mem y) h

theorem StandardBandChart.annulus_embedded [T2Space Y] (G : StandardBandChart left right) :
    IsClosedEmbedding G.annulus :=
  G.annulus.continuous.isClosedEmbedding G.annulus_injective

theorem StandardBandChart.annulus_faces (G : StandardBandChart left right) (x : SlideCircle) :
    G.annulus (x,0) = left x ∧ G.annulus (x,1) = right x :=
  ⟨G.left_mark x, G.right_mark x⟩

/-- The open wall misses the specified carriers exactly when their chart
preimages miss its interior coordinate cylinder. -/
def OpenWallClearance (G : StandardBandChart left right) (S : Set Y) : Prop :=
  ∀ p : SlideCircle × unitInterval, 0 < p.2.val → p.2.val < 1 →
    bandWall p ∉ G.chart.symm ⁻¹' S

theorem StandardBandChart.annulus_avoids (G : StandardBandChart left right) (S : Set Y)
    (c : OpenWallClearance G S) (p : SlideCircle × unitInterval)
    (h₀ : 0 < p.2.val) (h₁ : p.2.val < 1) : G.annulus p ∉ S :=
  c p h₀ h₁

def straightBandFace (t : unitInterval) : C(SlideCircle, BandCoordinates) where
  toFun x := (x.val, t.val, 0)
  continuous_toFun := by fun_prop

def straightBandChart : StandardBandChart (straightBandFace 0) (straightBandFace 1) where
  chart := OpenPartialHomeomorph.refl _
  contains _ := mem_univ _
  left_mark _ := rfl
  right_mark _ := rfl

/-- Non-vacuous four-dimensional reference chart with distinct endpoints. -/
theorem straight_band_reference (x : SlideCircle) :
    IsClosedEmbedding straightBandChart.annulus ∧
      straightBandChart.annulus (x,0) ≠ straightBandChart.annulus (x,1) := by
  refine ⟨straightBandChart.annulus_embedded, ?_⟩
  intro h
  have he := congrArg (fun y : BandCoordinates => y.2.1) h
  change (0 : ℝ) = 1 at he
  norm_num at he

#print axioms StandardBandChart.annulus_embedded
#print axioms straight_band_reference
end Poincare4D.H3X
