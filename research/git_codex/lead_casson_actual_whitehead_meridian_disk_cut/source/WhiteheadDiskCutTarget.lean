import ActualWhiteheadCoreEssential
import DifferentialGeometry.Topology.VanKampen.SelectedObjects

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualDesignDatum.WhiteheadDiskCut
open Set Metric Topology
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)

/-- Both disk coordinates use the radius-two complex disk. -/
abbrev Disk := closedBall (0 : ℂ) 2
abbrev CollarTime := Ioo (-1 : ℝ) 1

def middle : CollarTime := ⟨0, by norm_num⟩

def diskBoundary (z : Disk) : Prop := ‖(z : ℂ)‖ = 2

def outerBoundary : Set Parameters := {p | diskBoundary p.2}

/-- An open boundary-product bicollar of the given proper disk.
The central slice is the actual embedding supplied by the caller. -/
structure BoundaryBicollar (d : C(Disk, Parameters)) where
  chart : Disk × CollarTime → Parameters
  openEmbedding : IsOpenEmbedding chart
  center : ∀ z, chart (z, middle) = d z
  boundary : ∀ z t, chart (z, t) ∈ outerBoundary ↔ diskBoundary z

def complement (d : C(Disk, Parameters)) : Set Parameters := (range d)ᶜ

/-- Exact intersection target for the given disk and the same signed core. -/
def Intersects (b : Bool) (d : C(Disk, Parameters)) : Prop :=
  ∃ u : Real.Angle, ∃ z : Disk, signedTubeParam₀ b (zeroTubeParam u) = d z

end Poincare4D.ActualDesignDatum.WhiteheadDiskCut
