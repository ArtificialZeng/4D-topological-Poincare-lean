import WhiteheadDiskCut

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualDesignDatum.WhiteheadDiskCut
open Set Topology
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)

/-- Exact outer torus minus the trace of the given disk, in outer torus coordinates. -/
def outerCut (d : C(Disk, Parameters)) : Set outerBoundary := {x | x.val ∉ range d}

def outerMark {d : C(Disk, Parameters)} (c : BoundaryBicollar d) (b : Bool) : outerBoundary :=
  ⟨mark c b, (mark_mem_outer c b).1⟩

theorem outerMark_mem {d : C(Disk, Parameters)} (c : BoundaryBicollar d) (b : Bool) :
    outerMark c b ∈ outerCut d :=
  (mark_mem_outer c b).2

/-- The public disk-cut result specialized to an exact supplier of boundary nonseparation. -/
theorem signedCore_intersects_of_nonseparation_proof
    (nonseparation : EssentialBoundaryNonseparation)
    {d : C(Disk, Parameters)} (c : BoundaryBicollar d) (h : EssentialBoundary c) (b : Bool) :
    ∃ u : Real.Angle, ∃ z : Disk, signedTubeParam₀ b (zeroTubeParam u) = d z :=
  signedCore_intersects_of_essentialBoundary c b nonseparation h

end Poincare4D.ActualDesignDatum.WhiteheadDiskCut
