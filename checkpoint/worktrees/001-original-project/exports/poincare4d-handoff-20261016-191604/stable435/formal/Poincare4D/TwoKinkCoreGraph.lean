import Poincare4D.TwoKinkCoreFibers
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.CompactOpen
import DifferentialGeometry.Topology.Homotopy.DeformationRetract

/-! The actual two-kink disk image strongly retracts onto the image of its
real diameter segment. A clamped real projection and its convex source
homotopy fix all four centers, so the exact proved disk fibers permit descent.
No rank-two fundamental-group assertion is an input or conclusion. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.TwoKinkCoreGraph

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open TwoKinkCore
open GlobalSelfPlumbing (Plane)

abbrev AxisInterval := Icc (-(3/2):ℝ) (3/2)

def axisInclusion : C(AxisInterval,SourceDisk) :=
  ⟨fun s=>⟨((s:ℝ):Plane),mem_closedBall_zero_iff.mpr (by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
      constructor <;> linarith [s.2.1,s.2.2])⟩,by fun_prop⟩

def parameter : C(SourceDisk,AxisInterval) :=
  ⟨fun x=>Set.projIcc (-(3/2):ℝ) (3/2) (by norm_num) (x:Plane).re,
    (continuous_projIcc (a:=(-(3/2):ℝ)) (b:=(3/2:ℝ)) (h:=by norm_num)).comp
      (Complex.continuous_re.comp continuous_subtype_val)⟩

def sourceProjection : C(SourceDisk,SourceDisk) := axisInclusion.comp parameter

theorem sourceProjection_axis (s : AxisInterval) :
    sourceProjection (axisInclusion s)=axisInclusion s := by
  change axisInclusion (Set.projIcc (-(3/2):ℝ) (3/2) (by norm_num)
    (((s:ℝ):Plane).re))=axisInclusion s
  rw [Complex.ofReal_re,Set.projIcc_val]

theorem sourceProjection_center (a : TwoKinkPorts.Label) :
    sourceProjection (sourceCenter a)=sourceCenter a := by
  rcases a with ⟨a,b⟩
  cases a <;> cases b
  all_goals apply Subtype.ext
  all_goals norm_num [sourceProjection,parameter,axisInclusion,sourceCenter,
    TwoKinkPorts.center,Set.projIcc]

def sourceHomotopy (p : I×SourceDisk) : SourceDisk :=
  ⟨AffineMap.lineMap p.2.val (sourceProjection p.2).val (p.1:ℝ),
    (convex_closedBall (0:Plane) 3).lineMap_mem p.2.2 (sourceProjection p.2).2 p.1.2⟩

theorem continuous_sourceHomotopy : Continuous sourceHomotopy := by
  apply Continuous.subtype_mk
  simp only [AffineMap.lineMap_apply_module]
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp (sourceProjection.continuous.comp continuous_snd)))

theorem sourceHomotopy_zero (x : SourceDisk) : sourceHomotopy (0,x)=x := by
  apply Subtype.ext
  exact AffineMap.lineMap_apply_zero _ _

theorem sourceHomotopy_one (x : SourceDisk) : sourceHomotopy (1,x)=sourceProjection x := by
  apply Subtype.ext
  exact AffineMap.lineMap_apply_one _ _

theorem sourceHomotopy_axis (t : I) (s : AxisInterval) :
    sourceHomotopy (t,axisInclusion s)=axisInclusion s := by
  apply Subtype.ext
  change AffineMap.lineMap (axisInclusion s).val
    (sourceProjection (axisInclusion s)).val (t:ℝ)=(axisInclusion s).val
  rw [sourceProjection_axis,AffineMap.lineMap_same]
  rfl

theorem sourceHomotopy_center (t : I) (a : TwoKinkPorts.Label) :
    sourceHomotopy (t,sourceCenter a)=sourceCenter a := by
  apply Subtype.ext
  change AffineMap.lineMap (sourceCenter a).val
    (sourceProjection (sourceCenter a)).val (t:ℝ)=(sourceCenter a).val
  rw [sourceProjection_center,AffineMap.lineMap_same]
  rfl

abbrev CoreImage (sign : Bool→Bool) := range (coreDisk sign)

instance instCompactSpaceCoreImage (sign : Bool→Bool) : CompactSpace (CoreImage sign) :=
  isCompact_iff_compactSpace.mp (isCompact_range (coreDisk sign).continuous)

def coreImageMap (sign : Bool→Bool) : C(SourceDisk,CoreImage sign) :=
  ⟨fun x=>⟨coreDisk sign x,⟨x,rfl⟩⟩,(coreDisk sign).continuous.subtype_mk _⟩

theorem coreImageMap_surjective (sign : Bool→Bool) : Function.Surjective (coreImageMap sign) := by
  rintro ⟨y,x,rfl⟩
  exact ⟨x,rfl⟩

theorem isQuotientMap_coreImageMap (sign : Bool→Bool) : IsQuotientMap (coreImageMap sign) :=
  .of_surjective_continuous (coreImageMap_surjective sign) (coreImageMap sign).continuous

theorem sourceHomotopy_preserves_fibers (sign : Bool→Bool) (t : I) (x y : SourceDisk)
    (h : coreDisk sign x=coreDisk sign y) :
    coreDisk sign (sourceHomotopy (t,x))=coreDisk sign (sourceHomotopy (t,y)) := by
  rcases (core_eq_iff sign x y).mp h with rfl|⟨k,s,rfl,rfl⟩
  · rfl
  · rw [sourceHomotopy_center,sourceHomotopy_center]
    exact (core_eq_iff sign _ _).mpr (Or.inr ⟨k,s,rfl,rfl⟩)

private def representative (sign : Bool→Bool) (y : CoreImage sign) : SourceDisk :=
  (coreImageMap_surjective sign y).choose

private theorem representative_spec (sign : Bool→Bool) (y : CoreImage sign) :
    coreImageMap sign (representative sign y)=y :=
  (coreImageMap_surjective sign y).choose_spec

/-- This is the actual descended source homotopy, with no supplied deformation. -/
def homotopyFun (sign : Bool→Bool) (p : I×CoreImage sign) : CoreImage sign :=
  coreImageMap sign (sourceHomotopy (p.1,representative sign p.2))

theorem homotopyFun_coreImageMap (sign : Bool→Bool) (t : I) (x : SourceDisk) :
    homotopyFun sign (t,coreImageMap sign x)=coreImageMap sign (sourceHomotopy (t,x)) := by
  apply Subtype.ext
  exact sourceHomotopy_preserves_fibers sign t _ x
    (congrArg Subtype.val (representative_spec sign (coreImageMap sign x)))

theorem continuous_homotopyFun (sign : Bool→Bool) : Continuous (homotopyFun sign) := by
  apply (isQuotientMap_coreImageMap sign).continuous_lift_prod_right
  have he : (fun p : I×SourceDisk=>homotopyFun sign (p.1,coreImageMap sign p.2))=
      coreImageMap sign ∘ sourceHomotopy :=
    funext fun p=>homotopyFun_coreImageMap sign p.1 p.2
  rw [he]
  exact (coreImageMap sign).continuous.comp continuous_sourceHomotopy

theorem homotopyFun_zero (sign : Bool→Bool) (y : CoreImage sign) :
    homotopyFun sign (0,y)=y := by
  obtain ⟨x,rfl⟩ := coreImageMap_surjective sign y
  rw [homotopyFun_coreImageMap,sourceHomotopy_zero]

def graphMap (sign : Bool→Bool) : C(AxisInterval,CoreImage sign) :=
  (coreImageMap sign).comp axisInclusion

def graphSet (sign : Bool→Bool) : Set (CoreImage sign) := range (graphMap sign)

theorem homotopyFun_one_mem_graph (sign : Bool→Bool) (y : CoreImage sign) :
    homotopyFun sign (1,y)∈graphSet sign := by
  change coreImageMap sign (sourceHomotopy (1,representative sign y))∈range (graphMap sign)
  rw [sourceHomotopy_one]
  exact ⟨parameter (representative sign y),rfl⟩

theorem homotopyFun_fixed (sign : Bool→Bool) (t : I) (y : CoreImage sign)
    (hy : y∈graphSet sign) : homotopyFun sign (t,y)=y := by
  obtain ⟨a,rfl⟩ := hy
  change homotopyFun sign (t,coreImageMap sign (axisInclusion a))=
    coreImageMap sign (axisInclusion a)
  rw [homotopyFun_coreImageMap,sourceHomotopy_axis]

/-- The actual disk image strongly retracts to the image of the real interval
with its two prescribed pairs identified. This does not assert its π₁ rank. -/
def strongDeformationRetractGraph (sign : Bool→Bool) :
    DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract (graphSet sign) where
  retraction := ⟨fun y=>⟨homotopyFun sign (1,y),homotopyFun_one_mem_graph sign y⟩,
    ((continuous_homotopyFun sign).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  homotopy := {
    toHomotopy := {
      toFun := homotopyFun sign
      continuous_toFun := continuous_homotopyFun sign
      map_zero_left := homotopyFun_zero sign
      map_one_left := fun _=>rfl
    }
    prop' := homotopyFun_fixed sign
  }

def homotopyEquivGraph (sign : Bool→Bool) : CoreImage sign ≃ₕ graphSet sign :=
  (strongDeformationRetractGraph sign).toHomotopyEquiv

theorem homotopyEquivGraph_inverse_apply (sign : Bool→Bool) (y : graphSet sign) :
    (homotopyEquivGraph sign).invFun y=y.val := rfl

end Poincare4D.TwoKinkCoreGraph
