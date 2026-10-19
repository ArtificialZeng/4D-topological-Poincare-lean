import Poincare4D.FiniteKinkCoreFibers
import Mathlib.Topology.CompactOpen
import DifferentialGeometry.Topology.Homotopy.DeformationRetract

/-! For every finite count, the actual disk image strongly retracts onto
its real diameter image. Real projection fixes every actual center, so the
proved exact finite-pair fibers permit descent, including the zero-kink case. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkCoreGraph
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open FiniteKinkCore
open GlobalSelfPlumbing (Plane)
variable {n:ℕ}

abbrev AxisInterval (n:ℕ) := Icc (-FiniteKinkPorts.outerRadius n) (FiniteKinkPorts.outerRadius n)

def axisInclusion (n:ℕ) : C(AxisInterval n,SourceDisk n) :=
  ⟨fun s=>⟨((s:ℝ):Plane),mem_closedBall_zero_iff.mpr (by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact abs_le.mpr s.2)⟩,by fun_prop⟩

def parameter (n:ℕ) : C(SourceDisk n,AxisInterval n) :=
  ⟨fun x=>⟨(x:Plane).re,abs_le.mp
      ((Complex.abs_re_le_norm (x:Plane)).trans (mem_closedBall_zero_iff.mp x.2))⟩,
    (Complex.continuous_re.comp continuous_subtype_val).subtype_mk _⟩

def sourceProjection (n:ℕ) : C(SourceDisk n,SourceDisk n) := (axisInclusion n).comp (parameter n)

theorem sourceProjection_axis (s : AxisInterval n) :
    sourceProjection n (axisInclusion n s)=axisInclusion n s := rfl

theorem sourceProjection_center (a : FiniteKinkPorts.Label n) :
    sourceProjection n (sourceCenter a)=sourceCenter a := by
  apply Subtype.ext
  rfl

def sourceHomotopy (n:ℕ) (p : I×SourceDisk n) : SourceDisk n :=
  ⟨AffineMap.lineMap p.2.val (sourceProjection n p.2).val (p.1:ℝ),
    (convex_closedBall (0:Plane) (FiniteKinkPorts.outerRadius n)).lineMap_mem
      p.2.2 (sourceProjection n p.2).2 p.1.2⟩

theorem continuous_sourceHomotopy (n:ℕ) : Continuous (sourceHomotopy n) := by
  apply Continuous.subtype_mk
  simp only [AffineMap.lineMap_apply_module]
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp ((sourceProjection n).continuous.comp continuous_snd)))

theorem sourceHomotopy_zero (x : SourceDisk n) : sourceHomotopy n (0,x)=x := by
  apply Subtype.ext
  exact AffineMap.lineMap_apply_zero _ _

theorem sourceHomotopy_one (x : SourceDisk n) : sourceHomotopy n (1,x)=sourceProjection n x := by
  apply Subtype.ext
  exact AffineMap.lineMap_apply_one _ _

theorem sourceHomotopy_axis (t : I) (s : AxisInterval n) :
    sourceHomotopy n (t,axisInclusion n s)=axisInclusion n s := by
  apply Subtype.ext
  change AffineMap.lineMap (axisInclusion n s).val
    (sourceProjection n (axisInclusion n s)).val (t:ℝ)=(axisInclusion n s).val
  rw [sourceProjection_axis,AffineMap.lineMap_same]
  rfl

theorem sourceHomotopy_center (t : I) (a : FiniteKinkPorts.Label n) :
    sourceHomotopy n (t,sourceCenter a)=sourceCenter a := by
  apply Subtype.ext
  change AffineMap.lineMap (sourceCenter a).val
    (sourceProjection n (sourceCenter a)).val (t:ℝ)=(sourceCenter a).val
  rw [sourceProjection_center,AffineMap.lineMap_same]
  rfl

abbrev CoreImage (sign : Fin n→Bool) := range (coreDisk sign)

instance instCompactSpaceCoreImage (sign : Fin n→Bool) : CompactSpace (CoreImage sign) :=
  isCompact_iff_compactSpace.mp (isCompact_range (coreDisk sign).continuous)

def coreImageMap (sign : Fin n→Bool) : C(SourceDisk n,CoreImage sign) :=
  ⟨fun x=>⟨coreDisk sign x,⟨x,rfl⟩⟩,(coreDisk sign).continuous.subtype_mk _⟩

theorem coreImageMap_surjective (sign : Fin n→Bool) : Function.Surjective (coreImageMap sign) := by
  rintro ⟨y,x,rfl⟩
  exact ⟨x,rfl⟩

theorem isQuotientMap_coreImageMap (sign : Fin n→Bool) : IsQuotientMap (coreImageMap sign) :=
  .of_surjective_continuous (coreImageMap_surjective sign) (coreImageMap sign).continuous

theorem sourceHomotopy_preserves_fibers (sign : Fin n→Bool) (t : I) (x y : SourceDisk n)
    (h : coreDisk sign x=coreDisk sign y) :
    coreDisk sign (sourceHomotopy n (t,x))=coreDisk sign (sourceHomotopy n (t,y)) := by
  rcases (core_eq_iff sign x y).mp h with rfl|⟨k,s,rfl,rfl⟩
  · rfl
  · rw [sourceHomotopy_center,sourceHomotopy_center]
    exact (core_eq_iff sign _ _).mpr (Or.inr ⟨k,s,rfl,rfl⟩)

private def representative (sign : Fin n→Bool) (y : CoreImage sign) : SourceDisk n :=
  (coreImageMap_surjective sign y).choose

private theorem representative_spec (sign : Fin n→Bool) (y : CoreImage sign) :
    coreImageMap sign (representative sign y)=y :=
  (coreImageMap_surjective sign y).choose_spec

/-- Actual descent of the real-projection homotopy along the proved fibers. -/
def homotopyFun (sign : Fin n→Bool) (p : I×CoreImage sign) : CoreImage sign :=
  coreImageMap sign (sourceHomotopy n (p.1,representative sign p.2))

theorem homotopyFun_coreImageMap (sign : Fin n→Bool) (t : I) (x : SourceDisk n) :
    homotopyFun sign (t,coreImageMap sign x)=coreImageMap sign (sourceHomotopy n (t,x)) := by
  apply Subtype.ext
  exact sourceHomotopy_preserves_fibers sign t _ x
    (congrArg Subtype.val (representative_spec sign (coreImageMap sign x)))

theorem continuous_homotopyFun (sign : Fin n→Bool) : Continuous (homotopyFun sign) := by
  apply (isQuotientMap_coreImageMap sign).continuous_lift_prod_right
  have he : (fun p : I×SourceDisk n=>homotopyFun sign (p.1,coreImageMap sign p.2))=
      coreImageMap sign ∘ sourceHomotopy n := funext fun p=>homotopyFun_coreImageMap sign p.1 p.2
  rw [he]
  exact (coreImageMap sign).continuous.comp (continuous_sourceHomotopy n)

theorem homotopyFun_zero (sign : Fin n→Bool) (y : CoreImage sign) : homotopyFun sign (0,y)=y := by
  obtain ⟨x,rfl⟩ := coreImageMap_surjective sign y
  rw [homotopyFun_coreImageMap,sourceHomotopy_zero]

def graphMap (sign : Fin n→Bool) : C(AxisInterval n,CoreImage sign) :=
  (coreImageMap sign).comp (axisInclusion n)

def graphSet (sign : Fin n→Bool) : Set (CoreImage sign) := range (graphMap sign)

theorem homotopyFun_one_mem_graph (sign : Fin n→Bool) (y : CoreImage sign) :
    homotopyFun sign (1,y)∈graphSet sign := by
  change coreImageMap sign (sourceHomotopy n (1,representative sign y))∈range (graphMap sign)
  rw [sourceHomotopy_one]
  exact ⟨parameter n (representative sign y),rfl⟩

theorem homotopyFun_fixed (sign : Fin n→Bool) (t : I) (y : CoreImage sign)
    (hy : y∈graphSet sign) : homotopyFun sign (t,y)=y := by
  obtain ⟨a,rfl⟩ := hy
  change homotopyFun sign (t,coreImageMap sign (axisInclusion n a))=coreImageMap sign (axisInclusion n a)
  rw [homotopyFun_coreImageMap,sourceHomotopy_axis]

/-- A genuine strong deformation retract, including n=0; the whole real
diameter is fixed. Its outer tails are retained in this graph model. -/
def strongDeformationRetractGraph (sign : Fin n→Bool) :
    DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract (graphSet sign) where
  retraction := ⟨fun y=>⟨homotopyFun sign (1,y),homotopyFun_one_mem_graph sign y⟩,
    ((continuous_homotopyFun sign).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  homotopy := {
    toHomotopy := {
      toFun:=homotopyFun sign
      continuous_toFun:=continuous_homotopyFun sign
      map_zero_left:=homotopyFun_zero sign
      map_one_left:=fun _=>rfl
    }
    prop':=homotopyFun_fixed sign
  }

def homotopyEquivGraph (sign : Fin n→Bool) : CoreImage sign≃ₕgraphSet sign :=
  (strongDeformationRetractGraph sign).toHomotopyEquiv

theorem homotopyEquivGraph_inverse_apply (sign : Fin n→Bool) (y : graphSet sign) :
    (homotopyEquivGraph sign).invFun y=y.val := rfl

end Poincare4D.FiniteKinkCoreGraph
