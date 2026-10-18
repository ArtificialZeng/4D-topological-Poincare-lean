import Poincare4D.Freedman.Casson.FiniteCancellation.FiniteCapSeamConsumer
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! Immediate consumer: actual local flatness of the OLD spanning disk at
both whole caps and their entire seams. Invariance of domain upgrades the
constructed product's interior to a genuine OPEN ambient S3 chart. The
remaining outside and Hopf-band regions are not claimed to be charted here. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.Round6AmbientCapCharts
open Set Metric Topology
open scoped Manifold
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorCompressionSphere GeneratorFiniteSpanningDisk
open Round6ActualCapNeighborhood Round6CapProductAcrossSeams Round6FiniteCapSeamConsumer

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev S3 := sphere (0:StandardKirbyReference.E4) 1

private def coordinates : E3 ≃ₜ Plane×ℝ where
  toFun y := (⟨y 0,y 1⟩,y 2)
  invFun p := WithLp.toLp 2 ![p.1.re,p.1.im,p.2]
  left_inv y := by ext i; fin_cases i <;> rfl
  right_inv p := rfl
  continuous_toFun := by
    have h : Continuous (fun y : E3=>((y 0:Plane)+Complex.I*(y 1:Plane),y 2)) := by fun_prop
    convert h using 1
    funext y
    refine Prod.ext ?_ ?_
    · apply Complex.ext <;> simp
    · rfl
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 (fun _:Fin 3=>ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop

def chartDomain (r : ℝ) : Set E3 :=
  {y | ‖(coordinates y).1‖<2 ∧ -r/2<(coordinates y).2 ∧ (coordinates y).2<r/2}

private theorem isOpen_chartDomain (r : ℝ) : IsOpen (chartDomain r) :=
  (isOpen_lt (continuous_fst.comp coordinates.continuous).norm continuous_const).inter
    ((isOpen_lt continuous_const (continuous_snd.comp coordinates.continuous)).inter
      (isOpen_lt (continuous_snd.comp coordinates.continuous) continuous_const))

private theorem chartDomain_nonempty {r : ℝ} (hr0 : 0<r) : Nonempty (chartDomain r) := by
  refine ⟨⟨coordinates.symm (0,0),?_⟩⟩
  change ‖(coordinates (coordinates.symm (0,0))).1‖<2 ∧
    -r/2<(coordinates (coordinates.symm (0,0))).2 ∧ (coordinates (coordinates.symm (0,0))).2<r/2
  rw [Homeomorph.apply_symm_apply]
  simp only [norm_zero]
  constructor
  · norm_num
  · constructor <;> linarith

def chartParameter {r : ℝ} (b : Bool) : C(chartDomain r,ProductSource r) where
  toFun y := (b,⟨(coordinates y.val).1,mem_closedBall_zero_iff.mpr y.property.1.le⟩,
    ⟨(coordinates y.val).2,y.property.2.1.le,y.property.2.2.le⟩)
  continuous_toFun := continuous_const.prodMk
    (((continuous_fst.comp (coordinates.continuous.comp continuous_subtype_val)).subtype_mk _).prodMk
      ((continuous_snd.comp (coordinates.continuous.comp continuous_subtype_val)).subtype_mk _))

private theorem isEmbedding_chartParameter {r : ℝ} (b : Bool) : IsEmbedding (chartParameter (r:=r) b) := by
  let forget : ProductSource r→Plane×ℝ := fun p=>((p.2.1:Plane),(p.2.2:ℝ))
  have hf : Continuous forget :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  apply IsEmbedding.of_comp (chartParameter b).continuous hf
  exact coordinates.isEmbedding.comp IsEmbedding.subtypeVal

/-- The actual open part of our cap/seam product, for one of its two disks. -/
def chartMap (sign : Fin 1→Bool) (b : Bool) : C(chartDomain (radius sign),S3) :=
  (finiteSphereProduct sign).comp (chartParameter b)

private theorem isEmbedding_chartMap (sign : Fin 1→Bool) (b : Bool) : IsEmbedding (chartMap sign b) :=
  (isClosedEmbedding_finiteSphereProduct sign).isEmbedding.comp (isEmbedding_chartParameter b)

private theorem isOpenEmbedding_chartMap (sign : Fin 1→Bool) (b : Bool) : IsOpenEmbedding (chartMap sign b) :=
  ⟨isEmbedding_chartMap sign b,
    isOpen_range_of_isOpen_of_continuous_injective (𝓡 3) (isOpen_chartDomain (radius sign))
      (chartMap sign b) (chartMap sign b).continuous (isEmbedding_chartMap sign b).injective⟩

/-- A genuine AMBIENT open S3-to-R3 chart across the actual cap/parent seam.
The construction is derived from the actual product, not a chart hypothesis. -/
def capChart (sign : Fin 1→Bool) (b : Bool) : OpenPartialHomeomorph S3 E3 := by
  letI : Nonempty (chartDomain (radius sign)) :=
    chartDomain_nonempty (smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos sign))
  exact ((isOpenEmbedding_chartMap sign b).toOpenPartialHomeomorph (chartMap sign b)).symm.trans
    ((isOpen_chartDomain (radius sign)).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)

theorem capChart_source (sign : Fin 1→Bool) (b : Bool) :
    (capChart sign b).source=range (chartMap sign b) := by
  simp [capChart]

theorem capChart_chartMap (sign : Fin 1→Bool) (b : Bool) (y : chartDomain (radius sign)) :
    capChart sign b (chartMap sign b y)=y.val := by
  let _ : Nonempty (chartDomain (radius sign)) :=
    chartDomain_nonempty (smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos sign))
  change (((isOpenEmbedding_chartMap sign b).toOpenPartialHomeomorph
    (chartMap sign b)).symm (chartMap sign b y)).val = y.val
  exact congrArg Subtype.val ((isOpenEmbedding_chartMap sign b).toOpenPartialHomeomorph_left_inv (chartMap sign b))

/-- Exact local flatness equation for the ENTIRE old spanning disk.
Every old-disk point in this OPEN chart is on the coordinate plane y2=0,
and every point of that plane in the chart lies on the old disk. -/
theorem capChart_disk_iff (sign : Fin 1→Bool) (b : Bool) (x : S3)
    (hx : x∈(capChart sign b).source) :
    x∈range (finiteSpanningDisk sign) ↔ capChart sign b x 2=0 := by
  rw [capChart_source] at hx
  obtain ⟨y,rfl⟩ := hx
  rw [capChart_chartMap]
  exact finiteSphereProduct_mem_spanningDisk_iff sign (chartParameter b y)

/-- All |x|<2 points of the middle disk lie in the ambient chart. In
particular this covers the WHOLE old unit cap and its entire seam |x|=1. -/
theorem capChart_contains_middle (sign : Fin 1→Bool) (b : Bool) (x : closedBall (0:Plane) 2)
    (hx : ‖(x:Plane)‖<2) :
    finiteSphereProduct sign (b,x,⟨0,by
      have h := smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos sign)
      constructor <;> linarith⟩)∈(capChart sign b).source := by
  rw [capChart_source]
  let y : E3 := coordinates.symm ((x:Plane),0)
  have hy : y∈chartDomain (radius sign) := by
    change ‖(coordinates (coordinates.symm ((x:Plane),0))).1‖<2 ∧
      -(radius sign)/2<(coordinates (coordinates.symm ((x:Plane),0))).2 ∧
      (coordinates (coordinates.symm ((x:Plane),0))).2<(radius sign)/2
    rw [Homeomorph.apply_symm_apply]
    have hr0 := smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos sign)
    exact ⟨hx,by constructor <;> linarith⟩
  refine ⟨⟨y,hy⟩,?_⟩
  apply congrArg (finiteSphereProduct sign)
  apply Prod.ext rfl
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst (coordinates.apply_symm_apply ((x:Plane),0))
  · apply Subtype.ext
    exact congrArg Prod.snd (coordinates.apply_symm_apply ((x:Plane),0))

/-! Immediate consumer: show that the ambient chart actually covers the
old compression's two ENTIRE original caps, including every seam point. -/
def originalCapParameter (sign : Fin 1→Bool) (p : GeneratorCompression.CapSource) : HandleDisk :=
  finiteCompressionHomeomorph sign
    (adjunctionCell GeneratorCompression.capAttach
      (GeneratorCompression.keptAttach (sign 0)
        ((smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos sign)).trans
          (ExplicitFiniteGeneratorTubes.radius_lt sign 0))
        (smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos sign))
        (smallRadius_lt_ribbon (FiniteSingleCancellation.tubeRadius_pos sign)).le) p)

private theorem originalCap_value (sign : Fin 1→Bool) (p : GeneratorCompression.CapSource) :
    finiteSpanningDisk sign (originalCapParameter sign p)=
      finiteSphereProduct sign (innerCover (p.1,p.2,⟨0,by
        have h := smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos sign)
        constructor <;> linarith⟩)) := by
  change finiteSphereCompression sign ((finiteCompressionHomeomorph sign).symm
    (finiteCompressionHomeomorph sign _))=_
  rw [Homeomorph.symm_apply_apply]
  apply Subtype.ext
  change _=(GeneratorCompressionSphere.cancellationBall (sign 0) _ _
    (seamProduct (sign 0) _ _ _
      (cover (Sum.inl (p.1,p.2,⟨0,by
        have h := smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos sign)
        constructor <;> linarith⟩)))):StandardKirbyReference.E4)
  rw [seamProduct_pieces]
  change (GeneratorCompressionSphere.cancellationBall (sign 0) _ _
    (GeneratorCompression.capMap (sign 0) _ _ p):StandardKirbyReference.E4)=
    (GeneratorCompressionSphere.cancellationBall (sign 0) _ _
      (capProduct (sign 0) _ _ (p.1,p.2,⟨0,by
        have h := smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos sign)
        constructor <;> linarith⟩)):StandardKirbyReference.E4)
  rw [capProduct_middle]

/-- The chart covers every original child-cap point of the OLD actual
spanning disk. HandleDisk is CLOSED, so all attaching-circle edge points
are included; no interior-cap substitution is used. -/
theorem capChart_contains_originalCap (sign : Fin 1→Bool) (p : GeneratorCompression.CapSource) :
    finiteSpanningDisk sign (originalCapParameter sign p)∈(capChart sign p.1).source := by
  rw [originalCap_value]
  apply capChart_contains_middle sign p.1
    (⟨p.2,mem_closedBall_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp p.2.property).trans (by norm_num : (1:ℝ)≤2))⟩ : closedBall (0:Plane) 2)
  exact (mem_closedBall_zero_iff.mp p.2.property).trans_lt (by norm_num)

/-- Actual local flatness on both complete original caps, with ambient
chart existence and the exact whole-disk plane equation together. -/
theorem originalCap_local_flat (sign : Fin 1→Bool) (p : GeneratorCompression.CapSource) :
    ∃e : OpenPartialHomeomorph S3 E3,
      finiteSpanningDisk sign (originalCapParameter sign p)∈e.source ∧
      (∀x∈e.source,x∈range (finiteSpanningDisk sign) ↔ e x 2=0) :=
  ⟨capChart sign p.1,capChart_contains_originalCap sign p,capChart_disk_iff sign p.1⟩

end Poincare4D.Round6AmbientCapCharts
