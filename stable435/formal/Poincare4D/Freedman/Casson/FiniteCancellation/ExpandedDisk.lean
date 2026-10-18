import Poincare4D.Freedman.Casson.FiniteCancellation.NegativeOuterAnnulus
import DifferentialGeometry.Topology.ClosedCover

/-! An enlarged ACTUAL embedded disk, glued to the whole old disk along
its complete original boundary. The old disk is pointwise unchanged. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CassonDiskExtension
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorCompressionSphere GeneratorFiniteSpanningDisk
open GeneratorWholeCompressionDisk Round7FiniteOuterDiskRead Round7PageChartFromCoordinates

def expandedRadius : ℝ := 33/32
abbrev ExpandedDisk := closedBall (0:Plane) expandedRadius

def pieces (b : Bool) : Set ExpandedDisk :=
  if b then {z | ‖(z:Plane)‖≤1} else {z | 1≤‖(z:Plane)‖}

private def innerCoordinates : C(pieces true,HandleDisk) :=
  ⟨fun p => ⟨p.val,mem_closedBall_zero_iff.mpr p.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

private def outerCoordinates : C(pieces false,NegativeSource) where
  toFun p := (⟨(3/‖(p.val:Plane)‖) • (p.val:Plane),mem_sphere_zero_iff_norm.mpr (by
    have hn : 0<‖(p.val:Plane)‖ := lt_of_lt_of_le zero_lt_one p.property
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg (by norm_num) hn.le),div_mul_cancel₀ _ hn.ne'])⟩,
    ⟨32*(‖(p.val:Plane)‖-1),by
      have hn := mem_closedBall_zero_iff.mp p.val.property
      have hp : 1≤‖(p.val:Plane)‖ := p.property
      norm_num [expandedRadius] at hn
      constructor <;> linarith⟩)
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact (continuous_const.div (continuous_subtype_val.comp continuous_subtype_val).norm
        (fun p => ne_of_gt (lt_of_lt_of_le zero_lt_one p.property))).smul
          (continuous_subtype_val.comp continuous_subtype_val)
    · apply Continuous.subtype_mk
      fun_prop

private def pieceMap (sign : Fin 1→Bool) : ∀ b : Bool, C(pieces b,S3)
  | false => (negativeAnnulus sign).comp outerCoordinates
  | true => (finiteSpanningDisk sign).comp innerCoordinates

private theorem seam_agreement (sign : Fin 1→Bool) (x : ExpandedDisk)
    (hi : x∈pieces true) (ho : x∈pieces false) :
    pieceMap sign true ⟨x,hi⟩=pieceMap sign false ⟨x,ho⟩ := by
  have hn : ‖(x:Plane)‖=1 := le_antisymm hi ho
  have ht : (outerCoordinates ⟨x,ho⟩).2=0 := by
    apply Subtype.ext
    change 32*(‖(x:Plane)‖-1)=0
    rw [hn]
    ring
  have hd : innerCoordinates ⟨x,hi⟩=originalCircleParameter (outerCoordinates ⟨x,ho⟩).1 := by
    apply Subtype.ext
    change (x:Plane)=(1/3:ℝ) • ((3/‖(x:Plane)‖) • (x:Plane))
    rw [hn,smul_smul]
    norm_num
  change finiteSpanningDisk sign (innerCoordinates ⟨x,hi⟩)=negativeAnnulus sign (outerCoordinates ⟨x,ho⟩)
  rw [hd,disk_boundary_eq_outer,
    show outerCoordinates ⟨x,ho⟩=((outerCoordinates ⟨x,ho⟩).1,0) from Prod.ext rfl ht,
    negativeAnnulus_zero]

private theorem compatible (sign : Fin 1→Bool) (b c : Bool) (x : ExpandedDisk)
    (hb : x∈pieces b) (hc : x∈pieces c) :
    pieceMap sign b ⟨x,hb⟩=pieceMap sign c ⟨x,hc⟩ := by
  cases b <;> cases c
  · rfl
  · exact (seam_agreement sign x hc hb).symm
  · exact seam_agreement sign x hb hc
  · rfl

private theorem pieces_cover : ⋃ b, pieces b=univ := by
  apply eq_univ_of_forall
  intro x
  by_cases h : ‖(x:Plane)‖≤1
  · exact mem_iUnion.mpr ⟨true,h⟩
  · exact mem_iUnion.mpr ⟨false,(lt_of_not_ge h).le⟩

private theorem pieces_closed (b : Bool) : IsClosed (pieces b) := by
  cases b
  · exact isClosed_le continuous_const continuous_subtype_val.norm
  · exact isClosed_le continuous_subtype_val.norm continuous_const

def expandedDisk (sign : Fin 1→Bool) : C(ExpandedDisk,S3) :=
  ContinuousMap.liftClosedCover pieces (pieceMap sign) (compatible sign)
    pieces_cover pieces_closed (locallyFinite_of_finite _)

private theorem expandedDisk_inner (sign : Fin 1→Bool) (p : pieces true) :
    expandedDisk sign p.val=finiteSpanningDisk sign (innerCoordinates p) :=
  ContinuousMap.liftClosedCover_coe (i:=true) p

private theorem expandedDisk_outer (sign : Fin 1→Bool) (p : pieces false) :
    expandedDisk sign p.val=negativeAnnulus sign (outerCoordinates p) :=
  ContinuousMap.liftClosedCover_coe (i:=false) p

def oldInclusion (d : HandleDisk) : ExpandedDisk :=
  ⟨d,closedBall_subset_closedBall (by norm_num [expandedRadius]) d.property⟩

/-- The ENTIRE original closed disk, including its edge, is fixed pointwise. -/
theorem expandedDisk_old (sign : Fin 1→Bool) (d : HandleDisk) :
    expandedDisk sign (oldInclusion d)=finiteSpanningDisk sign d :=
  expandedDisk_inner sign ⟨oldInclusion d,mem_closedBall_zero_iff.mp d.property⟩

def annulusBase (p : NegativeSource) : ExpandedDisk :=
  ⟨((1+(p.2:ℝ)/32)/3:ℝ) • (p.1:Plane),by
    rw [mem_closedBall_zero_iff,norm_smul,
      Real.norm_of_nonneg (by have h := p.2.property.1; positivity : (0:ℝ)≤(1+(p.2:ℝ)/32)/3),
      mem_sphere_zero_iff_norm.mp p.1.property]
    have h := p.2.property.2
    norm_num [expandedRadius]
    linarith⟩

private theorem norm_annulusBase (p : NegativeSource) :
    ‖(annulusBase p:Plane)‖=1+(p.2:ℝ)/32 := by
  rw [annulusBase,norm_smul,Real.norm_of_nonneg (by have h := p.2.property.1; positivity : (0:ℝ)≤(1+(p.2:ℝ)/32)/3),
    mem_sphere_zero_iff_norm.mp p.1.property]
  ring

private theorem annulusBase_mem (p : NegativeSource) : annulusBase p∈pieces false := by
  change 1≤‖(annulusBase p:Plane)‖
  rw [norm_annulusBase]
  linarith [p.2.property.1]

private theorem outerCoordinates_annulusBase (p : NegativeSource) :
    outerCoordinates ⟨annulusBase p,annulusBase_mem p⟩=p := by
  apply Prod.ext
  · apply Subtype.ext
    change (3/‖(annulusBase p:Plane)‖) • (((1+(p.2:ℝ)/32)/3) • (p.1:Plane))=(p.1:Plane)
    rw [norm_annulusBase,smul_smul]
    have h : 0<1+(p.2:ℝ)/32 := by linarith [p.2.property.1]
    have he : 3/(1+(p.2:ℝ)/32)*((1+(p.2:ℝ)/32)/3)=1 := by
      have h32 : (32:ℝ)+(p.2:ℝ)≠0 := by linarith [p.2.property.1]
      field_simp [h32]
    rw [he,one_smul]
  · apply Subtype.ext
    change 32*(‖(annulusBase p:Plane)‖-1)=(p.2:ℝ)
    rw [norm_annulusBase]
    ring

private theorem annulusBase_outerCoordinates (p : pieces false) :
    annulusBase (outerCoordinates p)=p.val := by
  apply Subtype.ext
  change ((1+32*(‖(p.val:Plane)‖-1)/32)/3:ℝ) •
    ((3/‖(p.val:Plane)‖) • (p.val:Plane))=(p.val:Plane)
  rw [smul_smul]
  have h : 0<‖(p.val:Plane)‖ := lt_of_lt_of_le zero_lt_one p.property
  have he : ((1+32*(‖(p.val:Plane)‖-1)/32)/3)*(3/‖(p.val:Plane)‖)=1 := by field_simp; ring
  rw [he,one_smul]

/-- Every point of the added WHOLE closed annulus is in the enlarged disk. -/
theorem expandedDisk_annulus (sign : Fin 1→Bool) (p : NegativeSource) :
    expandedDisk sign (annulusBase p)=negativeAnnulus sign p := by
  rw [expandedDisk_outer sign ⟨annulusBase p,annulusBase_mem p⟩,outerCoordinates_annulusBase]

private theorem inner_outer_fibers (sign : Fin 1→Bool) (p : pieces true) (q : pieces false)
    (h : finiteSpanningDisk sign (innerCoordinates p)=negativeAnnulus sign (outerCoordinates q)) :
    p.val=q.val := by
  obtain ⟨ht,hd⟩ := (disk_eq_negativeAnnulus_iff sign (innerCoordinates p) (outerCoordinates q)).mp h
  have hq : (q.val:Plane)=(originalCircleParameter (outerCoordinates q).1:Plane) := by
    calc
      (q.val:Plane)=(annulusBase (outerCoordinates q):Plane) := congrArg Subtype.val (annulusBase_outerCoordinates q).symm
      _ = (originalCircleParameter (outerCoordinates q).1:Plane) := by
        change ((1+((outerCoordinates q).2:ℝ)/32)/3:ℝ) • ((outerCoordinates q).1:Plane)=
          (1/3:ℝ) • ((outerCoordinates q).1:Plane)
        rw [ht]
        norm_num
  apply Subtype.ext
  exact (congrArg Subtype.val hd).trans hq.symm

/-- A closed embedding of the ENTIRE enlarged source into the SAME S3. -/
theorem isClosedEmbedding_expandedDisk (sign : Fin 1→Bool) : IsClosedEmbedding (expandedDisk sign) := by
  apply (expandedDisk sign).continuous.isClosedEmbedding
  intro x y h
  by_cases hx : ‖(x:Plane)‖≤1 <;> by_cases hy : ‖(y:Plane)‖≤1
  · rw [expandedDisk_inner sign ⟨x,hx⟩,expandedDisk_inner sign ⟨y,hy⟩] at h
    exact Subtype.ext (congrArg (fun q : HandleDisk => (q:Plane)) ((isClosedEmbedding_finiteSpanningDisk sign).injective h))
  · have hy' : y∈pieces false := (lt_of_not_ge hy).le
    rw [expandedDisk_inner sign ⟨x,hx⟩,expandedDisk_outer sign ⟨y,hy'⟩] at h
    exact inner_outer_fibers sign ⟨x,hx⟩ ⟨y,hy'⟩ h
  · have hx' : x∈pieces false := (lt_of_not_ge hx).le
    rw [expandedDisk_outer sign ⟨x,hx'⟩,expandedDisk_inner sign ⟨y,hy⟩] at h
    exact (inner_outer_fibers sign ⟨y,hy⟩ ⟨x,hx'⟩ h.symm).symm
  · have hx' : x∈pieces false := (lt_of_not_ge hx).le
    have hy' : y∈pieces false := (lt_of_not_ge hy).le
    rw [expandedDisk_outer sign ⟨x,hx'⟩,expandedDisk_outer sign ⟨y,hy'⟩] at h
    have he := (isClosedEmbedding_negativeAnnulus sign).injective h
    exact (annulusBase_outerCoordinates ⟨x,hx'⟩).symm.trans
      ((congrArg annulusBase he).trans (annulusBase_outerCoordinates ⟨y,hy'⟩))

/-- Exact whole image, not just containment of the added annulus. -/
theorem range_expandedDisk (sign : Fin 1→Bool) :
    range (expandedDisk sign)=range (finiteSpanningDisk sign)∪range (negativeAnnulus sign) := by
  ext x
  constructor
  · rintro ⟨d,rfl⟩
    by_cases hd : ‖(d:Plane)‖≤1
    · exact Or.inl ⟨innerCoordinates ⟨d,hd⟩,(expandedDisk_inner sign ⟨d,hd⟩).symm⟩
    · exact Or.inr ⟨outerCoordinates ⟨d,(lt_of_not_ge hd).le⟩,
        (expandedDisk_outer sign ⟨d,(lt_of_not_ge hd).le⟩).symm⟩
  · rintro (⟨d,rfl⟩|⟨p,rfl⟩)
    · exact ⟨oldInclusion d,expandedDisk_old sign d⟩
    · exact ⟨annulusBase p,expandedDisk_annulus sign p⟩

/-- The original entire base disk lies STRICTLY inside the enlarged base. -/
theorem old_base_inside (d : HandleDisk) : ‖(oldInclusion d:Plane)‖<expandedRadius := by
  have h := mem_closedBall_zero_iff.mp d.property
  norm_num [oldInclusion,expandedRadius] at *
  linarith

end Poincare4D.CassonDiskExtension
