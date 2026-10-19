import HalfSpaceProduct
import Poincare4D.GlobalPlumbingInteriorAtlas
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Actual interior-to-half-space model change, followed by the existing
actual interior charts. No charted-space structure on the whole compact
plumbing quotient is an input or a conclusion of this module. -/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.InteriorHalfSpace

open Set Topology
open HalfSpaceCollar

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The genuine linear splitting into coordinate zero and the three
remaining coordinates. The inverse is literal `Fin.cons`. -/
def euclideanProduct : E4 ≃L[ℝ] ℝ × E3 where
  toFun x := (x 0,WithLp.toLp 2 (Fin.tail x))
  invFun p := WithLp.toLp 2 (Fin.cons p.1 p.2)
  left_inv x := by
    ext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl
  right_inv p := by
    apply Prod.ext
    · rfl
    · ext j
      rfl
  map_add' _ _ := by
    apply Prod.ext
    · rfl
    · ext j
      rfl
  map_smul' _ _ := by
    apply Prod.ext
    · rfl
    · ext j
      rfl
  continuous_toFun := by
    apply Continuous.prodMk
    · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
    · apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      exact continuous_pi fun k => (EuclideanSpace.proj (𝕜 := ℝ) k.succ).continuous
  continuous_invFun := by
    apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact continuous_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd

@[simp] theorem euclideanProduct_normal (x : E4) : (euclideanProduct x).1 = x 0 := rfl

@[simp] theorem euclideanProduct_tangent (x : E4) (j : Fin 3) :
    (euclideanProduct x).2 j = x j.succ := rfl

def positiveLine : Set H1 := {q | 0 < q.val 0}

theorem isOpen_positiveLine : IsOpen positiveLine :=
  isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
    continuous_subtype_val)

/-- Exponential into the strictly positive half-line, with its actual log inverse. -/
def positiveLineHomeomorph : ℝ ≃ₜ positiveLine where
  toFun x := ⟨⟨WithLp.toLp 2 (fun _ : Fin 1 => Real.exp x),by
    change 0 ≤ Real.exp x; exact (Real.exp_pos x).le⟩,Real.exp_pos x⟩
  invFun q := Real.log (q.val.val 0)
  left_inv x := Real.log_exp x
  right_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    ext j
    fin_cases j
    exact Real.exp_log q.property
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    exact continuous_pi fun _ => Real.continuous_exp
  continuous_invFun :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).log (fun q => q.property.ne')

def positiveHalfLine (x : ℝ) : H1 := (positiveLineHomeomorph x).val

@[simp] theorem positiveHalfLine_coordinate (x : ℝ) :
    (positiveHalfLine x).val 0 = Real.exp x := rfl

@[simp] theorem positiveLineHomeomorph_symm (q : positiveLine) :
    positiveLineHomeomorph.symm q = Real.log (q.val.val 0) := rfl

theorem isOpenEmbedding_positiveHalfLine : IsOpenEmbedding positiveHalfLine :=
  isOpen_positiveLine.isOpenEmbedding_subtypeVal.comp positiveLineHomeomorph.isOpenEmbedding

theorem range_positiveHalfLine : range positiveHalfLine = positiveLine := by
  change range ((Subtype.val : positiveLine → H1) ∘ positiveLineHomeomorph) = _
  rw [range_comp,positiveLineHomeomorph.range_coe,image_univ,Subtype.range_coe]

/-- A fully defined Euclidean-to-half-space open embedding whose image is
the entire strict interior of the standard half-space. -/
def modelEmbedding : E4 → H4 :=
  halfProduct ∘ Prod.map positiveHalfLine id ∘ euclideanProduct

theorem isOpenEmbedding_modelEmbedding : IsOpenEmbedding modelEmbedding :=
  halfProduct.isOpenEmbedding.comp
    ((isOpenEmbedding_positiveHalfLine.prodMap (Homeomorph.refl E3).isOpenEmbedding).comp
      euclideanProduct.toHomeomorph.isOpenEmbedding)

@[simp] theorem modelEmbedding_normal (x : E4) :
    (modelEmbedding x).val 0 = Real.exp (x 0) := rfl

@[simp] theorem modelEmbedding_tangent (x : E4) (j : Fin 3) :
    (modelEmbedding x).val j.succ = x j.succ := rfl

theorem modelEmbedding_normal_pos (x : E4) : 0 < (modelEmbedding x).val 0 := Real.exp_pos _

def positiveHalfSpace : Set H4 := {q | 0 < q.val 0}

theorem range_modelEmbedding : range modelEmbedding = positiveHalfSpace := by
  ext q
  constructor
  · rintro ⟨x,rfl⟩
    exact modelEmbedding_normal_pos x
  · intro hq
    let p : positiveLine := ⟨(halfProduct.symm q).1,hq⟩
    refine ⟨euclideanProduct.symm
      (positiveLineHomeomorph.symm p,(halfProduct.symm q).2),?_⟩
    change halfProduct (Prod.map positiveHalfLine id
      (euclideanProduct (euclideanProduct.symm _))) = q
    rw [ContinuousLinearEquiv.apply_symm_apply]
    have he : positiveHalfLine (positiveLineHomeomorph.symm p) = (halfProduct.symm q).1 :=
      congrArg Subtype.val (positiveLineHomeomorph.apply_symm_apply p)
    change halfProduct (positiveHalfLine (positiveLineHomeomorph.symm p),
      (halfProduct.symm q).2) = q
    rw [he,Homeomorph.apply_symm_apply]

def modelChart : OpenPartialHomeomorph E4 H4 :=
  isOpenEmbedding_modelEmbedding.toOpenPartialHomeomorph modelEmbedding

@[simp] theorem modelChart_source : modelChart.source = univ :=
  isOpenEmbedding_modelEmbedding.toOpenPartialHomeomorph_source modelEmbedding

@[simp] theorem modelChart_apply (x : E4) : modelChart x = modelEmbedding x := rfl

theorem modelChart_target : modelChart.target = positiveHalfSpace := by
  rw [modelChart,IsOpenEmbedding.toOpenPartialHomeomorph_target,range_modelEmbedding]

def convertChart {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X E4) :
    OpenPartialHomeomorph X H4 := e.trans modelChart

@[simp] theorem convertChart_source {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X E4) : (convertChart e).source = e.source := by
  simp [convertChart]

@[simp] theorem convertChart_apply {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X E4) (x : X) :
    convertChart e x = modelEmbedding (e x) := rfl

theorem convertChart_normal_pos {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X E4) (x : X) : 0 < (convertChart e x).val 0 :=
  modelEmbedding_normal_pos _

open GlobalSelfPlumbing GlobalPlumbingInterior

/-- Each of the actual existing interior charts, converted and lifted
through the proved open interior inclusion into the original compact quotient. -/
def ambientChart (negative : Bool) (i : GlobalPlumbingInteriorAtlas.ChartIndex) :
    OpenPartialHomeomorph (Space negative) H4 :=
  (convertChart (GlobalPlumbingInteriorAtlas.atlasChart negative i)).lift_openEmbedding
    (isOpenEmbedding_interiorInclusion negative)

theorem ambientChart_source (negative : Bool) (i : GlobalPlumbingInteriorAtlas.ChartIndex) :
    (ambientChart negative i).source = range (GlobalPlumbingInteriorAtlas.chartMap negative i) := by
  rw [ambientChart,OpenPartialHomeomorph.lift_openEmbedding_source,convertChart_source,
    GlobalPlumbingInteriorAtlas.atlasChart_source,← range_comp]
  rfl

theorem ambientChart_source_subset (negative : Bool) (i : GlobalPlumbingInteriorAtlas.ChartIndex) :
    (ambientChart negative i).source ⊆ interiorSet negative := by
  rw [ambientChart_source]
  rintro _ ⟨p,rfl⟩
  exact GlobalPlumbingInteriorAtlas.chartMap_mem_interior negative i p

theorem ambientChart_apply (negative : Bool) (i : GlobalPlumbingInteriorAtlas.ChartIndex)
    (p : InteriorSpace negative) :
    ambientChart negative i p.val =
      modelEmbedding (GlobalPlumbingInteriorAtlas.atlasChart negative i p) :=
  OpenPartialHomeomorph.lift_openEmbedding_apply _ _

theorem ambientChart_normal_pos (negative : Bool) (i : GlobalPlumbingInteriorAtlas.ChartIndex)
    (x : Space negative) (hx : x ∈ (ambientChart negative i).source) :
    0 < (ambientChart negative i x).val 0 := by
  let p : InteriorSpace negative := ⟨x,ambientChart_source_subset negative i hx⟩
  rw [show x = p.val from rfl,ambientChart_apply]
  exact modelEmbedding_normal_pos _

theorem exists_ambientChart (negative : Bool) (x : Space negative) (hx : x ∈ interiorSet negative) :
    ∃ i : GlobalPlumbingInteriorAtlas.ChartIndex,x ∈ (ambientChart negative i).source := by
  obtain ⟨i,hi⟩ := GlobalPlumbingInteriorAtlas.exists_atlasChart negative ⟨x,hx⟩
  refine ⟨i,?_⟩
  rw [ambientChart,OpenPartialHomeomorph.lift_openEmbedding_source,convertChart_source]
  exact ⟨⟨x,hx⟩,hi,rfl⟩

/-- Exact actual coverage, without an ambient charted-space assumption. -/
theorem iUnion_ambientChart_source (negative : Bool) :
    (⋃ i : GlobalPlumbingInteriorAtlas.ChartIndex,(ambientChart negative i).source) =
      interiorSet negative := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ambientChart_source_subset negative i hi
  · intro hx
    exact mem_iUnion.mpr (exists_ambientChart negative x hx)

end Poincare4D.InteriorHalfSpace

#print axioms Poincare4D.InteriorHalfSpace.E4
#print axioms Poincare4D.InteriorHalfSpace.euclideanProduct
#print axioms Poincare4D.InteriorHalfSpace.euclideanProduct_normal
#print axioms Poincare4D.InteriorHalfSpace.euclideanProduct_tangent
#print axioms Poincare4D.InteriorHalfSpace.positiveLine
#print axioms Poincare4D.InteriorHalfSpace.isOpen_positiveLine
#print axioms Poincare4D.InteriorHalfSpace.positiveLineHomeomorph
#print axioms Poincare4D.InteriorHalfSpace.positiveHalfLine
#print axioms Poincare4D.InteriorHalfSpace.positiveHalfLine_coordinate
#print axioms Poincare4D.InteriorHalfSpace.positiveLineHomeomorph_symm
#print axioms Poincare4D.InteriorHalfSpace.isOpenEmbedding_positiveHalfLine
#print axioms Poincare4D.InteriorHalfSpace.range_positiveHalfLine
#print axioms Poincare4D.InteriorHalfSpace.modelEmbedding
#print axioms Poincare4D.InteriorHalfSpace.isOpenEmbedding_modelEmbedding
#print axioms Poincare4D.InteriorHalfSpace.modelEmbedding_normal
#print axioms Poincare4D.InteriorHalfSpace.modelEmbedding_tangent
#print axioms Poincare4D.InteriorHalfSpace.modelEmbedding_normal_pos
#print axioms Poincare4D.InteriorHalfSpace.positiveHalfSpace
#print axioms Poincare4D.InteriorHalfSpace.range_modelEmbedding
#print axioms Poincare4D.InteriorHalfSpace.modelChart
#print axioms Poincare4D.InteriorHalfSpace.modelChart_source
#print axioms Poincare4D.InteriorHalfSpace.modelChart_apply
#print axioms Poincare4D.InteriorHalfSpace.modelChart_target
#print axioms Poincare4D.InteriorHalfSpace.convertChart
#print axioms Poincare4D.InteriorHalfSpace.convertChart_source
#print axioms Poincare4D.InteriorHalfSpace.convertChart_apply
#print axioms Poincare4D.InteriorHalfSpace.convertChart_normal_pos
#print axioms Poincare4D.InteriorHalfSpace.ambientChart
#print axioms Poincare4D.InteriorHalfSpace.ambientChart_source
#print axioms Poincare4D.InteriorHalfSpace.ambientChart_source_subset
#print axioms Poincare4D.InteriorHalfSpace.ambientChart_apply
#print axioms Poincare4D.InteriorHalfSpace.ambientChart_normal_pos
#print axioms Poincare4D.InteriorHalfSpace.exists_ambientChart
#print axioms Poincare4D.InteriorHalfSpace.iUnion_ambientChart_source
