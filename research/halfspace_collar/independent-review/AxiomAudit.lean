import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ChartedSpace

/-! Explicit half-space product coordinates and the actual half-open collar
parameter. These are model and collar-product constructions, not an atlas
assertion for any whole plumbing quotient. -/

noncomputable section

namespace Poincare4D.HalfSpaceCollar

open Set Topology

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev H1 := EuclideanHalfSpace 1
abbrev H4 := EuclideanHalfSpace 4
abbrev Time := Ico (0 : ℝ) 1

/-- The normal coordinate is coordinate zero, followed by the three
unchanged tangential coordinates. -/
def halfProduct : H1 × E3 ≃ₜ H4 where
  toFun p := ⟨WithLp.toLp 2 (Fin.cons (p.1.val 0) p.2), by
    simpa using p.1.property⟩
  invFun q := (⟨WithLp.toLp 2 (fun _ : Fin 1 => q.val 0), by
    simpa using q.property⟩, WithLp.toLp 2 (Fin.tail q.val))
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      ext j
      fin_cases j
      rfl
    · ext j
      rfl
  right_inv q := by
    apply Subtype.ext
    ext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
        (continuous_subtype_val.comp continuous_fst)
    · exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      apply (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
      exact continuous_pi fun _ => (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
        continuous_subtype_val
    · apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      exact continuous_pi fun k => (EuclideanSpace.proj (𝕜 := ℝ) k.succ).continuous.comp
        continuous_subtype_val

@[simp] theorem halfProduct_zero (p : H1 × E3) :
    (halfProduct p).val 0 = p.1.val 0 := rfl

@[simp] theorem halfProduct_succ (p : H1 × E3) (j : Fin 3) :
    (halfProduct p).val j.succ = p.2 j := rfl

@[simp] theorem halfProduct_symm_normal (q : H4) :
    (halfProduct.symm q).1.val 0 = q.val 0 := rfl

@[simp] theorem halfProduct_symm_tangent (q : H4) (j : Fin 3) :
    (halfProduct.symm q).2 j = q.val j.succ := rfl

/-- The real collar time occupies the actual open strip of the half-line. -/
def timeImage : Set H1 := {q | q.val 0 < 1}

theorem isOpen_timeImage : IsOpen timeImage :=
  isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
    continuous_subtype_val) continuous_const

def timeHomeomorph : Time ≃ₜ timeImage where
  toFun t := ⟨⟨WithLp.toLp 2 (fun _ : Fin 1 => t.val), by simpa using t.property.1⟩,
    by change t.val < 1; exact t.property.2⟩
  invFun q := ⟨q.val.val 0, q.val.property, q.property⟩
  left_inv t := rfl
  right_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    ext j
    fin_cases j
    rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    exact continuous_pi fun _ => continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)

def timeToHalfLine (t : Time) : H1 := (timeHomeomorph t).val

@[simp] theorem timeToHalfLine_coordinate (t : Time) :
    (timeToHalfLine t).val 0 = t.val := rfl

theorem isOpenEmbedding_timeToHalfLine : IsOpenEmbedding timeToHalfLine :=
  isOpen_timeImage.isOpenEmbedding_subtypeVal.comp timeHomeomorph.isOpenEmbedding

@[simp] theorem range_timeToHalfLine : range timeToHalfLine = timeImage := by
  change range ((Subtype.val : timeImage → H1) ∘ timeHomeomorph) = _
  rw [range_comp, timeHomeomorph.range_coe, image_univ, Subtype.range_coe]

/-- Tangential coordinates first in the source, normal coordinate first
in the half-space target. -/
def sideHalfProduct : E3 × H1 ≃ₜ H4 :=
  (Homeomorph.prodComm E3 H1).trans halfProduct

@[simp] theorem sideHalfProduct_zero (p : E3 × H1) :
    (sideHalfProduct p).val 0 = p.2.val 0 := rfl

@[simp] theorem sideHalfProduct_succ (p : E3 × H1) (j : Fin 3) :
    (sideHalfProduct p).val j.succ = p.1 j := rfl

private theorem timeNonempty : Nonempty Time := ⟨⟨0, by norm_num⟩⟩

/-- A single actual half-line chart covers all half-open collar times. -/
def timeChart : OpenPartialHomeomorph Time H1 := by
  letI := timeNonempty
  exact isOpenEmbedding_timeToHalfLine.toOpenPartialHomeomorph timeToHalfLine

@[simp] theorem timeChart_source : timeChart.source = univ := by
  let := timeNonempty
  exact isOpenEmbedding_timeToHalfLine.toOpenPartialHomeomorph_source timeToHalfLine

@[simp] theorem timeChart_apply (t : Time) : timeChart t = timeToHalfLine t := rfl

@[instance_reducible]
def timeChartedSpace : ChartedSpace H1 Time where
  atlas := {timeChart}
  chartAt _ := timeChart
  mem_chart_source _ := by rw [timeChart_source]; trivial
  chart_mem_atlas _ := rfl

/-- An actual chart on a three-dimensional side produces a half-space
chart on the whole product with the half-open inward time. -/
def productChart {S : Type*} [TopologicalSpace S]
    (e : OpenPartialHomeomorph S E3) : OpenPartialHomeomorph (S × Time) H4 :=
  (e.prod timeChart).trans sideHalfProduct.toOpenPartialHomeomorph

@[simp] theorem productChart_source {S : Type*} [TopologicalSpace S]
    (e : OpenPartialHomeomorph S E3) :
    (productChart e).source = e.source ×ˢ univ := by
  ext p
  simp [productChart]

@[simp] theorem productChart_normal {S : Type*} [TopologicalSpace S]
    (e : OpenPartialHomeomorph S E3) (p : S × Time) :
    (productChart e p).val 0 = p.2.val := rfl

@[simp] theorem productChart_tangent {S : Type*} [TopologicalSpace S]
    (e : OpenPartialHomeomorph S E3) (p : S × Time) (j : Fin 3) :
    (productChart e p).val j.succ = e p.1 j := rfl

/-- Model transfer uses actual product charts and the explicit global
half-space homeomorphism, via Mathlib's chart composition API. -/
@[instance_reducible]
def productChartedSpace (S : Type*) [TopologicalSpace S] [ChartedSpace E3 S] :
    ChartedSpace H4 (S × Time) := by
  letI := timeChartedSpace
  letI : ChartedSpace H4 (ModelProd E3 H1) := sideHalfProduct.symm.chartedSpace
  exact ChartedSpace.comp H4 (ModelProd E3 H1) (S × Time)

/-- Lift the actual product chart through an actual open collar map into
an ambient space. No ambient atlas or ambient chart coverage is an input. -/
def collarChart {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    (e : OpenPartialHomeomorph S E3) {c : S × Time → X} (hc : IsOpenEmbedding c) :
    OpenPartialHomeomorph X H4 :=
  (productChart e).lift_openEmbedding hc

theorem collarChart_source {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    (e : OpenPartialHomeomorph S E3) {c : S × Time → X} (hc : IsOpenEmbedding c) :
    (collarChart e hc).source = c '' (e.source ×ˢ univ) := by
  rw [collarChart, OpenPartialHomeomorph.lift_openEmbedding_source, productChart_source]

theorem collarChart_mem_source {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    (e : OpenPartialHomeomorph S E3) {c : S × Time → X} (hc : IsOpenEmbedding c)
    (p : S) (hp : p ∈ e.source) (t : Time) :
    c (p, t) ∈ (collarChart e hc).source := by
  rw [collarChart_source]
  exact ⟨(p, t), ⟨hp, mem_univ _⟩, rfl⟩

end Poincare4D.HalfSpaceCollar

#print axioms Poincare4D.HalfSpaceCollar.E3
#print axioms Poincare4D.HalfSpaceCollar.H1
#print axioms Poincare4D.HalfSpaceCollar.H4
#print axioms Poincare4D.HalfSpaceCollar.Time
#print axioms Poincare4D.HalfSpaceCollar.halfProduct
#print axioms Poincare4D.HalfSpaceCollar.halfProduct_zero
#print axioms Poincare4D.HalfSpaceCollar.halfProduct_succ
#print axioms Poincare4D.HalfSpaceCollar.halfProduct_symm_normal
#print axioms Poincare4D.HalfSpaceCollar.halfProduct_symm_tangent
#print axioms Poincare4D.HalfSpaceCollar.timeImage
#print axioms Poincare4D.HalfSpaceCollar.isOpen_timeImage
#print axioms Poincare4D.HalfSpaceCollar.timeHomeomorph
#print axioms Poincare4D.HalfSpaceCollar.timeToHalfLine
#print axioms Poincare4D.HalfSpaceCollar.timeToHalfLine_coordinate
#print axioms Poincare4D.HalfSpaceCollar.isOpenEmbedding_timeToHalfLine
#print axioms Poincare4D.HalfSpaceCollar.range_timeToHalfLine
#print axioms Poincare4D.HalfSpaceCollar.sideHalfProduct
#print axioms Poincare4D.HalfSpaceCollar.sideHalfProduct_zero
#print axioms Poincare4D.HalfSpaceCollar.sideHalfProduct_succ
#print axioms Poincare4D.HalfSpaceCollar.timeChart
#print axioms Poincare4D.HalfSpaceCollar.timeChart_source
#print axioms Poincare4D.HalfSpaceCollar.timeChart_apply
#print axioms Poincare4D.HalfSpaceCollar.timeChartedSpace
#print axioms Poincare4D.HalfSpaceCollar.productChart
#print axioms Poincare4D.HalfSpaceCollar.productChart_source
#print axioms Poincare4D.HalfSpaceCollar.productChart_normal
#print axioms Poincare4D.HalfSpaceCollar.productChart_tangent
#print axioms Poincare4D.HalfSpaceCollar.productChartedSpace
#print axioms Poincare4D.HalfSpaceCollar.collarChart
#print axioms Poincare4D.HalfSpaceCollar.collarChart_source
#print axioms Poincare4D.HalfSpaceCollar.collarChart_mem_source
