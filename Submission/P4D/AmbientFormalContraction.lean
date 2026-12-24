import Submission.P4D.Port436
import Submission.P4D.FormalDiskContraction
import Submission.P4D.FormalReparam

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Convex-domain contraction in the original ambient tangent microbundle.
The physical second point is in E, not in the domain subtype U. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalSpatialGerms
open LashofFormalDiskComparison (contractPoint continuous_contractPoint
  contractPoint_zero contractPoint_one contractPoint_origin contractBaseMap)

namespace LashofAmbientFormalContraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A Q : Type*} [TopologicalSpace A] [TopologicalSpace Q] [ChartedSpace E Q]

/-- A literal ambient tangent pair with base in U and arbitrary second point. -/
def point (U : TopologicalSpace.Opens E) (a : A) (x : U) (y : E) :
    FamilyTotal (E := E) A E U := ⟨((a,x),(x.val,y)),rfl⟩

variable (U : TopologicalSpace.Opens E) (hU : Convex ℝ (U : Set E)) (h0 : (0:E) ∈ U)

/-- The original ambient physical pair is translated with the contracting
base. No assertion that the translated second point belongs to U is needed. -/
def shiftedPoint : C(FamilyTotal (E := E) (A × unitInterval) E U,
    FamilyTotal (E := E) A E U) :=
  ⟨fun z => point U z.val.1.1.1 (contractPoint U hU h0 z.val.1.1.2 z.val.1.2)
      ((contractPoint U hU h0 z.val.1.1.2 z.val.1.2).val + z.val.2.2 - z.val.1.2.val),
    by
      have hc : Continuous (fun z : FamilyTotal (E := E) (A × unitInterval) E U =>
          contractPoint U hU h0 z.val.1.1.2 z.val.1.2) :=
        (continuous_contractPoint U hU h0).comp
          (show Continuous (fun z : FamilyTotal (E := E) (A × unitInterval) E U =>
            (z.val.1.1.2,z.val.1.2)) by fun_prop)
      unfold point
      fun_prop⟩

theorem shiftedPoint_section (b : (A × unitInterval) × U) :
    shiftedPoint U hU h0 ((FamilyBundle (E := E) (A × unitInterval) E U).sectionMap b) =
      (FamilyBundle (E := E) A E U).sectionMap (contractBaseMap U hU h0 b) := by
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact add_sub_cancel_right _ _

/-- A true bundle-map representative over the noninjective base contraction.
Its fibre maps are translations, so they remain injective even at time one. -/
def contractionMap : BundleMapRepresentative
    (FamilyBundle (E := E) (A × unitInterval) E U)
    (FamilyBundle (E := E) A E U) (contractBaseMap U hU h0) where
  source := univ
  open_source := isOpen_univ
  section_mem_source _ := mem_univ _
  toFun := shiftedPoint U hU h0
  continuousOn_toFun := (shiftedPoint U hU h0).continuous.continuousOn
  map_section := shiftedPoint_section U hU h0
  projection_eq _ _ := rfl
  fibre_injective := by
    intro b z hz w hw he
    have hb : z.val.1 = w.val.1 := hz.2.trans hw.2.symm
    have hv := congrArg (fun v : FamilyTotal (E := E) A E U => v.val.2.2) he
    change (contractPoint U hU h0 z.val.1.1.2 z.val.1.2).val + z.val.2.2 - z.val.1.2.val =
      (contractPoint U hU h0 w.val.1.1.2 w.val.1.2).val + w.val.2.2 - w.val.1.2.val at hv
    have hc := congrArg (fun b : (A × unitInterval) × U =>
      (contractPoint U hU h0 b.1.2 b.2).val) hb
    have hx := congrArg (fun b : (A × unitInterval) × U => b.2.val) hb
    rw [hc,hx] at hv
    have hv' := congrArg (fun v : E => v + w.val.1.2.val) hv
    simp only [sub_add_cancel] at hv'
    have hy : z.val.2.2 = w.val.2.2 := add_left_cancel hv'
    apply Subtype.ext
    exact Prod.ext hb (Prod.ext (z.property.symm.trans (hx.trans w.property)) hy)

variable (f : C(A × U,Q))
    (F : BundleMapRepresentative (FamilyBundle (E := E) A E U)
      (tangentMicrobundle (E := E) (M := Q)) f)

/-- The original formal datum near the origin, retaining its actual source. -/
def original : FormalRepresentative (E := E) A E Q ({0} : Set E) :=
  ⟨U,(by rintro x rfl; exact h0),f,F⟩

/-- The actual ambient formal contraction, on the same original domain U. -/
def contractRepresentative : FormalRepresentative (E := E) (A × unitInterval) E Q ({0} : Set E) :=
  ⟨U,(by rintro x rfl; exact h0),
    f.comp (contractBaseMap U hU h0),F.comp (contractionMap U hU h0)⟩

theorem contract_source_iff (z : FamilyTotal (E := E) (A × unitInterval) E U) :
    z ∈ (contractRepresentative U hU h0 f F).map.source ↔
      shiftedPoint U hU h0 z ∈ F.source := by
  change z ∈ univ ∧ shiftedPoint U hU h0 z ∈ F.source ↔ _
  exact and_iff_right (mem_univ _)

theorem contract_apply (z : FamilyTotal (E := E) (A × unitInterval) E U) :
    (contractRepresentative U hU h0 f F).map.toFun z = F.toFun (shiftedPoint U hU h0 z) := rfl

omit [NormedSpace ℝ E] in
theorem point_eta (z : FamilyTotal (E := E) A E U) :
    point U z.val.1.1 z.val.1.2 z.val.2.2 = z := by
  apply Subtype.ext
  exact Prod.ext rfl (Prod.ext z.property rfl)

def atTime (t : unitInterval) : C(A,A × unitInterval) :=
  ⟨fun a => (a,t),continuous_id.prodMk continuous_const⟩

omit [NormedSpace ℝ E] in
theorem parameterTotal_atTime (t : unitInterval) (z : FamilyTotal (E := E) A E U) :
    parameterTotal (atTime t) U z = point U (z.val.1.1,t) z.val.1.2 z.val.2.2 := by
  apply Subtype.ext
  exact Prod.ext rfl (Prod.ext z.property.symm rfl)

theorem shiftedPoint_zero (a : A) (x : U) (y : E) :
    shiftedPoint U hU h0 (point U (a,0) x y) = point U a x y := by
  change point U a (contractPoint U hU h0 0 x)
    ((contractPoint U hU h0 0 x).val + y - x.val) = _
  rw [contractPoint_zero]
  simp only [add_sub_cancel_left]

theorem shiftedPoint_one (a : A) (x : U) (y : E) :
    shiftedPoint U hU h0 (point U (a,1) x y) = point U a ⟨0,h0⟩ (y-x.val) := by
  change point U a (contractPoint U hU h0 1 x)
    ((contractPoint U hU h0 1 x).val + y - x.val) = _
  rw [contractPoint_one]
  simp only [zero_add]

theorem shiftedPoint_origin (a : A) (t : unitInterval) (y : E) :
    shiftedPoint U hU h0 (point U (a,t) ⟨0,h0⟩ y) = point U a ⟨0,h0⟩ y := by
  change point U a (contractPoint U hU h0 t ⟨0,h0⟩)
    ((contractPoint U hU h0 t ⟨0,h0⟩).val + y - 0) = _
  rw [contractPoint_origin]
  simp only [zero_add,sub_zero]

/-- Time zero preserves the full original ambient source, not only a
smaller source with its second point required to lie in U. -/
theorem contract_source_zero_iff (z : FamilyTotal (E := E) A E U) :
    parameterTotal (atTime 0) U z ∈ (contractRepresentative U hU h0 f F).map.source ↔
      z ∈ F.source := by
  rw [contract_source_iff,parameterTotal_atTime,shiftedPoint_zero,point_eta]

theorem contract_apply_zero (z : FamilyTotal (E := E) A E U) :
    (contractRepresentative U hU h0 f F).map.toFun (parameterTotal (atTime 0) U z) =
      F.toFun z := by
  rw [contract_apply,parameterTotal_atTime,shiftedPoint_zero,point_eta]

/-- The exact endpoint source is tested on the original ambient zero fibre;
neither y nor y-x is silently assumed to belong to U. -/
theorem contract_source_one_iff (a : A) (x : U) (y : E) :
    point U (a,1) x y ∈ (contractRepresentative U hU h0 f F).map.source ↔
      point U a ⟨0,h0⟩ (y-x.val) ∈ F.source := by
  rw [contract_source_iff,shiftedPoint_one]

theorem contract_apply_one (a : A) (x : U) (y : E) :
    (contractRepresentative U hU h0 f F).map.toFun (point U (a,1) x y) =
      F.toFun (point U a ⟨0,h0⟩ (y-x.val)) := by
  rw [contract_apply,shiftedPoint_one]

/-- The SAME entire ambient zero fibre is fixed for every original
parameter and every time, with exact original source membership. -/
theorem contract_source_origin_iff (a : A) (t : unitInterval) (y : E) :
    point U (a,t) ⟨0,h0⟩ y ∈ (contractRepresentative U hU h0 f F).map.source ↔
      point U a ⟨0,h0⟩ y ∈ F.source := by
  rw [contract_source_iff,shiftedPoint_origin]

theorem contract_apply_origin (a : A) (t : unitInterval) (y : E) :
    (contractRepresentative U hU h0 f F).map.toFun (point U (a,t) ⟨0,h0⟩ y) =
      F.toFun (point U a ⟨0,h0⟩ y) := by
  rw [contract_apply,shiftedPoint_origin]

theorem contract_base_zero (a : A) (x : U) :
    (contractRepresentative U hU h0 f F).base ((a,0),x) = f (a,x) := by
  change f (a,contractPoint U hU h0 0 x) = _
  rw [contractPoint_zero]

theorem contract_base_one (a : A) (x : U) :
    (contractRepresentative U hU h0 f F).base ((a,1),x) = f (a,⟨0,h0⟩) := by
  change f (a,contractPoint U hU h0 1 x) = _
  rw [contractPoint_one]

theorem contract_base_origin (a : A) (t : unitInterval) :
    (contractRepresentative U hU h0 f F).base ((a,t),⟨0,h0⟩) = f (a,⟨0,h0⟩) := by
  change f (a,contractPoint U hU h0 t ⟨0,h0⟩) = _
  rw [contractPoint_origin]

/-- Equality holds on the original open source over the whole section,
so time zero agrees in the actual uniform spatial germ quotient. -/
theorem contract_zero_agrees :
    UniformlyAgree ((contractRepresentative U hU h0 f F).reparam (atTime 0))
      (original U h0 f F) := by
  refine ⟨U,(original U h0 f F).contains,le_rfl,le_rfl,F.source,
    F.open_source,F.section_mem_source,?_⟩
  intro z hz
  exact ⟨(contract_source_zero_iff U hU h0 f F z).mpr hz,hz,
    contract_apply_zero U hU h0 f F z⟩

theorem contract_zero_germ :
    reparam (germ (contractRepresentative U hU h0 f F)) (atTime 0) =
      germ (original U h0 f F) :=
  Quotient.sound (contract_zero_agrees U hU h0 f F)

/-- Direct use by an original formal representative, with its domain and
origin membership retained rather than supplied by an extra certificate. -/
def contract (R : FormalRepresentative (E := E) A E Q ({0} : Set E))
    (hR : Convex ℝ (R.domain : Set E)) :
    FormalRepresentative (E := E) (A × unitInterval) E Q ({0} : Set E) :=
  contractRepresentative R.domain hR (R.contains (mem_singleton 0)) R.base R.map

theorem contract_domain (R : FormalRepresentative (E := E) A E Q ({0} : Set E))
    (hR : Convex ℝ (R.domain : Set E)) : (contract R hR).domain = R.domain := rfl

theorem contract_zero_agrees_original
    (R : FormalRepresentative (E := E) A E Q ({0} : Set E))
    (hR : Convex ℝ (R.domain : Set E)) :
    UniformlyAgree ((contract R hR).reparam (atTime 0)) R :=
  contract_zero_agrees R.domain hR (R.contains (mem_singleton 0)) R.base R.map

end LashofAmbientFormalContraction

#print axioms LashofAmbientFormalContraction.contractRepresentative
#print axioms LashofAmbientFormalContraction.contract_zero_agrees_original
#print axioms LashofAmbientFormalContraction.contract_source_zero_iff
#print axioms LashofAmbientFormalContraction.contract_source_one_iff
#print axioms LashofAmbientFormalContraction.contract_apply_one
#print axioms LashofAmbientFormalContraction.contract_source_origin_iff
#print axioms LashofAmbientFormalContraction.contract_apply_origin
