import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.BundleMapRepresentatives
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.MicrobundlePullback
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.UnitInterval
import Mathlib.Geometry.Manifold.HasGroupoid

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Lashof, printed pp298–300: actual representative-level formal disk contraction.
The base contraction is not an immersion; only its translated tangent fibres
must be injective. Every source membership remains in the original U and F. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle

namespace LashofFormalDiskComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev FamilyBundle (A : Type*) [TopologicalSpace A] (U : TopologicalSpace.Opens E) :=
  pullback (tangentMicrobundle (E := E) (M := U)) (ContinuousMap.snd : C(A × U,U))

abbrev FamilyTotal (A : Type*) [TopologicalSpace A] (U : TopologicalSpace.Opens E) :=
  PullbackTotal (tangentMicrobundle (E := E) (M := U)) (ContinuousMap.snd : C(A × U,U))

/-- Keep both physical U points, including the section base point. -/
def familyPoint {A : Type*} [TopologicalSpace A] (U : TopologicalSpace.Opens E)
    (a : A) (x y : U) : FamilyTotal A U := ⟨((a,x),(x,y)),rfl⟩

/-- Convexity keeps the physical base in the ORIGINAL U at all times. -/
def contractPoint (U : TopologicalSpace.Opens E) (hU : Convex ℝ (U : Set E))
    (h0 : (0:E) ∈ U) (t : unitInterval) (x : U) : U :=
  ⟨(1-(t:ℝ)) • x.val,hU.smul_mem_of_zero_mem h0 x.property
    ⟨sub_nonneg.mpr t.property.2,by linarith [t.property.1]⟩⟩

theorem continuous_contractPoint (U : TopologicalSpace.Opens E)
    (hU : Convex ℝ (U : Set E)) (h0 : (0:E) ∈ U) :
    Continuous (fun z : unitInterval × U => contractPoint U hU h0 z.1 z.2) :=
  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

@[simp] theorem contractPoint_zero (U : TopologicalSpace.Opens E)
    (hU : Convex ℝ (U : Set E)) (h0 : (0:E) ∈ U) (x : U) :
    contractPoint U hU h0 0 x = x := by ext; simp [contractPoint]

@[simp] theorem contractPoint_one (U : TopologicalSpace.Opens E)
    (hU : Convex ℝ (U : Set E)) (h0 : (0:E) ∈ U) (x : U) :
    contractPoint U hU h0 1 x = ⟨0,h0⟩ := by ext; simp [contractPoint]

@[simp] theorem contractPoint_origin (U : TopologicalSpace.Opens E)
    (hU : Convex ℝ (U : Set E)) (h0 : (0:E) ∈ U) (t : unitInterval) :
    contractPoint U hU h0 t ⟨0,h0⟩ = ⟨0,h0⟩ := by ext; simp [contractPoint]

variable {A Q : Type*} [TopologicalSpace A] [TopologicalSpace Q] [ChartedSpace E Q]
    (U : TopologicalSpace.Opens E) (hU : Convex ℝ (U : Set E)) (h0 : (0:E) ∈ U)

/-- Only the original base map is reparametrized; no actual regular family is input. -/
def contractBaseMap : C((A × unitInterval) × U,A × U) :=
  ⟨fun z => (z.1.1,contractPoint U hU h0 z.1.2 z.2),
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_contractPoint U hU h0).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩

def contractBase (f : C(A × U,Q)) : C((A × unitInterval) × U,Q) :=
  f.comp (contractBaseMap U hU h0)

/-- The actual translated physical fibre vector, not assumed to lie in U. -/
def shiftedVector (z : FamilyTotal (A × unitInterval) U) : E :=
  (contractPoint U hU h0 z.val.1.1.2 z.val.1.2).val + z.val.2.2.val - z.val.1.2.val

theorem continuous_shiftedVector : Continuous (shiftedVector (A := A) U hU h0) := by
  exact (((continuous_subtype_val.comp (continuous_contractPoint U hU h0)).comp
    ((continuous_snd.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)))).add
      (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))).sub
        (continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)))

/-- A total auxiliary function. Only on shiftedVector∈U is this its actual
translated point; elsewhere use the original section, never an invented U point. -/
def shiftedPoint (z : FamilyTotal (A × unitInterval) U) : FamilyTotal A U := by
  classical
  exact if hy : shiftedVector U hU h0 z ∈ U then
    familyPoint U z.val.1.1.1 (contractPoint U hU h0 z.val.1.1.2 z.val.1.2)
      ⟨shiftedVector U hU h0 z,hy⟩
  else (FamilyBundle A U).sectionMap (contractBaseMap U hU h0 z.val.1)

@[simp] theorem shiftedPoint_projection (z : FamilyTotal (A × unitInterval) U) :
    (shiftedPoint U hU h0 z).val.1 = contractBaseMap U hU h0 z.val.1 := by
  classical
  by_cases hy : shiftedVector U hU h0 z ∈ U <;> simp [shiftedPoint,hy,familyPoint,contractBaseMap]

theorem shiftedPoint_eq (z : FamilyTotal (A × unitInterval) U)
    (hy : shiftedVector U hU h0 z ∈ U) :
    shiftedPoint U hU h0 z = familyPoint U z.val.1.1.1
      (contractPoint U hU h0 z.val.1.1.2 z.val.1.2) ⟨shiftedVector U hU h0 z,hy⟩ := by
  classical
  simp only [shiftedPoint,dite_eq_left hy]

theorem continuousOn_shiftedPoint : ContinuousOn (shiftedPoint (A := A) U hU h0)
    {z | shiftedVector U hU h0 z ∈ U} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let D := {z : FamilyTotal (A × unitInterval) U | shiftedVector U hU h0 z ∈ U}
  have hp : Continuous (fun z : D => contractBaseMap (A := A) U hU h0 z.val.val.1) :=
    (contractBaseMap U hU h0).continuous.comp
      ((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val)
  have hy : Continuous (fun z : D => (⟨shiftedVector U hU h0 z.val,z.property⟩ : U)) :=
    ((continuous_shiftedVector U hU h0).comp continuous_subtype_val).subtype_mk _
  have hc : Continuous (fun z : D =>
      familyPoint U z.val.val.1.1.1
        (contractPoint U hU h0 z.val.val.1.1.2 z.val.val.1.2)
        ⟨shiftedVector U hU h0 z.val,z.property⟩) :=
    (hp.prodMk ((continuous_snd.comp hp).prodMk hy)).subtype_mk _
  exact hc.congr (fun z => (shiftedPoint_eq U hU h0 z.val z.property).symm)

variable (f : C(A × U,Q))
    (F : BundleMapRepresentative (FamilyBundle A U) (tangentMicrobundle (E := E) (M := Q)) f)

/-- Actual source near the WHOLE section. Both original U and F source conditions
are retained, including at the final time where the base map is constant in x. -/
def contractionSource : Set (FamilyTotal (A × unitInterval) U) :=
  {z | shiftedVector U hU h0 z ∈ U} ∩ shiftedPoint U hU h0 ⁻¹' F.source

theorem isOpen_contractionSource : IsOpen (contractionSource U hU h0 f F) :=
  (continuousOn_shiftedPoint U hU h0).isOpen_inter_preimage
    (U.isOpen.preimage (continuous_shiftedVector U hU h0)) F.open_source

/-- Off the actual source there is only the target section default. -/
def contractionValue (z : FamilyTotal (A × unitInterval) U) : Q × Q := by
  classical
  exact if hz : z ∈ contractionSource U hU h0 f F then
    F.toFun (shiftedPoint U hU h0 z)
  else (tangentMicrobundle (E := E) (M := Q)).sectionMap
    (contractBase U hU h0 f z.val.1)

@[simp] theorem contractionValue_of_mem (z : FamilyTotal (A × unitInterval) U)
    (hz : z ∈ contractionSource U hU h0 f F) :
    contractionValue U hU h0 f F z = F.toFun (shiftedPoint U hU h0 z) := by
  classical
  simp only [contractionValue,dite_eq_left hz]

@[simp] theorem contractionValue_of_not_mem (z : FamilyTotal (A × unitInterval) U)
    (hz : z ∉ contractionSource U hU h0 f F) :
    contractionValue U hU h0 f F z =
      (tangentMicrobundle (E := E) (M := Q)).sectionMap
        (contractBase U hU h0 f z.val.1) := by
  classical
  simp only [contractionValue,dite_eq_right hz]

/-- The entire diagonal is retained; there is no compactness or choice of
separate parameterwise sources hidden in this statement. -/
theorem shiftedPoint_diagonal (a : A) (t : unitInterval) (x : U) :
    shiftedPoint U hU h0 (familyPoint U (a,t) x x) =
      (FamilyBundle A U).sectionMap (a,contractPoint U hU h0 t x) := by
  have hv : shiftedVector U hU h0 (familyPoint U (a,t) x x) =
      (contractPoint U hU h0 t x).val := by simp [shiftedVector,familyPoint]
  have hy : shiftedVector U hU h0 (familyPoint U (a,t) x x) ∈ U :=
    hv.symm ▸ (contractPoint U hU h0 t x).property
  rw [shiftedPoint_eq U hU h0 _ hy]
  apply Subtype.ext
  exact Prod.ext rfl (Prod.ext rfl (Subtype.ext hv))

theorem section_mem_contractionSource (b : (A × unitInterval) × U) :
    (FamilyBundle (A × unitInterval) U).sectionMap b ∈ contractionSource U hU h0 f F := by
  change familyPoint U b.1 b.2 b.2 ∈ contractionSource U hU h0 f F
  refine ⟨?_,?_⟩
  · simp [shiftedVector,familyPoint]
  · change shiftedPoint U hU h0 (familyPoint U (b.1.1,b.1.2) b.2 b.2) ∈ F.source
    rw [shiftedPoint_diagonal U hU h0]
    exact F.section_mem_source _

/-- The actual formal homotopy, with the SAME original F on its actual
transported source. The source base contraction need not be an immersion. -/
def contractRepresentative : BundleMapRepresentative
    (FamilyBundle (A × unitInterval) U) (tangentMicrobundle (E := E) (M := Q))
    (contractBase U hU h0 f) where
  source := contractionSource U hU h0 f F
  open_source := isOpen_contractionSource U hU h0 f F
  section_mem_source := section_mem_contractionSource U hU h0 f F
  toFun := contractionValue U hU h0 f F
  continuousOn_toFun := by
    have hc := F.continuousOn_toFun.comp (s := contractionSource U hU h0 f F)
      ((continuousOn_shiftedPoint U hU h0).mono inter_subset_left)
      (fun _ hz => hz.2)
    exact hc.congr (fun z hz => contractionValue_of_mem U hU h0 f F z hz)
  map_section := by
    intro b
    rw [contractionValue_of_mem U hU h0 f F _ (section_mem_contractionSource U hU h0 f F b)]
    change F.toFun (shiftedPoint U hU h0 (familyPoint U b.1 b.2 b.2)) = _
    rw [shiftedPoint_diagonal U hU h0,F.map_section]
    rfl
  projection_eq := by
    intro z hz
    rw [contractionValue_of_mem U hU h0 f F z hz,F.projection_eq _ hz.2]
    change f (shiftedPoint U hU h0 z).val.1 = _
    rw [shiftedPoint_projection]
    rfl
  fibre_injective := by
    intro b z hz w hw heq
    have hbase : z.val.1 = w.val.1 := hz.2.trans hw.2.symm
    have hb : (shiftedPoint U hU h0 w).val.1 =
        contractBaseMap U hU h0 z.val.1 := by rw [shiftedPoint_projection,hbase]
    have heq' : F.toFun (shiftedPoint U hU h0 z) =
        F.toFun (shiftedPoint U hU h0 w) := by
      simpa only [contractionValue_of_mem U hU h0 f F z hz.1,
        contractionValue_of_mem U hU h0 f F w hw.1] using heq
    have hp := F.fibre_injective (contractBaseMap U hU h0 z.val.1)
      ⟨hz.1.2,shiftedPoint_projection U hU h0 z⟩ ⟨hw.1.2,hb⟩ heq'
    have hv : shiftedVector U hU h0 z = shiftedVector U hU h0 w := by
      have h := congrArg (fun p : FamilyTotal A U => p.val.2.2.val) hp
      simpa only [shiftedPoint_eq U hU h0 z hz.1.1,shiftedPoint_eq U hU h0 w hw.1.1,
        familyPoint] using h
    have hanchor := congrArg (fun b : (A × unitInterval) × U =>
      (contractPoint U hU h0 b.1.2 b.2).val) hbase
    have hx := congrArg (fun b : (A × unitInterval) × U => b.2.val) hbase
    have hy : z.val.2.2 = w.val.2.2 := by
      apply Subtype.ext
      dsimp [shiftedVector] at hv
      rw [hanchor,hx] at hv
      have hv' := congrArg (fun v : E => v + w.val.1.2.val) hv
      simp only [sub_add_cancel] at hv'
      exact add_left_cancel hv' 
    apply Subtype.ext
    exact Prod.ext hbase (Prod.ext (z.property.symm.trans
      ((congrArg Prod.snd hbase).trans w.property)) hy)

/-- The two REAL domain conditions, not a source-unrestricted fibre formula. -/
theorem contract_source_iff (z : FamilyTotal (A × unitInterval) U) :
    z ∈ (contractRepresentative U hU h0 f F).source ↔
      shiftedVector U hU h0 z ∈ U ∧ shiftedPoint U hU h0 z ∈ F.source := Iff.rfl

theorem contract_apply (z : FamilyTotal (A × unitInterval) U)
    (hz : z ∈ (contractRepresentative U hU h0 f F).source) :
    (contractRepresentative U hU h0 f F).toFun z = F.toFun (shiftedPoint U hU h0 z) :=
  contractionValue_of_mem U hU h0 f F z hz

/-- The actual representative, not merely its auxiliary function, uses only
the target section outside its true source. -/
theorem contract_apply_of_not_mem (z : FamilyTotal (A × unitInterval) U)
    (hz : z ∉ (contractRepresentative U hU h0 f F).source) :
    (contractRepresentative U hU h0 f F).toFun z =
      (tangentMicrobundle (E := E) (M := Q)).sectionMap
        (contractBase U hU h0 f z.val.1) :=
  contractionValue_of_not_mem U hU h0 f F z hz

/-- Exact formula on the original transported physical point, including U membership. -/
theorem contract_apply_shifted (z : FamilyTotal (A × unitInterval) U)
    (hz : z ∈ (contractRepresentative U hU h0 f F).source) :
    (contractRepresentative U hU h0 f F).toFun z =
      F.toFun (familyPoint U z.val.1.1.1
        (contractPoint U hU h0 z.val.1.1.2 z.val.1.2)
        ⟨shiftedVector U hU h0 z,hz.1⟩) := by
  rw [contract_apply U hU h0 f F z hz,shiftedPoint_eq U hU h0 z hz.1]

omit [NormedSpace ℝ E] in
/-- These physical-point coordinates exhaust the original tangent total space. -/
theorem familyPoint_eta (z : FamilyTotal A U) :
    familyPoint U z.val.1.1 z.val.1.2 z.val.2.2 = z := by
  apply Subtype.ext
  exact Prod.ext rfl (Prod.ext z.property rfl)

theorem shiftedPoint_time_zero (a : A) (x y : U) :
    shiftedPoint U hU h0 (familyPoint U (a,0) x y) = familyPoint U a x y := by
  have hv : shiftedVector U hU h0 (familyPoint U (a,0) x y) = y.val := by
    simp [shiftedVector,familyPoint]
  have hy : shiftedVector U hU h0 (familyPoint U (a,0) x y) ∈ U := hv.symm ▸ y.property
  rw [shiftedPoint_eq U hU h0 _ hy]
  change familyPoint U a (contractPoint U hU h0 0 x) _ = _
  rw [contractPoint_zero]
  exact congrArg (familyPoint U a x) (Subtype.ext hv)

theorem shiftedPoint_time_one (a : A) (x y : U) (hy : y.val-x.val ∈ U) :
    shiftedPoint U hU h0 (familyPoint U (a,1) x y) =
      familyPoint U a ⟨0,h0⟩ ⟨y.val-x.val,hy⟩ := by
  have hv : shiftedVector U hU h0 (familyPoint U (a,1) x y) = y.val-x.val := by
    simp [shiftedVector,familyPoint]
  have hy' : shiftedVector U hU h0 (familyPoint U (a,1) x y) ∈ U := hv.symm ▸ hy
  rw [shiftedPoint_eq U hU h0 _ hy']
  change familyPoint U a (contractPoint U hU h0 1 x) _ = _
  rw [contractPoint_one]
  exact congrArg (familyPoint U a ⟨0,h0⟩) (Subtype.ext hv)

theorem shiftedPoint_origin (a : A) (t : unitInterval) (y : U) :
    shiftedPoint U hU h0 (familyPoint U (a,t) ⟨0,h0⟩ y) =
      familyPoint U a ⟨0,h0⟩ y := by
  have hv : shiftedVector U hU h0 (familyPoint U (a,t) ⟨0,h0⟩ y) = y.val := by
    simp [shiftedVector,familyPoint]
  have hy : shiftedVector U hU h0 (familyPoint U (a,t) ⟨0,h0⟩ y) ∈ U := hv.symm ▸ y.property
  rw [shiftedPoint_eq U hU h0 _ hy]
  change familyPoint U a (contractPoint U hU h0 t ⟨0,h0⟩) _ = _
  rw [contractPoint_origin]
  exact congrArg (familyPoint U a ⟨0,h0⟩) (Subtype.ext hv)

/-- EXACT original source at time0, not just an unspecified smaller germ. -/
theorem contract_source_zero_iff (a : A) (x y : U) :
    familyPoint U (a,0) x y ∈ (contractRepresentative U hU h0 f F).source ↔
      familyPoint U a x y ∈ F.source := by
  rw [contract_source_iff,shiftedPoint_time_zero]
  have hv : shiftedVector U hU h0 (familyPoint U (a,0) x y) = y.val := by
    simp [shiftedVector,familyPoint]
  rw [hv]
  exact and_iff_right y.property

theorem contract_apply_zero (a : A) (x y : U) (hz : familyPoint U a x y ∈ F.source) :
    (contractRepresentative U hU h0 f F).toFun (familyPoint U (a,0) x y) =
      F.toFun (familyPoint U a x y) := by
  rw [contract_apply U hU h0 f F _ ((contract_source_zero_iff U hU h0 f F a x y).2 hz),
    shiftedPoint_time_zero]

/-- EXACT final source: the original zero-fibre point must really exist in U
and lie in the ORIGINAL F.source. -/
theorem contract_source_one_iff (a : A) (x y : U) :
    familyPoint U (a,1) x y ∈ (contractRepresentative U hU h0 f F).source ↔
      ∃ hy : y.val-x.val ∈ U, familyPoint U a ⟨0,h0⟩ ⟨y.val-x.val,hy⟩ ∈ F.source := by
  rw [contract_source_iff]
  have hv : shiftedVector U hU h0 (familyPoint U (a,1) x y) = y.val-x.val := by
    simp [shiftedVector,familyPoint]
  constructor
  · intro hz
    have hy : y.val-x.val ∈ U := hv ▸ hz.1
    exact ⟨hy,by rw [← shiftedPoint_time_one U hU h0 a x y hy]; exact hz.2⟩
  · rintro ⟨hy,hF⟩
    exact ⟨hv.symm ▸ hy,by rw [shiftedPoint_time_one U hU h0 a x y hy]; exact hF⟩

theorem contract_apply_one (a : A) (x y : U) (hy : y.val-x.val ∈ U)
    (hz : familyPoint U a ⟨0,h0⟩ ⟨y.val-x.val,hy⟩ ∈ F.source) :
    (contractRepresentative U hU h0 f F).toFun (familyPoint U (a,1) x y) =
      F.toFun (familyPoint U a ⟨0,h0⟩ ⟨y.val-x.val,hy⟩) := by
  rw [contract_apply U hU h0 f F _ ((contract_source_one_iff U hU h0 f F a x y).2 ⟨hy,hz⟩),
    shiftedPoint_time_one U hU h0 a x y hy]

/-- The SAME entire original zero fibre is fixed for EVERY time and parameter,
including exact source membership rather than only equality on a new choice. -/
theorem contract_source_origin_iff (a : A) (t : unitInterval) (y : U) :
    familyPoint U (a,t) ⟨0,h0⟩ y ∈ (contractRepresentative U hU h0 f F).source ↔
      familyPoint U a ⟨0,h0⟩ y ∈ F.source := by
  rw [contract_source_iff,shiftedPoint_origin]
  have hv : shiftedVector U hU h0 (familyPoint U (a,t) ⟨0,h0⟩ y) = y.val := by
    simp [shiftedVector,familyPoint]
  rw [hv]
  exact and_iff_right y.property

theorem contract_apply_origin (a : A) (t : unitInterval) (y : U)
    (hz : familyPoint U a ⟨0,h0⟩ y ∈ F.source) :
    (contractRepresentative U hU h0 f F).toFun (familyPoint U (a,t) ⟨0,h0⟩ y) =
      F.toFun (familyPoint U a ⟨0,h0⟩ y) := by
  rw [contract_apply U hU h0 f F _ ((contract_source_origin_iff U hU h0 f F a t y).2 hz),
    shiftedPoint_origin]

omit [ChartedSpace E Q] in
@[simp] theorem contractBase_zero (a : A) (x : U) :
    contractBase U hU h0 f ((a,0),x) = f (a,x) := by simp [contractBase,contractBaseMap]

omit [ChartedSpace E Q] in
@[simp] theorem contractBase_one (a : A) (x : U) :
    contractBase U hU h0 f ((a,1),x) = f (a,⟨0,h0⟩) := by simp [contractBase,contractBaseMap]

omit [ChartedSpace E Q] in
@[simp] theorem contractBase_origin (a : A) (t : unitInterval) :
    contractBase U hU h0 f ((a,t),⟨0,h0⟩) = f (a,⟨0,h0⟩) := by simp [contractBase,contractBaseMap]

end LashofFormalDiskComparison
