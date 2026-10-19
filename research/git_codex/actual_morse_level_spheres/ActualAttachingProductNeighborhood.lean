import AttachingNormalCoordinates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualMorseLevelSpheres
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment

variable {n k : ℕ} {hk : k≤n} {c : ℝ}
variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
variable {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}

abbrev AttachingNormalDisk (D : MorseChart n k hk c I f) :=
  {y : EuclideanSpace ℝ (Fin (n-k)) // ‖y‖<handleRadius D}

abbrev AttachingTubeDomain (D : MorseChart n k hk c I f) :=
  AttachingNormalDisk D × CellBoundary k

abbrev AttachingLevel (D : MorseChart n k hk c I f) :=
  {z : X // f z=c-handleHeight D}

theorem attachingModelPoint_mem_source (D : MorseChart n k hk c I f)
    (w : AttachingTubeDomain D) :
    attachingModelPoint hk (attachingNormalScale D) w.1.val w.2∈D.χ.source := by
  apply D.closedBall_subset_source
  exact (attachingModelPoint_inside D _ w.1.property w.2).le.trans
    ((half_le_self (lt_min D.radius_pos D.smoothRadius_pos).le).trans (min_le_left _ _))

/-- Original negative-level tube with the original positive normal coordinate. -/
def attachingTubeMap (D : MorseChart n k hk c I f) (w : AttachingTubeDomain D) : AttachingLevel D :=
  ⟨D.χ (attachingModelPoint hk (attachingNormalScale D) w.1.val w.2),by
    rw [D.normalForm_on _ ((attachingModelPoint_inside D _ w.1.property w.2).le.trans
      ((half_le_self (lt_min D.radius_pos D.smoothRadius_pos).le).trans (min_le_left _ _)))]
    rw [attachingModelPoint_value,attachingNormalScale_sq]
    ring⟩

/-- Independently specified ORIGINAL inverse-chart region in the lower level. -/
def attachingTubeSet (D : MorseChart n k hk c I f) : Set (AttachingLevel D) :=
  {z | z.val∈D.χ.target ∧
    morseNorm n (D.χ.symm z.val)<min D.R D.smoothRadius/2 ∧
    ‖posPart hk (D.χ.symm z.val)‖<handleRadius D}

theorem attachingTubeMap_mem (D : MorseChart n k hk c I f) (w : AttachingTubeDomain D) :
    attachingTubeMap D w∈attachingTubeSet D := by
  have hs := attachingModelPoint_mem_source D w
  refine ⟨D.χ.map_source hs,?_,?_⟩
  · simpa only [attachingTubeMap,D.χ.left_inv hs] using
      attachingModelPoint_inside D w.1.val w.1.property w.2
  · simpa only [attachingTubeMap,D.χ.left_inv hs,attachingModelPoint_positive] using w.1.property

theorem attachingTubeSet_balance (D : MorseChart n k hk c I f) (z : attachingTubeSet D) :
    ‖negPart hk (D.χ.symm z.val.val)‖^2=
      (attachingNormalScale D)^2+‖posPart hk (D.χ.symm z.val.val)‖^2 := by
  have hR : morseNorm n (D.χ.symm z.val.val)≤D.R :=
    z.property.2.1.le.trans
      ((half_le_self (lt_min D.radius_pos D.smoothRadius_pos).le).trans (min_le_left _ _))
  have hf := D.normalForm_on (D.χ.symm z.val.val) hR
  rw [D.χ.right_inv z.property.1,morseNormalForm_split] at hf
  have hz := z.val.property
  linarith [attachingNormalScale_sq D]

theorem attachingTubeSet_direction_norm (D : MorseChart n k hk c I f) (z : attachingTubeSet D) :
    ‖(attachingModelCoordinates hk (attachingNormalScale D) (D.χ.symm z.val.val)).2‖=1 := by
  have hpos : 0<Real.sqrt ((attachingNormalScale D)^2+‖posPart hk (D.χ.symm z.val.val)‖^2) := by
    have hr := attachingNormalScale_pos D
    positivity
  have heq : Real.sqrt ((attachingNormalScale D)^2+‖posPart hk (D.χ.symm z.val.val)‖^2)=
      ‖negPart hk (D.χ.symm z.val.val)‖ := by
    rw [←attachingTubeSet_balance D z,Real.sqrt_sq (norm_nonneg _)]
  change ‖(Real.sqrt ((attachingNormalScale D)^2+‖posPart hk (D.χ.symm z.val.val)‖^2))⁻¹ •
    negPart hk (D.χ.symm z.val.val)‖=1
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (Real.sqrt_nonneg _),←heq,
    inv_mul_cancel₀ hpos.ne']

def attachingTubeInverse (D : MorseChart n k hk c I f) (z : attachingTubeSet D) :
    AttachingTubeDomain D :=
  (⟨(attachingModelCoordinates hk (attachingNormalScale D) (D.χ.symm z.val.val)).1,z.property.2.2⟩,
   ⟨(attachingModelCoordinates hk (attachingNormalScale D) (D.χ.symm z.val.val)).2,
      attachingTubeSet_direction_norm D z⟩)

def attachingTubeMapToSet (D : MorseChart n k hk c I f) (w : AttachingTubeDomain D) :
    attachingTubeSet D := ⟨attachingTubeMap D w,attachingTubeMap_mem D w⟩

theorem attachingTube_left_inv (D : MorseChart n k hk c I f) (w : AttachingTubeDomain D) :
    attachingTubeInverse D (attachingTubeMapToSet D w)=w := by
  have hs := attachingModelPoint_mem_source D w
  have hcoords := attachingModelCoordinates_point hk (attachingNormalScale_pos D) w.1.val w.2
  apply Prod.ext
  · apply Subtype.ext
    change (attachingModelCoordinates hk (attachingNormalScale D)
      (D.χ.symm (D.χ (attachingModelPoint hk (attachingNormalScale D) w.1.val w.2)))).1=w.1.val
    rw [D.χ.left_inv hs]
    exact congrArg Prod.fst hcoords
  · apply Subtype.ext
    change (attachingModelCoordinates hk (attachingNormalScale D)
      (D.χ.symm (D.χ (attachingModelPoint hk (attachingNormalScale D) w.1.val w.2)))).2=w.2.val
    rw [D.χ.left_inv hs]
    exact congrArg Prod.snd hcoords

theorem attachingTube_right_inv (D : MorseChart n k hk c I f) (z : attachingTubeSet D) :
    attachingTubeMapToSet D (attachingTubeInverse D z)=z := by
  apply Subtype.ext
  apply Subtype.ext
  change D.χ (recombine hk
    ((Real.sqrt ((attachingNormalScale D)^2+‖posPart hk (D.χ.symm z.val.val)‖^2)) •
      ((Real.sqrt ((attachingNormalScale D)^2+‖posPart hk (D.χ.symm z.val.val)‖^2))⁻¹ •
        negPart hk (D.χ.symm z.val.val))) (posPart hk (D.χ.symm z.val.val)))=z.val.val
  have hpos : 0<Real.sqrt ((attachingNormalScale D)^2+‖posPart hk (D.χ.symm z.val.val)‖^2) := by
    have hr := attachingNormalScale_pos D
    positivity
  rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul,recombine_decompose,
    D.χ.right_inv z.property.1]

theorem continuous_attachingTubeMapToSet (D : MorseChart n k hk c I f) :
    Continuous (attachingTubeMapToSet D) := by
  have hleft : Continuous (fun w : AttachingTubeDomain D => w.1.val) :=
    continuous_subtype_val.comp (continuous_fst : Continuous (fun w : AttachingTubeDomain D => w.1))
  have hpre : Continuous (fun w : AttachingTubeDomain D =>
      ((w.1.val : EuclideanSpace ℝ (Fin (n-k))),w.2)) := hleft.prodMk continuous_snd
  have hmodel : Continuous (fun p : EuclideanSpace ℝ (Fin (n-k)) × CellBoundary k =>
      attachingModelPoint hk (attachingNormalScale D) p.1 p.2) :=
    continuous_attachingModelPoint hk (attachingNormalScale D)
  have hm : Continuous (fun w : AttachingTubeDomain D =>
      attachingModelPoint hk (attachingNormalScale D) w.1.val w.2) := by
    simpa only [Function.comp_def] using hmodel.comp hpre
  have hactual : Continuous (fun w : AttachingTubeDomain D =>
      D.χ (attachingModelPoint hk (attachingNormalScale D) w.1.val w.2)) := by
    apply continuousOn_univ.mp
    exact D.χ.continuousOn_toFun.comp hm.continuousOn (fun w _ => attachingModelPoint_mem_source D w)
  exact (hactual.subtype_mk _).subtype_mk _

theorem continuous_attachingTubeInverse (D : MorseChart n k hk c I f) :
    Continuous (attachingTubeInverse D) := by
  have hval : Continuous (fun z : attachingTubeSet D => z.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hchi : Continuous (fun z : attachingTubeSet D => D.χ.symm z.val.val) := by
    apply continuousOn_univ.mp
    exact D.χ.symm.continuousOn_toFun.comp hval.continuousOn (fun z _ => z.property.1)
  have hc := (continuous_attachingModelCoordinates hk (attachingNormalScale_pos D)).comp hchi
  exact ((continuous_fst.comp hc).subtype_mk _).prodMk
    ((continuous_snd.comp hc).subtype_mk _)

/-- Actual original attaching-sphere normal product, not a desired tube input. -/
def attachingTubeHomeomorph (D : MorseChart n k hk c I f) :
    AttachingTubeDomain D ≃ₜ attachingTubeSet D where
  toFun := attachingTubeMapToSet D
  invFun := attachingTubeInverse D
  left_inv := attachingTube_left_inv D
  right_inv := attachingTube_right_inv D
  continuous_toFun := continuous_attachingTubeMapToSet D
  continuous_invFun := continuous_attachingTubeInverse D

theorem isOpen_attachingTubeSet (D : MorseChart n k hk c I f) : IsOpen (attachingTubeSet D) := by
  have hO : IsOpen {z : AttachingLevel D | z.val∈D.χ.target} :=
    D.χ.open_target.preimage continuous_subtype_val
  have hchi : ContinuousOn (fun z : AttachingLevel D => D.χ.symm z.val)
      {z | z.val∈D.χ.target} :=
    D.χ.symm.continuousOn_toFun.comp continuous_subtype_val.continuousOn (fun _ hz => hz)
  have hnorm : Continuous (morseNorm n) :=
    continuous_norm.comp (PiLp.continuous_toLp 2 _)
  have hmodel : IsOpen {y : MorseModel n | morseNorm n y<min D.R D.smoothRadius/2 ∧
      ‖posPart hk y‖<handleRadius D} :=
    (isOpen_lt hnorm continuous_const).inter
      (isOpen_lt (continuous_posPart hk).norm continuous_const)
  exact hchi.isOpen_inter_preimage hO hmodel

/-- Exactly the OLD actual attaching sphere, with no change of handle radius. -/
theorem attachingTube_zero_section (D : MorseChart n k hk c I f) (u : CellBoundary k) :
    attachingTubeMap D (⟨0,by simpa using beltNormalRadius_pos D⟩,u)=attachingSphereAt D u := by
  apply Subtype.ext
  change D.χ (attachingModelPoint hk (attachingNormalScale D) 0 u)=
    D.χ (modelHandleMap hk (handleHeight D) (handleRadius D) (attachingSphereInclusion k (n-k) u))
  congr 1
  simp only [attachingModelPoint,norm_zero]
  simp [attachingNormalScale,modelHandleMap,attachingSphereInclusion,closedCellCenter,cellBoundaryInclusion]

theorem attachingSphere_range_subset_tube (D : MorseChart n k hk c I f) :
    range (attachingSphereAt D)⊆attachingTubeSet D := by
  rintro _ ⟨u,rfl⟩
  rw [←attachingTube_zero_section D u]
  exact attachingTubeMap_mem D _

/-- The index-three attaching S² has its actual rank-two normal product
inside the ORIGINAL lower Morse level, with the old attaching zero section. -/
theorem indexThree_attaching_product_neighborhood
    {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ (MorseModel 5) H} {f : X→ℝ} {c : ℝ}
    (D : MorseChart 5 3 (by decide) c I f) :
    0<handleRadius D ∧ IsOpen (attachingTubeSet D) ∧
    range (attachingSphereAt D)⊆attachingTubeSet D ∧
    ∃E : ({y : EuclideanSpace ℝ (Fin 2) // ‖y‖<handleRadius D} × CellBoundary 3) ≃ₜ attachingTubeSet D,
      (∀w, (E w).val=attachingTubeMap D w) ∧
      (∀u, (E (⟨0,by simpa using beltNormalRadius_pos D⟩,u)).val=attachingSphereAt D u) :=
  ⟨beltNormalRadius_pos D,isOpen_attachingTubeSet D,attachingSphere_range_subset_tube D,
    attachingTubeHomeomorph D,fun _ => rfl,attachingTube_zero_section D⟩

end Poincare4D.ActualMorseLevelSpheres
