import BeltNormalCoordinates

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

/-- Genuine open normal disk, chosen entirely from the original Morse chart. -/
abbrev BeltNormalDisk (D : MorseChart n k hk c I f) :=
  {x : EuclideanSpace ℝ (Fin k) // ‖x‖<handleRadius D}

abbrev BeltTubeDomain (D : MorseChart n k hk c I f) :=
  BeltNormalDisk D × CellBoundary (n-k)

abbrev BeltLevel (D : MorseChart n k hk c I f) :=
  {z : X // f z=c+(handleRadius D)^2/2}

theorem beltModelPoint_mem_source (D : MorseChart n k hk c I f) (w : BeltTubeDomain D) :
    beltModelPoint hk (handleRadius D) w.1.val w.2∈D.χ.source := by
  apply D.closedBall_subset_source
  exact (beltModelPoint_inside D _ w.1.property w.2).le.trans
    ((half_le_self (lt_min D.radius_pos D.smoothRadius_pos).le).trans (min_le_left _ _))

/-- The actual explicit tube map into the literal original positive level. -/
def beltTubeMap (D : MorseChart n k hk c I f) (w : BeltTubeDomain D) : BeltLevel D :=
  ⟨D.χ (beltModelPoint hk (handleRadius D) w.1.val w.2),by
    rw [D.normalForm_on _ ((beltModelPoint_inside D _ w.1.property w.2).le.trans
      ((half_le_self (lt_min D.radius_pos D.smoothRadius_pos).le).trans (min_le_left _ _)))]
    exact beltModelPoint_value hk c _ _ _⟩

/-- This target is described by the ORIGINAL inverse chart and radii,
independently of the desired tube image. -/
def beltTubeSet (D : MorseChart n k hk c I f) : Set (BeltLevel D) :=
  {z | z.val∈D.χ.target ∧
    morseNorm n (D.χ.symm z.val)<min D.R D.smoothRadius/2 ∧
    ‖negPart hk (D.χ.symm z.val)‖<handleRadius D}

theorem beltTubeMap_mem (D : MorseChart n k hk c I f) (w : BeltTubeDomain D) :
    beltTubeMap D w∈beltTubeSet D := by
  have hs := beltModelPoint_mem_source D w
  refine ⟨D.χ.map_source hs,?_,?_⟩
  · simpa only [beltTubeMap,D.χ.left_inv hs] using
      beltModelPoint_inside D w.1.val w.1.property w.2
  · simpa only [beltTubeMap,D.χ.left_inv hs,beltModelPoint_negative] using w.1.property

/-- Exact model-coordinate balance on the geometric target. -/
theorem beltTubeSet_balance (D : MorseChart n k hk c I f) (z : beltTubeSet D) :
    ‖posPart hk (D.χ.symm z.val.val)‖^2=
      (handleRadius D)^2+‖negPart hk (D.χ.symm z.val.val)‖^2 := by
  have hR : morseNorm n (D.χ.symm z.val.val)≤D.R :=
    z.property.2.1.le.trans
      ((half_le_self (lt_min D.radius_pos D.smoothRadius_pos).le).trans (min_le_left _ _))
  have hf := D.normalForm_on (D.χ.symm z.val.val) hR
  rw [D.χ.right_inv z.property.1,morseNormalForm_split] at hf
  have hz := z.val.property
  linarith

/-- Inverse normal coordinates land in the actual reference unit sphere. -/
theorem beltTubeSet_direction_norm (D : MorseChart n k hk c I f) (z : beltTubeSet D) :
    ‖(beltModelCoordinates hk (handleRadius D) (D.χ.symm z.val.val)).2‖=1 := by
  have hpos : 0<Real.sqrt ((handleRadius D)^2+‖negPart hk (D.χ.symm z.val.val)‖^2) := by
    have hr := beltNormalRadius_pos D
    positivity
  have heq : Real.sqrt ((handleRadius D)^2+‖negPart hk (D.χ.symm z.val.val)‖^2)=
      ‖posPart hk (D.χ.symm z.val.val)‖ := by
    rw [←beltTubeSet_balance D z,Real.sqrt_sq (norm_nonneg _)]
  change ‖(Real.sqrt ((handleRadius D)^2+‖negPart hk (D.χ.symm z.val.val)‖^2))⁻¹ •
    posPart hk (D.χ.symm z.val.val)‖=1
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (Real.sqrt_nonneg _),←heq,
    inv_mul_cancel₀ hpos.ne']

/-- The inverse is an explicit projection and normalized positive coordinate. -/
def beltTubeInverse (D : MorseChart n k hk c I f) (z : beltTubeSet D) : BeltTubeDomain D :=
  (⟨(beltModelCoordinates hk (handleRadius D) (D.χ.symm z.val.val)).1,z.property.2.2⟩,
   ⟨(beltModelCoordinates hk (handleRadius D) (D.χ.symm z.val.val)).2,
      beltTubeSet_direction_norm D z⟩)

def beltTubeMapToSet (D : MorseChart n k hk c I f) (w : BeltTubeDomain D) : beltTubeSet D :=
  ⟨beltTubeMap D w,beltTubeMap_mem D w⟩

theorem beltTube_left_inv (D : MorseChart n k hk c I f) (w : BeltTubeDomain D) :
    beltTubeInverse D (beltTubeMapToSet D w)=w := by
  have hs := beltModelPoint_mem_source D w
  have hcoords := beltModelCoordinates_point hk (beltNormalRadius_pos D) w.1.val w.2
  apply Prod.ext
  · apply Subtype.ext
    change (beltModelCoordinates hk (handleRadius D)
      (D.χ.symm (D.χ (beltModelPoint hk (handleRadius D) w.1.val w.2)))).1=w.1.val
    rw [D.χ.left_inv hs]
    exact congrArg Prod.fst hcoords
  · apply Subtype.ext
    change (beltModelCoordinates hk (handleRadius D)
      (D.χ.symm (D.χ (beltModelPoint hk (handleRadius D) w.1.val w.2)))).2=w.2.val
    rw [D.χ.left_inv hs]
    exact congrArg Prod.snd hcoords

theorem beltTube_right_inv (D : MorseChart n k hk c I f) (z : beltTubeSet D) :
    beltTubeMapToSet D (beltTubeInverse D z)=z := by
  apply Subtype.ext
  apply Subtype.ext
  change D.χ (recombine hk (negPart hk (D.χ.symm z.val.val))
    ((Real.sqrt ((handleRadius D)^2+‖negPart hk (D.χ.symm z.val.val)‖^2)) •
      ((Real.sqrt ((handleRadius D)^2+‖negPart hk (D.χ.symm z.val.val)‖^2))⁻¹ •
        posPart hk (D.χ.symm z.val.val))))=z.val.val
  have hpos : 0<Real.sqrt ((handleRadius D)^2+‖negPart hk (D.χ.symm z.val.val)‖^2) := by
    have hr := beltNormalRadius_pos D
    positivity
  rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul,recombine_decompose,
    D.χ.right_inv z.property.1]

theorem continuous_beltTubeMapToSet (D : MorseChart n k hk c I f) :
    Continuous (beltTubeMapToSet D) := by
  have hleft : Continuous (fun w : BeltTubeDomain D => w.1.val) :=
    continuous_subtype_val.comp (continuous_fst : Continuous (fun w : BeltTubeDomain D => w.1))
  have hpre : Continuous (fun w : BeltTubeDomain D =>
      ((w.1.val : EuclideanSpace ℝ (Fin k)),w.2)) := hleft.prodMk continuous_snd
  have hmodel : Continuous (fun p : EuclideanSpace ℝ (Fin k) × CellBoundary (n-k) =>
      beltModelPoint hk (handleRadius D) p.1 p.2) :=
    continuous_beltModelPoint hk (handleRadius D)
  have hm : Continuous (fun w : BeltTubeDomain D =>
      beltModelPoint hk (handleRadius D) w.1.val w.2) := by
    simpa only [Function.comp_def] using hmodel.comp hpre
  have hactual : Continuous (fun w : BeltTubeDomain D =>
      D.χ (beltModelPoint hk (handleRadius D) w.1.val w.2)) := by
    apply continuousOn_univ.mp
    exact D.χ.continuousOn_toFun.comp hm.continuousOn (fun w _ => beltModelPoint_mem_source D w)
  exact (hactual.subtype_mk _).subtype_mk _

theorem continuous_beltTubeInverse (D : MorseChart n k hk c I f) :
    Continuous (beltTubeInverse D) := by
  have hval : Continuous (fun z : beltTubeSet D => z.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hchi : Continuous (fun z : beltTubeSet D => D.χ.symm z.val.val) := by
    apply continuousOn_univ.mp
    exact D.χ.symm.continuousOn_toFun.comp hval.continuousOn (fun z _ => z.property.1)
  have hc := (continuous_beltModelCoordinates hk (beltNormalRadius_pos D)).comp hchi
  exact ((continuous_fst.comp hc).subtype_mk _).prodMk
    ((continuous_snd.comp hc).subtype_mk _)

/-- A real product parametrization and inverse, constructed from D alone. -/
def beltTubeHomeomorph (D : MorseChart n k hk c I f) :
    BeltTubeDomain D ≃ₜ beltTubeSet D where
  toFun := beltTubeMapToSet D
  invFun := beltTubeInverse D
  left_inv := beltTube_left_inv D
  right_inv := beltTube_right_inv D
  continuous_toFun := continuous_beltTubeMapToSet D
  continuous_invFun := continuous_beltTubeInverse D

theorem isOpen_beltTubeSet (D : MorseChart n k hk c I f) : IsOpen (beltTubeSet D) := by
  have hO : IsOpen {z : BeltLevel D | z.val∈D.χ.target} :=
    D.χ.open_target.preimage continuous_subtype_val
  have hchi : ContinuousOn (fun z : BeltLevel D => D.χ.symm z.val)
      {z | z.val∈D.χ.target} :=
    D.χ.symm.continuousOn_toFun.comp continuous_subtype_val.continuousOn (fun _ hz => hz)
  have hnorm : Continuous (morseNorm n) :=
    continuous_norm.comp (PiLp.continuous_toLp 2 _)
  have hmodel : IsOpen {y : MorseModel n | morseNorm n y<min D.R D.smoothRadius/2 ∧
      ‖negPart hk y‖<handleRadius D} :=
    (isOpen_lt hnorm continuous_const).inter
      (isOpen_lt (continuous_negPart hk).norm continuous_const)
  exact hchi.isOpen_inter_preimage hO hmodel

/-- The product zero section is EXACTLY the old actual closed-handle belt. -/
theorem beltTube_zero_section (D : MorseChart n k hk c I f) (v : CellBoundary (n-k)) :
    beltTubeMap D (⟨0,by simpa using beltNormalRadius_pos D⟩,v)=beltSphereAt D v := by
  apply Subtype.ext
  change D.χ (beltModelPoint hk (handleRadius D) 0 v)=
    D.χ (modelHandleMap hk (handleHeight D) (handleRadius D) (beltSphereInclusion k (n-k) v))
  congr 1
  simp [beltModelPoint,modelHandleMap,beltSphereInclusion,closedCellCenter,
    cellBoundaryInclusion,Real.sqrt_sq (beltNormalRadius_pos D).le]

theorem beltSphere_range_subset_tube (D : MorseChart n k hk c I f) :
    range (beltSphereAt D)⊆beltTubeSet D := by
  rintro _ ⟨v,rfl⟩
  rw [←beltTube_zero_section D v]
  exact beltTubeMap_mem D _

/-- Exact rank-two topological normal product for an index-two handle in five
dimensions. No desired framing, tube, global regularity, or duality is assumed. -/
theorem indexTwo_belt_product_neighborhood
    {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ (MorseModel 5) H} {f : X→ℝ} {c : ℝ}
    (D : MorseChart 5 2 (by decide) c I f) :
    0<handleRadius D ∧ IsOpen (beltTubeSet D) ∧ range (beltSphereAt D)⊆beltTubeSet D ∧
    ∃E : ({x : EuclideanSpace ℝ (Fin 2) // ‖x‖<handleRadius D} × CellBoundary 3) ≃ₜ beltTubeSet D,
      (∀w, (E w).val=beltTubeMap D w) ∧
      (∀v, (E (⟨0,by simpa using beltNormalRadius_pos D⟩,v)).val=beltSphereAt D v) :=
  ⟨beltNormalRadius_pos D,isOpen_beltTubeSet D,beltSphere_range_subset_tube D,
    beltTubeHomeomorph D,fun _ => rfl,beltTube_zero_section D⟩

end Poincare4D.ActualMorseLevelSpheres
