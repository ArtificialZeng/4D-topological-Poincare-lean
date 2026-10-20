import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section

open Set

namespace Poincare4D.RelativeHalfHandleHeightShear

/-- The three-dimensional transverse Euclidean factor of the regular-foot
coordinate chart. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The relative half-handle corner carrier in a regular-foot chart: a height
coordinate `y` coupled to the normal half-line `t ≥ 0`, with transverse
coordinate `z`. -/
abbrev Q : Type := (ℝ × E3) × Set.Ici (0 : ℝ)

/-- The ambient chart space before imposing the half-space condition `t ≥ 0`. -/
abbrev Ambient : Type := (ℝ × E3) × ℝ

/-- Forget the half-space condition, viewing the corner carrier inside the
ambient chart space. -/
def toAmbient (q : Q) : Ambient := ((q.1.1, q.1.2), (q.2 : ℝ))

/-- The forward formula of the exact compensating height shear. -/
def shearFun (q : Q) : Q := ((q.1.1 - (q.2 : ℝ), q.1.2), q.2)

/-- The explicit inverse formula of the height shear. -/
def shearInvFun (q : Q) : Q := ((q.1.1 + (q.2 : ℝ), q.1.2), q.2)

theorem shear_left_inv (q : Q) : shearInvFun (shearFun q) = q := by
  obtain ⟨⟨y, z⟩, t⟩ := q
  simp [shearFun, shearInvFun]

theorem shear_right_inv (q : Q) : shearFun (shearInvFun q) = q := by
  obtain ⟨⟨y, z⟩, t⟩ := q
  simp [shearFun, shearInvFun]

theorem continuous_shearFun : Continuous shearFun := by
  have h1 : Continuous (fun q : Q => q.1.1) := continuous_fst.fst
  have h2 : Continuous (fun q : Q => (q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have h4 : Continuous (fun q : Q => q.1.2) := continuous_fst.snd
  have h5 : Continuous
      (fun q : Q => ((q.1.1 - (q.2 : ℝ), q.1.2), q.2)) :=
    ((h1.sub h2).prodMk h4).prodMk continuous_snd
  change Continuous (fun q : Q => ((q.1.1 - (q.2 : ℝ), q.1.2), q.2))
  exact h5

theorem continuous_shearInvFun : Continuous shearInvFun := by
  have h1 : Continuous (fun q : Q => q.1.1) := continuous_fst.fst
  have h2 : Continuous (fun q : Q => (q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have h4 : Continuous (fun q : Q => q.1.2) := continuous_fst.snd
  have h5 : Continuous
      (fun q : Q => ((q.1.1 + (q.2 : ℝ), q.1.2), q.2)) :=
    ((h1.add h2).prodMk h4).prodMk continuous_snd
  change Continuous (fun q : Q => ((q.1.1 + (q.2 : ℝ), q.1.2), q.2))
  exact h5

/-- The exact compensating height shear in a regular foot chart,
`((y,z),t) ↦ ((y-t,z),t)`. -/
def shear : Q ≃ₜ Q where
  toFun := shearFun
  invFun := shearInvFun
  left_inv := shear_left_inv
  right_inv := shear_right_inv
  continuous_toFun := continuous_shearFun
  continuous_invFun := continuous_shearInvFun

/-- The ambient linear shear on `(ℝ × E3) × ℝ`, with unrestricted height. -/
def ambientShear (q : Ambient) : Ambient := ((q.1.1 - q.2, q.1.2), q.2)

/-- The explicit inverse ambient linear shear. -/
def ambientShearInv (q : Ambient) : Ambient := ((q.1.1 + q.2, q.1.2), q.2)

@[simp]
theorem shear_apply (q : Q) :
    shear q = ((q.1.1 - (q.2 : ℝ), q.1.2), q.2) := rfl

@[simp]
theorem shear_symm_apply (q : Q) :
    shear.symm q = ((q.1.1 + (q.2 : ℝ), q.1.2), q.2) := rfl

@[simp]
theorem shear_fst (q : Q) : (shear q).1.1 = q.1.1 - (q.2 : ℝ) := rfl

@[simp]
theorem shear_snd (q : Q) : (shear q).1.2 = q.1.2 := rfl

@[simp]
theorem shear_normal (q : Q) : (shear q).2 = q.2 := rfl

@[simp]
theorem shear_symm_fst (q : Q) : (shear.symm q).1.1 = q.1.1 + (q.2 : ℝ) := rfl

@[simp]
theorem shear_symm_snd (q : Q) : (shear.symm q).1.2 = q.1.2 := rfl

@[simp]
theorem shear_symm_normal (q : Q) : (shear.symm q).2 = q.2 := rfl

theorem shear_symm_fst_shear (q : Q) :
    (shear.symm (shear q)).1.1 = q.1.1 := by
  simp

theorem shear_fst_symm (q : Q) :
    (shear (shear.symm q)).1.1 = q.1.1 := by
  simp

@[simp]
theorem toAmbient_shear (q : Q) :
    toAmbient (shear q) = ambientShear (toAmbient q) := rfl

@[simp]
theorem toAmbient_shear_symm (q : Q) :
    toAmbient (shear.symm q) = ambientShearInv (toAmbient q) := rfl

theorem toAmbient_injective : Function.Injective toAmbient := by
  rintro ⟨⟨y, z⟩, t⟩ ⟨⟨y', z'⟩, t'⟩ h
  simp only [toAmbient, Prod.mk.injEq] at h
  obtain ⟨⟨hy, hz⟩, ht⟩ := h
  have htt : t = t' := Subtype.ext ht
  subst hy
  subst hz
  subst htt
  rfl

/-- The physical boundary of the corner carrier, where the normal coordinate
vanishes. -/
def physicalBoundary : Set Q := {q | (q.2 : ℝ) = 0}

/-- The total height in the regular-foot chart, `y + t`. -/
def totalHeight (q : Q) : ℝ := q.1.1 + (q.2 : ℝ)

/-- The closed source box of radius `r` around the foot. -/
def sourceBox (r : ℝ) : Set Q :=
  {q | |q.1.1| ≤ r ∧ ‖q.1.2‖ ≤ r ∧ (q.2 : ℝ) ≤ r}

/-- The open chart target box of radius `a`. -/
def targetOpenBox (a : ℝ) : Set Ambient :=
  {q | |q.1.1| < a ∧ ‖q.1.2‖ < a ∧ q.2 < a}

/-- The ambient closed half-space `t ≥ 0` whose intersection with the chart is
the corner carrier. -/
def cornerHalfSpace : Set Ambient := {q | 0 ≤ q.2}

theorem shear_physicalBoundary_iff (q : Q) :
    shear q ∈ physicalBoundary ↔ q ∈ physicalBoundary := by
  simp [physicalBoundary]

theorem shear_preimage_physicalBoundary :
    shear ⁻¹' physicalBoundary = physicalBoundary := by
  ext q
  exact shear_physicalBoundary_iff q

theorem shear_image_physicalBoundary :
    shear '' physicalBoundary = physicalBoundary := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (shear_physicalBoundary_iff p).mp hp
  · intro hq
    refine ⟨shear.symm q, ?_, by simp⟩
    rw [← shear_physicalBoundary_iff (shear.symm q)]
    simpa using hq

theorem shear_eq_self_of_normal_eq_zero (q : Q)
    (h0 : (q.2 : ℝ) = 0) : shear q = q := by
  rw [shear_apply]
  simp [h0]

theorem totalHeight_shear (q : Q) : totalHeight (shear q) = q.1.1 := by
  simp [totalHeight]

theorem shear_preimage_totalHeight_nonneg :
    shear ⁻¹' {q : Q | 0 ≤ totalHeight q} = {q : Q | 0 ≤ q.1.1} := by
  ext q
  change 0 ≤ totalHeight (shear q) ↔ 0 ≤ q.1.1
  rw [totalHeight_shear]

theorem totalHeight_shear_eq_zero_iff (q : Q) :
    totalHeight (shear q) = 0 ↔ q.1.1 = 0 := by
  rw [totalHeight_shear]

theorem abs_fst_shear_le {r : ℝ} {q : Q}
    (hy : |q.1.1| ≤ r) (ht : (q.2 : ℝ) ≤ r) :
    |(shear q).1.1| ≤ 2 * r := by
  have ht0 : 0 ≤ (q.2 : ℝ) := q.2.2
  have htabs : |(q.2 : ℝ)| = (q.2 : ℝ) := abs_of_nonneg ht0
  rw [shear_fst]
  calc
    |q.1.1 - (q.2 : ℝ)| ≤ |q.1.1| + |(q.2 : ℝ)| := by
      simpa [sub_eq_add_neg] using abs_add_le q.1.1 (-(q.2 : ℝ))
    _ ≤ r + r := add_le_add hy (by rw [htabs]; exact ht)
    _ = 2 * r := by ring

theorem norm_snd_shear_le {r : ℝ} {q : Q} (hz : ‖q.1.2‖ ≤ r) :
    ‖(shear q).1.2‖ ≤ r := by
  simpa using hz

theorem normal_shear_bounds {r : ℝ} {q : Q} (ht : (q.2 : ℝ) ≤ r) :
    0 ≤ ((shear q).2 : ℝ) ∧ ((shear q).2 : ℝ) ≤ r ∧
      |((shear q).2 : ℝ)| ≤ r := by
  have h0 : 0 ≤ ((shear q).2 : ℝ) := (shear q).2.2
  have ht' : ((shear q).2 : ℝ) ≤ r := by simpa using ht
  exact ⟨h0, ht', by rw [abs_of_nonneg h0]; exact ht'⟩

theorem shear_bounds {r : ℝ} (_hr : 0 ≤ r) {q : Q}
    (hy : |q.1.1| ≤ r) (hz : ‖q.1.2‖ ≤ r) (ht : (q.2 : ℝ) ≤ r) :
    |(shear q).1.1| ≤ 2 * r ∧ ‖(shear q).1.2‖ ≤ r ∧
      0 ≤ ((shear q).2 : ℝ) ∧ ((shear q).2 : ℝ) ≤ r ∧
      |((shear q).2 : ℝ)| ≤ r := by
  obtain ⟨h0, hle, habs⟩ := normal_shear_bounds ht
  exact ⟨abs_fst_shear_le hy ht, norm_snd_shear_le hz, h0, hle, habs⟩

theorem shear_maps_sourceBox_into_targetOpenBox {a r : ℝ} (_ha : 0 < a)
    (hr : 0 < r) (h2r : 2 * r < a) :
    ∀ q : Q, q ∈ sourceBox r → toAmbient (shear q) ∈ targetOpenBox a := by
  intro q hq
  obtain ⟨hy, hz, ht⟩ := hq
  have h_abs : |(shear q).1.1| ≤ 2 * r := abs_fst_shear_le hy ht
  have h_snd : ‖(shear q).1.2‖ ≤ r := norm_snd_shear_le hz
  have h_norm : ((shear q).2 : ℝ) ≤ r := by simpa using ht
  exact ⟨lt_of_le_of_lt h_abs h2r,
    lt_of_le_of_lt h_snd (by linarith),
    lt_of_le_of_lt h_norm (by linarith)⟩

theorem ambientShear_ambientShearInv (q : Ambient) :
    ambientShear (ambientShearInv q) = q := by
  ext <;> simp [ambientShear, ambientShearInv]

theorem ambientShearInv_ambientShear (q : Ambient) :
    ambientShearInv (ambientShear q) = q := by
  ext <;> simp [ambientShear, ambientShearInv]

theorem ambientShear_comp_ambientShearInv :
    ambientShear ∘ ambientShearInv = id := by
  funext q
  exact ambientShear_ambientShearInv q

theorem ambientShearInv_comp_ambientShear :
    ambientShearInv ∘ ambientShear = id := by
  funext q
  exact ambientShearInv_ambientShear q

theorem contDiff_ambientShear : ContDiff ℝ ⊤ ambientShear := by
  have h1 : ContDiff ℝ ⊤ (fun q : Ambient => q.1.1) := contDiff_fst.fst
  have h2 : ContDiff ℝ ⊤ (fun q : Ambient => q.2) := contDiff_snd
  have h4 : ContDiff ℝ ⊤ (fun q : Ambient => q.1.2) := contDiff_fst.snd
  have h5 : ContDiff ℝ ⊤
      (fun q : Ambient => (((q.1.1 - q.2, q.1.2) : ℝ × E3), q.2)) :=
    ((h1.sub h2).prodMk h4).prodMk h2
  change ContDiff ℝ ⊤ (fun q : Ambient => ((q.1.1 - q.2, q.1.2), q.2))
  exact h5

theorem contDiff_ambientShearInv : ContDiff ℝ ⊤ ambientShearInv := by
  have h1 : ContDiff ℝ ⊤ (fun q : Ambient => q.1.1) := contDiff_fst.fst
  have h2 : ContDiff ℝ ⊤ (fun q : Ambient => q.2) := contDiff_snd
  have h4 : ContDiff ℝ ⊤ (fun q : Ambient => q.1.2) := contDiff_fst.snd
  have h5 : ContDiff ℝ ⊤
      (fun q : Ambient => (((q.1.1 + q.2, q.1.2) : ℝ × E3), q.2)) :=
    ((h1.add h2).prodMk h4).prodMk h2
  change ContDiff ℝ ⊤ (fun q : Ambient => ((q.1.1 + q.2, q.1.2), q.2))
  exact h5

theorem contDiffOn_ambientShear_corner :
    ContDiffOn ℝ ⊤ ambientShear cornerHalfSpace :=
  contDiff_ambientShear.contDiffOn

theorem contDiffOn_ambientShearInv_corner :
    ContDiffOn ℝ ⊤ ambientShearInv cornerHalfSpace :=
  contDiff_ambientShearInv.contDiffOn

theorem ambientShear_preimage_cornerHalfSpace :
    ambientShear ⁻¹' cornerHalfSpace = cornerHalfSpace := by
  ext q
  simp [cornerHalfSpace, ambientShear]

theorem ambientShearInv_preimage_cornerHalfSpace :
    ambientShearInv ⁻¹' cornerHalfSpace = cornerHalfSpace := by
  ext q
  simp [cornerHalfSpace, ambientShearInv]

end Poincare4D.RelativeHalfHandleHeightShear
