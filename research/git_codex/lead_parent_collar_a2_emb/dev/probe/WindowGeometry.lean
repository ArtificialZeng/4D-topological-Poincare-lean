import PCEHalfCoordinates
import PCEBlockBoundary
import PCEManifoldID

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.ParentCollarLead.PCE

/-- The parent phase window, with its actual relative topology. -/
def windowDomain (δ ε τ : ℝ) : Set (ℂ × ℂ) :=
  parentSide δ ε ∩ SmoothStageLead.phaseWindow τ

def windowHalfDomain (δ ε τ : ℝ) : Set Half3 :=
  {p | (parentHalfCoordinates.symm p).val ∈ windowDomain δ ε τ}

/-- The phase window is relatively open even along the closed parent face. -/
theorem isOpen_windowHalfDomain (δ ε τ : ℝ) : IsOpen (windowHalfDomain δ ε τ) := by
  have he : windowHalfDomain δ ε τ =
      {p : Half3 | |(parentHalfCoordinates.symm p).val.1.im| < ε ∧
        ‖(parentHalfCoordinates.symm p).val.2‖ < δ + ε ∧
        |(parentHalfCoordinates.symm p).val.1.re - τ| < 1 / 4} := by
    ext p
    have hp : (parentHalfCoordinates.symm p).val.1.im ≤ 0 :=
      (parentHalfCoordinates.symm p).property
    change (((_ ∧ _ ∧ (_ ∨ _)) ∧ _) ∧ _) ↔ _
    simp only [mem_setOf_eq, SmoothStageLead.phaseWindow] at *
    tauto
  rw [he]
  have hc : Continuous (fun p : Half3 => (parentHalfCoordinates.symm p).val) :=
    continuous_subtype_val.comp parentHalfCoordinates.symm.continuous
  exact (isOpen_lt ((Complex.continuous_im.comp (continuous_fst.comp hc)).abs) continuous_const).inter
    ((isOpen_lt ((continuous_snd.comp hc).norm) continuous_const).inter
      (isOpen_lt (((Complex.continuous_re.comp (continuous_fst.comp hc)).sub continuous_const).abs)
        continuous_const))

/-- A literal identification of the original window with its product half-space domain. -/
def windowCoordinates (δ ε τ : ℝ) : windowDomain δ ε τ ≃ₜ windowHalfDomain δ ε τ where
  toFun q := ⟨parentHalfCoordinates ⟨q.val, q.property.1.2⟩, by
    change (parentHalfCoordinates.symm (parentHalfCoordinates ⟨q.val, q.property.1.2⟩)).val ∈ windowDomain δ ε τ
    simpa only [Homeomorph.symm_apply_apply] using q.property⟩
  invFun p := ⟨(parentHalfCoordinates.symm p.val).val, p.property⟩
  left_inv q := by apply Subtype.ext; simp
  right_inv p := by apply Subtype.ext; simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply parentHalfCoordinates.continuous.comp
    exact continuous_subtype_val.subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (parentHalfCoordinates.symm.continuous.comp continuous_subtype_val)

/-- Convert the actual block atlas to the product half-space used by reflection. -/
theorem block_product_halfspace_chart {n : ℕ} (sign : Fin n → Bool)
    (x : FiniteKinkPlumbing.Space sign) :
    ∃ e : OpenPartialHomeomorph (FiniteKinkPlumbing.Space sign) Half3,
      x ∈ e.source ∧ ∀ y ∈ e.source,
        y ∈ FiniteKinkBoundary.boundarySet sign ↔ (e y).2.val = 0 := by
  obtain ⟨d, hd, hr⟩ := block_halfspace_chart sign x
  let e := d.trans halfCoordinates.toOpenPartialHomeomorph
  refine ⟨e, ?_, ?_⟩
  · simpa [e] using hd
  · intro y hy
    have hyd : y ∈ d.source := by simpa [e] using hy
    exact hr y hyd

/-- Reflection invariance of domain supplies an open embedding on any open half-space domain. -/
theorem isOpenEmbedding_halfspace_restrict
    {Y : Type*} [TopologicalSpace Y] {U : Set Half3} (hU : IsOpen U)
    {f : Half3 → Y} (hf : ContinuousOn f U) (hinj : InjOn f U)
    (hcharts : ∀ x ∈ U, ∃ e : OpenPartialHomeomorph Y Half3,
      f x ∈ e.source ∧ ∀ z ∈ U, f z ∈ e.source →
        ((e (f z)).2.val = 0 ↔ z.2.val = 0)) :
    IsOpenEmbedding (fun x : U => f x) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuousOn_iff_continuous_domRestrict.mp hf) ?_ ?_
  · intro x y hxy
    exact Subtype.ext (hinj x.property y.property hxy)
  · intro V hV
    have hVopen : IsOpen (Subtype.val '' V : Set Half3) := hU.isOpenMap_subtype_val V hV
    have hVU : (Subtype.val '' V : Set Half3) ⊆ U := by
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    have hopen := isOpen_image_of_halfspace_charts hVopen (hf.mono hVU) (hinj.mono hVU)
      (fun x hx => by
        obtain ⟨e, he, hb⟩ := hcharts x (hVU hx)
        exact ⟨e, he, fun z hz => hb z (hVU hz)⟩)
    simpa only [image_image, Function.comp_def] using hopen

end Poincare4D.ParentCollarLead.PCE
