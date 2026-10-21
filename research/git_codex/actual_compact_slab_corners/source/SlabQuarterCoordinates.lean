import CompactSlabCornerModel

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCompactSlabCorners
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport
open ActualRegularFootOpenCornerChart NativeLevelRestriction

/-- Exact identification of a real nonnegative normal with the canonical
one-dimensional halfspace; no nonlinear corner rounding is used. -/
def nonnegativeHalfLine : NonnegativeNormal ≃ₜ EuclideanHalfSpace 1 where
  toFun t := ⟨(t:ℝ) • EuclideanSpace.single 0 1,by
    change 0≤((t:ℝ) • EuclideanSpace.single (0:Fin 1) (1:ℝ)) 0
    simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, ite_true, mul_one]
    exact t.property⟩
  invFun u := ⟨u.val 0,u.property⟩
  left_inv t := by apply Subtype.ext; simp
  right_inv u := by
    apply Subtype.ext
    ext i
    rw [Subsingleton.elim i 0]
    simp
  continuous_toFun := by
    have h : Continuous (fun t : NonnegativeNormal => (t:ℝ) • EuclideanSpace.single (0:Fin 1) (1:ℝ)) :=
      continuous_subtype_val.smul continuous_const
    exact h.subtype_mk (fun t => by
      change 0≤((t:ℝ) • EuclideanSpace.single (0:Fin 1) (1:ℝ)) 0
      simp only [PiLp.smul_apply,PiLp.single_apply,smul_eq_mul,ite_true,mul_one]
      exact t.property)
  continuous_invFun := ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).subtype_mk _

abbrev BandFoot (δ : ℝ) := {q : OpenFootModel // q.1.1∈Icc (0:ℝ) δ}

/-- The full closed height interval and original physical half-line are
kept as independent factors of the same five-dimensional model. -/
def bandFootProduct (δ : ℝ) : BandFoot δ ≃ₜ (Icc (0:ℝ) δ ×
    (EuclideanSpace ℝ (Fin 3) × EuclideanHalfSpace 1)) where
  toFun q := (⟨q.val.1.1,q.property⟩,(q.val.1.2,nonnegativeHalfLine q.val.2))
  invFun q := ⟨((q.1.val,q.2.1),nonnegativeHalfLine.symm q.2.2),q.1.property⟩
  left_inv q := by
    apply Subtype.ext
    exact Prod.ext (Prod.ext rfl rfl) (nonnegativeHalfLine.left_inv q.val.2)
  right_inv q := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact nonnegativeHalfLine.right_inv q.2.2
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def quarterLeftChart (δ : ℝ) (hδ : 0<δ) : OpenPartialHomeomorph (BandFoot δ) Corner5 :=
  letI : Fact ((0:ℝ)<δ) := ⟨hδ⟩
  (bandFootProduct δ).toOpenPartialHomeomorph.trans
    ((IccLeftChart 0 δ).prod (OpenPartialHomeomorph.refl _))

theorem quarterLeftChart_source (δ : ℝ) (hδ : 0<δ) (q : BandFoot δ) :
    q∈(quarterLeftChart δ hδ).source ↔ q.val.1.1<δ := by
  change (True ∧ (q.val.1.1<δ ∧ True)) ↔ _
  tauto

theorem quarterLeftChart_readout (δ : ℝ) (hδ : 0<δ) (q : BandFoot δ) :
    ((quarterLeftChart δ hδ q).1.val 0=q.val.1.1) ∧
      (quarterLeftChart δ hδ q).2.1=q.val.1.2 ∧
      (quarterLeftChart δ hδ q).2.2.val 0=(q.val.2:ℝ) := by
  exact ⟨by change q.val.1.1-0=q.val.1.1; ring,rfl,by simp [quarterLeftChart,bandFootProduct,nonnegativeHalfLine]⟩

theorem quarterLeftChart_inverse_readout (δ : ℝ) (hδ : 0<δ) (u : Corner5)
    (hu : u∈(quarterLeftChart δ hδ).target) :
    ((quarterLeftChart δ hδ).symm u).val=
      ((u.1.val 0,u.2.1),⟨u.2.2.val 0,u.2.2.property⟩) := by
  have h := (quarterLeftChart δ hδ).right_inv hu
  have hr := quarterLeftChart_readout δ hδ ((quarterLeftChart δ hδ).symm u)
  rw [h] at hr
  exact Prod.ext (Prod.ext hr.1.symm hr.2.1.symm) (Subtype.ext hr.2.2.symm)

private def predicateHomeomorph {X : Type} [TopologicalSpace X] (A : X→Prop) :
    {x // A x} ≃ₜ {x // A x=True} :=
  Homeomorph.setCongr (by ext x; simp)

variable {X : Type} [TopologicalSpace X]

private theorem bandPredicateEq (e : OpenPartialHomeomorph X OpenFootModel)
    (g : X→ℝ) (a b : ℝ) (hread : ∀x∈e.source,(e x).1.1=g x-a) :
    ∀x∈e.source,((e x).1.1∈Icc (0:ℝ) (b-a))=(g x∈Icc a b) := by
  intro x hx
  apply propext
  rw [hread x hx]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

/-- Reuse the existing genuine fiber restriction with target type Prop.
This keeps the complete closed band, not an open interior proxy. -/
def closedBandRestriction (e : OpenPartialHomeomorph X OpenFootModel)
    (g : X→ℝ) (a b : ℝ) (hread : ∀x∈e.source,(e x).1.1=g x-a)
    (x₀ : X) (hx₀ : x₀∈e.source) (hband : g x₀∈Icc a b) :
    OpenPartialHomeomorph {x // g x∈Icc a b} (BandFoot (b-a)) :=
  (predicateHomeomorph (fun x => g x∈Icc a b)).toOpenPartialHomeomorph.trans
    ((levelRestriction e (fun x => g x∈Icc a b) (fun q => q.1.1∈Icc (0:ℝ) (b-a)) True
      (bandPredicateEq e g a b hread) x₀ hx₀ (propext (iff_true_intro hband))).trans
      (predicateHomeomorph (fun q : OpenFootModel => q.1.1∈Icc (0:ℝ) (b-a))).symm.toOpenPartialHomeomorph)

theorem closedBandRestriction_source (e : OpenPartialHomeomorph X OpenFootModel)
    (g : X→ℝ) (a b : ℝ) (hread : ∀x∈e.source,(e x).1.1=g x-a)
    (x₀ : X) (hx₀ : x₀∈e.source) (hband : g x₀∈Icc a b)
    (x : {x // g x∈Icc a b}) :
    x∈(closedBandRestriction e g a b hread x₀ hx₀ hband).source ↔ x.val∈e.source := by
  change (True ∧ (x.val∈e.source ∧ True)) ↔ _
  tauto

theorem closedBandRestriction_apply_val (e : OpenPartialHomeomorph X OpenFootModel)
    (g : X→ℝ) (a b : ℝ) (hread : ∀x∈e.source,(e x).1.1=g x-a)
    (x₀ : X) (hx₀ : x₀∈e.source) (hband : g x₀∈Icc a b)
    (x : {x // g x∈Icc a b}) (hx : x.val∈e.source) :
    (closedBandRestriction e g a b hread x₀ hx₀ hband x).val=e x.val := by
  exact levelRestriction_apply_val e (fun x => g x∈Icc a b)
    (fun q => q.1.1∈Icc (0:ℝ) (b-a)) True (bandPredicateEq e g a b hread)
    x₀ hx₀ (propext (iff_true_intro hband)) _ hx

theorem closedBandRestriction_inverse_val (e : OpenPartialHomeomorph X OpenFootModel)
    (g : X→ℝ) (a b : ℝ) (hread : ∀x∈e.source,(e x).1.1=g x-a)
    (x₀ : X) (hx₀ : x₀∈e.source) (hband : g x₀∈Icc a b)
    (u : BandFoot (b-a))
    (hu : u∈(closedBandRestriction e g a b hread x₀ hx₀ hband).target) :
    ((closedBandRestriction e g a b hread x₀ hx₀ hband).symm u).val=e.symm u.val := by
  apply levelRestriction_symm_apply_val e (fun x => g x∈Icc a b)
    (fun q => q.1.1∈Icc (0:ℝ) (b-a)) True (bandPredicateEq e g a b hread)
    x₀ hx₀ (propext (iff_true_intro hband))
  exact hu.1.2

end Poincare4D.ActualCompactSlabCorners
