import Submission.P4D.Port436
import Submission.P4D.ThreeHandleCollarRegions
import Submission.P4D.GoodPositionGluing
import Mathlib.Topology.Maps.Proper.Basic

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Function Poincare4D LashofThreeHandleGeometry LashofThreeHandleInitialPatch
open LashofHandleContract (RegularFamily Cube)
open scoped ContinuousMap

namespace LashofThreeHandleSeamGoodPosition

private def annulusInSource : TopologicalSpace.Opens M₁ :=
  ⟨{x | (3 / 4 : ℝ) < ‖x.val.1‖},
    isOpen_lt continuous_const
      (continuous_subtype_val.fst.norm)⟩

private def annulusEquiv : annulusInSource ≃ₜ innerAnnulus where
  toFun x := ⟨x.val.val, x.property, x.val.property⟩
  invFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The actual whole inner seam supplied by the initial patch produces an open
good-position cover. Compactness is used only for the parameter projection;
no uniform radial-width certificate or overlap-avoidance premise is needed.
The ambient K and initial patch endpoint remain explicit upstream inputs. -/
theorem exists_extension_of_seam_avoidance
    {P Q : Type*} [TopologicalSpace P] [CompactSpace P] [TopologicalSpace Q]
    (f : RegularFamily P M₁ Q) (h : RegularFamily P innerAnnulus collar)
    (τ : collar → Q) (hτ : IsLocalHomeomorph τ)
    (hfactor : ∀ p (x : innerAnnulus),
      f.eval (p,⟨x.val,x.property.2⟩) = τ (h.eval (p,x)))
    (H : (P × collar) ≃ₜ (P × collar))
    (hH : ∀ p (x : innerAnnulus), h.eval (p,x) =
      (H (p,⟨x.val,innerAnnulus_subset_collar x.property⟩)).2)
    (K : ((P × unitInterval) × collar) ≃ₜ ((P × unitInterval) × collar))
    (hp : ∀ z, (K z).1 = z.1) (D : Set collar) (hD : IsCompact D)
    (hfix : ∀ (q : P × unitInterval) x, x ∉ D → (K (q,x)).2 = x)
    (hseam : ∀ p (x : collar), ‖x.val.1‖ = 3 / 4 →
      ‖x.val.2‖ ≤ 5 / 4 → (H (p,x)).2 ∉ D) :
    ∃ F : RegularFamily (P × unitInterval) M₁ Q,
      (∀ p x, F.eval ((p,0),x) = f.eval (p,x)) ∧
      (∀ q (x : innerAnnulus), F.eval (q,⟨x.val,x.property.2⟩) =
        τ (LashofGoodPosition.adjustment K hp q (h.eval (q.1,x)))) := by
  classical
  let bad : Set collar := {x | ∃ p : P, (H (p,x)).2 ∈ D}
  have hbad : IsClosed bad := by
    have hc := isClosedMap_snd_of_compactSpace
      ((fun z : P × collar => (H z).2) ⁻¹' D)
      (hD.isClosed.preimage H.continuous.snd)
    convert hc using 1
    ext x
    simp [bad, Set.mem_image, Set.mem_preimage]
  let good : Set Space := Subtype.val '' badᶜ
  have hgood : IsOpen good :=
    collar.isOpen.isOpenMap_subtype_val _ hbad.isOpen_compl
  let O : TopologicalSpace.Opens M₁ :=
    ⟨{x | ‖x.val.1‖ < (3 / 4 : ℝ) ∨ x.val ∈ good},
      (isOpen_lt (continuous_subtype_val.fst.norm) continuous_const).union
        (hgood.preimage continuous_subtype_val)⟩
  have hcover : (annulusInSource : Set M₁) ∪ O = univ := by
    apply eq_univ_of_forall
    intro x
    rcases lt_trichotomy (3 / 4 : ℝ) ‖x.val.1‖ with hi | he | ho
    · exact Or.inl hi
    · apply Or.inr
      apply Or.inr
      have hxcol : x.val ∈ collar := by
        refine ⟨?_, ?_, ?_⟩ <;> linarith [x.property.1, x.property.2]
      refine ⟨⟨x.val,hxcol⟩, ?_, rfl⟩
      intro hb
      obtain ⟨p,hpD⟩ := hb
      exact hseam p ⟨x.val,hxcol⟩ he.symm x.property.2.le hpD
    · exact Or.inr (Or.inl ho)
  let hv : RegularFamily P annulusInSource collar :=
    ⟨⟨fun z => h.eval (z.1,annulusEquiv z.2),
      h.eval.continuous.comp
        (continuous_fst.prodMk (annulusEquiv.continuous.comp continuous_snd))⟩,
      h.regular.comp
        ((Homeomorph.refl P).prodCongr annulusEquiv).isLocalHomeomorph⟩
  have hfac (p : P) (x : annulusInSource) :
      f.eval (p,x.val) = τ (hv.eval (p,x)) := hfactor p (annulusEquiv x)
  have havoid (p : P) (x : annulusInSource) (hx : x.val ∈ O) :
      hv.eval (p,x) ∉ D := by
    rcases hx with hlo | hgoodx
    · exact False.elim ((not_lt_of_ge x.property.le) hlo)
    · obtain ⟨y,hy,he⟩ := hgoodx
      have hey : y = ⟨(annulusEquiv x).val,innerAnnulus_subset_collar
          (annulusEquiv x).property⟩ := Subtype.ext he
      change h.eval (p,annulusEquiv x) ∉ D
      rw [hH p (annulusEquiv x), ← hey]
      exact fun hmem => hy ⟨p,hmem⟩
  obtain ⟨F,hfront,hlocal,_hout,_hmatch⟩ :=
    LashofGoodPosition.exists_good_position_extension annulusInSource O hcover
      f hv τ hτ hfac K hp D hfix havoid
  refine ⟨F,hfront,?_⟩
  intro q x
  exact hlocal q (annulusEquiv.symm x)

end LashofThreeHandleSeamGoodPosition
