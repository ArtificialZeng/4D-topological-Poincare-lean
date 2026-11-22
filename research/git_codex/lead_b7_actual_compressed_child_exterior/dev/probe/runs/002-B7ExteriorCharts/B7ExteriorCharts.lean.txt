import B7Theorem42ActualPlacement

/-! Joint descent in the actual phase windows of the original collar. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Topology
namespace Poincare4D.B7Exterior
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage)
open SmoothStageLead SeamCompression B7BBranch

variable {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}

/-- Real phase shifts by any integer act trivially on the actual image. -/
theorem gamma_eq_phase (C : SeamCollar B s) {p q : ℂ × ℂ} (hp : p ∈ seamModel s.delta C.ε)
    (hz : q.2 = p.2) (ht : q.1.im = p.1.im) {n : ℤ} (hr : q.1.re = p.1.re + n) :
    C.Γ q = C.Γ p := by
  let f := fun u : ℝ => C.Γ (⟨u, p.1.im⟩, p.2)
  have hf : Function.Periodic f 1 := by
    intro u
    have he : (⟨u, p.1.im⟩ : ℂ) + 1 = ⟨u + 1, p.1.im⟩ := Complex.ext (by simp) (by simp)
    have hm : (⟨u, p.1.im⟩, p.2) ∈ seamModel s.delta C.ε := hp
    simpa only [f, he] using C.periodic _ hm
  have hq : (⟨p.1.re + n,p.1.im⟩,p.2) = q :=
    Prod.ext (Complex.ext hr.symm ht.symm) hz.symm
  simpa only [f, mul_one, hq, Complex.eta] using hf.int_mul n p.1.re

private theorem in_center_window (q : ℂ × ℂ) : q ∈ phaseWindow q.1.re := by
  change |q.1.re - q.1.re| < 1 / 4
  norm_num

theorem continuousOn_gamma (C : SeamCollar B s) : ContinuousOn C.Γ (seamModel s.delta C.ε) := by
  intro q hq
  have hw : IsOpen (phaseWindow q.1.re) :=
    isOpen_lt ((Complex.continuous_re.comp continuous_fst).sub continuous_const).abs continuous_const
  have hc : ContinuousOn C.Γ (seamModel s.delta C.ε ∩ phaseWindow q.1.re) :=
    continuousOn_iff_continuous_domRestrict.mpr (C.emb _).continuous
  exact (hc q ⟨hq,in_center_window q⟩).mono_of_mem_nhdsWithin (Filter.inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (hw.mem_nhds (in_center_window q))))

section Descent
variable {P X : Type} {A : Set (ℂ × ℂ)} (C : SeamCollar B s)

/-- Descend functions that have the same value on all lifts of the same collar point. -/
def descend (A : Set (ℂ × ℂ)) (f : P × (ℂ × ℂ) → X) (p : P × Stage Q (m + 1)) : X :=
  f (p.1,Function.invFunOn C.Γ A p.2)

theorem descend_apply {f : P × (ℂ × ℂ) → X}
    (hEq : ∀ t ⦃p q⦄, p ∈ A → q ∈ A → C.Γ p = C.Γ q → f (t,p) = f (t,q))
    (t : P) {q : ℂ × ℂ} (hq : q ∈ A) : descend C A f (t,C.Γ q) = f (t,q) :=
  hEq t (Function.invFunOn_apply_mem hq) hq (Function.invFunOn_apply_eq hq)

/-- The genuine open phase embeddings give joint continuity on the entire actual image. -/
theorem continuousOn_descend [TopologicalSpace P] [TopologicalSpace X] {f : P × (ℂ × ℂ) → X}
    (hA : A ⊆ seamModel s.delta C.ε)
    (hInvariant : ∀ ⦃p q : ℂ × ℂ⦄, p ∈ A → q.2 = p.2 → q.1.im = p.1.im → q ∈ A)
    (hEq : ∀ t ⦃p q⦄, p ∈ A → q ∈ A → C.Γ p = C.Γ q → f (t,p) = f (t,q))
    (hf : ContinuousOn f (univ ×ˢ A)) : ContinuousOn (descend C A f) (univ ×ˢ (C.Γ '' A)) := by
  rintro ⟨t,y⟩ ⟨_,q,hq,rfl⟩
  let W := seamModel s.delta C.ε ∩ phaseWindow q.1.re
  let ΓW := fun z : W => C.Γ z
  let g : P × W → P × Stage Q (m + 1) := Prod.map id ΓW
  let e : IsOpenEmbedding g := IsOpenEmbedding.id.prodMap (C.emb q.1.re)
  let V : Set (P × Stage Q (m + 1)) := univ ×ˢ (C.Γ '' A)
  let z : P × W := (t,⟨q,hA hq,in_center_window q⟩)
  let k : P × W → P × (ℂ × ℂ) := Prod.map id Subtype.val
  have hpre : MapsTo k (g ⁻¹' V) (univ ×ˢ A) := by
    rintro ⟨u,p⟩ ⟨_,w,hw,he⟩
    obtain ⟨hz,ht,_⟩ := C.inj w (hA hw) p p.property.1 he
    exact ⟨mem_univ _,hInvariant hw hz ht⟩
  have hc : ContinuousOn (descend C A f ∘ g) (g ⁻¹' V) := by
    apply (hf.comp (continuous_id.prodMap continuous_subtype_val).continuousOn hpre).congr
    intro p hp
    exact descend_apply C hEq p.1 (hpre hp).2
  have hl := hc z (show z ∈ g ⁻¹' V from ⟨mem_univ _,q,hq,rfl⟩)
  change ContinuousWithinAt (descend C A f) V (g z)
  unfold ContinuousWithinAt Filter.Tendsto at hl ⊢
  rw [← e.map_nhdsWithin_preimage_eq V z, Filter.map_map]
  exact hl

end Descent

theorem continuous_scale (h lam : ℝ) : Continuous (scale h lam) :=
  continuous_const.add ((continuous_const.mul continuous_id).div_const h)

theorem scale_at_zero (h lam : ℝ) : scale h lam 0 = lam := by simp [scale]

theorem scale_at_cutoff {h lam : ℝ} (hh : 0 < h) : scale h lam h = 1 := by
  rw [scale, mul_div_assoc, div_self hh.ne', mul_one]
  ring

theorem scale_lt_one {h lam t : ℝ} (hh : 0 < h) (hlt : lam < 1) (ht : t < h) :
    scale h lam t < 1 := by
  have hd : t / h < 1 := (div_lt_iff₀ hh).2 (by simpa only [one_mul] using ht)
  rw [scale,mul_div_assoc]
  have he := mul_lt_mul_of_pos_left hd (sub_pos.mpr hlt)
  linarith

end Poincare4D.B7Exterior
