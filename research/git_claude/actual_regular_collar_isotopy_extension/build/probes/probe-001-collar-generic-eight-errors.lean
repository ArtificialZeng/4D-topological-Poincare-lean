import CollarTarget
import Radius

/-!
# CL-ACTUAL-REGULAR-COLLAR-ISOTOPY-EXTENSION (N4d.4c producer): proofs

1. **The cutoff.** `collarCutoff s₋ ι₋ ι₊ s₊ h = σ((h − s₋)/(ι₋ − s₋)) · σ((s₊ − h)/(s₊ − ι₊))`, with
   `σ = Real.smoothTransition`. It is C∞, takes values in `[0, 1]`, vanishes off `(s₋, s₊)`, and equals `1` on
   `[ι₋, ι₊]`.
2. **The product family.** `collarFamily` is `(h, x) ↦ (h, Ψ (t χ(h)) x)` on `Ioo a b × X`, a genuine jointly C∞
   family of diffeomorphisms. It is the identity off the compact `[s₋, s₊] × K` because `Ψ 0 = id` and `Ψ` is
   supported in `K`.
3. **The extension.** DG `exists_isotopy_extension_of_isCompact` acts through the chart `F⁻¹ ∘ (O-inclusion)⁻¹`,
   whose target is the WHOLE product. The compactness of the support comes from the closed subinterval times `K`
   inside the open domain; no global properness of `F` is used.
4. **The flow collar.** `flowCollar` is `(h, x) ↦ flow x (s − h)` with inverse `y ↦ (g y, flow y (g y − s))`. It is
   built from the SAME `B.dynamics` (joint smoothness, value law, additivity, `flow · 0 = id`) and from the smooth
   submanifold structure of the level (`actualFullLevel_native_inclusion_smooth`,
   `actualFullLevel_contMDiff_factor`).
5. **Raw consumer.** The SAME N3/N4a witnesses. The collar height interval is `(s − ε₃, c₃ − δ₃)` inside the regular
   band. EACH N4d.4a tube transport is extended by its own call of the generic theorem.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularCollarIsotopyExtension
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3)
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
local notation "subtypeValPD" => DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal

/-! ## The cutoff -/

/-- The C∞ cutoff `σ((h − s₋)/(ι₋ − s₋)) · σ((s₊ − h)/(s₊ − ι₊))`. -/
def collarCutoff (sm im ip sp : ℝ) (h : ℝ) : ℝ :=
  Real.smoothTransition ((h - sm) / (im - sm)) * Real.smoothTransition ((sp - h) / (sp - ip))

section Cutoff
variable {sm im ip sp : ℝ}

theorem contDiff_collarCutoff : ContDiff ℝ ∞ (collarCutoff sm im ip sp) := by
  unfold collarCutoff
  exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

theorem collarCutoff_mem (h : ℝ) : 0 ≤ collarCutoff sm im ip sp h ∧ collarCutoff sm im ip sp h ≤ 1 := by
  unfold collarCutoff
  have h1 := Real.smoothTransition.nonneg ((h - sm) / (im - sm))
  have h2 := Real.smoothTransition.le_one ((h - sm) / (im - sm))
  have h3 := Real.smoothTransition.nonneg ((sp - h) / (sp - ip))
  have h4 := Real.smoothTransition.le_one ((sp - h) / (sp - ip))
  exact ⟨mul_nonneg h1 h3, by nlinarith⟩

theorem collarCutoff_out (hsi : sm < im) (hip : ip < sp) {h : ℝ} (hh : h ∉ Ioo sm sp) :
    collarCutoff sm im ip sp h = 0 := by
  unfold collarCutoff
  rcases not_and_or.mp (show ¬(sm < h ∧ h < sp) from hh) with h1 | h1
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
      zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
      mul_zero]

theorem collarCutoff_one (hsi : sm < im) (hip : ip < sp) {h : ℝ} (hh : h ∈ Icc im ip) :
    collarCutoff sm im ip sp h = 1 := by
  unfold collarCutoff
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith [hh.1])),
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith [hh.2])), mul_one]
end Cutoff

/-! ## The generic collar extension -/

section Generic
variable {E HW W EX HX X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HW]
  [TopologicalSpace W] [ChartedSpace HW W] {I : ModelWithCorners ℝ E HW}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX] [TopologicalSpace X] [ChartedSpace HX X]
  {IX : ModelWithCorners ℝ EX HX}

theorem diffeo_symm_eq_of' {M : Type} [TopologicalSpace M] [ChartedSpace HW M] (e : M ≃ₘ⟮I, I⟯ M) {x y : M}
    (h : e x = y) : e.symm y = x := by
  rw [← h]; exact e.symm_apply_apply x

variable {a b : ℝ} (Ψ : ℝ → (X ≃ₘ⟮IX, IX⟯ X))
  (hΨs : ContMDiff (𝓘(ℝ,ℝ).prod IX) IX ∞ (fun z : ℝ × X => Ψ z.1 z.2))
  (hΨis : ContMDiff (𝓘(ℝ,ℝ).prod IX) IX ∞ (fun z : ℝ × X => (Ψ z.1).symm z.2))
  (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)

theorem contMDiff_collarScale :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓘(ℝ,ℝ).prod IX)) (𝓘(ℝ,ℝ).prod IX) ∞
      (fun z : ℝ × (collarInterval a b × X) => (z.1 * χ z.2.1.val, z.2.2)) := by
  have h1 : ContMDiff (𝓘(ℝ,ℝ).prod (𝓘(ℝ,ℝ).prod IX)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : ℝ × (collarInterval a b × X) => (z.1, z.2.1.val)) :=
    contMDiff_fst.prodMk_space ((contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := collarInterval a b)).comp
      (contMDiff_fst.comp contMDiff_snd))
  have h2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => q.1 * χ q.2) := contDiff_fst.mul (hχ.comp contDiff_snd)
  exact (h2.contMDiff.comp h1).prodMk (contMDiff_snd.comp contMDiff_snd)

/-- The product family `(h, x) ↦ (h, Ψ (t χ(h)) x)` of the collar domain. -/
def collarFamily (t : ℝ) :
    (collarInterval a b × X) ≃ₘ⟮𝓘(ℝ,ℝ).prod IX, 𝓘(ℝ,ℝ).prod IX⟯ (collarInterval a b × X) where
  toFun p := (p.1, Ψ (t * χ p.1.val) p.2)
  invFun p := (p.1, (Ψ (t * χ p.1.val)).symm p.2)
  left_inv _ := Prod.ext rfl ((Ψ _).symm_apply_apply _)
  right_inv _ := Prod.ext rfl ((Ψ _).apply_symm_apply _)
  contMDiff_toFun :=
    contMDiff_fst.prodMk ((hΨs.comp (contMDiff_collarScale χ hχ)).comp (contMDiff_const.prodMk contMDiff_id))
  contMDiff_invFun :=
    contMDiff_fst.prodMk ((hΨis.comp (contMDiff_collarScale χ hχ)).comp (contMDiff_const.prodMk contMDiff_id))

theorem collarFamily_apply (t : ℝ) (p : collarInterval a b × X) :
    collarFamily Ψ hΨs hΨis χ hχ t p = (p.1, Ψ (t * χ p.1.val) p.2) := rfl

theorem collarFamily_symm_apply (t : ℝ) (p : collarInterval a b × X) :
    (collarFamily Ψ hΨs hΨis χ hχ t).symm p = (p.1, (Ψ (t * χ p.1.val)).symm p.2) := rfl
end Generic

theorem collarIsotopyExtensionTarget_holds : collarIsotopyExtensionTarget := by
  intro E HW W EX HX X _ _ _ _ _ _ I _ _ _ _ _ IX a b O F s hs K hK Ψ hΨ0 hΨs hΨis hΨfix
  obtain ⟨has, hsb⟩ := hs
  set d := min (s - a) (b - s) with hd
  have hd0 : 0 < d := lt_min (by linarith) (by linarith)
  have hda : d ≤ s - a := min_le_left _ _
  have hdb : d ≤ b - s := min_le_right _ _
  set sm := s - d / 2 with hsm
  set im := s - d / 4 with him
  set ip := s + d / 4 with hip
  set sp := s + d / 2 with hsp
  have hsmi : sm < im := by linarith
  have hipp : ip < sp := by linarith
  set χ := collarCutoff sm im ip sp with hχdef
  have hχ : ContDiff ℝ ∞ χ := contDiff_collarCutoff
  have hχout : ∀ h : ℝ, h ∉ Ioo sm sp → χ h = 0 := fun h hh => collarCutoff_out hsmi hipp hh
  have hχone : ∀ h ∈ Icc im ip, χ h = 1 := fun h hh => collarCutoff_one hsmi hipp hh
  have hcut : a < sm ∧ sm < s ∧ s < sp ∧ sp < b ∧ ContDiff ℝ ∞ χ ∧ (∀ h : ℝ, 0 ≤ χ h ∧ χ h ≤ 1) ∧
      (∀ h : ℝ, h ∉ Ioo sm sp → χ h = 0) ∧
      (∃ ιm ιp : ℝ, sm < ιm ∧ ιm < s ∧ s < ιp ∧ ιp < sp ∧ ∀ h ∈ Icc ιm ιp, χ h = 1) :=
    ⟨by linarith, by linarith, by linarith, by linarith, hχ, fun h => collarCutoff_mem h, hχout,
      ⟨im, ip, hsmi, by linarith, by linarith, hipp, hχone⟩⟩
  -- the support set and its set-builder form
  set Kp : Set (collarInterval a b × X) := {p | p.1.val ∈ Icc sm sp ∧ p.2 ∈ K} with hKpdef
  rcases isEmpty_or_nonempty X with hX | hX
  · -- an empty level: the identity isotopy does everything
    refine ⟨sm, sp, χ, fun _ => Diffeomorph.refl I W ∞, ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcut
    have hempty : collarSupport O F sm sp K = ∅ := by
      ext y; simp only [collarSupport, mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨p, -⟩; exact isEmptyElim p.2
    have hOempty : ∀ y : W, y ∉ O := fun y hy => isEmptyElim (F.symm ⟨y, hy⟩).2
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, rfl, contMDiff_snd, contMDiff_snd, fun _ p => isEmptyElim p.2,
      fun _ p => isEmptyElim p.2, fun _ p => isEmptyElim p.2, by rw [hempty]; exact isCompact_empty,
      by rw [hempty]; exact empty_subset _, fun _ _ _ => ⟨rfl, rfl⟩, fun _ y hy => absurd hy (hOempty y),
      fun _ y hy => absurd hy (hOempty y), fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨x₀⟩ := hX
    have hO : Nonempty O := ⟨F (⟨s, has, hsb⟩, x₀)⟩
    let D := collarFamily Ψ hΨs hΨis χ hχ
    let c := (subtypeValPD (I := I) O hO).symm.trans F.symm.toPartialDiffeomorph
    have hctgt : ∀ p : collarInterval a b × X, p ∈ c.target := fun _ => ⟨mem_univ _, mem_univ _⟩
    have hKp : IsCompact Kp := by
      have hb : IsCompact {h : collarInterval a b | h.val ∈ Icc sm sp} := by
        rw [Subtype.isCompact_iff]
        have he : Subtype.val '' {h : collarInterval a b | h.val ∈ Icc sm sp} = Icc sm sp := by
          ext h
          constructor
          · rintro ⟨h', hh', rfl⟩; exact hh'
          · intro hh
            exact ⟨⟨h, show h ∈ Ioo a b from ⟨by linarith [hh.1], by linarith [hh.2]⟩⟩, hh, rfl⟩
        rw [he]; exact isCompact_Icc
      have hprod : Kp = {h : collarInterval a b | h.val ∈ Icc sm sp} ×ˢ K := by
        ext p; simp [hKpdef]
      rw [hprod]; exact hb.prod hK
    have hfix : ∀ (t : ℝ) (p : collarInterval a b × X), p ∉ Kp → D t p = p := by
      intro t p hp
      refine Prod.ext rfl ?_
      show Ψ (t * χ p.1.val) p.2 = p.2
      by_cases h1 : p.1.val ∈ Icc sm sp
      · have h2 : p.2 ∉ K := fun h2 => hp ⟨h1, h2⟩
        exact (hΨfix _ _ h2).1
      · rw [hχout _ (fun h => h1 (Ioo_subset_Icc_self h)), mul_zero, hΨ0]; rfl
    have hD : ContMDiff (𝓘(ℝ,ℝ).prod (𝓘(ℝ,ℝ).prod IX)) (𝓘(ℝ,ℝ).prod IX) ∞
        (fun z : ℝ × (collarInterval a b × X) => D z.1 z.2) :=
      (contMDiff_fst.comp contMDiff_snd).prodMk (hΨs.comp (contMDiff_collarScale χ hχ))
    have hDi : ContMDiff (𝓘(ℝ,ℝ).prod (𝓘(ℝ,ℝ).prod IX)) (𝓘(ℝ,ℝ).prod IX) ∞
        (fun z : ℝ × (collarInterval a b × X) => (D z.1).symm z.2) :=
      (contMDiff_fst.comp contMDiff_snd).prodMk (hΨis.comp (contMDiff_collarScale χ hχ))
    obtain ⟨Hc, hHs, hHis, hHsrc, hconj1, hconj2, hrefl, hKc, hKsub, hKfix⟩ :=
      PartialDiffeomorph.exists_isotopy_extension_of_isCompact c D hD hDi hKp (fun p _ => hctgt p) hfix
    have hD0 : D 0 = Diffeomorph.refl (𝓘(ℝ,ℝ).prod IX) (collarInterval a b × X) ∞ := by
      refine Diffeomorph.ext fun p => Prod.ext rfl ?_
      show Ψ (0 * χ p.1.val) p.2 = p.2
      rw [zero_mul, hΨ0]; rfl
    have hsupp : collarSupport O F sm sp K = c.symm '' Kp := by
      ext y
      constructor
      · rintro ⟨p, h1, h2, rfl⟩; exact ⟨p, ⟨h1, h2⟩, rfl⟩
      · rintro ⟨p, ⟨h1, h2⟩, rfl⟩; exact ⟨p, h1, h2, rfl⟩
    have hform : ∀ (t : ℝ) (p : collarInterval a b × X), Hc t (F p).val = (F (D t p)).val :=
      fun t p => hconj1 t p (hctgt p)
    have hforminv : ∀ (t : ℝ) (p : collarInterval a b × X), (Hc t).symm (F p).val = (F ((D t).symm p)).val := by
      intro t p
      apply diffeo_symm_eq_of'
      rw [hform, Diffeomorph.apply_symm_apply]
    have hFsurj : ∀ (y : W) (hy : y ∈ O), (F (F.symm ⟨y, hy⟩)).val = y := fun y hy =>
      congrArg Subtype.val (F.apply_symm_apply ⟨y, hy⟩)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcut
    refine ⟨sm, sp, χ, Hc, h1, h2, h3, h4, h5, h6, h7, h8, hrefl 0 hD0, hHs, hHis, hform, hforminv, ?_,
      by rw [hsupp]; exact hKc, ?_, by rw [hsupp]; exact hKfix, ?_, ?_, ?_⟩
    · intro t p hp
      rw [hform]
      show (F (p.1, Ψ (t * χ p.1.val) p.2)).val = _
      rw [hp, mul_one]
    · rintro y ⟨p, -, -, rfl⟩; exact (F p).property
    · intro t y hy
      have e1 := hform t (F.symm ⟨y, hy⟩)
      rw [hFsurj y hy] at e1
      have hmem : Hc t y ∈ O := by rw [e1]; exact (F _).property
      refine ⟨hmem, ?_⟩
      have he : (⟨Hc t y, hmem⟩ : O) = F (D t (F.symm ⟨y, hy⟩)) := Subtype.ext e1
      rw [he, Diffeomorph.symm_apply_apply]
      rfl
    · intro t y hy
      have e1 := hforminv t (F.symm ⟨y, hy⟩)
      rw [hFsurj y hy] at e1
      have hmem : (Hc t).symm y ∈ O := by rw [e1]; exact (F _).property
      refine ⟨hmem, ?_⟩
      have he : (⟨(Hc t).symm y, hmem⟩ : O) = F ((D t).symm (F.symm ⟨y, hy⟩)) := Subtype.ext e1
      rw [he, Diffeomorph.symm_apply_apply]
      rfl
    · intro Z hZ t y hy
      have hyS : y ∉ c.symm '' Kp := by
        rw [← hsupp]; exact fun h => (Set.disjoint_left.mp hZ) hy h
      exact hKfix t y hyS

end Poincare4D.ActualRegularCollarIsotopyExtension
