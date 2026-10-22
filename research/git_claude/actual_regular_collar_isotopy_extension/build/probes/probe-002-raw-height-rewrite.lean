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
  · have h2 : (h - sm) / (im - sm) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    rw [Real.smoothTransition.zero_of_nonpos h2, zero_mul]
  · have h2 : (sp - h) / (sp - ip) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    rw [Real.smoothTransition.zero_of_nonpos h2, mul_zero]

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

variable {a b : ℝ} (Ψ : ℝ → (X ≃ₘ⟮IX, IX⟯ X)) (χ : ℝ → ℝ)

theorem contMDiff_collarScale (hχ : ContDiff ℝ ∞ χ) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓘(ℝ,ℝ).prod IX)) (𝓘(ℝ,ℝ).prod IX) ∞
      (fun z : ℝ × (collarInterval a b × X) => (z.1 * χ z.2.1.val, z.2.2)) := by
  have h1 : ContMDiff (𝓘(ℝ,ℝ).prod (𝓘(ℝ,ℝ).prod IX)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : ℝ × (collarInterval a b × X) => (z.1, z.2.1.val)) :=
    contMDiff_fst.prodMk_space ((contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := collarInterval a b)).comp
      (contMDiff_fst.comp contMDiff_snd))
  have h2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => q.1 * χ q.2) := contDiff_fst.mul (hχ.comp contDiff_snd)
  exact (h2.contMDiff.comp h1).prodMk (contMDiff_snd.comp contMDiff_snd)

/-- The product family `(h, x) ↦ (h, Ψ (t χ(h)) x)` of the collar domain. -/
def collarFamily (hΨs : ContMDiff (𝓘(ℝ,ℝ).prod IX) IX ∞ (fun z : ℝ × X => Ψ z.1 z.2))
    (hΨis : ContMDiff (𝓘(ℝ,ℝ).prod IX) IX ∞ (fun z : ℝ × X => (Ψ z.1).symm z.2)) (hχ : ContDiff ℝ ∞ χ) (t : ℝ) :
    (collarInterval a b × X) ≃ₘ⟮𝓘(ℝ,ℝ).prod IX, 𝓘(ℝ,ℝ).prod IX⟯ (collarInterval a b × X) where
  toFun p := (p.1, Ψ (t * χ p.1.val) p.2)
  invFun p := (p.1, (Ψ (t * χ p.1.val)).symm p.2)
  left_inv _ := Prod.ext rfl ((Ψ _).symm_apply_apply _)
  right_inv _ := Prod.ext rfl ((Ψ _).apply_symm_apply _)
  contMDiff_toFun :=
    contMDiff_fst.prodMk ((hΨs.comp (contMDiff_collarScale χ hχ)).comp (contMDiff_const.prodMk contMDiff_id))
  contMDiff_invFun :=
    contMDiff_fst.prodMk ((hΨis.comp (contMDiff_collarScale χ hχ)).comp (contMDiff_const.prodMk contMDiff_id))

theorem collarFamily_apply (hΨs : ContMDiff (𝓘(ℝ,ℝ).prod IX) IX ∞ (fun z : ℝ × X => Ψ z.1 z.2))
    (hΨis : ContMDiff (𝓘(ℝ,ℝ).prod IX) IX ∞ (fun z : ℝ × X => (Ψ z.1).symm z.2)) (hχ : ContDiff ℝ ∞ χ) (t : ℝ)
    (p : collarInterval a b × X) :
    collarFamily Ψ χ hΨs hΨis hχ t p = (p.1, Ψ (t * χ p.1.val) p.2) := rfl

theorem collarFamily_symm_apply (hΨs : ContMDiff (𝓘(ℝ,ℝ).prod IX) IX ∞ (fun z : ℝ × X => Ψ z.1 z.2))
    (hΨis : ContMDiff (𝓘(ℝ,ℝ).prod IX) IX ∞ (fun z : ℝ × X => (Ψ z.1).symm z.2)) (hχ : ContDiff ℝ ∞ χ) (t : ℝ)
    (p : collarInterval a b × X) :
    (collarFamily Ψ χ hΨs hΨis hχ t).symm p = (p.1, (Ψ (t * χ p.1.val)).symm p.2) := rfl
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
      ext y
      exact ⟨fun ⟨p, _⟩ => isEmptyElim p.2, fun h => h.elim⟩
    have hOempty : ∀ y : W, y ∉ O := fun y hy => isEmptyElim (F.symm ⟨y, hy⟩).2
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, rfl, contMDiff_snd, contMDiff_snd, fun _ p => isEmptyElim p.2,
      fun _ p => isEmptyElim p.2, fun _ p => isEmptyElim p.2, by rw [hempty]; exact isCompact_empty,
      by rw [hempty]; exact empty_subset _, fun _ _ _ => ⟨rfl, rfl⟩, fun _ y hy => absurd hy (hOempty y),
      fun _ y hy => absurd hy (hOempty y), fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨x₀⟩ := hX
    have hO : Nonempty O := ⟨F (⟨s, has, hsb⟩, x₀)⟩
    let D := collarFamily (a := a) (b := b) Ψ χ hΨs hΨis hχ
    let c := (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := I) O hO).symm.trans F.symm.toPartialDiffeomorph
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

/-! ## The actual flow collar through a regular middle level -/

section FlowCollar
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport ActualRegularMiddleLevelSmooth
open ActualRegularMiddleLevelBoundary
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {lo hi : ℝ}

/-- The open collar region `g⁻¹(α, β)` of `W`. -/
def collarOpen (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (α β : ℝ) : Opens (CappedCylinder (U:Set P)) :=
  ⟨g ⁻¹' Ioo α β, hg.continuous.isOpen_preimage _ isOpen_Ioo⟩

variable {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {R : RegularBand U g lo hi}

theorem flowCollar_height (B : SmoothTransportFamily U g hg lo hi R) {s : ℝ} (hs : s ∈ Icc lo hi) {α β : ℝ}
    (hα : lo ≤ α) (hβ : β ≤ hi) (h : ℝ) (hh : h ∈ Ioo α β) (x : FullLevel U g s) :
    g (B.dynamics.flow x.val (s - h)) = h := by
  have h1 : g x.val ∈ Icc lo hi := by rw [x.property]; exact hs
  have h2 : g x.val - (s - h) ∈ Icc lo hi := by
    rw [x.property, sub_sub_cancel]; exact ⟨hα.trans hh.1.le, hh.2.le.trans hβ⟩
  rw [B.dynamics.value _ _ h1 h2, x.property, sub_sub_cancel]

theorem flowCollar_level (B : SmoothTransportFamily U g hg lo hi R) {s : ℝ} (hs : s ∈ Icc lo hi)
    (y : CappedCylinder (U:Set P)) (hy : g y ∈ Icc lo hi) : g (B.dynamics.flow y (g y - s)) = s := by
  have h2 : g y - (g y - s) ∈ Icc lo hi := by rw [sub_sub_cancel]; exact hs
  rw [B.dynamics.value _ _ hy h2, sub_sub_cancel]

theorem flow_flow (B : SmoothTransportFamily U g hg lo hi R) (x : CappedCylinder (U:Set P)) (t₁ t₂ : ℝ) :
    B.dynamics.flow (B.dynamics.flow x t₁) t₂ = B.dynamics.flow x (t₂ + t₁) := (B.dynamics.add x t₁ t₂).symm

/-- **The actual two-sided regular product collar** `(h, x) ↦ flow x (s − h)`, built from the SAME flow of `B`. -/
def flowCollar (B : SmoothTransportFamily U g hg lo hi R) (s : ℝ) (hs : s ∈ Icc lo hi) (α β : ℝ)
    (hα : lo ≤ α) (hβ : β ≤ hi) :
    letI := bandLevelChartedSpace R hg s hs
    (collarInterval α β × FullLevel U g s) ≃ₘ⟮𝓘(ℝ,ℝ).prod (𝓡∂ 4), nativeModel⟯ collarOpen hg α β :=
  letI := bandLevelChartedSpace R hg s hs
  { toFun := fun p => ⟨B.dynamics.flow p.2.val (s - p.1.val),
      show g _ ∈ Ioo α β by rw [flowCollar_height B hs hα hβ _ p.1.property p.2]; exact p.1.property⟩
    invFun := fun y => (⟨g y.val, y.property⟩, ⟨B.dynamics.flow y.val (g y.val - s),
      flowCollar_level B hs y.val ⟨hα.trans (y.property : g y.val ∈ Ioo α β).1.le,
        (y.property : g y.val ∈ Ioo α β).2.le.trans hβ⟩⟩)
    left_inv := fun p => by
      have hh := flowCollar_height B hs hα hβ _ p.1.property p.2
      refine Prod.ext (Subtype.ext hh) (Subtype.ext ?_)
      show B.dynamics.flow (B.dynamics.flow p.2.val (s - p.1.val))
        (g (B.dynamics.flow p.2.val (s - p.1.val)) - s) = p.2.val
      rw [hh, flow_flow, show p.1.val - s + (s - p.1.val) = 0 by ring, B.dynamics.zero]
    right_inv := fun y => by
      refine Subtype.ext ?_
      show B.dynamics.flow (B.dynamics.flow y.val (g y.val - s)) (s - g y.val) = y.val
      rw [flow_flow, show s - g y.val + (g y.val - s) = 0 by ring, B.dynamics.zero]
    contMDiff_toFun := by
      intro p
      refine (ContMDiffWithinAt.subtypeVal_comp_iff (collarOpen hg α β) _ univ p).mp ?_
      have h1 : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ 4)) (𝓘(ℝ,ℝ).prod nativeModel) ∞
          (fun q : collarInterval α β × FullLevel U g s => (s - q.1.val, q.2.val)) :=
        ((contDiff_const.sub contDiff_id).contMDiff.comp
          ((contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := collarInterval α β)).comp contMDiff_fst)).prodMk
          ((actualFullLevel_native_inclusion_smooth U g hg s (bandInteriorRegular R s hs) (bandBottomRegular R s hs)
            (bandTopRegular R s hs)).comp contMDiff_snd)
      exact (B.dynamics.smooth.comp h1) p
    contMDiff_invFun := by
      have h1 : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (fun y : collarOpen hg α β => g y.val) :=
        hg.comp (contMDiff_subtype_val (I := nativeModel) (U := collarOpen hg α β))
      have hfst : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞
          (fun y : collarOpen hg α β => (⟨g y.val, y.property⟩ : collarInterval α β)) := fun y =>
        (ContMDiffWithinAt.subtypeVal_comp_iff (collarInterval α β) _ univ y).mp (h1 y)
      have h2 : ContMDiff nativeModel nativeModel ∞
          (fun y : collarOpen hg α β => B.dynamics.flow y.val (g y.val - s)) :=
        B.dynamics.smooth.comp (((contDiff_id.sub contDiff_const).contMDiff.comp h1).prodMk
          (contMDiff_subtype_val (I := nativeModel) (U := collarOpen hg α β)))
      have hsnd := actualFullLevel_contMDiff_factor U g hg s (bandInteriorRegular R s hs) (bandBottomRegular R s hs)
        (bandTopRegular R s hs) le_rfl _ h2 (fun y => flowCollar_level B hs y.val
          ⟨hα.trans (y.property : g y.val ∈ Ioo α β).1.le, (y.property : g y.val ∈ Ioo α β).2.le.trans hβ⟩)
      exact hfst.prodMk hsnd }

theorem flowCollar_apply (B : SmoothTransportFamily U g hg lo hi R) (s : ℝ) (hs : s ∈ Icc lo hi) (α β : ℝ)
    (hα : lo ≤ α) (hβ : β ≤ hi) (p : collarInterval α β × FullLevel U g s) :
    letI := bandLevelChartedSpace R hg s hs
    (flowCollar B s hs α β hα hβ p).val = B.dynamics.flow p.2.val (s - p.1.val) := rfl

theorem flowCollar_symm_apply (B : SmoothTransportFamily U g hg lo hi R) (s : ℝ) (hs : s ∈ Icc lo hi) (α β : ℝ)
    (hα : lo ≤ α) (hβ : β ≤ hi) (y : CappedCylinder (U:Set P)) (hy : y ∈ collarOpen hg α β) :
    letI := bandLevelChartedSpace R hg s hs
    (((flowCollar B s hs α β hα hβ).symm ⟨y, hy⟩).1.val = g y ∧
      ((flowCollar B s hs α β hα hβ).symm ⟨y, hy⟩).2.val = B.dynamics.flow y (g y - s)) := ⟨rfl, rfl⟩
end FlowCollar

/-! ## N4d.4c raw consumer on the SAME original N3/N4a witnesses -/

section Raw
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary ActualRegularMiddleLevelSmooth ActualCommonLevelPair RelativeMarkedTrace
open ActualTubeCorrection FiniteCommonCriticalAttachments ActualPointwiseMarkedCrossing
open ActualIndexThreeIncomingMarking ActualTwoCriticalComposition FramedSphereTransport ActualMeridianLocalNormalForm
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open Poincare4D.ActualSmoothMorseNormalProducts (beltTubeOpen actualIndexTwoBeltTubeDiffeomorph
  actualIndexTwoBeltTubeDiffeomorph_apply_val)
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}


/-- **N4d.4c PROVED (raw consumer).** -/
theorem collarRawTarget_holds :
    collarRawTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) := by
  intro A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂, _, C₃, _, _, _, _, _, _, H₂, lo₃, hi₃, R₃, B₃, ε₃, L, _, Θ₂, Θ₃, _, _, hsl, _, _, _, _, _, _, _,
    _, hε₃, hlo₃, hshi₃, _, _, _, _, _, _, _, _, _, _, _, hmark1, hΘ3f, _, hmark2, _⟩ :=
    twoCriticalMarkedCompositionTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  have hδ₃ := C₃.scales.cut_eq
  have hsl' : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 < c₃ - C₃.scales.cut.δ := by
    rw [hδ₃]; exact hsl
  have hτ : c₃ - C₃.scales.cut.δ ∈ Icc lo₃ hi₃ := ⟨by linarith, hshi₃.le⟩
  have hs : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 ∈ Icc lo₃ hi₃ := ⟨by linarith, by linarith⟩
  have hχ := toIndexThree_χ (F.interior.D p₃.val) hk3 p₃.property
  have hRad := toIndexThree_handleRadius (F.interior.D p₃.val) hk3 p₃.property
  have hHt := toIndexThree_handleHeight (F.interior.D p₃.val) hk3 p₃.property
  have hR0 := beltNormalRadius_pos (F.interior.D p₃.val)
  have hsle := (C₃.scales.cut.d (.inl p₃)).s_le
  have hspos := (C₃.scales.cut.d (.inl p₃)).s_pos
  have hκ : handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s <
      9/8 * handleRadius (indexThreeChart F p₃ hk3) := by
    show _ < 9/8 * handleRadius (toIndexThree (F.interior.D p₃.val) hk3 p₃.property)
    rw [hRad]; nlinarith
  have hδpos : 0 < C₃.scales.cut.δ := C₃.scales.cut.δ_pos
  have hδE : C₃.scales.cut.δ < handleHeight (indexThreeChart F p₃ hk3) / 2 := by
    have h1 := (C₃.scales.cut.d (.inl p₃)).δ_small
    rw [C₃.scales.cut.δ_eq (.inl p₃), C₃.scales.cut.E_eq (.inl p₃)] at h1
    show _ < handleHeight (toIndexThree (F.interior.D p₃.val) hk3 p₃.property) / 2
    rw [hHt]; exact h1
  have hint : ∀ y ∈ (indexThreeChart F p₃ hk3).χ.source,
      nativeModel.IsInteriorPoint ((indexThreeChart F p₃ hk3).χ y) := by
    intro y hy
    have hy' : y ∈ (F.interior.D p₃.val).χ.source := by
      have : (indexThreeChart F p₃ hk3).χ = (F.interior.D p₃.val).χ := hχ
      rw [this] at hy; exact hy
    have : (indexThreeChart F p₃ hk3).χ y = (F.interior.D p₃.val).χ y := by
      show (toIndexThree (F.interior.D p₃.val) hk3 p₃.property).χ y = _
      rw [hχ]
    rw [this]
    exact F.interior.interior p₃.val _ ((F.interior.D p₃.val).χ.map_source hy')
  -- the SAME generic N4a producer: the SAME `Ts`
  obtain ⟨-, Oτ, Tτ, Os, Ts, hTf, -, -, -, hTsmap, hTsflow, hTsinv, -, hTint, hTends⟩ :=
    cutLevelTubeTarget_holds A₀.smooth (indexThreeChart F p₃ hk3) C₃.scales.cut.δ hδpos hδE hint R₃ B₃ hτ _ hs
  let _ := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) :=
    actualFullLevel_isManifold U g A₀.smooth _ (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs)
      (bandTopRegular R₃ _ hs)
  have hflow : ∀ z : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)), (Ts z).val.val =
      B₃.dynamics.flow ((F.interior.D p₃.val).χ (attachingModelPoint ActualSmoothMorseNormalProducts.three_le_five
        (Real.sqrt (2*C₃.scales.cut.δ)) z.1.val z.2))
        (c₃ - C₃.scales.cut.δ - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) := by
    intro z
    rw [hTsflow z]
    show B₃.dynamics.flow ((toIndexThree (F.interior.D p₃.val) hk3 p₃.property).χ _) _ = _
    rw [hχ]
  -- the FULL N3 incoming marking, every closed original parameter
  have hlower : ∀ (m : CellBoundary 3) (z : E2) (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)),
      C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet := by
    intro m z hz
    obtain ⟨-, hgv, -⟩ := hmark2 (Θ₃.symm (m, ⟨z, hz⟩))
    show g (C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩) ≤ c₃ - C₃.scales.cut.δ
    rw [hgv, hδ₃]
    exact le_rfl
  have hread : ∀ (m : CellBoundary 3) (z : E2) (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
        (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
      (hzr : ‖z‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3))
      (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
      (H₂ (L.symm ⟨_, h⟩)).val = (Ts (⟨z, hzr⟩, m)).val.val := by
    intro m z hz hzr h
    obtain ⟨hpt, -, hrest⟩ := hmark2 (Θ₃.symm (m, ⟨z, hz⟩))
    rw [Homeomorph.apply_symm_apply] at hpt
    obtain ⟨-, hH, -, -⟩ := hrest h
    rw [hH, hflow, hpt]
    congr 2
    simp only [attachingModelPoint]
    rw [Real.sq_sqrt (by positivity), hδ₃, show 2 * (C₃.scales.b / 4) = C₃.scales.b / 2 by ring, add_comm]
  -- the N1 outgoing marking of the SAME belt tube
  have hbeltΘ : ∀ (n : E2) (y : CellBoundary 3)
      (hκ₂ : n ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)))
      (hn : ‖n‖ < handleRadius (indexTwoChart F p₂ hk2)),
      (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨n, hκ₂⟩, y)).val⟩)).val =
        (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
          (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
          (⟨n, hn⟩, y)).val.val := by
    intro n y hκ₂ hn
    have h := (hmark1 (Θ₂.symm (⟨n, hκ₂⟩, y)) (⟨n, hn⟩, y) (by rw [Homeomorph.apply_symm_apply])
      (by rw [Homeomorph.apply_symm_apply])).1
    rw [h]
    exact congrArg Subtype.val (actualIndexTwoBeltTubeDiffeomorph_apply_val U g A₀.smooth (indexTwoChart F p₂ hk2)
      (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs) (⟨n, hn⟩, y)).symm
  have hOsends : ∀ y : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2), y ∈ Os →
      y.val ∉ range (bottom (U:Set P)) ∧ y.val ∉ range (top (U:Set P)) := by
    intro y hy
    have hyz : (Ts (Ts.symm ⟨y, hy⟩)).val = y := congrArg Subtype.val (Ts.apply_symm_apply ⟨y, hy⟩)
    obtain ⟨-, hb, ht⟩ := hTint (Ts.symm ⟨y, hy⟩)
    obtain ⟨heb, het⟩ := hTends (Ts.symm ⟨y, hy⟩)
    rw [← hyz]
    exact ⟨fun h => hb (heb.mp h), fun h => ht (het.mp h)⟩
  have hκ₃0 : 0 < handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s := mul_pos hR0 hspos
  have hκ₂r := ActualMarkedTubeRadiusTransport.kappa_two_lt_handleRadius F C₂ p₂ hk2
  have hκ₂0 : 0 < Real.sqrt (3*C₂.scales.b/4) := Real.sqrt_pos.2 (by have := C₂.scales.positive; positivity)
  have hbeltends : ∀ y : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
      y ∈ beltTubeOpen U g (indexTwoChart F p₂ hk2) →
      y.val ∉ range (bottom (U:Set P)) ∧ y.val ∉ range (top (U:Set P)) := by
    intro y hy
    have hyz := congrArg Subtype.val ((actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
      (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)).apply_symm_apply ⟨y, hy⟩)
    have h := ActualMarkedTubeRadiusTransport.beltTube_avoids_ends A₀ F p₂ hk2 R₃ hs ((actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth
      (indexTwoChart F p₂ hk2) (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs)
      (bandTopRegular R₃ _ hs)).symm ⟨y, hy⟩)
    rw [hyz] at h
    exact h
  have hα : lo₃ < c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃ := hlo₃
  have hαs : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃ < c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 := by
    linarith
  -- the collar through the middle level, from the SAME flow of `B₃`
  let Fc := flowCollar B₃ (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
    (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃) (c₃ - C₃.scales.cut.δ) hα.le hshi₃.le
  have hFc0 : ∀ x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
      (Fc (⟨c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2, hαs, hsl'⟩, x)).val = x.val := by
    intro x
    show B₃.dynamics.flow x.val (_ - _) = x.val
    rw [sub_self, B₃.dynamics.zero]
  have hsupp_ends : ∀ (Kx : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))),
      (∀ x ∈ Kx, x.val ∉ range (bottom (U:Set P)) ∧ x.val ∉ range (top (U:Set P))) →
      ∀ (sm sp : ℝ), ∀ y ∈ collarSupport (collarOpen A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃)
        (c₃ - C₃.scales.cut.δ)) Fc sm sp Kx, y ∉ range (bottom (U:Set P)) ∧ y ∉ range (top (U:Set P)) := by
    rintro Kx hKx sm sp y ⟨p, -, hp2, rfl⟩
    have he := hKx p.2 hp2
    have hflowends := B₃.dynamics.ends p.2.val (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - p.1.val)
    exact ⟨fun h => he.1 (hflowends.1.mp h), fun h => he.2 (hflowends.2.mp h)⟩
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, hflow, hκ₃0, hκ, hκ₂0, hκ₂r, hlower, hread,
    hbeltΘ, hOsends, hbeltends, c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃, c₃ - C₃.scales.cut.δ,
    collarOpen A₀.smooth _ _, Fc, hα, hαs, hsl', hshi₃, fun y => Iff.rfl,
    fun p => ⟨rfl, flowCollar_height B₃ hs hα.le hshi₃.le _ p.1.property p.2⟩, fun y hy => ⟨rfl, rfl⟩, ?_, ?_⟩
  · -- (A) the ATTACHING tube: its OWN transport, extended to `W`
    intro e he heκ
    obtain ⟨Rr, Φ, Ψ₃, K₃, hrad, hnat⟩ :=
      ActualMarkedTubeRadiusTransport.nativeRadiusTransportTarget_holds Os Ts e _ he heκ hκ
    obtain ⟨hΨ0, hΨs, hΨis, hKc, hKO, _, hKfix, _, _, _, _, _, hend, hendinv, _⟩ := id hnat
    obtain ⟨sM, sP, χ, Hc, hcol⟩ := collarIsotopyExtensionTarget_holds _ Fc _ ⟨hαs, hsl'⟩ K₃ hKc Ψ₃ hΨ0 hΨs hΨis
      hKfix
    obtain ⟨_, _, _, _, _, _, _, ⟨ιm, ιp, _, hιm, hιp, _, hone⟩, _, _, _, hform, hforminv, hcentral, _, hSO, hSfix,
      _, _, _⟩ := id hcol
    have hχs : χ (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) = 1 := hone _ ⟨hιm.le, hιp.le⟩
    have hSends := hsupp_ends K₃ (fun x hx => hOsends x (hKO hx)) sM sP
    have hlevel : ∀ x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
        Hc 1 x.val = (Ψ₃ 1 x).val ∧ (Hc 1).symm x.val = ((Ψ₃ 1).symm x).val := by
      intro x
      have e1 := hcentral 1 (⟨_, hαs, hsl'⟩, x) hχs
      have e2 := hforminv 1 (⟨_, hαs, hsl'⟩, x)
      rw [hFc0] at e1 e2
      refine ⟨e1.trans (hFc0 _), ?_⟩
      rw [e2]
      show (Fc (_, (Ψ₃ (1 * χ _)).symm x)).val = _
      rw [hχs, mul_one, hFc0]
    refine ⟨Rr, Φ, Ψ₃, K₃, sM, sP, χ, Hc, hrad, hnat, hcol, ?_, ?_, hSends, hlevel, ?_, ?_⟩
    · -- the original `g` is preserved globally
      intro t y
      by_cases hy : y ∈ collarOpen A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃)
          (c₃ - C₃.scales.cut.δ)
      · have hyz : (Fc (Fc.symm ⟨y, hy⟩)).val = y := congrArg Subtype.val (Fc.apply_symm_apply ⟨y, hy⟩)
        rw [← hyz, hform]
        rw [flowCollar_height B₃ hs hα.le hshi₃.le _ (Fc.symm ⟨y, hy⟩).1.property,
          flowCollar_height B₃ hs hα.le hshi₃.le _ (Fc.symm ⟨y, hy⟩).1.property]
      · rw [(hSfix t y (fun h => hy (hSO h))).1]
    · -- both physical ends are fixed
      intro t y hy
      apply hSfix
      intro hyS
      rcases hy with h | h
      · exact (hSends y hyS).1 h
      · exact (hSends y hyS).2 h
    · -- the literal `W` equation on EVERY old closed `Θ₃` parameter
      intro m z hz h
      have hzr : ‖z‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3) :=
        lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) hκ
      obtain ⟨h', he1, -⟩ := hend z hzr m (mem_closedBall_zero_iff.mp hz)
      refine ⟨h', ?_⟩
      rw [hread m z hz hzr h, (hlevel _).1, he1]
    · -- and back
      intro m w hwr hwe
      obtain ⟨h', he1⟩ := hendinv w hwr m hwe
      have hz : ((handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) / e) • w ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
            (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hκ₃0 he)]
        calc (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) / e * ‖w‖ ≤
            (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) / e * e :=
              mul_le_mul_of_nonneg_left hwe (div_pos hκ₃0 he).le
          _ = handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s := div_mul_cancel₀ _ he.ne'
      have hlow := hlower m _ hz
      refine ⟨hz, hlow, ?_⟩
      rw [(hlevel _).2, he1, hread m _ hz h' hlow]
  · -- (B) the BELT tube: its OWN transport, extended to `W` (a SEPARATE construction)
    intro e he heκ
    obtain ⟨Rr, Φ, Ψ₂, K₂, hrad, hnat⟩ :=
      ActualMarkedTubeRadiusTransport.nativeRadiusTransportTarget_holds (beltTubeOpen U g (indexTwoChart F p₂ hk2))
        (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
          (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) e _ he heκ hκ₂r
    obtain ⟨hΨ0, hΨs, hΨis, hKc, hKO, _, hKfix, _, _, _, _, _, hend, hendinv, _⟩ := id hnat
    obtain ⟨sM, sP, χ, Hc, hcol⟩ := collarIsotopyExtensionTarget_holds _ Fc _ ⟨hαs, hsl'⟩ K₂ hKc Ψ₂ hΨ0 hΨs hΨis
      hKfix
    obtain ⟨_, _, _, _, _, _, _, ⟨ιm, ιp, _, hιm, hιp, _, hone⟩, _, _, _, hform, hforminv, hcentral, _, hSO, hSfix,
      _, _, _⟩ := id hcol
    have hχs : χ (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) = 1 := hone _ ⟨hιm.le, hιp.le⟩
    have hSends := hsupp_ends K₂ (fun x hx => hbeltends x (hKO hx)) sM sP
    have hlevel : ∀ x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
        Hc 1 x.val = (Ψ₂ 1 x).val ∧ (Hc 1).symm x.val = ((Ψ₂ 1).symm x).val := by
      intro x
      have e1 := hcentral 1 (⟨_, hαs, hsl'⟩, x) hχs
      have e2 := hforminv 1 (⟨_, hαs, hsl'⟩, x)
      rw [hFc0] at e1 e2
      refine ⟨e1.trans (hFc0 _), ?_⟩
      rw [e2]
      show (Fc (_, (Ψ₂ (1 * χ _)).symm x)).val = _
      rw [hχs, mul_one, hFc0]
    refine ⟨Rr, Φ, Ψ₂, K₂, sM, sP, χ, Hc, hrad, hnat, hcol, ?_, ?_, hSends, hlevel, ?_, ?_⟩
    · intro t y
      by_cases hy : y ∈ collarOpen A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃)
          (c₃ - C₃.scales.cut.δ)
      · have hyz : (Fc (Fc.symm ⟨y, hy⟩)).val = y := congrArg Subtype.val (Fc.apply_symm_apply ⟨y, hy⟩)
        rw [← hyz, hform]
        rw [flowCollar_height B₃ hs hα.le hshi₃.le _ (Fc.symm ⟨y, hy⟩).1.property,
          flowCollar_height B₃ hs hα.le hshi₃.le _ (Fc.symm ⟨y, hy⟩).1.property]
      · rw [(hSfix t y (fun h => hy (hSO h))).1]
    · intro t y hy
      apply hSfix
      intro hyS
      rcases hy with h | h
      · exact (hSends y hyS).1 h
      · exact (hSends y hyS).2 h
    · intro n y hκ'
      have hn : ‖n‖ < handleRadius (indexTwoChart F p₂ hk2) := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hκ') hκ₂r
      obtain ⟨h', he1, -⟩ := hend n hn y (mem_closedBall_zero_iff.mp hκ')
      refine ⟨h', ?_⟩
      rw [hbeltΘ n y hκ' hn, (hlevel _).1, he1]
    · intro w y hwr hwe
      obtain ⟨h', he1⟩ := hendinv w hwr y hwe
      have hκ' : (Real.sqrt (3*C₂.scales.b/4) / e) • w ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hκ₂0 he)]
        calc Real.sqrt (3*C₂.scales.b/4) / e * ‖w‖ ≤ Real.sqrt (3*C₂.scales.b/4) / e * e :=
              mul_le_mul_of_nonneg_left hwe (div_pos hκ₂0 he).le
          _ = Real.sqrt (3*C₂.scales.b/4) := div_mul_cancel₀ _ he.ne'
      refine ⟨hκ', ?_⟩
      rw [(hlevel _).2, he1, hbeltΘ _ y hκ' h']
end Raw

end Poincare4D.ActualRegularCollarIsotopyExtension

#print axioms Poincare4D.ActualRegularCollarIsotopyExtension.collarIsotopyExtensionTarget_holds
#print axioms Poincare4D.ActualRegularCollarIsotopyExtension.collarRawTarget_holds
