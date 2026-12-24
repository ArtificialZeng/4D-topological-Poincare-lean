import Submission.P4D.Port436
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homeomorph.Lemmas

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Abstract Skyscraper Standardness Assembly (BKKPR 2021, Chapter 27, Theorem 27.1)

This module proves the clean, coordinate-free point-set topology engine of BKKPR Chapter 27
(*Skyscrapers Are Standard: An Overview*, pp. 399–404):

1. **Design Quotient Identification (`design_quotient_homeomorph`)**:
   Given compact Hausdorff spaces `S` (skyscraper `Ŝ`) and `H` (standard 2-handle `D² × D²`),
   closed design subsets `D_S ⊆ S`, `D_H ⊆ H` with a design homeomorphism `φ : D_S ≃ₜ D_H`,
   and equivalence relations `R_S` on `S`, `R_H` on `H` (with Hausdorff quotients, e.g. from USC
   decompositions `𝒢⁺` and `ℋ⁺`) such that every equivalence class meets the design and `φ`
   respects the induced relations on `D_S` and `D_H`, there is a canonical homeomorphism
   `ψ : Quotient R_S ≃ₜ Quotient R_H` satisfying `ψ ⟦d⟧ = ⟦φ d⟧` for all `d ∈ D_S`.

2. **Collar-Restriction Lemma (`restrict_homeomorph_of_collar_agreement`)**:
   If a homeomorphism `F : S_col ≃ₜ H_col` between collared spaces sends the open collar exterior
   bijectively to the target open collar exterior, then `F` restricts to a homeomorphism `S ≃ₜ H`
   preserving all pointwise boundary agreements.

3. **Abstract Skyscraper Standardness (`skyscraper_standard_of_design_and_shrinks`)**:
   Combines Design Quotient Identification, the α-shrink (`H ≃ₜ H/ℋ⁺` rel `∂H`, supplied by
   Meier–Orson–Ray Theorem 3.4 / BKKPR Theorem 9.18), Collar Adding (BKKPR Lemma 25.1), and
   the β-shrink (Ball to Ball Theorem, BKKPR Theorem 10.1 / Row 9 `RelativeSphereShrinking`)
   to produce the exact relative-boundary homeomorphism `S ≃ₜ H` of BKKPR Theorem 27.1.
-/

set_option autoImplicit false

namespace Poincare4DModern.Core

open Set Topology

/-- **BKKPR §27.2 Design Quotient Identification (p. 403)**:
If `D_S ⊆ S` and `D_H ⊆ H` are closed subsets of compact spaces, `R_S` and `R_H` have Hausdorff
quotients, every point of `S` (resp. `H`) is equivalent to some point of `D_S` (resp. `D_H`),
and `φ : D_S ≃ₜ D_H` preserves the equivalence relations, then `Quotient R_S ≃ₜ Quotient R_H`
via a homeomorphism sending `⟦d⟧ ↦ ⟦φ d⟧` for every `d ∈ D_S`. -/
noncomputable def design_quotient_homeomorph
    {S H : Type*} [TopologicalSpace S] [TopologicalSpace H]
    [CompactSpace S] [CompactSpace H]
    (R_S : Setoid S) (R_H : Setoid H)
    [T2Space (Quotient R_S)] [T2Space (Quotient R_H)]
    {D_S : Set S} {D_H : Set H}
    (hDS_closed : IsClosed D_S) (hDH_closed : IsClosed D_H)
    (φ : D_S ≃ₜ D_H)
    (hcover_S : ∀ x : S, ∃ d : D_S, R_S.r x d.1)
    (hcover_H : ∀ y : H, ∃ d : D_H, R_H.r y d.1)
    (hcompat : ∀ d₁ d₂ : D_S, R_S.r d₁.1 d₂.1 ↔ R_H.r (φ d₁).1 (φ d₂).1) :
    { ψ : Quotient R_S ≃ₜ Quotient R_H // ∀ d : D_S, ψ ⟦d.1⟧ = ⟦(φ d).1⟧ } := by
  haveI : CompactSpace D_S := isCompact_iff_compactSpace.mp hDS_closed.isCompact
  haveI : CompactSpace D_H := isCompact_iff_compactSpace.mp hDH_closed.isCompact
  let jS : D_S → Quotient R_S := fun d => Quotient.mk R_S d.1
  let jH : D_H → Quotient R_H := fun d => Quotient.mk R_H d.1
  have hjS_cont : Continuous jS := continuous_quot_mk.comp continuous_subtype_val
  have hjH_cont : Continuous jH := continuous_quot_mk.comp continuous_subtype_val
  have hjS_surj : Function.Surjective jS := by
    intro q
    induction q using Quotient.ind with
    | _ x =>
      obtain ⟨d, hd⟩ := hcover_S x
      exact ⟨d, Quotient.sound (R_S.symm hd)⟩
  have hjH_surj : Function.Surjective jH := by
    intro q
    induction q using Quotient.ind with
    | _ y =>
      obtain ⟨d, hd⟩ := hcover_H y
      exact ⟨d, Quotient.sound (R_H.symm hd)⟩
  have hjS_quot : IsQuotientMap jS :=
    hjS_cont.isClosedMap.isQuotientMap hjS_cont hjS_surj
  have hjH_quot : IsQuotientMap jH :=
    hjH_cont.isClosedMap.isQuotientMap hjH_cont hjH_surj
  -- Define `toFun : Quotient R_S → Quotient R_H` via `jS` surjectivity and `hcompat`.
  let toFun : Quotient R_S → Quotient R_H := fun q => jH (φ (hjS_surj q).choose)
  have htoFun_jS : ∀ d : D_S, toFun (jS d) = jH (φ d) := by
    intro d
    have hrel : R_S.r (hjS_surj (jS d)).choose.1 d.1 :=
      Quotient.exact (hjS_surj (jS d)).choose_spec
    exact Quotient.sound ((hcompat _ _).mp hrel)
  -- Define `invFun : Quotient R_H → Quotient R_S` symmetrically.
  let invFun : Quotient R_H → Quotient R_S := fun q => jS (φ.symm (hjH_surj q).choose)
  have hinvFun_jH : ∀ d : D_H, invFun (jH d) = jS (φ.symm d) := by
    intro d
    have hrel : R_H.r (hjH_surj (jH d)).choose.1 d.1 :=
      Quotient.exact (hjH_surj (jH d)).choose_spec
    have hback : R_S.r (φ.symm (hjH_surj (jH d)).choose).1 (φ.symm d).1 := by
      rw [hcompat]
      simpa using hrel
    exact Quotient.sound hback
  have hleft : Function.LeftInverse invFun toFun := by
    intro q
    obtain ⟨d, rfl⟩ := hjS_surj q
    rw [htoFun_jS, hinvFun_jH, Homeomorph.symm_apply_apply]
  have hright : Function.RightInverse invFun toFun := by
    intro q
    obtain ⟨d, rfl⟩ := hjH_surj q
    rw [hinvFun_jH, htoFun_jS, Homeomorph.apply_symm_apply]
  have htoFun_cont : Continuous toFun :=
    hjS_quot.continuous_iff.mpr (by
      have : toFun ∘ jS = jH ∘ φ := funext htoFun_jS
      rw [this]
      exact hjH_cont.comp φ.continuous)
  have hinvFun_cont : Continuous invFun :=
    hjH_quot.continuous_iff.mpr (by
      have : invFun ∘ jH = jS ∘ φ.symm := funext hinvFun_jH
      rw [this]
      exact hjS_cont.comp φ.symm.continuous)
  exact ⟨{ toFun := toFun
           invFun := invFun
           left_inv := hleft
           right_inv := hright
           continuous_toFun := htoFun_cont
           continuous_invFun := hinvFun_cont }, htoFun_jS⟩

/-- **Collar-Restriction Lemma (BKKPR §27.2, p. 404)**:
Given embeddings `iS : S → S_col`, `iH : H → H_col` identifying `S` and `H` as subspaces of
collared spaces `S_col` and `H_col`, if `F : S_col ≃ₜ H_col` maps `range iS` onto `range iH`,
then `F` restricts to a homeomorphism `S ≃ₜ H` satisfying `iH (e x) = F (iS x)` for all `x : S`. -/
noncomputable def restrict_homeomorph_of_range_image
    {S H S_col H_col : Type*}
    [TopologicalSpace S] [TopologicalSpace H]
    [TopologicalSpace S_col] [TopologicalSpace H_col]
    {iS : S → S_col} {iH : H → H_col}
    (hiS : IsEmbedding iS) (hiH : IsEmbedding iH)
    (F : S_col ≃ₜ H_col)
    (himg : F '' Set.range iS = Set.range iH) :
    { e : S ≃ₜ H // ∀ x : S, iH (e x) = F (iS x) } := by
  let eS : S ≃ₜ Set.range iS := hiS.toHomeomorph
  let eH : H ≃ₜ Set.range iH := hiH.toHomeomorph
  let Fsub : Set.range iS ≃ₜ Set.range iH :=
    (F.image (Set.range iS)).trans (Homeomorph.setCongr himg)
  refine ⟨(eS.trans Fsub).trans eH.symm, ?_⟩
  intro x
  have h1 : iH (eH.symm (Fsub (eS x))) = ((eH (eH.symm (Fsub (eS x)))) : H_col) := rfl
  rw [show ((eS.trans Fsub).trans eH.symm) x = eH.symm (Fsub (eS x)) from rfl,
    h1, Homeomorph.apply_symm_apply]
  rfl

/-- **Abstract Theorem 27.1 (BKKPR 2021, pp. 399–404 — Skyscrapers Are Standard)**:
Given:
1. Compact Hausdorff spaces `S` (skyscraper `Ŝ`) and `H` (standard handle `D² × D²`) with closed
   design subsets `D_S ⊆ S`, `D_H ⊆ H`, a design homeomorphism `φ : D_S ≃ₜ D_H`, and equivalence
   relations `R_S` (`𝒢⁺`), `R_H` (`ℋ⁺`) with Hausdorff quotients satisfying the design-gap/hole
   compatibility of BKKPR §27.2.
2. An α-shrink homeomorphism `h_α : H ≃ₜ Quotient R_H` agreeing with `Quotient.mk R_H` on a
   closed boundary/attaching subset `B_H ⊆ D_H` (supplied by Meier–Orson–Ray Theorem 3.4 /
   BKKPR Theorem 9.18).
3. A collared extension `S_col`, `H_col` with embeddings `iS : S ↪ S_col`, `iH : H ↪ H_col`,
   and a β-shrink homeomorphism `F_β : S_col ≃ₜ H_col` agreeing with the induced map
   `h_α⁻¹ ∘ ψ ∘ π_S` on `iS '' B_S` and mapping the open collar `(range iS)ᶜ` onto `(range iH)ᶜ`
   (supplied by the Collar Adding Lemma 25.1 + Ball to Ball Theorem 10.1 / Row 9).

Then there exists a homeomorphism `z : S ≃ₜ H` agreeing pointwise with `φ` on `B_S`! -/
theorem skyscraper_standard_of_design_and_shrinks
    {S H S_col H_col : Type*}
    [TopologicalSpace S] [TopologicalSpace H]
    [TopologicalSpace S_col] [TopologicalSpace H_col]
    [CompactSpace S] [CompactSpace H]
    (R_S : Setoid S) (R_H : Setoid H)
    [T2Space (Quotient R_S)] [T2Space (Quotient R_H)]
    {D_S : Set S} {D_H : Set H}
    (hDS_closed : IsClosed D_S) (hDH_closed : IsClosed D_H)
    (φ : D_S ≃ₜ D_H)
    (hcover_S : ∀ x : S, ∃ d : D_S, R_S.r x d.1)
    (hcover_H : ∀ y : H, ∃ d : D_H, R_H.r y d.1)
    (hcompat : ∀ d₁ d₂ : D_S, R_S.r d₁.1 d₂.1 ↔ R_H.r (φ d₁).1 (φ d₂).1)
    -- Boundary / attaching region `B_S ⊆ D_S`
    (B_S : Set D_S)
    -- α-shrink (BKKPR Thm 9.18 / MOR Thm 3.4): `H ≃ₜ Quotient R_H` agreeing with `π_H` on `φ '' B_S`
    (h_α : H ≃ₜ Quotient R_H)
    (hα_agree : ∀ d ∈ B_S, h_α (φ d).1 = ⟦(φ d).1⟧)
    -- Collared spaces and β-shrink (Collar Adding Lemma 25.1 + Ball to Ball Thm 10.1)
    {iS : S → S_col} {iH : H → H_col}
    (hiS : IsEmbedding iS) (hiH : IsEmbedding iH)
    (hβ : ∀ f : S → H, Continuous f →
      (∀ d ∈ B_S, f d.1 = (φ d).1) →
      ∃ F : S_col ≃ₜ H_col,
        F '' Set.range iS = Set.range iH ∧
        ∀ d ∈ B_S, F (iS d.1) = iH (f d.1)) :
    ∃ z : S ≃ₜ H, ∀ d ∈ B_S, z d.1 = (φ d).1 := by
  -- Step 1: Design quotient homeomorphism `ψ : Quotient R_S ≃ₜ Quotient R_H`
  obtain ⟨ψ, hψ⟩ := design_quotient_homeomorph R_S R_H hDS_closed hDH_closed φ
    hcover_S hcover_H hcompat
  -- Step 2: Compose `π_S`, `ψ`, and `h_α⁻¹` to obtain the continuous map `f : S → H`
  let f : S → H := fun x => h_α.symm (ψ ⟦x⟧)
  have hf_cont : Continuous f :=
    h_α.symm.continuous.comp (ψ.continuous.comp continuous_quot_mk)
  have hf_agree : ∀ d ∈ B_S, f d.1 = (φ d).1 := by
    intro d hd
    change h_α.symm (ψ ⟦d.1⟧) = (φ d).1
    rw [hψ d, ← hα_agree d hd, Homeomorph.symm_apply_apply]
  -- Step 3: Apply Collar Adding + β-shrink to get `F : S_col ≃ₜ H_col`
  obtain ⟨F, hF_img, hF_agree⟩ := hβ f hf_cont hf_agree
  -- Step 4: Restrict `F` back from `S_col` to `S`
  obtain ⟨z, hz⟩ := restrict_homeomorph_of_range_image hiS hiH F hF_img
  refine ⟨z, fun d hd => ?_⟩
  apply hiH.injective
  rw [hz d.1, hF_agree d hd, hf_agree d hd]

end Poincare4DModern.Core
