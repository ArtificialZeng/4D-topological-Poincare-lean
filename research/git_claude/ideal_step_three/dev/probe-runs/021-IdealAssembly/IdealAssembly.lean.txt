import IdealAssemblyTarget
import IdealHoles
import IdealStepTwo
import NullStarLikeRel
import Theorem81Assembly

/-!
# The composite on the compact core for a path design, CONDITIONAL on Step 3 (proof, revision 2)

Proof of the frozen `idealAssemblyTarget`. The hypothesis `hstar` (star-like charts of the hole images) is Freedman's
Step 3 and is not proved anywhere; this module only does the bookkeeping:

* a nontrivial fibre of a hole quotient is one hole image (`holeQuotient_fibre`);
* Theorem 7.2 of the October library (`nearHomeomorphismRel_of_countableNull_of_starLike`) for `α₃`, with the nullity
  clause of `idealHoles_holds`; the image of `A` misses the hole images because the closed holes are saturated
  (clause 1 of `idealHoles_holds`) and `A` misses the holes, the disks and a stage;
* Fact 7.1 three times (`nearHomeomorphismRel_comp₃`) with Steps 1 and 2 on the core (`idealStepTwo_holds`).

Revision 2 follows the general form compiled in scratch by the independent reviewer (`REVIEW-H1H2-20261110.md`,
MINOR 1; `dev/review-scratch-h1h2/ReviewAssemblyGeneral.lean.scratch.txt`).
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric
open Poincare4D (LargeFiberValues)
open Poincare4D.BingShrinking (NearHomeomorphismRel restrictPiece StarLikeChart
  nearHomeomorphismRel_of_countableNull_of_starLike nearHomeomorphismRel_comp₃)
open Poincare4D.BingShrinking.Whitehead (Ambient)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

/-- A nontrivial fibre of a hole quotient is the image of one closed hole. -/
theorem holeQuotient_fibre {P : List Bool → Set (List Step)} {Q : Type} [MetricSpace Q] {π : Ambient → Q}
    {X₂ : Type} [MetricSpace X₂] {α₂ : ↥(π '' coreK) → X₂}
    (hdisj : ∀ e, ∀ p ∈ P e, ∀ e', ∀ p' ∈ P e', (e ≠ e' ∨ p ≠ p') →
      Disjoint (holeImage π α₂ e p) (holeImage π α₂ e' p'))
    {Y : Type} [TopologicalSpace Y] {α₃ : X₂ → Y} (hα₃ : IsHoleQuotient P π α₂ α₃) {y : Y}
    (hnt : (α₃ ⁻¹' {y}).Nontrivial) : ∃ e : List Bool, ∃ p ∈ P e, α₃ ⁻¹' {y} = holeImage π α₂ e p := by
  obtain ⟨u, hu, v, hv, huv⟩ := hnt
  have hu' : α₃ u = y := hu
  have hv' : α₃ v = y := hv
  rcases (hα₃.2.2 u v).1 (hu'.trans hv'.symm) with h | ⟨e, p, hp, hue, hve⟩
  · exact absurd h huv
  · refine ⟨e, p, hp, ?_⟩
    ext w
    constructor
    · intro hw
      have hw' : α₃ w = y := hw
      rcases (hα₃.2.2 w u).1 (hw'.trans hu'.symm) with h | ⟨e', p', hp', hwe, hue'⟩
      · rw [h]
        exact hue
      · by_cases hsame : e = e' ∧ p = p'
        · obtain ⟨h1, h2⟩ := hsame
          rw [h1, h2]
          exact hwe
        · exfalso
          have hne' : e ≠ e' ∨ p ≠ p' := by
            by_contra hcon
            exact hsame ⟨by_contra fun h => hcon (Or.inl h), by_contra fun h => hcon (Or.inr h)⟩
          exact Set.disjoint_left.1 (hdisj e p hp e' p' hp' hne') hue hue'
    · intro hw
      show α₃ w = y
      rw [← hu']
      exact (hα₃.2.2 w u).2 (Or.inr ⟨e, p, hp, hw, hue⟩)

/-- **The composite on the compact core, conditional on star-like charts of the hole images (Step 3).** -/
theorem idealAssembly_holds : idealAssemblyTarget := by
  intro P hP hne ρ ε κ W θ hρ hF hsep Q _ π hπ X₂ _ α₂ hα₂ Y _ α₃ hα₃ hstar A hA m hAm hAd hAh
  obtain ⟨h1, -, h3, -, -⟩ := idealStepTwo_holds P hP hne ρ ε κ W θ hρ hF hsep π hπ
  obtain ⟨hsat, -, -, hH⟩ := idealHoles_holds P hP hne ρ ε κ W θ hρ hF π hπ
  obtain ⟨-, hHdisj, hHnull, -, -⟩ := hH α₂ hα₂
  have hK : CompactSpace ↥coreK := isCompact_iff_compactSpace.1 isCompact_coreK
  have : CompactSpace ↥(π '' coreK) := isCompact_iff_compactSpace.1 (isCompact_coreK.image hπ.1)
  have : CompactSpace X₂ := ⟨by
    rw [← hα₂.2.1.range_eq]
    exact isCompact_range hα₂.1⟩
  have : CompactSpace Y := ⟨by
    rw [← hα₃.2.1.range_eq]
    exact isCompact_range hα₃.1⟩
  have hα₁c : Continuous (restrictPiece π coreK) := (hπ.1.comp continuous_subtype_val).subtype_mk _
  have hcl : IsClosed (restrictPiece π coreK '' A) := (hA.isCompact.image hα₁c).isClosed
  -- the image of `A` misses the image of every disk
  have hmiss : ∀ e, ∀ p ∈ P e, ∀ u ∈ restrictPiece π coreK '' A, (u : Q) ∉ π '' placedDisk p (θ e p) := by
    rintro e p hp _ ⟨x, hx, rfl⟩ ⟨d, hd, hdx⟩
    have hdx' : π d = π (x : Ambient) := hdx
    rcases (hπ.2.2.2 d (x : Ambient)).1 hdx' with h | h
    · rw [h] at hd
      exact hAd e p hp x hx hd
    · obtain ⟨e', p', hl, hp', -, hxp⟩ := h m
      exact hAm x hx (mem_stage4.2 ⟨e', hl, p', hp', hxp⟩)
  have hA1 : NearHomeomorphismRel (restrictPiece π coreK) A := by
    intro η hη
    obtain ⟨g, hg1, hg2⟩ := h1 m η hη
    exact ⟨g, hg1, fun x hx => hg2 x (hAm x hx)⟩
  have hA2 : NearHomeomorphismRel α₂ (restrictPiece π coreK '' A) := h3 α₂ hα₂ _ hcl hmiss
  have hA3 : NearHomeomorphismRel α₃ (α₂ '' (restrictPiece π coreK '' A)) := by
    refine nearHomeomorphismRel_of_countableNull_of_starLike α₃ hα₃.1 hα₃.2.1 ?_ ?_ ?_ ?_
    · intro δ hδ
      refine ((hHnull δ hδ).biUnion (t := fun i => α₃ '' holeImage π α₂ i.1 i.2) fun i hi => ?_).subset ?_
      · refine Set.Subsingleton.finite ?_
        rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
        exact (hα₃.2.2 u v).2 (Or.inr ⟨i.1, i.2, hi.1, hu, hv⟩)
      · rintro y ⟨u, v, hu, hv, hd⟩
        have huv : u ≠ v := by
          rintro rfl
          rw [dist_self] at hd
          linarith
        rcases (hα₃.2.2 u v).1 (hu.trans hv.symm) with h | ⟨e, p, hp, hue, hve⟩
        · exact absurd h huv
        · exact mem_biUnion (show ((e, p) : List Bool × List Step) ∈ {i : List Bool × List Step | i.2 ∈ P i.1 ∧
              ∃ u ∈ holeImage π α₂ i.1 i.2, ∃ u' ∈ holeImage π α₂ i.1 i.2, δ ≤ dist u u'} from
            ⟨hp, u, hue, v, hve, hd⟩) ⟨u, hue, hu⟩
    · intro y hnt
      obtain ⟨e, p, hp, hfib⟩ := holeQuotient_fibre hHdisj hα₃ hnt
      rw [hfib]
      exact hstar e p hp
    · exact (hcl.isCompact.image hα₂.1).isClosed
    · intro y hnt
      obtain ⟨e, p, hp, hfib⟩ := holeQuotient_fibre hHdisj hα₃ hnt
      rw [hfib, Set.disjoint_left]
      rintro _ ⟨v, ⟨b, hb, hbv⟩, rfl⟩ ⟨_, ⟨x, hx, rfl⟩, hxv⟩
      rcases (hα₂.2.2 (restrictPiece π coreK x) v).1 hxv with h | ⟨e'', p'', hp'', hx'', -⟩
      · have hbx : π b = π (x : Ambient) := by
          rw [hbv, ← h]
          rfl
        have hmem : (x : Ambient) ∈ π ⁻¹' (π '' closedHole e p) := ⟨b, hb, hbx⟩
        rw [hsat e p hp] at hmem
        exact hAh e p hp x hx hmem
      · exact hmiss e'' p'' hp'' _ ⟨x, hx, rfl⟩ hx''
  exact ⟨hA3, nearHomeomorphismRel_comp₃ hA1 hA2 hA3⟩

end Poincare4D.IdealDesign
