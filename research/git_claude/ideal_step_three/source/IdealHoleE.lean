import IdealStepThreeTarget
import IdealHoleCone
import IdealHoles
import BranchWh
import PieceSmall
import QuotientChart
import QuotientShrink
import RestrictHomeo
import StarLikeEmbed
import StarLikeSubtype
import IdealStepTwo
import DiskShrink
import IdealLemma81
import NullStarLikeRel

/-!
# Step 3 for a path design, leaf H4: the relative Addendum E (proof)

Proof of the frozen `idealHoleETarget` ((E′) of `SPEC.md` §§3, 7, 8): for a quotient `qc : ↥coreK → Xc` of the
compact core by `𝒢_c` (the disk of `(e, p)` and the elements of Wh in the closed hole) there is a homeomorphism
`Xc ≃ₜ X₂` onto the Step 2 quotient which agrees with the canonical map on the image of the hole.

The canonical map `Xc → X₂` is factored through the quotient `Y` of the core of the Step 1 quotient by the image of
the ONE disk of `(e, p)` (`OneDiskRel`, `exists_oneDiskQuotient`):

* **Second stage** (`nearHomeomorphismRel_otherDisks`), `b₂ : Y → X₂`: its nondegenerate fibres are the images of
  the other disks. They are a null family (`idealDiskNull_holds`), each has a star-like chart (flat by
  `idealLemma81_holds`; the chart is carried into `Y` along the quotient map, an open embedding off the one
  disk: `starLikeSubtype_holds`, `starLikeEmbed_holds`), and they miss the image of the hole
  (`idealHoles_holds`). Theorem 7.2 in its relative form.
* **First stage** (`nearHomeomorphismRel_wh`), `b₁ : Xc → Y`: the relative Bing criterion through the quotient
  `qc` (`quotientShrink_holds`). The shrinking homeomorphisms are those of `diskShrink_holds` (they fix the disk
  pointwise) restricted to the pieces of a depth `n₀` which miss the closed hole (`exists_good_shrink`,
  `restrictHomeo_holds`). Then:
  - a piece which meets the disk misses the hole (`piece_meets_disk_good`: the hatch heights keep a positive
    distance from the closed gap, `disk_in_tube`), so the hairs of the disk are shrunk towards the disk;
  - a piece which meets the hole is a tube along one of the two branches of the ends of the gap below `p`
    (`bad_piece_branch`), and the elements in it are small in `Xc` already, because the deep tubes along a branch
    have small images at the crushed face (`face_small_branch`: `pieceSmall_holds` for the sub-system below `p`
    of `branchWh_holds`) and the cell is short.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric
open Poincare4D (LargeFiberValues)
open Poincare4D.BingShrinking (NearHomeomorphismRel restrictPiece StarLikeChart IsFlatTwoCell
  nearHomeomorphismRel_of_countableNull_of_starLike DefiningSequenceData ShrinksInside)
open Poincare4D.BingShrinking.Whitehead (stageT Ambient)
open Poincare4D.StarLikeSubtype (starLikeSubtype_holds starLikeEmbed_holds)
open Poincare4D.CompactQuotient (compactQuotient_holds)
open Poincare4D.QuotientChart (isOpen_image_of_singleton_fibres)
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapCentre gapHalfWidth gapHalfWidth_pos)
open Poincare4D.PieceQuotient (IsPieceSystem SamePiece pieceStage)
open Poincare4D.RestrictHomeo (restrictHomeo_holds)
open DS045CantorGapIntervals (wordMap wordMap_append wordMap_mono wordMap_nonneg wordMap_le_one closedGap
  leftEndpoint rightEndpoint leftEndpoint_lt_rightEndpoint)

/-! ### The quotient by one disk -/

section OneDisk

/-- The decomposition of the core of the Step 1 quotient whose only nondegenerate element is the image of one
set `D`. -/
def OneDiskRel {Q : Type} (f : Ambient → Q) (D : Set Ambient) (u v : ↥(f '' coreK)) : Prop :=
  u = v ∨ ((u : Q) ∈ f '' D ∧ (v : Q) ∈ f '' D)

theorem oneDiskRel_equivalence {Q : Type} (f : Ambient → Q) (D : Set Ambient) :
    Equivalence (OneDiskRel f D) where
  refl := fun _ => Or.inl rfl
  symm := by
    rintro u v (rfl | ⟨hu, hv⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hv, hu⟩
  trans := by
    rintro u v w (rfl | ⟨hu, hv⟩) hvw
    · exact hvw
    · rcases hvw with rfl | ⟨-, hw⟩
      · exact Or.inr ⟨hu, hv⟩
      · exact Or.inr ⟨hu, hw⟩

variable {Q : Type} [MetricSpace Q]

theorem isClosed_oneDiskRel {f : Ambient → Q} (hf : Continuous f) {D : Set Ambient} (hD : IsCompact D) :
    IsClosed {q : ↥(f '' coreK) × ↥(f '' coreK) | OneDiskRel f D q.1 q.2} := by
  have hcl : IsClosed (Subtype.val ⁻¹' (f '' D) : Set ↥(f '' coreK)) :=
    (hD.image hf).isClosed.preimage continuous_subtype_val
  have e1 : {q : ↥(f '' coreK) × ↥(f '' coreK) | OneDiskRel f D q.1 q.2} =
      {q : ↥(f '' coreK) × ↥(f '' coreK) | q.1 = q.2} ∪
        ((Subtype.val ⁻¹' (f '' D)) ×ˢ (Subtype.val ⁻¹' (f '' D))) := by
    ext q
    exact Iff.rfl
  rw [e1]
  exact (isClosed_eq continuous_fst continuous_snd).union (hcl.prod hcl)

theorem exists_oneDiskQuotient {f : Ambient → Q} (hf : Continuous f) {D : Set Ambient} (hD : IsCompact D) :
    ∃ (Y : Type) (_ : MetricSpace Y) (d₁ : ↥(f '' coreK) → Y), Continuous d₁ ∧ Function.Surjective d₁ ∧
      ∀ u v : ↥(f '' coreK), d₁ u = d₁ v ↔ OneDiskRel f D u v := by
  have hK : CompactSpace ↥(f '' coreK) := isCompact_iff_compactSpace.1 (isCompact_coreK.image hf)
  obtain ⟨Y, hY, d₁, -, hd, hs, hfib⟩ := compactQuotient_holds.1 (OneDiskRel f D) (oneDiskRel_equivalence f D)
    (isClosed_oneDiskRel hf hD)
  exact ⟨Y, hY, d₁, hd, hs, hfib⟩

end OneDisk

section Design

variable {P : List Bool → Set (List Step)} {ρ ε κ : List Bool → ℝ} {W : List Bool → List Step → ℝ}
  {θ : List Bool → List Step → ℝ × ℝ → ℝ}

/-- **The other disks, after the disk of `(e, p)`.** The quotient of the one-disk quotient by the images of the
other disks is approximable by homeomorphisms relative to the image of the hole (Theorem 7.2, relative). -/
theorem nearHomeomorphismRel_otherDisks (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    (hsep : ∀ e, ∀ p ∈ P e, IsDiskSep e (lastSign p) (relBelow P e p) (θ e p)) {e : List Bool} {p : List Step}
    (hp : p ∈ P e) {Q : Type} [MetricSpace Q] (f : Ambient → Q) (hf : IsStepOneMap P f) {X₂ : Type}
    [MetricSpace X₂] (α₂ : ↥(f '' coreK) → X₂) (hα₂ : IsDiskQuotient P θ f α₂) {Y : Type} [MetricSpace Y]
    (d₁ : ↥(f '' coreK) → Y) (hd₁c : Continuous d₁) (hd₁s : Function.Surjective d₁)
    (hd₁ : ∀ u v : ↥(f '' coreK), d₁ u = d₁ v ↔ OneDiskRel f (placedDisk p (θ e p)) u v) (b₂ : Y → X₂)
    (hb₂c : Continuous b₂) (hb₂ : ∀ u, b₂ (d₁ u) = α₂ u) :
    NearHomeomorphismRel b₂ (d₁ '' (restrictPiece f coreK '' holeSet e p)) := by
  have hK : CompactSpace ↥coreK := isCompact_iff_compactSpace.1 isCompact_coreK
  have hX₁ : CompactSpace ↥(f '' coreK) := isCompact_iff_compactSpace.1 (isCompact_coreK.image hf.1)
  have hY : CompactSpace Y := ⟨by
    rw [← hd₁s.range_eq]
    exact isCompact_range hd₁c⟩
  have hX₂ : CompactSpace X₂ := ⟨by
    rw [← hα₂.2.1.range_eq]
    exact isCompact_range hα₂.1⟩
  have hb₂s : Function.Surjective b₂ := fun y => by
    obtain ⟨u, rfl⟩ := hα₂.2.1 y
    exact ⟨d₁ u, hb₂ u⟩
  obtain ⟨-, hdisj, hnull⟩ := idealDiskNull_holds P hP hne ρ ε κ W θ hρ hF f hf
  obtain ⟨-, -, hholedisk, -⟩ := idealHoles_holds P hP hne ρ ε κ W θ hρ hF f hf
  have hDc : IsCompact (placedDisk p (θ e p)) := isCompact_placedDisk hP hne hρ hF hp
  -- the open set off the disk of `(e, p)`, on which `d₁` is injective and open
  set O : Set ↥(f '' coreK) := {u | (u : Q) ∉ f '' placedDisk p (θ e p)} with hOdef
  have hO : IsOpen O := ((hDc.image hf.1).isClosed.preimage continuous_subtype_val).isOpen_compl
  have hOfib : ∀ u ∈ O, ∀ u' : ↥(f '' coreK), d₁ u' = d₁ u → u' = u := by
    intro u hu u' huu'
    rcases (hd₁ u' u).1 huu' with h | ⟨-, h⟩
    · exact h
    · exact absurd h hu
  have hemb : Topology.IsOpenEmbedding fun x : ↥O => d₁ (x : ↥(f '' coreK)) := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hd₁c.comp continuous_subtype_val) ?_ ?_
    · intro x y hxy
      exact Subtype.ext (hOfib y y.2 x hxy)
    · intro V hV
      obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
      have himg : (fun x : ↥O => d₁ (x : ↥(f '' coreK))) '' (Subtype.val ⁻¹' V') = d₁ '' (V' ∩ O) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, ⟨hx, x.2⟩, rfl⟩
        · rintro ⟨u, ⟨hu, huO⟩, rfl⟩
          exact ⟨⟨u, huO⟩, hu, rfl⟩
      rw [himg]
      exact isOpen_image_of_singleton_fibres hd₁c hd₁s (hV'.inter hO) fun u hu => hOfib u hu.2
  -- the nondegenerate fibres of `b₂`
  have hfibre : ∀ y : X₂, (b₂ ⁻¹' {y}).Nontrivial → ∃ e' : List Bool, ∃ p' ∈ P e', (e ≠ e' ∨ p ≠ p') ∧
      b₂ ⁻¹' {y} = d₁ '' (Subtype.val ⁻¹' (f '' placedDisk p' (θ e' p'))) := by
    rintro y ⟨w, hw, w', hw', hww'⟩
    obtain ⟨u, rfl⟩ := hd₁s w
    obtain ⟨v, rfl⟩ := hd₁s w'
    have hu : α₂ u = y := by rw [← hb₂ u]; exact hw
    have hv : α₂ v = y := by rw [← hb₂ v]; exact hw'
    have huv : u ≠ v := fun h => hww' (by rw [h])
    rcases (hα₂.2.2 u v).1 (hu.trans hv.symm) with h | ⟨e', p', hp', hue, hve⟩
    · exact absurd h huv
    · have hne' : e ≠ e' ∨ p ≠ p' := by
        by_contra hcon
        have h1 : e = e' := by_contra fun h => hcon (Or.inl h)
        have h2 : p = p' := by_contra fun h => hcon (Or.inr h)
        subst h1 h2
        exact hww' ((hd₁ u v).2 (Or.inr ⟨hue, hve⟩))
      refine ⟨e', p', hp', hne', ?_⟩
      ext w''
      constructor
      · intro hw''
        obtain ⟨u'', rfl⟩ := hd₁s w''
        have hu'' : α₂ u'' = y := by rw [← hb₂ u'']; exact hw''
        rcases (hα₂.2.2 u'' u).1 (hu''.trans hu.symm) with h | ⟨e'', p'', hp'', hu''e, hue''⟩
        · rw [h]
          exact ⟨u, hue, rfl⟩
        · by_cases hsame : e' = e'' ∧ p' = p''
          · obtain ⟨h1, h2⟩ := hsame
            rw [h1, h2]
            exact ⟨u'', hu''e, rfl⟩
          · exfalso
            have hne'' : e' ≠ e'' ∨ p' ≠ p'' := by
              by_contra hcon
              exact hsame ⟨by_contra fun h => hcon (Or.inl h), by_contra fun h => hcon (Or.inr h)⟩
            exact Set.disjoint_left.1 (hdisj e' p' hp' e'' p'' hp'' hne'') hue hue''
      · rintro ⟨u'', hu'', rfl⟩
        show b₂ (d₁ u'') = y
        rw [hb₂, ← hu]
        exact (hα₂.2.2 u'' u).2 (Or.inr ⟨e', p', hp', hu'', hue⟩)
  have hα₁c : Continuous (restrictPiece f coreK) := (hf.1.comp continuous_subtype_val).subtype_mk _
  have hholecl : IsClosed (holeSet e p) := (isCompact_closedHole e p).isClosed.preimage continuous_subtype_val
  have hAcl : IsClosed (d₁ '' (restrictPiece f coreK '' holeSet e p)) :=
    ((hholecl.isCompact.image hα₁c).image hd₁c).isClosed
  refine nearHomeomorphismRel_of_countableNull_of_starLike b₂ hb₂c hb₂s ?_ ?_ hAcl ?_
  · -- nullity
    intro δ hδ
    obtain ⟨δ', hδ', hunif⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous hd₁c) δ hδ
    refine ((hnull δ' hδ').biUnion (t := fun i => α₂ '' (Subtype.val ⁻¹' (f '' placedDisk i.2 (θ i.1 i.2))))
      fun i hi => ?_).subset ?_
    · refine Set.Subsingleton.finite ?_
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      exact (hα₂.2.2 u v).2 (Or.inr ⟨i.1, i.2, hi.1, hu, hv⟩)
    · rintro y ⟨w, w', hw, hw', hd⟩
      obtain ⟨u, rfl⟩ := hd₁s w
      obtain ⟨v, rfl⟩ := hd₁s w'
      have hu : α₂ u = y := by rw [← hb₂ u]; exact hw
      have hv : α₂ v = y := by rw [← hb₂ v]; exact hw'
      have huv : u ≠ v := by
        rintro rfl
        rw [dist_self] at hd
        linarith
      have hduv : δ' ≤ dist u v := by
        by_contra hlt
        have := hunif (not_le.1 hlt)
        linarith
      rcases (hα₂.2.2 u v).1 (hu.trans hv.symm) with h | ⟨e', p', hp', hue, hve⟩
      · exact absurd h huv
      · obtain ⟨x, hx, hxu⟩ := hue
        obtain ⟨x', hx', hxv⟩ := hve
        have hd' : δ' ≤ dist (f x) (f x') := by
          rw [hxu, hxv]
          exact hduv
        exact mem_biUnion (show ((e', p') : List Bool × List Step) ∈ {i : List Bool × List Step | i.2 ∈ P i.1 ∧
            ∃ x ∈ placedDisk i.2 (θ i.1 i.2), ∃ x' ∈ placedDisk i.2 (θ i.1 i.2), δ' ≤ dist (f x) (f x')} from
          ⟨hp', x, hx, x', hx', hd'⟩) ⟨u, ⟨x, hx, hxu⟩, hu⟩
  · -- star-like charts
    intro y hnt
    obtain ⟨e', p', hp', hne', hfib⟩ := hfibre y hnt
    rw [hfib]
    have hflat : IsFlatTwoCell (f '' placedDisk p' (θ e' p')) :=
      (idealLemma81_holds P hP hne ρ ε κ W θ hρ hF f hf e' p' hp' (hsep e' p' hp')).2
    have hTne : (Subtype.val ⁻¹' (f '' placedDisk p' (θ e' p')) : Set ↥(f '' coreK)).Nonempty := by
      obtain ⟨w, hw, -⟩ := hnt
      rw [hfib] at hw
      obtain ⟨u, hu, -⟩ := hw
      exact ⟨u, hu⟩
    have hc₁ : Nonempty (StarLikeChart (Subtype.val ⁻¹' (f '' placedDisk p' (θ e' p')) : Set ↥(f '' coreK))) := by
      obtain ⟨u, hu⟩ := hTne
      exact starLikeSubtype_holds.1 (isOpen_image_coreU hP f hf)
        (image_mono (placedDisk_subset_coreU hne hρ hF hp')) (image_mono coreU_subset_coreK) ⟨u, hu⟩
        hflat.nonempty_starLikeChart
    have hTO : (Subtype.val ⁻¹' (f '' placedDisk p' (θ e' p')) : Set ↥(f '' coreK)) ⊆ O := by
      intro u hu huD
      exact Set.disjoint_left.1 (hdisj e p hp e' p' hp' hne') huD hu
    have hc₂ := starLikeSubtype_holds.1 hO hTO (Subset.refl O) hTne hc₁
    have hTne' : (Subtype.val ⁻¹' (Subtype.val ⁻¹' (f '' placedDisk p' (θ e' p')) : Set ↥(f '' coreK)) :
        Set ↥O).Nonempty := by
      obtain ⟨u, hu⟩ := hTne
      exact ⟨⟨u, hTO hu⟩, hu⟩
    have hc₃ := starLikeEmbed_holds _ hemb hTne' hc₂
    have himg : (fun x : ↥O => d₁ (x : ↥(f '' coreK))) ''
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' (f '' placedDisk p' (θ e' p')) : Set ↥(f '' coreK)) : Set ↥O) =
        d₁ '' (Subtype.val ⁻¹' (f '' placedDisk p' (θ e' p'))) := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, hTO hu⟩, hu, rfl⟩
    rw [← himg]
    exact hc₃
  · -- the fibres miss the image of the hole
    intro y hnt
    obtain ⟨e', p', hp', hne', hfib⟩ := hfibre y hnt
    rw [hfib, Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨_, ⟨x, hx, rfl⟩, hxu⟩
    rcases (hd₁ (restrictPiece f coreK x) u).1 hxu with h | ⟨-, huD⟩
    · have hmem : (u : Q) ∈ f '' closedHole e p := by
        rw [← h]
        exact ⟨x, hx, rfl⟩
      exact Set.disjoint_left.1 (hholedisk e p hp e' p' hp' hne') hmem hu
    · exact Set.disjoint_left.1 (hdisj e p hp e' p' hp' hne') huD hu

/-! ### The pieces which meet the hole -/

/-- A padded cell of a longer word which meets the closed gap of `e` contains an end of the gap. -/
theorem endpoint_mem_cellN_of_meets {e e' : List Bool} (hlen : e.length < e'.length) {s : ℝ}
    (hs : s ∈ cellN e') (hsg : s ∈ closedGap e) :
    rightEndpoint e ∈ cellN e' ∨ leftEndpoint e ∈ cellN e' := by
  have htake : e'.take e.length = e := by
    by_contra hne
    have hl : (e'.take e.length).length = e.length := by
      rw [List.length_take]
      omega
    exact Set.disjoint_left.1 (cellN_disjoint_of_ne hl hne) (cellN_take_subset e' e.length hs)
      (closedGap_subset_cellN e hsg)
  have hdrop : e'.drop e.length ≠ [] := by
    intro h
    have := congrArg List.length (List.take_append_drop e.length e')
    rw [List.length_append, h, List.length_nil, htake] at this
    omega
  obtain ⟨d, w, hdw⟩ := List.exists_cons_of_ne_nil hdrop
  have he' : e' = e ++ d :: w := by
    have h := List.take_append_drop e.length e'
    rw [htake, hdw] at h
    exact h.symm
  have hs' : wordMap e' 0 - cellPad e'.length ≤ s ∧ s ≤ wordMap e' 1 + cellPad e'.length := hs
  have hpad := cellPad_pos e'.length
  have h01 : wordMap e' 0 ≤ wordMap e' 1 := wordMap_mono e' (by norm_num)
  cases d with
  | true =>
    left
    have hw : rightEndpoint e ≤ wordMap e' 0 := by
      rw [he', wordMap_append]
      apply wordMap_mono e
      show (2 / 3 : ℝ) ≤ wordMap (true :: w) 0
      rw [wordMap_cons_eq]
      have h0 := wordMap_nonneg (le_refl (0 : ℝ)) w
      simp only [ite_true]
      linarith
    exact ⟨by linarith [hs'.1, hsg.2], by linarith⟩
  | false =>
    right
    have hw : wordMap e' 1 ≤ leftEndpoint e := by
      rw [he', wordMap_append]
      apply wordMap_mono e
      show wordMap (false :: w) 1 ≤ (1 / 3 : ℝ)
      rw [wordMap_cons_eq]
      have h1 := wordMap_le_one (le_refl (1 : ℝ)) w
      simp only [Bool.false_eq_true, ite_false]
      linarith
    exact ⟨by linarith, by linarith [hs'.2, hsg.1]⟩

/-- A piece of a depth below `e` which meets the closed hole of `(e, p)` is a tube along one of the two branches
of the ends of the gap, below `p`, and its cell contains that end. -/
theorem bad_piece_branch (hP : IsPathDesign P) {e : List Bool} {p : List Step} (hp : p ∈ P e) {e' : List Bool}
    {p' : List Step} (hp' : p' ∈ P e') (hlen : e.length < e'.length) {z : Ambient} (hz : z ∈ piece4 e' p')
    (hzB : z ∈ closedHole e p) :
    (rightEndpoint e ∈ cellN e' ∧ p' ∈ branchBelow P e p topBranch (e'.length - e.length)) ∨
    (leftEndpoint e ∈ cellN e' ∧ p' ∈ branchBelow P e p botBranch (e'.length - e.length)) := by
  have hbelow : ∀ a : ℕ → Bool, e' = e ++ branchWord a (e'.length - e.length) →
      p' ∈ branchBelow P e p a (e'.length - e.length) := by
    intro a he'
    have hp'' : p' ∈ P (e ++ branchWord a (e'.length - e.length)) := by
      rw [← he']
      exact hp'
    obtain ⟨p₀, hp₀, r, rfl, -, -⟩ := hP.ancestor e _ p' hp''
    have hpp : p₀ = p := by
      by_contra hne
      exact Set.disjoint_left.1 (hP.disjoint_tubes hp₀ hp hne) (tube_append_subset p₀ r hz.1) hzB.1
    subst hpp
    exact ⟨hp'', List.prefix_append _ _⟩
  have hlen' : ∀ a : ℕ → Bool, (e ++ branchWord a (e'.length - e.length)).length = e'.length := by
    intro a
    rw [List.length_append, branchWord_length]
    omega
  rcases endpoint_mem_cellN_of_meets hlen hz.2 hzB.2 with h | h
  · left
    refine ⟨h, hbelow topBranch ?_⟩
    by_contra hne
    exact Set.disjoint_left.1 (cellN_disjoint_of_ne (hlen' topBranch).symm hne) h
      (rightEndpoint_mem_cellN_top e _)
  · right
    refine ⟨h, hbelow botBranch ?_⟩
    by_contra hne
    exact Set.disjoint_left.1 (cellN_disjoint_of_ne (hlen' botBranch).symm hne) h
      (leftEndpoint_mem_cellN_bot e _)

/-- The length of a padded cell. -/
theorem cellN_dist {e' : List Bool} {s t : ℝ} (hs : s ∈ cellN e') (ht : t ∈ cellN e') :
    |s - t| ≤ 6 / 5 * (1 / 3 : ℝ) ^ e'.length := by
  have h := cell_length e'
  have hs' : loN e' ≤ s ∧ s ≤ hiN e' := hs
  have ht' : loN e' ≤ t ∧ t ≤ hiN e' := ht
  rw [abs_le]
  constructor <;> linarith [hs'.1, hs'.2, ht'.1, ht'.2]

/-- A deep piece which meets the disk of `(e, p)` misses the closed hole of `(e, p)`. -/
theorem piece_meets_disk_good (hP : IsPathDesign P) {e : List Bool} {p : List Step} (hp : p ∈ P e) {δ : ℝ}
    (hdisk : ∀ X ∈ placedDisk p (θ e p), (X.1, X.2.2) ∈ pathMap p '' stageT →
      X.2.1 = gapCentre e ∨ ∀ y ∈ closedGap e, δ ≤ |X.2.1 - y|) {e' : List Bool} {p' : List Step}
    (hp' : p' ∈ P e') (hlen : e.length < e'.length) (hcell : 6 / 5 * (1 / 3 : ℝ) ^ e'.length < δ) {d : Ambient}
    (hd : d ∈ placedDisk p (θ e p)) (hdK : d ∈ piece4 e' p') : Disjoint (piece4 e' p') (closedHole e p) := by
  rw [Set.disjoint_left]
  intro z hz hzB
  -- the tube of `p'` lies in the tube of `p`
  have hsub : pathMap p' '' stageT ⊆ pathMap p '' stageT := by
    rcases bad_piece_branch hP hp hp' hlen hz hzB with ⟨-, -, hpre⟩ | ⟨-, -, hpre⟩
    · obtain ⟨r, rfl⟩ := hpre
      exact tube_append_subset p r
    · obtain ⟨r, rfl⟩ := hpre
      exact tube_append_subset p r
  rcases hdisk d hd (hsub hdK.1) with hm | hc
  · -- the gap centre is in no cell of a longer word
    have hcen : gapCentre e ∈ cellN e' := by
      rw [← hm]
      exact hdK.2
    have h1 := cellN_take_subset e' (e.length + 1) hcen
    have htk : e'.take e.length = e := by
      by_contra hne'
      have hl : (e'.take e.length).length = e.length := by
        rw [List.length_take]
        omega
      exact Set.disjoint_left.1 (cellN_disjoint_of_ne hl hne') (cellN_take_subset e' e.length hz.2)
        (closedGap_subset_cellN e hzB.2)
    have hl1 : (e'.take (e.length + 1)).length = e.length + 1 := by
      rw [List.length_take]
      omega
    obtain ⟨dd, hdd⟩ : ∃ dd : Bool, e'.take (e.length + 1) = e ++ [dd] := by
      have h2 : (e'.take (e.length + 1)).take e.length = e := by
        rw [List.take_take, min_eq_left (Nat.le_succ _)]
        exact htk
      have h3 := List.take_append_drop e.length (e'.take (e.length + 1))
      rw [h2] at h3
      have h4 : ((e'.take (e.length + 1)).drop e.length).length = 1 := by
        rw [List.length_drop, hl1]
        omega
      obtain ⟨dd, hdd⟩ := List.length_eq_one_iff.1 h4
      exact ⟨dd, by rw [← h3, hdd]⟩
    rw [hdd] at h1
    have hg := gap_between e
    have h1' : loN (e ++ [dd]) ≤ gapCentre e ∧ gapCentre e ≤ hiN (e ++ [dd]) := h1
    cases dd with
    | true => linarith [hg.2.1, h1'.1]
    | false => linarith [hg.1, h1'.2]
  · have := hc z.2.1 hzB.2
    have h2 := cellN_dist hdK.2 hz.2
    linarith

/-! ### The shrinking homeomorphisms restricted to the pieces which miss the hole -/

/-- The union of the pieces of depth `n` which miss the closed hole of `(e, p)`. -/
def goodSet (P : List Bool → Set (List Step)) (e : List Bool) (p : List Step) (n : ℕ) : Set Ambient :=
  ⋃ i ∈ {i : List Bool × List Step | i ∈ stageIdx P n ∧ Disjoint (piece4 i.1 i.2) (closedHole e p)},
    piece4 i.1 i.2

/-- The union of the pieces of depth `n` which meet the closed hole of `(e, p)`. -/
def badSet (P : List Bool → Set (List Step)) (e : List Bool) (p : List Step) (n : ℕ) : Set Ambient :=
  ⋃ i ∈ {i : List Bool × List Step | i ∈ stageIdx P n ∧ ¬ Disjoint (piece4 i.1 i.2) (closedHole e p)},
    piece4 i.1 i.2

theorem isClosed_goodSet (hP : IsPathDesign P) (e : List Bool) (p : List Step) (n : ℕ) :
    IsClosed (goodSet P e p n) :=
  ((finite_stageIdx hP n).subset fun _ h => h.1).isClosed_biUnion fun i _ => (isCompact_piece4 i.1 i.2).isClosed

theorem isClosed_badSet (hP : IsPathDesign P) (e : List Bool) (p : List Step) (n : ℕ) :
    IsClosed (badSet P e p n) :=
  ((finite_stageIdx hP n).subset fun _ h => h.1).isClosed_biUnion fun i _ => (isCompact_piece4 i.1 i.2).isClosed

theorem stage4_subset_good_union_bad (e : List Bool) (p : List Step) (n : ℕ) :
    stage4 P n ⊆ goodSet P e p n ∪ badSet P e p n := by
  intro x hx
  obtain ⟨e', hl, p', hp', hxp⟩ := mem_stage4.1 hx
  by_cases hd : Disjoint (piece4 e' p') (closedHole e p)
  · exact Or.inl (mem_biUnion (show ((e', p') : List Bool × List Step) ∈ _ from ⟨⟨hl, hp'⟩, hd⟩) hxp)
  · exact Or.inr (mem_biUnion (show ((e', p') : List Bool × List Step) ∈ _ from ⟨⟨hl, hp'⟩, hd⟩) hxp)

theorem goodSet_subset_stage4 (e : List Bool) (p : List Step) (n : ℕ) : goodSet P e p n ⊆ stage4 P n := by
  intro x hx
  obtain ⟨i, ⟨⟨hl, hp'⟩, -⟩, hxi⟩ := mem_iUnion₂.1 hx
  exact mem_stage4.2 ⟨i.1, hl, i.2, hp', hxi⟩

theorem disjoint_goodSet_badSet (hP : IsPathDesign P) (e : List Bool) (p : List Step) (n : ℕ) :
    Disjoint (goodSet P e p n) (badSet P e p n) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨i, ⟨⟨hl, hpi⟩, hgood⟩, hxi⟩ := mem_iUnion₂.1 hx
  obtain ⟨i', ⟨⟨hl', hpi'⟩, hbad⟩, hxi'⟩ := mem_iUnion₂.1 hx'
  have hii : i.1 = i'.1 ∧ i.2 = i'.2 := by
    by_contra hne
    have hne' : i.1 ≠ i'.1 ∨ i.2 ≠ i'.2 := by
      by_contra hcon
      exact hne ⟨by_contra fun h => hcon (Or.inl h), by_contra fun h => hcon (Or.inr h)⟩
    exact Set.disjoint_left.1 (piece4_disjoint hP (hl.trans hl'.symm) hpi hpi' hne') hxi hxi'
  rw [hii.1, hii.2] at hgood
  exact hbad hgood

theorem disjoint_goodSet_closedHole (e : List Bool) (p : List Step) (n : ℕ) :
    Disjoint (goodSet P e p n) (closedHole e p) := by
  rw [Set.disjoint_left]
  intro x hx hxB
  obtain ⟨i, ⟨-, hgood⟩, hxi⟩ := mem_iUnion₂.1 hx
  exact Set.disjoint_left.1 hgood hxi hxB

/-- A point of a piece of depth `n` which misses the hole lies in the good set; a point of a piece which meets
it does not. -/
theorem mem_goodSet_iff (hP : IsPathDesign P) {e : List Bool} {p : List Step} {n : ℕ} {e' : List Bool}
    {p' : List Step} (hl : e'.length = n) (hp' : p' ∈ P e') {x : Ambient} (hx : x ∈ piece4 e' p') :
    x ∈ goodSet P e p n ↔ Disjoint (piece4 e' p') (closedHole e p) := by
  constructor
  · intro hxg
    by_contra hbad
    exact Set.disjoint_left.1 (disjoint_goodSet_badSet hP e p n) hxg
      (mem_biUnion (show ((e', p') : List Bool × List Step) ∈ _ from ⟨⟨hl, hp'⟩, hbad⟩) hx)
  · intro hd
    exact mem_biUnion (show ((e', p') : List Bool × List Step) ∈ _ from ⟨⟨hl, hp'⟩, hd⟩) hx

/-- **The restricted shrinking homeomorphism.** -/
theorem exists_good_shrink (hP : IsPathDesign P) {D : Set Ambient} (hsh : ShrinksInside (stage4 P) D)
    (e : List Bool) (p : List Step) (n₀ : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (j : ℕ) (h₁ : Ambient ≃ₜ Ambient), (∀ x ∈ D, h₁ x = x) ∧ (∀ x, x ∉ goodSet P e p n₀ → h₁ x = x) ∧
      (∀ (e' : List Bool) (p' : List Step), e'.length = n₀ → p' ∈ P e' → ∀ x ∈ piece4 e' p',
        h₁ x ∈ piece4 e' p') ∧
      ∀ x ∈ goodSet P e p n₀, ∀ x' : Ambient, SameStagePiece P j x x' → x' ∈ goodSet P e p n₀ →
        dist (h₁ x) (h₁ x') < η := by
  obtain ⟨j, h₀, hD, hsupp, hcomp, hsmall⟩ := hsh n₀ η hη
  have hpiece : ∀ (e' : List Bool) (p' : List Step), e'.length = n₀ → p' ∈ P e' → ∀ x ∈ piece4 e' p',
      h₀ x ∈ piece4 e' p' := by
    intro e' p' hl hp' x hx
    have h1 := hcomp x (mem_stage4.2 ⟨e', hl, p', hp', hx⟩)
    rw [← hl] at h1
    exact component_stage4 hP hp' hx h1
  have hFiff : ∀ x, h₀ x ∈ goodSet P e p n₀ ↔ x ∈ goodSet P e p n₀ := by
    intro x
    constructor
    · intro hx
      by_cases hxs : x ∈ stage4 P n₀
      · obtain ⟨e', hl, p', hp', hxp⟩ := mem_stage4.1 hxs
        have h1 := hpiece e' p' hl hp' x hxp
        exact (mem_goodSet_iff hP hl hp' hxp).2 ((mem_goodSet_iff hP hl hp' h1).1 hx)
      · rw [hsupp x hxs] at hx
        exact hx
    · intro hx
      obtain ⟨i, ⟨⟨hl, hp'⟩, hgood⟩, hxi⟩ := mem_iUnion₂.1 hx
      exact (mem_goodSet_iff hP hl hp' (hpiece i.1 i.2 hl hp' x hxi)).2 hgood
  have hfront : ∀ x ∈ frontier (goodSet P e p n₀), h₀ x = x := by
    intro x hx
    have hxF : x ∈ goodSet P e p n₀ := (isClosed_goodSet hP e p n₀).frontier_subset hx
    have hxc : x ∈ closure (goodSet P e p n₀)ᶜ := by
      rw [frontier_eq_closure_inter_closure] at hx
      exact hx.2
    have hsub : (goodSet P e p n₀)ᶜ ⊆ (stage4 P n₀)ᶜ ∪ badSet P e p n₀ := by
      intro y hy
      by_cases hys : y ∈ stage4 P n₀
      · rcases stage4_subset_good_union_bad e p n₀ hys with h | h
        · exact absurd h hy
        · exact Or.inr h
      · exact Or.inl hys
    have hxc' : x ∈ closure (stage4 P n₀)ᶜ ∪ badSet P e p n₀ := by
      have := closure_mono hsub hxc
      rwa [closure_union, (isClosed_badSet hP e p n₀).closure_eq] at this
    rcases hxc' with h | h
    · have hcl : IsClosed {y : Ambient | h₀ y = y} := isClosed_eq h₀.continuous continuous_id
      exact closure_minimal (fun y hy => hsupp y hy) hcl h
    · exact absurd h (Set.disjoint_left.1 (disjoint_goodSet_badSet hP e p n₀) hxF)
  obtain ⟨h₁, h₁F, h₁off⟩ := restrictHomeo_holds h₀ (goodSet P e p n₀) hFiff hfront
  refine ⟨j, h₁, ?_, h₁off, ?_, ?_⟩
  · intro x hx
    by_cases hxF : x ∈ goodSet P e p n₀
    · rw [h₁F x hxF]
      exact hD x hx
    · exact h₁off x hxF
  · intro e' p' hl hp' x hx
    by_cases hxF : x ∈ goodSet P e p n₀
    · rw [h₁F x hxF]
      exact hpiece e' p' hl hp' x hx
    · rw [h₁off x hxF]
      exact hx
  · intro x hx x' hs hx'
    rw [h₁F x hx, h₁F x' hx']
    obtain ⟨e', p', hl, hp', hxp, hx'p⟩ := hs
    have hxs : x ∈ stage4 P j := mem_stage4.2 ⟨e', hl, p', hp', hxp⟩
    have hsubp : piece4 e' p' ⊆ stage4 P j := fun y hy => mem_stage4.2 ⟨e', hl, p', hp', hy⟩
    exact hsmall x hxs x' ((isConnected_piece4 e' p').isPreconnected.subset_connectedComponentIn hxp hsubp hx'p)

/-! ### Smallness at the crushed faces -/

open Classical in
/-- A total map onto the core (the identity on the core). -/
def coreProj (X : Ambient) : ↥coreK :=
  if h : X ∈ coreK then ⟨X, h⟩ else ⟨((0 : Real.Angle), (0 : ℝ), (0 : ℂ)), by
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    simp⟩

theorem coreProj_of_mem {X : Ambient} (h : X ∈ coreK) : coreProj X = ⟨X, h⟩ := by
  simp only [coreProj, h, ↓reduceDIte]

theorem face_mem_closedHole {e : List Bool} {p : List Step} {c : ℝ} (hc : c ∈ closedGap e)
    {v : Real.Angle × ℂ} (hv : v ∈ tube3 p) : ((v.1, c, v.2) : Ambient) ∈ closedHole e p := ⟨hv, hc⟩

theorem face_mem_coreK {e : List Bool} {p : List Step} {c : ℝ} (hc : c ∈ closedGap e)
    {v : Real.Angle × ℂ} (hv : v ∈ tube3 p) : ((v.1, c, v.2) : Ambient) ∈ coreK :=
  coreU_subset_coreK (closedHole_subset_coreU e p (face_mem_closedHole hc hv))

/-- The deep tubes along a branch below `p` have small images at the crushed face. -/
theorem face_small_branch (hP : IsPathDesign P) {e : List Bool} {p : List Step} (hp : p ∈ P e) (a : ℕ → Bool)
    {c : ℝ} (hc : c ∈ closedGap e)
    (hlevel : ∀ X X' : Ambient, X.2.1 = c → ((∀ n : ℕ, SameStagePiece P n X X') ↔
      X'.2.1 = X.2.1 ∧ ∀ j : ℕ, SamePiece (branchIdx P e a) tube3 j (X.1, X.2.2) (X'.1, X'.2.2)))
    {Xc : Type} [MetricSpace Xc] (qc : ↥coreK → Xc) (hqc : IsHoleCQuotient P θ e p qc) {τ : ℝ} (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ p' ∈ branchBelow P e p a k, ∀ v ∈ tube3 p', ∀ v' ∈ tube3 p',
      dist (qc (coreProj (v.1, c, v.2))) (qc (coreProj (v'.1, c, v'.2))) < τ := by
  obtain ⟨-, -, -, hsys, hsame, hstage⟩ := branchWh_holds P hP
  set g : Unit × (Real.Angle × ℂ) → Xc := fun q => qc (coreProj (q.2.1, c, q.2.2)) with hg
  have hcont : ContinuousOn g ((univ : Set Unit) ×ˢ pieceStage (branchBelow P e p a) tube3 0) := by
    rw [hstage e p hp a, continuousOn_iff_continuous_domRestrict]
    have hfun : ((univ : Set Unit) ×ˢ tube3 p).domRestrict g =
        fun x : ↥((univ : Set Unit) ×ˢ tube3 p) =>
          qc ⟨((x : Unit × (Real.Angle × ℂ)).2.1, c, (x : Unit × (Real.Angle × ℂ)).2.2),
            face_mem_coreK hc x.2.2⟩ := by
      funext x
      show qc (coreProj _) = _
      rw [coreProj_of_mem (face_mem_coreK hc x.2.2)]
    rw [hfun]
    refine hqc.1.comp (Continuous.subtype_mk ?_ _)
    exact ((continuous_fst.comp continuous_snd).comp continuous_subtype_val).prodMk
      (continuous_const.prodMk ((continuous_snd.comp continuous_snd).comp continuous_subtype_val))
  have hconst : ∀ (l : Unit) (v v' : Real.Angle × ℂ),
      (∀ n : ℕ, SamePiece (branchBelow P e p a) tube3 n v v') → g (l, v) = g (l, v') := by
    intro l v v' hs
    have hv : v ∈ tube3 p := by
      obtain ⟨p'', hp'', hv, -⟩ := hs 0
      rw [← hstage e p hp a]
      exact mem_biUnion hp'' hv
    have hv' : v' ∈ tube3 p := by
      obtain ⟨p'', hp'', -, hv'⟩ := hs 0
      rw [← hstage e p hp a]
      exact mem_biUnion hp'' hv'
    show qc (coreProj (v.1, c, v.2)) = qc (coreProj (v'.1, c, v'.2))
    rw [coreProj_of_mem (face_mem_coreK hc hv), coreProj_of_mem (face_mem_coreK hc hv')]
    refine (hqc.2.2 _ _).2 (Or.inr (Or.inr ⟨face_mem_closedHole hc hv, ?_⟩))
    refine (hlevel (v.1, c, v.2) (v'.1, c, v'.2) rfl).2 ⟨rfl, fun j => ?_⟩
    exact (hsame e p hp a j v v' hv).2 (hs j)
  obtain ⟨N, hN⟩ := Poincare4D.PieceSmall.pieceSmall_holds (branchBelow P e p a) tube3 (hsys e p hp a) g hcont
    hconst τ hτ
  exact ⟨N, fun k hk p' hp' v hv v' hv' => hN k hk p' hp' v hv v' hv' ()⟩

theorem dist_level_le (X : Ambient) (c : ℝ) : dist X ((X.1, c, X.2.2) : Ambient) ≤ |X.2.1 - c| := by
  obtain ⟨φ, t, w⟩ := X
  rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq]
  exact max_le (abs_nonneg _) (max_le le_rfl (abs_nonneg _))

/-! ### The elements of Wh off the faces -/

/-- **(E′), first stage.** The map of the quotient by `𝒢_c` onto the one-disk quotient of the Step 1 quotient is
approximable by homeomorphisms relative to the image of the hole. -/
theorem nearHomeomorphismRel_wh (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    (hsep : ∀ e, ∀ p ∈ P e, IsDiskSep e (lastSign p) (relBelow P e p) (θ e p)) {e : List Bool} {p : List Step}
    (hp : p ∈ P e) {Q : Type} [MetricSpace Q] (f : Ambient → Q) (hf : IsStepOneMap P f) {Xc : Type}
    [MetricSpace Xc] (qc : ↥coreK → Xc) (hqc : IsHoleCQuotient P θ e p qc) {Y : Type} [MetricSpace Y]
    (d₁ : ↥(f '' coreK) → Y) (hd₁c : Continuous d₁) (hd₁s : Function.Surjective d₁)
    (hd₁ : ∀ u v : ↥(f '' coreK), d₁ u = d₁ v ↔ OneDiskRel f (placedDisk p (θ e p)) u v) (b₁ : Xc → Y)
    (hb₁c : Continuous b₁) (hb₁ : ∀ x, b₁ (qc x) = d₁ (restrictPiece f coreK x)) :
    NearHomeomorphismRel b₁ (qc '' holeSet e p) := by
  have hK : CompactSpace ↥coreK := isCompact_iff_compactSpace.1 isCompact_coreK
  have hX₁ : CompactSpace ↥(f '' coreK) := isCompact_iff_compactSpace.1 (isCompact_coreK.image hf.1)
  have hb₁s : Function.Surjective b₁ := by
    intro y
    obtain ⟨u, rfl⟩ := hd₁s y
    obtain ⟨X, hX, hXu⟩ := u.2
    refine ⟨qc ⟨X, hX⟩, ?_⟩
    rw [hb₁]
    congr 1
    exact Subtype.ext hXu
  refine Poincare4D.QuotientShrink.quotientShrink_holds.2 qc b₁ hqc.1 hqc.2.1 hb₁c hb₁s (holeSet e p) ?_
  intro τ hτ
  -- constants
  obtain ⟨δ₁, hδ₁, hqcu⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hqc.1) (τ / 4) (by positivity)
  obtain ⟨δ₂, hδ₂, hd₁u⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hd₁c) τ hτ
  obtain ⟨hdef, -⟩ := (idealStepOne_holds P hP).2 f hf
  obtain ⟨i₀, hi₀⟩ := hdef.small δ₂ hδ₂
  obtain ⟨δ, hδ, hdisk⟩ := disk_in_tube hne hF hp
  obtain ⟨-, htop, hbot, -⟩ := branchWh_holds P hP
  have hlr := leftEndpoint_lt_rightEndpoint e
  have hcr : rightEndpoint e ∈ closedGap e := ⟨hlr.le, le_refl _⟩
  have hcl : leftEndpoint e ∈ closedGap e := ⟨le_refl _, hlr.le⟩
  obtain ⟨N₁, hN₁⟩ := face_small_branch hP hp topBranch hcr (fun X X' hX => htop e X X' hX) qc hqc
    (show 0 < τ / 4 by positivity)
  obtain ⟨N₂, hN₂⟩ := face_small_branch hP hp botBranch hcl (fun X X' hX => hbot e X X' hX) qc hqc
    (show 0 < τ / 4 by positivity)
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → 6 / 5 * (1 / 3 : ℝ) ^ n < min δ δ₁ := by
    have hm : 0 < min δ δ₁ / 2 := by
      have := lt_min hδ hδ₁
      linarith
    obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one hm (show (1 / 3 : ℝ) < 1 by norm_num)
    refine ⟨n₁, fun n hn => ?_⟩
    have h1 : (1 / 3 : ℝ) ^ n ≤ (1 / 3 : ℝ) ^ n₁ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    linarith
  set n₀ : ℕ := max (max (e.length + 1) i₀) (max (e.length + max N₁ N₂) n₁) with hn₀
  have hn₀e : e.length + 1 ≤ n₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hn₀i : i₀ ≤ n₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hn₀N : e.length + max N₁ N₂ ≤ n₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hcell := hn₁ n₀ ((le_max_right _ _).trans (le_max_right _ _))
  have hcellδ : 6 / 5 * (1 / 3 : ℝ) ^ n₀ < δ := hcell.trans_le (min_le_left _ _)
  have hcellδ₁ : 6 / 5 * (1 / 3 : ℝ) ^ n₀ < δ₁ := hcell.trans_le (min_le_right _ _)
  have hsh := diskShrink_holds P hP hne ρ ε κ W θ hρ hF e p hp (hsep e p hp)
  obtain ⟨j, h₁, h₁D, h₁off, h₁piece, h₁small⟩ := exists_good_shrink hP hsh e p n₀ hδ₁
  have hfixB : ∀ x ∈ closedHole e p, h₁ x = x := fun x hx =>
    h₁off x fun hg => Set.disjoint_left.1 (disjoint_goodSet_closedHole e p n₀) hg hx
  have hinvB : ∀ x : Ambient, h₁ x ∈ closedHole e p → h₁ x = x := fun x hx =>
    h₁.injective (hfixB _ hx)
  have hinvD : ∀ x : Ambient, h₁ x ∈ placedDisk p (θ e p) → h₁ x = x := fun x hx =>
    h₁.injective (h₁D _ hx)
  have hcore : ∀ x : Ambient, x ∈ coreK ↔ h₁ x ∈ coreK := by
    intro x
    by_cases hx : x ∈ goodSet P e p n₀
    · obtain ⟨e', hl, p', hp', hxp⟩ := mem_stage4.1 (goodSet_subset_stage4 e p n₀ hx)
      have h1 := h₁piece e' p' hl hp' x hxp
      exact ⟨fun _ => coreU_subset_coreK (piece4_subset_coreU e' p' h1),
        fun _ => coreU_subset_coreK (piece4_subset_coreU e' p' hxp)⟩
    · rw [h₁off x hx]
  refine ⟨h₁.subtype hcore, ?_, ?_, ?_, ?_⟩
  · -- the homeomorphism respects `𝒢_c`
    intro x y
    rw [hqc.2.2, hqc.2.2]
    show HoleCRel P θ e p x y ↔ HoleCRel P θ e p (h₁ x) (h₁ y)
    constructor
    · rintro (hxy | ⟨hx, hy⟩ | ⟨hx, hs⟩)
      · exact Or.inl (congrArg h₁ hxy)
      · rw [h₁D _ hx, h₁D _ hy]
        exact Or.inr (Or.inl ⟨hx, hy⟩)
      · have hy := closedHole_saturated hP hs hp hx
        rw [hfixB _ hx, hfixB _ hy]
        exact Or.inr (Or.inr ⟨hx, hs⟩)
    · rintro (hxy | ⟨hx, hy⟩ | ⟨hx, hs⟩)
      · exact Or.inl (h₁.injective hxy)
      · have e1 := hinvD _ hx
        have e2 := hinvD _ hy
        rw [e1] at hx
        rw [e2] at hy
        exact Or.inr (Or.inl ⟨hx, hy⟩)
      · have hy := closedHole_saturated hP hs hp hx
        have e1 := hinvB _ hx
        have e2 := hinvB _ hy
        rw [e1, e2] at hs
        rw [e1] at hx
        exact Or.inr (Or.inr ⟨hx, hs⟩)
  · -- it is the identity on the hole
    intro x hx
    have : (h₁.subtype hcore) x = x := Subtype.ext (hfixB _ hx)
    rw [this]
  · -- the fibres become small
    intro x x' hxx'
    rw [hb₁, hb₁] at hxx'
    -- a point over the image of the disk is moved close to the disk
    have hhair : ∀ y : ↥coreK, f (y : Ambient) ∈ f '' placedDisk p (θ e p) →
        ∃ d ∈ placedDisk p (θ e p), dist (h₁ (y : Ambient)) d < δ₁ := by
      rintro y ⟨d, hd, hdy⟩
      rcases (hf.2.2.2 d (y : Ambient)).1 hdy with h | hs
      · refine ⟨d, hd, ?_⟩
        rw [← h, h₁D d hd, dist_self]
        exact hδ₁
      · obtain ⟨e', p', hl, hp', hdK, hyK⟩ := hs n₀
        have hlen : e.length < e'.length := by omega
        have hgood : Disjoint (piece4 e' p') (closedHole e p) :=
          piece_meets_disk_good hP hp hdisk hp' hlen (by rw [hl]; exact hcellδ) hd hdK
        have hdg := (mem_goodSet_iff hP hl hp' hdK).2 hgood
        have hyg := (mem_goodSet_iff hP hl hp' hyK).2 hgood
        have := h₁small d hdg (y : Ambient) (hs j) hyg
        rw [h₁D d hd] at this
        exact ⟨d, hd, by rwa [dist_comm]⟩
    rcases (hd₁ _ _).1 hxx' with hα | ⟨hxD, hx'D⟩
    · have hfx : f (x : Ambient) = f (x' : Ambient) := congrArg Subtype.val hα
      rcases (hf.2.2.2 (x : Ambient) (x' : Ambient)).1 hfx with h | hs
      · have : x = x' := Subtype.ext h
        rw [this, dist_self]
        exact hτ
      · obtain ⟨e', p', hl, hp', hxK, hx'K⟩ := hs n₀
        by_cases hgood : Disjoint (piece4 e' p') (closedHole e p)
        · have hxg := (mem_goodSet_iff hP hl hp' hxK).2 hgood
          have hx'g := (mem_goodSet_iff hP hl hp' hx'K).2 hgood
          have h1 : dist ((h₁.subtype hcore) x) ((h₁.subtype hcore) x') < δ₁ :=
            h₁small (x : Ambient) hxg (x' : Ambient) (hs j) hx'g
          have := hqcu h1
          linarith
        · have hxb : (x : Ambient) ∉ goodSet P e p n₀ := fun h => hgood ((mem_goodSet_iff hP hl hp' hxK).1 h)
          have hx'b : (x' : Ambient) ∉ goodSet P e p n₀ := fun h =>
            hgood ((mem_goodSet_iff hP hl hp' hx'K).1 h)
          have e1 : (h₁.subtype hcore) x = x := Subtype.ext (h₁off _ hxb)
          have e2 : (h₁.subtype hcore) x' = x' := Subtype.ext (h₁off _ hx'b)
          rw [e1, e2]
          obtain ⟨z, hz, hzB⟩ := Set.not_disjoint_iff.1 hgood
          have hlen : e.length < e'.length := by omega
          have hk : max N₁ N₂ ≤ e'.length - e.length := by omega
          -- the estimate through the face level
          have hest : ∀ (a : ℕ → Bool) (c : ℝ), c ∈ closedGap e → c ∈ cellN e' →
              p' ∈ branchBelow P e p a (e'.length - e.length) →
              (∀ v ∈ tube3 p', ∀ v' ∈ tube3 p',
                dist (qc (coreProj (v.1, c, v.2))) (qc (coreProj (v'.1, c, v'.2))) < τ / 4) →
              dist (qc x) (qc x') < τ := by
            intro a c hc hcc hbr hsmall
            have hsub : tube3 p' ⊆ tube3 p := by
              obtain ⟨r, rfl⟩ := hbr.2
              exact tube_append_subset p r
            have hmid := hsmall ((x : Ambient).1, (x : Ambient).2.2) hxK.1
              ((x' : Ambient).1, (x' : Ambient).2.2) hx'K.1
            have hxc : dist x (coreProj ((x : Ambient).1, c, (x : Ambient).2.2)) < δ₁ := by
              rw [coreProj_of_mem (face_mem_coreK hc (hsub hxK.1))]
              have h1 := dist_level_le (x : Ambient) c
              have h2 := cellN_dist hxK.2 hcc
              rw [hl] at h2
              exact lt_of_le_of_lt (h1.trans h2) hcellδ₁
            have hx'c : dist x' (coreProj ((x' : Ambient).1, c, (x' : Ambient).2.2)) < δ₁ := by
              rw [coreProj_of_mem (face_mem_coreK hc (hsub hx'K.1))]
              have h1 := dist_level_le (x' : Ambient) c
              have h2 := cellN_dist hx'K.2 hcc
              rw [hl] at h2
              exact lt_of_le_of_lt (h1.trans h2) hcellδ₁
            have h3 := hqcu hxc
            have h4 := hqcu hx'c
            calc dist (qc x) (qc x')
                ≤ dist (qc x) (qc (coreProj ((x : Ambient).1, c, (x : Ambient).2.2))) +
                  dist (qc (coreProj ((x : Ambient).1, c, (x : Ambient).2.2)))
                    (qc (coreProj ((x' : Ambient).1, c, (x' : Ambient).2.2))) +
                  dist (qc (coreProj ((x' : Ambient).1, c, (x' : Ambient).2.2))) (qc x') :=
                  dist_triangle4 _ _ _ _
              _ < τ := by
                  rw [dist_comm (qc (coreProj ((x' : Ambient).1, c, (x' : Ambient).2.2))) (qc x')]
                  linarith
          rcases bad_piece_branch hP hp hp' hlen hz hzB with ⟨hcc, hbr⟩ | ⟨hcc, hbr⟩
          · exact hest topBranch _ hcr hcc hbr fun v hv v' hv' =>
              hN₁ _ ((le_max_left _ _).trans hk) p' hbr v hv v' hv'
          · exact hest botBranch _ hcl hcc hbr fun v hv v' hv' =>
              hN₂ _ ((le_max_right _ _).trans hk) p' hbr v hv v' hv'
    · obtain ⟨d, hd, hdx⟩ := hhair x hxD
      obtain ⟨d', hd', hdx'⟩ := hhair x' hx'D
      have hdK : d ∈ coreK := coreU_subset_coreK (placedDisk_subset_coreU hne hρ hF hp hd)
      have hd'K : d' ∈ coreK := coreU_subset_coreK (placedDisk_subset_coreU hne hρ hF hp hd')
      have hstar : qc ⟨d, hdK⟩ = qc ⟨d', hd'K⟩ := (hqc.2.2 _ _).2 (Or.inr (Or.inl ⟨hd, hd'⟩))
      have h1 : dist ((h₁.subtype hcore) x) (⟨d, hdK⟩ : ↥coreK) < δ₁ := hdx
      have h2 : dist ((h₁.subtype hcore) x') (⟨d', hd'K⟩ : ↥coreK) < δ₁ := hdx'
      have h3 := hqcu h1
      have h4 := hqcu h2
      rw [hstar] at h3
      calc dist (qc ((h₁.subtype hcore) x)) (qc ((h₁.subtype hcore) x'))
          ≤ dist (qc ((h₁.subtype hcore) x)) (qc ⟨d', hd'K⟩) +
              dist (qc ⟨d', hd'K⟩) (qc ((h₁.subtype hcore) x')) := dist_triangle _ _ _
        _ < τ := by
            rw [dist_comm (qc ⟨d', hd'K⟩) (qc ((h₁.subtype hcore) x'))]
            linarith
  · -- the homeomorphism moves points within pieces with small images
    intro x
    rw [hb₁, hb₁]
    apply hd₁u
    show dist (f (x : Ambient)) (f (h₁ (x : Ambient))) < δ₂
    by_cases hx : (x : Ambient) ∈ goodSet P e p n₀
    · obtain ⟨e', hl, p', hp', hxp⟩ := mem_stage4.1 (goodSet_subset_stage4 e p n₀ hx)
      have h1 := h₁piece e' p' hl hp' _ hxp
      have hsub : piece4 e' p' ⊆ stage4 P i₀ := fun y hy =>
        stage4_anti hP hn₀i (mem_stage4.2 ⟨e', hl, p', hp', hy⟩)
      exact hi₀ _ (hsub hxp) _
        ((isConnected_piece4 e' p').isPreconnected.subset_connectedComponentIn hxp hsub h1)
    · rw [h₁off _ hx, dist_self]
      exact hδ₂

/-- **(E′): the quotient by `𝒢_c` is homeomorphic to the Step 2 quotient, relative to the hole.** -/
theorem idealHoleE_holds : idealHoleETarget := by
  intro P hP hne ρ ε κ W θ hρ hF hsep e p hp Q _ f hf X₂ _ α₂ hα₂ Xc _ qc hqc
  have hK : CompactSpace ↥coreK := isCompact_iff_compactSpace.1 isCompact_coreK
  have hX₁ : CompactSpace ↥(f '' coreK) := isCompact_iff_compactSpace.1 (isCompact_coreK.image hf.1)
  have hXc : CompactSpace Xc := ⟨by
    rw [← hqc.2.1.range_eq]
    exact isCompact_range hqc.1⟩
  have hDc : IsCompact (placedDisk p (θ e p)) := isCompact_placedDisk hP hne hρ hF hp
  obtain ⟨Y, hY, d₁, hd₁c, hd₁s, hd₁⟩ := exists_oneDiskQuotient hf.1 hDc
  have hα₁c : Continuous (restrictPiece f coreK) := (hf.1.comp continuous_subtype_val).subtype_mk _
  -- the factor through the quotient by one disk
  obtain ⟨b₂, hb₂c, hb₂⟩ := compactQuotient_holds.2.2 d₁ α₂ hd₁c hd₁s hα₂.1 (by
    intro u v huv
    rcases (hd₁ u v).1 huv with h | ⟨hu, hv⟩
    · rw [h]
    · exact (hα₂.2.2 u v).2 (Or.inr ⟨e, p, hp, hu, hv⟩))
  obtain ⟨b₁, hb₁c, hb₁⟩ := compactQuotient_holds.2.2 qc (fun x => d₁ (restrictPiece f coreK x)) hqc.1 hqc.2.1
    (hd₁c.comp hα₁c) (by
    intro x y hxy
    rcases (hqc.2.2 x y).1 hxy with h | ⟨hx, hy⟩ | ⟨-, hs⟩
    · rw [Subtype.ext h]
    · exact (hd₁ _ _).2 (Or.inr ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩)
    · have : restrictPiece f coreK x = restrictPiece f coreK y :=
        Subtype.ext ((hf.2.2.2 x y).2 (Or.inr hs))
      rw [this])
  have h1 := nearHomeomorphismRel_wh hP hne hρ hF hsep hp f hf qc hqc d₁ hd₁c hd₁s hd₁ b₁ hb₁c hb₁
  have h2 := nearHomeomorphismRel_otherDisks hP hne hρ hF hsep hp f hf α₂ hα₂ d₁ hd₁c hd₁s hd₁ b₂ hb₂c hb₂
  obtain ⟨e₁, -, he₁⟩ := h1 1 one_pos
  obtain ⟨e₂, -, he₂⟩ := h2 1 one_pos
  refine ⟨e₁.trans e₂, fun x hx => ?_⟩
  show e₂ (e₁ (qc x)) = α₂ (restrictPiece f coreK x)
  rw [he₁ (qc x) ⟨x, hx, rfl⟩, hb₁, he₂ _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hb₂]

end Design

end Poincare4D.IdealDesign
