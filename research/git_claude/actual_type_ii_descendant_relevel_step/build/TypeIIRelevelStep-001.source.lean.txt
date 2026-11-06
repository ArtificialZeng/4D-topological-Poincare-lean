import TypeIIRelevelStepTarget
import TypeIIRelevelFullLiteralTarget
import TypeIIFirstHeightMargin
import WhiteheadRotatedRelevel

/-!
# CL-ACTUAL-TYPE-II-DESCENDANT-RELEVEL-STEP: proofs

* `exists_sep`: a positive finite separation for an injective real family on a finite type.
* **The step** (`relevelStep_holds`).
  - **Child values.** For each parent, `exists_exitLevels_near` gives an injective Cantor-exit sequence within `ε`
    of its value. The children take it at their natural codes. Same parent: distinct by code. Different parents:
    distinct by the old `8 ε` separation.
  - **The relevel.** `exists_relevel_finset` runs on the nonempty child pieces, with open rooms the parent interiors
    (`descendantTrace_holds` nesting) and the parent values as the constants.
  - **The new scale.** `ε' = min (ε / 2) (min (σ / 8) (ρ / 4))`, with `σ` the finite separation and `ρ` the common
    finite-gap margin (`common_margin`).
* **The base** (`relevelBase_holds`). It invokes `firstHeightMargin_holds` ONCE, keeps the whole tuple, and takes
  `ε₀ = min (σ₀ / 8) (min (δ / 4) ((W − w₀ − κ) / 4))`.
* **The literal consumer.** It is the base composed with one step at depth `0`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRelevelStep

open Set Metric
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualTypeIIFirstHeight (Succ hatch successorPiece common_margin)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece eqDesc0 descendantTrace_holds)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth)

noncomputable instance (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (j : ℕ) : Fintype (Desc T D w j) := by
  classical
  unfold Desc
  exact Subtype.fintype _

/-- **A positive finite separation** for an injective real family on a finite type. -/
theorem exists_sep {ι : Type*} [Fintype ι] {f : ι → ℝ} (hf : Function.Injective f) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ i i', i ≠ i' → σ ≤ |f i - f i'| := by
  classical
  let S : Finset (ι × ι) := (Finset.univ ×ˢ Finset.univ).filter (fun q => q.1 ≠ q.2)
  by_cases hS : S.Nonempty
  · refine ⟨(S.image (fun q => |f q.1 - f q.2|)).min' (hS.image _), ?_, fun i i' hii => ?_⟩
    · rw [Finset.lt_min'_iff]
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
      exact abs_pos.2 (sub_ne_zero.2 (hf.ne (Finset.mem_filter.1 hq).2))
    · have hmem : (i, i') ∈ S := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hii⟩
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun q => |f q.1 - f q.2|) hmem)
  · refine ⟨1, one_pos, fun i i' hii => absurd ⟨(i, i'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hii⟩⟩ hS⟩

/-- **The exact arbitrary-finite-depth relevel step** (frozen `relevelStepTarget`). -/
theorem relevelStep_holds : relevelStepTarget := by
  classical
  intro T D w e j θ b ε hinv
  obtain ⟨hθc, hθb, hbex, hε, hsep, hgap⟩ := hinv
  obtain ⟨-, hdisj, -, hnest, -⟩ := descendantTrace_holds T D w (gapCentre e)
  have hcomp : ∀ i, IsCompact (descPiece T D w (gapCentre e) (j + 1) i) := fun i =>
    ((descendantTrace_holds T D w (gapCentre e)).1 (j + 1) i).1
  -- new values
  choose y hyinj hy using fun p : Bool × Desc T D w j =>
    CantorExit.exists_exitLevels_near (hbex p).1.1 hε (∅ : Finset ℝ)
  let parent : Bool × Desc T D w (j + 1) → Bool × Desc T D w j := fun i => (i.1, par T D w j i.2)
  let code : Desc T D w (j + 1) → ℕ := fun v => ((v.val : Fin _) : ℕ)
  let b' : Bool × Desc T D w (j + 1) → ℝ := fun i => y (parent i) (code i.2)
  have hb'near : ∀ i, |b' i - b (parent i)| < ε := fun i => (hy _ _).2.1
  have hb'ex : ∀ i, b' i ∈ cantorExitLevels := fun i => (hy _ _).1
  have hb'inj : Function.Injective b' := by
    intro i i' heq
    by_cases hp : parent i = parent i'
    · have h1 : y (parent i) (code i.2) = y (parent i) (code i'.2) := by
        have : b' i' = y (parent i) (code i'.2) := by simp only [b', hp]
        rw [← this]; exact heq
      have hc := hyinj (parent i) h1
      have h2 : i.2 = i'.2 := Subtype.ext (Fin.ext hc)
      have h1 : (parent i).1 = (parent i').1 := congrArg Prod.fst hp
      exact Prod.ext h1 h2
    · exfalso
      have s := hsep _ _ hp
      have n1 := abs_lt.1 (hb'near i)
      have n2 := abs_lt.1 (hb'near i')
      have : b' i = b' i' := heq
      rcases abs_cases (b (parent i) - b (parent i')) with ⟨hab, -⟩ | ⟨hab, -⟩ <;> rw [hab] at s <;> linarith
  -- the relevel
  let K := descPiece T D w (gapCentre e) (j + 1)
  let s : Finset (Bool × Desc T D w (j + 1)) := Finset.univ.filter (fun i => (K i).Nonempty)
  have hc : ∀ i ∈ s, ∀ x ∈ interior (descPiece T D w (gapCentre e) j (parent i)), θ x = b (parent i) :=
    fun i _ x hx => hθb _ x (interior_subset hx)
  obtain ⟨r, hr, hrU, θ', hθ'c, hθ'K, hθ'out, hθ'M⟩ :=
    exists_relevel_finset (θ := θ) hθc s (K := K)
      (U := fun i => interior (descPiece T D w (gapCentre e) j (parent i))) (c := fun i => b (parent i)) (v := b')
      (fun i _ => hcomp i) (fun i hi => (Finset.mem_filter.1 hi).2) (fun _ _ => isOpen_interior)
      (fun i _ => hnest j i.1 i.2) hc
      (fun i _ i' _ hii => hdisj (j + 1) i i' hii) hε.le (fun i _ => (hb'near i).le)
  -- new scale
  obtain ⟨σ, hσ, hσsep⟩ := exists_sep hb'inj
  obtain ⟨ρ, hρ, hρgap⟩ := common_margin hb'ex (e.length + (j + 1) + 3)
  let ε' := min (ε / 2) (min (σ / 8) (ρ / 4))
  have hε'pos : 0 < ε' := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε'1 : ε' ≤ ε / 2 := min_le_left _ _
  have hε'2 : ε' ≤ σ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'3 : ε' ≤ ρ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨θ', b', ε', r, ⟨hθ'c, ?_, hb'ex, hε'pos, ?_, ?_⟩, hr, hε'1, hb'near, ?_, ?_, ?_, hθ'M⟩
  · intro i p hp
    exact hθ'K i (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨p, hp⟩⟩) p hp
  · intro i i' hii
    have := hσsep i i' hii
    linarith
  · intro i y' hy' v hv
    exact hρgap i y' (by linarith) v hv
  · intro i hi
    exact hrU i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
  · intro p hp
    refine hθ'out p fun i hi hpi => ?_
    exact hp (parent i) (hrU i hi hpi)
  · intro p hp
    exact hθ'out p fun i hi => hp i (Finset.mem_filter.1 hi).2


/-- **The original base consumer** (frozen `relevelBaseTarget`): ONE invocation of the first-height margin, the whole
tuple retained, and the depth-zero invariant with its budget. -/
theorem relevelBase_holds : relevelBaseTarget := by
  classical
  intro T D w e ε hε
  obtain ⟨h1, h2, h3, W, κ, θ₁, a, c1, c2, c3, c4, c5, c6, c7, c8, c9, ⟨δ, hδ, hm⟩, c10, c11, c12, c13, c14, c15,
    c16, c17, c18, J, Fdisk, E, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩ :=
    Poincare4D.ActualTypeIIFirstHeight.firstHeightMargin_holds T D w e ε hε
  let b0 : Bool × Desc T D w 0 → ℝ := fun i => a (i.1, eqDesc0 T D w i.2)
  have hb0inj : Function.Injective b0 :=
    c8.comp (Function.Injective.prodMap Function.injective_id (eqDesc0 T D w).injective)
  obtain ⟨σ₀, hσ₀, hσ₀sep⟩ := exists_sep hb0inj
  have hWκ : 0 < W - gapHalfWidth e - κ := by linarith
  let ε₀ := min (σ₀ / 8) (min (δ / 4) ((W - gapHalfWidth e - κ) / 4))
  have hε₀ : 0 < ε₀ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε₀1 : ε₀ ≤ σ₀ / 8 := min_le_left _ _
  have hε₀2 : ε₀ ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀3 : ε₀ ≤ (W - gapHalfWidth e - κ) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hinv : StageInv T D w e 0 θ₁ b0 ε₀ := by
    refine ⟨c7, fun i p hp => c11 (i.1, eqDesc0 T D w i.2) p hp, fun i => c9 _, hε₀, fun i i' hii => ?_,
      fun i y hy v hv => hm (i.1, eqDesc0 T D w i.2) y (by linarith) v (by simpa using hv)⟩
    have := hσ₀sep i i' hii
    linarith
  exact ⟨h1, h2, h3, W, κ, θ₁, a, δ, c1, c2, c3, c4, c5, c6, c7, c8, c9, hδ, hm, c10, c11, c12, c13, c14, c15,
    c16, c17, c18, J, Fdisk, E, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, fun _ _ => rfl,
    ε₀, hinv, by linarith, by linarith⟩

/-- **The literal original consumer** (frozen `relevelLiteralConsumerTarget`): the base, then one step at depth
`0`. -/
theorem relevelLiteralConsumer_holds : relevelLiteralConsumerTarget := by
  intro T D w e ε hε
  obtain ⟨-, -, -, W, κ, θ₁, a, δ, c1, -, -, -, c5, -, c7, -, -, -, -, -, c11, -, -, -, -, -, -, -,
    J, Fdisk, E, -, -, -, -, -, -, -, -, -, -, -, -, -, ε₀, hinv, -, h5⟩ := relevelBase_holds T D w e ε hε
  obtain ⟨θ₂, b, ε', r, hinv', -, -, hnear, -, hout, -, hM⟩ := relevelStep_holds T D w e 0 θ₁ _ ε₀ hinv
  obtain ⟨hc2, hpiece2, hex2, hε'pos, hsep2, -⟩ := hinv'
  refine ⟨W, κ, ε₀, θ₁, θ₂, a, b, c1, c5, hinv.2.2.2.1, h5, c7, hc2, fun h v p hp hread => c11 (h, v) p ⟨hp, hread⟩,
    fun h v hv p hp hread => hpiece2 (h, ⟨v, hv⟩) p ⟨hp, hread⟩, hex2, ?_, fun h v => hnear (h, v), hM, ?_⟩
  · intro i i' heq
    by_contra hne
    have := hsep2 i i' hne
    rw [heq, sub_self, abs_zero] at this
    linarith
  · intro p hH hL
    apply hout p
    intro i hi
    have hint : p ∈ interior (hatch i.1) := interior_mono inter_subset_left hi
    cases hb : i.1
    · rw [hb] at hint; exact hL hint
    · rw [hb] at hint; exact hH hint


/-- **The complete literal contract** (frozen `relevelFullLiteralTarget`): ONE base tuple, then ONE step at depth `0`
under the SAME tuple. -/
theorem relevelFullLiteral_holds : relevelFullLiteralTarget := by
  intro T D w e ε hε
  obtain ⟨h1, h2, h3, W, κ, θ₁, a, δ, c1, c2, c3, c4, c5, c6, c7, c8, c9, hδ, hm, c10, c11, c12, c13, c14, c15,
    c16, c17, c18, J, Fdisk, E, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, hid, ε₀, hinv, h4, h5⟩ :=
    relevelBase_holds T D w e ε hε
  obtain ⟨θ₂, b₂, ε₁, r, hinv', hr, hε₁, hnear, hthick, hout, hout2, hM⟩ :=
    relevelStep_holds T D w e 0 θ₁ _ ε₀ hinv
  exact ⟨h1, h2, h3, W, κ, θ₁, a, δ, c1, c2, c3, c4, c5, c6, c7, c8, c9, hδ, hm, c10, c11, c12, c13, c14, c15,
    c16, c17, c18, J, Fdisk, E, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, hid, ε₀, hinv, h4, h5,
    θ₂, b₂, ε₁, r, hinv', hr, hε₁, hnear, hthick, hout, hout2, hM⟩

end Poincare4D.ActualTypeIIRelevelStep
