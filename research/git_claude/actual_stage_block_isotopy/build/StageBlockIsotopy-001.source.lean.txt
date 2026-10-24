import StageBlockIsotopyTarget
import StageBlockIsotopyRaw
import StageOffSeam
import StageRetainedBoundaryCore
import CorrectedFiniteConsumers

/-! Proof of CL-ACTUAL-STAGE-BLOCK-ISOTOPY. A given isotopy of ONE original signed block, fixing its whole physical
boundary, extends to an ambient isotopy of the SAME finite `Stage T N`.

Route. Seam compatibility is DERIVED, never assumed.
- **Seam lemma** (`seam_mem_boundary`). If a point of the selected block is also a point of a DIFFERENT original
  block, it lies on the selected block's physical `boundarySet`. The classification is my `StageOffSeam`:
  - `same_level` and `far_levels` are impossible;
  - for a parent/child pair, the original `adjacent_block_equal_iff` makes the point
    `explicitAttachMap … a` (`explicitAttachMap_mem_boundary`) or `correctedMark a` (`corrected_mem_boundary`).
- **Extension** (`extFun`). A block self-map `f` acts as `stageBlock p ↦ stageBlock (f p)` on the block's range and is
  the identity elsewhere.
- **Joint continuity** (`continuous_extFun`). Paste over the finite closed cover `ℝ × range stageBlock`
  (`isClosedEmbedding_stageBlock`) ∪ `ℝ × otherBlocks` (`isClosed_otherBlocks`, `exists_block`) with Mathlib
  `ContinuousOn.union_of_isClosed`.
  - On the first piece the map is `stageBlock ∘ Φ ∘ (embedding inverse)`.
  - On the second it is the identity, by the seam lemma and boundary fixing.
- **Isotopy.** `H t` is the extension of `G t`, with inverse the extension of `(G t).symm`. Its support is
  `stageBlock '' K`, compact as a continuous image. The retained boundary is fixed by `stageBlock_mem_iff` (its
  `boundarySet` conjunct) together with the other-block clause. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageBlockIsotopyProof
open Set Topology Function
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary CoreFramedTubeBridge
open ActualFiniteStageOffSeam (nodeBlock_eq_of_stage same_level adjacent_level far_levels exists_block otherBlocks
  isClosed_otherBlocks mem_otherBlocks)
open ActualStageBlockIsotopyNext

variable (T : LevelTree) (N : ℕ)

/-! ## The seam lemma, from the ORIGINAL corrected seams -/

/-- A point of the selected original block that is also a point of a DIFFERENT original block lies on the selected
block's physical boundary. -/
theorem seam_mem_boundary {d e : ℕ} {hd : d ≤ N} {he : e ≤ N} {v : Vertex T d} {w : Vertex T e}
    (hne : (⟨e,w⟩ : InfiniteCorrected.Index T) ≠ ⟨d,v⟩)
    {p : FiniteKinkPlumbing.Space (T.sign d v)} {q : FiniteKinkPlumbing.Space (T.sign e w)}
    (h : stageBlock T N d hd v p = stageBlock T N e he w q) :
    p ∈ FiniteKinkBoundary.boundarySet (T.sign d v) := by
  rcases lt_trichotomy d e with hlt | rfl | hgt
  · obtain rfl | h2 : e = d + 1 ∨ d + 2 ≤ e := by omega
    · -- the other block is a child of the selected one: `p` is on the explicit outgoing torus
      have hv := adjacent_level T N h
      subst hv
      obtain ⟨a,hp,-⟩ := (InfiniteCorrected.adjacent_block_equal_iff T d w p q).mp (nodeBlock_eq_of_stage T N h)
      rw [hp]
      exact explicitAttachMap_mem_boundary (T.sign d (T.children d w).1) (fun _ => T.kinkCount (d+1) w)
        (T.children d w).2 a
    · exact absurd h (far_levels T N h2 p q)
  · obtain rfl := same_level T N h
    exact absurd rfl hne
  · obtain rfl | h2 : d = e + 1 ∨ e + 2 ≤ d := by omega
    · -- the other block is the parent of the selected one: `p` is on the corrected incoming mark
      have hw := adjacent_level T N h.symm
      subst hw
      obtain ⟨a,-,hp⟩ := (InfiniteCorrected.adjacent_block_equal_iff T e v q p).mp
        (nodeBlock_eq_of_stage T N h.symm)
      rw [hp]
      exact corrected_mem_boundary (T.sign (e+1) v) a
    · exact absurd h.symm (far_levels T N h2 q p)

/-! ## Extension of a block self-map by the identity -/

variable {d : ℕ} (hd : d ≤ N) (v : Vertex T d)

open Classical in
/-- `stageBlock p ↦ stageBlock (f p)` on the selected block, the identity elsewhere. -/
def extFun (f : FiniteKinkPlumbing.Space (T.sign d v) → FiniteKinkPlumbing.Space (T.sign d v))
    (x : Stage T N) : Stage T N :=
  if h : x ∈ range (stageBlock T N d hd v) then stageBlock T N d hd v (f (Classical.choose h)) else x

theorem extFun_block (f : FiniteKinkPlumbing.Space (T.sign d v) → FiniteKinkPlumbing.Space (T.sign d v))
    (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    extFun T N hd v f (stageBlock T N d hd v p) = stageBlock T N d hd v (f p) := by
  have h : stageBlock T N d hd v p ∈ range (stageBlock T N d hd v) := ⟨p,rfl⟩
  rw [extFun, dite_eq_left h, injective_stageBlock T N d hd v (Classical.choose_spec h)]

theorem extFun_not_mem (f : FiniteKinkPlumbing.Space (T.sign d v) → FiniteKinkPlumbing.Space (T.sign d v))
    {x : Stage T N} (hx : x ∉ range (stageBlock T N d hd v)) : extFun T N hd v f x = x := by
  rw [extFun, dite_eq_right hx]

theorem extFun_of_fix (f : FiniteKinkPlumbing.Space (T.sign d v) → FiniteKinkPlumbing.Space (T.sign d v))
    (hf : ∀ p, f p = p) (x : Stage T N) : extFun T N hd v f x = x := by
  by_cases h : x ∈ range (stageBlock T N d hd v)
  · obtain ⟨p,rfl⟩ := h
    rw [extFun_block, hf]
  · exact extFun_not_mem T N hd v f h

/-- Every OTHER original block is fixed pointwise, as soon as `f` fixes the selected block's physical boundary. -/
theorem extFun_other (f : FiniteKinkPlumbing.Space (T.sign d v) → FiniteKinkPlumbing.Space (T.sign d v))
    (hf : ∀ p ∈ FiniteKinkBoundary.boundarySet (T.sign d v), f p = p)
    {e : ℕ} (he : e ≤ N) {w : Vertex T e} (hne : (⟨e,w⟩ : InfiniteCorrected.Index T) ≠ ⟨d,v⟩)
    (q : FiniteKinkPlumbing.Space (T.sign e w)) :
    extFun T N hd v f (stageBlock T N e he w q) = stageBlock T N e he w q := by
  by_cases h : stageBlock T N e he w q ∈ range (stageBlock T N d hd v)
  · obtain ⟨p,hp⟩ := h
    rw [← hp, extFun_block, hf p (seam_mem_boundary T N hne hp)]
  · exact extFun_not_mem T N hd v f h

theorem extFun_mem_otherBlocks
    (f : FiniteKinkPlumbing.Space (T.sign d v) → FiniteKinkPlumbing.Space (T.sign d v))
    (hf : ∀ p ∈ FiniteKinkBoundary.boundarySet (T.sign d v), f p = p)
    {x : Stage T N} (hx : x ∈ otherBlocks T N d v) : extFun T N hd v f x = x := by
  obtain ⟨e,he⟩ := mem_iUnion.mp hx
  obtain ⟨w,hne,q,rfl⟩ := mem_iUnion.mp he
  exact extFun_other T N hd v f hf _ hne q

/-- The whole retained Stage boundary is fixed. -/
theorem extFun_retained (f : FiniteKinkPlumbing.Space (T.sign d v) → FiniteKinkPlumbing.Space (T.sign d v))
    (hf : ∀ p ∈ FiniteKinkBoundary.boundarySet (T.sign d v), f p = p)
    {x : Stage T N} (hx : x ∈ retainedStageBoundary T N) : extFun T N hd v f x = x := by
  obtain ⟨e,he,w,q,rfl⟩ := exists_block T N x
  by_cases hne : (⟨e,w⟩ : InfiniteCorrected.Index T) = ⟨d,v⟩
  · obtain ⟨rfl,hw⟩ := Sigma.mk.inj hne
    obtain rfl := eq_of_heq hw
    rw [extFun_block, hf q ((stageBlock_mem_iff T N e he w q).mp hx).1]
  · exact extFun_other T N hd v f hf he hne q

/-- The selected block's range and all other blocks cover `Stage T N`. -/
theorem block_or_other (x : Stage T N) :
    x ∈ range (stageBlock T N d hd v) ∨ x ∈ otherBlocks T N d v := by
  obtain ⟨e,he,w,q,rfl⟩ := exists_block T N x
  by_cases hne : (⟨e,w⟩ : InfiniteCorrected.Index T) = ⟨d,v⟩
  · obtain ⟨rfl,hw⟩ := Sigma.mk.inj hne
    obtain rfl := eq_of_heq hw
    exact Or.inl ⟨q,rfl⟩
  · exact Or.inr (mem_otherBlocks T N he hne q)

/-! ## Joint continuity by finite closed-cover pasting -/

theorem continuousOn_block
    (Φ : ℝ → FiniteKinkPlumbing.Space (T.sign d v) → FiniteKinkPlumbing.Space (T.sign d v))
    (hΦ : Continuous (fun z : ℝ × FiniteKinkPlumbing.Space (T.sign d v) => Φ z.1 z.2)) :
    ContinuousOn (fun z : ℝ × Stage T N => extFun T N hd v (Φ z.1) z.2)
      (univ ×ˢ range (stageBlock T N d hd v)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let pre : (univ ×ˢ range (stageBlock T N d hd v) : Set (ℝ × Stage T N)) →
      FiniteKinkPlumbing.Space (T.sign d v) := fun z => Classical.choose z.2.2
  have hpre : Continuous pre := by
    rw [(isClosedEmbedding_stageBlock T N d hd v).toIsEmbedding.toIsInducing.continuous_iff]
    have hc : stageBlock T N d hd v ∘ pre =
        fun z : (univ ×ˢ range (stageBlock T N d hd v) : Set (ℝ × Stage T N)) => z.1.2 :=
      funext fun z => Classical.choose_spec z.2.2
    rw [hc]
    exact continuous_snd.comp continuous_subtype_val
  have heq : (univ ×ˢ range (stageBlock T N d hd v)).domRestrict
      (fun z : ℝ × Stage T N => extFun T N hd v (Φ z.1) z.2) =
      fun z : (univ ×ˢ range (stageBlock T N d hd v) : Set (ℝ × Stage T N)) =>
        stageBlock T N d hd v (Φ z.1.1 (pre z)) := by
    funext z
    show extFun T N hd v (Φ z.1.1) z.1.2 = _
    rw [extFun, dite_eq_left z.2.2]
  rw [heq]
  exact (stageBlock T N d hd v).continuous.comp
    (hΦ.comp ((continuous_fst.comp continuous_subtype_val).prodMk hpre))

theorem continuous_extFun
    (Φ : ℝ → FiniteKinkPlumbing.Space (T.sign d v) → FiniteKinkPlumbing.Space (T.sign d v))
    (hΦ : Continuous (fun z : ℝ × FiniteKinkPlumbing.Space (T.sign d v) => Φ z.1 z.2))
    (hb : ∀ t, ∀ p ∈ FiniteKinkBoundary.boundarySet (T.sign d v), Φ t p = p) :
    Continuous (fun z : ℝ × Stage T N => extFun T N hd v (Φ z.1) z.2) := by
  have hcC : ContinuousOn (fun z : ℝ × Stage T N => extFun T N hd v (Φ z.1) z.2)
      (univ ×ˢ otherBlocks T N d v) :=
    continuous_snd.continuousOn.congr fun z hz => extFun_mem_otherBlocks T N hd v (Φ z.1) (hb z.1) hz.2
  have hAC : (univ ×ˢ range (stageBlock T N d hd v)) ∪ (univ ×ˢ otherBlocks T N d v) =
      (univ : Set (ℝ × Stage T N)) :=
    eq_univ_of_forall fun z => (block_or_other T N hd v z.2).imp (fun h => ⟨mem_univ _,h⟩)
      (fun h => ⟨mem_univ _,h⟩)
  rw [← continuousOn_univ, ← hAC]
  exact (continuousOn_block T N hd v Φ hΦ).union_of_isClosed hcC
    (isClosed_univ.prod (isClosedEmbedding_stageBlock T N d hd v).isClosed_range)
    (isClosed_univ.prod (isClosed_otherBlocks T N d v))

/-! ## The extended homeomorphism -/

theorem symm_fix (g : FiniteKinkPlumbing.Space (T.sign d v) ≃ₜ FiniteKinkPlumbing.Space (T.sign d v))
    (hg : ∀ p ∈ FiniteKinkBoundary.boundarySet (T.sign d v), g p = p) :
    ∀ p ∈ FiniteKinkBoundary.boundarySet (T.sign d v), g.symm p = p :=
  fun p hp => g.symm_apply_eq.mpr (hg p hp).symm

/-- The extension of a boundary-fixing block homeomorphism, with inverse the extension of its inverse. -/
def extHomeo (g : FiniteKinkPlumbing.Space (T.sign d v) ≃ₜ FiniteKinkPlumbing.Space (T.sign d v))
    (hg : ∀ p ∈ FiniteKinkBoundary.boundarySet (T.sign d v), g p = p) : Stage T N ≃ₜ Stage T N where
  toFun := extFun T N hd v g
  invFun := extFun T N hd v g.symm
  left_inv x := by
    by_cases h : x ∈ range (stageBlock T N d hd v)
    · obtain ⟨p,rfl⟩ := h
      rw [extFun_block, extFun_block, g.symm_apply_apply]
    · rw [extFun_not_mem T N hd v _ h, extFun_not_mem T N hd v _ h]
  right_inv x := by
    by_cases h : x ∈ range (stageBlock T N d hd v)
    · obtain ⟨p,rfl⟩ := h
      rw [extFun_block, extFun_block, g.apply_symm_apply]
    · rw [extFun_not_mem T N hd v _ h, extFun_not_mem T N hd v _ h]
  continuous_toFun := (continuous_extFun T N hd v (fun _ => g) (g.continuous.comp continuous_snd)
    (fun _ => hg)).comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
  continuous_invFun := (continuous_extFun T N hd v (fun _ => g.symm) (g.symm.continuous.comp continuous_snd)
    (fun _ => symm_fix T v g hg)).comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)

/-! ## The producer -/

theorem stageBlockIsotopyTarget_holds : stageBlockIsotopyTarget := by
  intro T N d hd v G K hGc hGic hG0 hG1 hGb hK hGK
  have hb : ∀ t, ∀ p ∈ FiniteKinkBoundary.boundarySet (T.sign d v), G t p = p := fun t p hp => hGb t p hp
  have hbi : ∀ t, ∀ p ∈ FiniteKinkBoundary.boundarySet (T.sign d v), (G t).symm p = p :=
    fun t => symm_fix T v (G t) (hb t)
  let H : ℝ → Stage T N ≃ₜ Stage T N := fun t => extHomeo T N hd v (G t) (hb t)
  have hH : ∀ t x, H t x = extFun T N hd v (G t) x := fun _ _ => rfl
  have hHi : ∀ t x, (H t).symm x = extFun T N hd v (G t).symm x := fun _ _ => rfl
  have hout : ∀ (t : ℝ) (x : Stage T N), x ∉ stageBlock T N d hd v '' K → H t x = x ∧ (H t).symm x = x := by
    intro t x hx
    rw [hH, hHi]
    by_cases h : x ∈ range (stageBlock T N d hd v)
    · obtain ⟨p,rfl⟩ := h
      have hp : p ∉ K := fun hp => hx ⟨p,hp,rfl⟩
      rw [extFun_block, extFun_block, (hGK t p hp).1, (hGK t p hp).2]
      exact ⟨rfl,rfl⟩
    · exact ⟨extFun_not_mem T N hd v _ h,extFun_not_mem T N hd v _ h⟩
  have hKc : IsCompact (stageBlock T N d hd v '' K) := hK.image (stageBlock T N d hd v).continuous
  refine ⟨H,continuous_extFun T N hd v (fun t => G t) hGc hb,
    continuous_extFun T N hd v (fun t => (G t).symm) hGic hbi,?_,?_,?_,?_,hKc,hout,?_,?_,?_⟩
  · -- (1) start
    refine Homeomorph.ext fun x => ?_
    rw [hH]
    exact extFun_of_fix T N hd v _ (fun p => by rw [hG0]; rfl) x
  · -- (1) stationary
    intro t ht
    refine Homeomorph.ext fun x => ?_
    rw [hH, hH, hG1 t ht]
  · -- (2) H is G on the selected block
    intro t p
    exact ⟨extFun_block T N hd v _ p,extFun_block T N hd v _ p⟩
  · -- (3) every other original block fixed pointwise
    intro e he w hne t q
    exact ⟨extFun_other T N hd v _ (hb t) he hne q,extFun_other T N hd v _ (hbi t) he hne q⟩
  · -- (4) closure of the forward moved set
    intro t
    exact closure_minimal (fun x hx => by_contra fun hn => hx (hout t x hn).1) hKc.isClosed
  · -- (4) closure of the inverse moved set
    intro t
    exact closure_minimal (fun x hx => by_contra fun hn => hx (hout t x hn).2) hKc.isClosed
  · -- (5) the retained Stage boundary
    intro t x hx
    exact ⟨extFun_retained T N hd v _ (hb t) hx,extFun_retained T N hd v _ (hbi t) hx⟩

/-- The exact frozen raw consumer, applied to the real producer. -/
theorem exact_consumer : stageBlockIsotopyTarget := exactRaw stageBlockIsotopyTarget_holds

/-- **Expanded raw consumer.** The frozen literal `exactRaw` applied to the real producer, at an ARBITRARY given block
isotopy, and destructured at its full arity (twelve components). It returns the block, other-block and
retained-boundary forward laws in the shapes root's consumer freeze `0f4c5e0b7` uses. -/
theorem expanded_consumer (T : LevelTree) (N d : ℕ) (hd : d ≤ N) (v : Vertex T d)
    (G : ℝ → FiniteKinkPlumbing.Space (T.sign d v) ≃ₜ FiniteKinkPlumbing.Space (T.sign d v))
    (K : Set (FiniteKinkPlumbing.Space (T.sign d v)))
    (hGc : Continuous (fun p : ℝ × FiniteKinkPlumbing.Space (T.sign d v) => G p.1 p.2))
    (hGic : Continuous (fun p : ℝ × FiniteKinkPlumbing.Space (T.sign d v) => (G p.1).symm p.2))
    (hG0 : G 0 = Homeomorph.refl (FiniteKinkPlumbing.Space (T.sign d v)))
    (hG1 : ∀ t : ℝ, 1 ≤ t → G t = G 1)
    (hGb : ∀ (t : ℝ) (p : FiniteKinkPlumbing.Space (T.sign d v)),
      p ∈ FiniteKinkBoundary.boundarySet (T.sign d v) → G t p = p)
    (hK : IsCompact K)
    (hGK : ∀ (t : ℝ) (p : FiniteKinkPlumbing.Space (T.sign d v)), p ∉ K → G t p = p ∧ (G t).symm p = p) :
    ∃ H : ℝ → Stage T N ≃ₜ Stage T N,
      Continuous (fun p : ℝ × Stage T N => H p.1 p.2) ∧ H 0 = Homeomorph.refl (Stage T N) ∧
      (∀ (t : ℝ) (p : FiniteKinkPlumbing.Space (T.sign d v)),
        H t (stageBlock T N d hd v p) = stageBlock T N d hd v (G t p)) ∧
      (∀ (e : ℕ) (he : e ≤ N) (w : Vertex T e), (⟨e,w⟩ : InfiniteCorrected.Index T) ≠ ⟨d,v⟩ →
        ∀ (t : ℝ) (q : FiniteKinkPlumbing.Space (T.sign e w)),
          H t (stageBlock T N e he w q) = stageBlock T N e he w q) ∧
      IsCompact (stageBlock T N d hd v '' K) ∧
      (∀ (t : ℝ) (x : Stage T N), x ∈ retainedStageBoundary T N → H t x = x) := by
  obtain ⟨H,hc,-,h0,-,h2,h3,hKc,-,-,-,h5⟩ :=
    exactRaw stageBlockIsotopyTarget_holds T N d hd v G K hGc hGic hG0 hG1 hGb hK hGK
  exact ⟨H,hc,h0,fun t p => (h2 t p).1,fun e he w hne t q => (h3 e he w hne t q).1,hKc,
    fun t x hx => (h5 t x hx).1⟩

end Poincare4D.ActualStageBlockIsotopyProof

#print axioms Poincare4D.ActualStageBlockIsotopyProof.stageBlockIsotopyTarget_holds
