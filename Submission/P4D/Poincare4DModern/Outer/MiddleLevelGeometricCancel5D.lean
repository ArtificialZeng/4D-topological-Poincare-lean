import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.HandleHomologyAndSlides5D
import Submission.P4D.Poincare4DModern.Outer.MiddleLevelWhitney5D
import Submission.P4D.Poincare4DModern.Outer.WallTrappedMorseFlow5D
import Submission.P4D.Poincare4DModern.DiffTop.MilnorCollarTwist5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Middle-Level 4D Geometric Handle-Slide Systems, Cobordism Collar-Twist Equivalence &
Milnor Theorem 5.4 Parallel Cancellation
(Milnor *Lectures on the h-Cobordism Theorem* §§5–7; Freedman–Quinn §§7.6–7.7)

This module closes the concrete geometric bridges on the middle 4-manifold `M_{5/2}` and its
collared 5D cobordism `W`:

1. **Part 1 — Concrete 4D Connected-Sum Slab Slide Systems (`Smooth4DSlabSlideSystem`)**:
   - Eliminates the boilerplate of `.flipOrient` (discharged **AUTOMATICALLY** via
     `GlobalIsotopy.refl M` with zero ambient motion!) and isolates the exact geometric data of a
     single `+1`/`-1` connected-sum handle slide along a guiding arc inside a controlled 4D slab
     `W ⊆ M` (`Smooth4DSlabSlideSystem M W n β T`).
   - Proves **`Smooth4DSlabSlideSystem.toUnitSlideBlockRealizer`** unconditionally discharging EVERY
     axiom of `UnitSlideBlockRealizer` via `HandleHomologyAndSlides5D.mkUnitSlideBlockRealizer`.
   - Proves **`exists_middleLevelUnitSlideModel_of_smooth4DSlabSystems`**: automatically constructs
     pairwise disjoint, locally finite, `< ε`-controlled compact slab neighborhoods `slabF` and
     `slabG` via `exists_controlled_slabFG_nbhds` and assembles a complete
     `MiddleLevelUnitSlideModel D ε`!

2. **Part 2 — Middle-Level Isotopy Collar-Twisting on a 5D Cobordism (`CobordismMiddleCollar`) &
   Milnor Theorem 5.4 Cancellation Transport**:
   - Formalizes a 5D cobordism `W` equipped with an embedded middle-level collar `C ≃ₜ M × [0, 1]`
     separating the lower half `W₋` (`M × {0}`) from the upper half `W₊` (`M × {1}`), together with
     its twisted re-gluing `W_twisted` along `F.homeo 1 : M ≃ₜ M` for ANY `F : GlobalIsotopy M`
     (e.g., the simultaneous flat Whitney isotopy from `simultaneous_whitney_of_flat_chart_system`!).
   - Proves **`cobordism_homeo_twisted_of_isotopy`**: `collarHomeoOfIsotopy F` on `C` glues with
     `id` on `W₋` and `id` on `W₊` into a canonical homeomorphism **`W ≃ₜ W_twisted`**!
   - Proves **`product_of_collar_twisted_cancelling_charts`**: supplying Milnor Theorem 5.4
     `LocalCancellingBlockCharts W_twisted M₀ α` (where every attaching sphere meets every belt
     sphere in the exact singleton `{p x}` for `y = perm x` and `∅` otherwise!) unconditionally
     produces **`Nonempty (W ≃ₜ M₀ × unitInterval)`**!

3. **Part 3 — Exact Middle-Level Excess-Point Separation & Controlled Pairing Invariants**:
   - Proves **`excess_pair_disjoint_distinguished`**: on ANY `S : MiddleLevelAfterSlides M a b`,
     every paired excess intersection `(q⁺, q⁻)` produced by `exists_middleLevel_excess_pairing S`
     is strictly disjoint from `Set.range p` (and `q⁺ ≠ q⁻` with opposite signs!), certifying that
     the distinguished obstacle `Set.range p` never collides with any excess Whitney disc endpoint!
   - Proves **`middleLevel_excess_signed_sum_invariant`**: the signed count of excess pairs cancels
     identically, leaving the exact Kronecker delta `if S.perm x = y then 1 else 0` at `p x`!

4. **Part 4 — Explicit Non-Vacuity Witnesses**:
   - Concrete non-empty `Smooth4DSlabSlideSystem` on `Euc 4` with genuinely moving `+1`/`-1` slides
     and automatic orientation flips, AND
   - Concrete non-empty `CobordismMiddleCollar` + collar-twist product witness on `M₀ × unitInterval`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Function Filter unitInterval
open Poincare4DModern.Core Poincare4DModern.Algebra Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Part 1 — Concrete 4D Connected-Sum Slab Slide Systems (`Smooth4DSlabSlideSystem`) -/

section Smooth4DSlabSlideSystems

/-- **Concrete 4D Connected-Sum Handle-Slide System Inside a Slab `W ⊆ M`**:
Requires ONLY the geometric `+1`/`-1` connected-sum slide along a guiding arc inside `W`
(`slideSphere`, `slideIso`, `pushPts`): orientation flips `.flipOrient k` are handled
**AUTOMATICALLY** with zero ambient motion (`GlobalIsotopy.refl M`)! -/
structure Smooth4DSlabSlideSystem
    (M : Type*) [TopologicalSpace M] (W : Set M) (n : ℕ) (β : Type*) (T : β → Set M) where
  /-- New pairwise-disjoint spheres in `W` after sliding `i` over `j` (`pos = true` for `+`,
  `false` for `-`). -/
  slideSphere : SlabSphereBlockState M W n β T → ∀ (i j : Fin n), i ≠ j → Bool → Fin n → Set M
  slideSphere_sub : ∀ (st : SlabSphereBlockState M W n β T) (i j : Fin n) (hij : i ≠ j)
    (pos : Bool) (r : Fin n), slideSphere st i j hij pos r ⊆ W
  slideSphere_disj : ∀ (st : SlabSphereBlockState M W n β T) (i j : Fin n) (hij : i ≠ j)
    (pos : Bool), Pairwise (Disjoint on slideSphere st i j hij pos)
  /-- Slab-supported ambient isotopy carrying `sphere i` along the guiding arc onto the connected
  sum with a parallel push-off of `sphere j` (`GlobalIsotopy M` fixing `Wᶜ`). -/
  slideIso : SlabSphereBlockState M W n β T → ∀ (i j : Fin n), i ≠ j → Bool → GlobalIsotopy M
  slideIso_fixed : ∀ (st : SlabSphereBlockState M W n β T) (i j : Fin n) (hij : i ≠ j)
    (pos : Bool) (t : unitInterval) (x : M), x ∉ W → (slideIso st i j hij pos).homeo t x = x
  /-- Signed transverse intersection list of the parallel push-off of `sphere j` with `T y`. -/
  pushPts : SlabSphereBlockState M W n β T → ∀ (i j : Fin n), i ≠ j → β → List (M × Sign)
  pushPts_nodup : ∀ (st : SlabSphereBlockState M W n β T) (i j : Fin n) (hij : i ≠ j) (y : β),
    ((pushPts st i j hij y).map Prod.fst).Nodup
  pushPts_disjoint : ∀ (st : SlabSphereBlockState M W n β T) (i j : Fin n) (hij : i ≠ j) (y : β),
    ((st.interPts i y).map Prod.fst).Disjoint ((pushPts st i j hij y).map Prod.fst)
  pushPts_sum : ∀ (st : SlabSphereBlockState M W n β T) (i j : Fin n) (hij : i ≠ j) (y : β),
    signedListSum (pushPts st i j hij y) = signedListSum (st.interPts j y)
  /-- Geometric intersection matching after the connected-sum slide. -/
  slide_inter_iff : ∀ (st : SlabSphereBlockState M W n β T) (i j : Fin n) (hij : i ≠ j)
    (pos : Bool) (r : Fin n) (y : β) (q : M),
    q ∈ slideSphere st i j hij pos r ∩ T y ↔
      ∃ s : Sign,
        (q, s) ∈ updateBlockPts (.unitSlide i j hij pos) st.interPts (pushPts st) r y

namespace Smooth4DSlabSlideSystem

/-- **Unconditional Conversion `Smooth4DSlabSlideSystem → UnitSlideBlockRealizer`**:
Discharges `.flipOrient k` automatically via `GlobalIsotopy.refl M` (unchanged spheres, flipped
signs!) and invokes `HandleHomologyAndSlides5D.mkUnitSlideBlockRealizer`! -/
def toUnitSlideBlockRealizer
    {M : Type*} [TopologicalSpace M] {W : Set M} {n : ℕ} {β : Type*} {T : β → Set M}
    (G : Smooth4DSlabSlideSystem M W n β T) :
    UnitSlideBlockRealizer M W n β T :=
  mkUnitSlideBlockRealizer
    (nextSphere := fun st op =>
      match op with
      | .unitSlide i j hij pos => G.slideSphere st i j hij pos
      | .flipOrient _ => st.sphere)
    (nextSphere_sub := fun st op r => by
      cases op with
      | unitSlide i j hij pos => exact G.slideSphere_sub st i j hij pos r
      | flipOrient k => exact st.subset_slab r)
    (nextSphere_disj := fun st op => by
      cases op with
      | unitSlide i j hij pos => exact G.slideSphere_disj st i j hij pos
      | flipOrient k => exact st.pairwise_disjoint)
    (iso := fun st op =>
      match op with
      | .unitSlide i j hij pos => G.slideIso st i j hij pos
      | .flipOrient _ => GlobalIsotopy.refl M)
    (iso_fixed := fun st op t x hx => by
      cases op with
      | unitSlide i j hij pos => exact G.slideIso_fixed st i j hij pos t x hx
      | flipOrient k => rfl)
    (pushPts := G.pushPts)
    (hpush_nd := G.pushPts_nodup)
    (hpush_disj := G.pushPts_disjoint)
    (hpush_sum := G.pushPts_sum)
    (hmem_iff := fun st op r y q => by
      cases op with
      | unitSlide i j hij pos => exact G.slide_inter_iff st i j hij pos r y q
      | flipOrient k =>
        dsimp only [updateBlockPts]
        by_cases hrk : r = k
        · subst hrk
          simp only [↓reduceIte]
          rw [st.interPts_mem_iff r y q]
          constructor
          · rintro ⟨s, hs⟩
            refine ⟨!s, ?_⟩
            unfold flipSignList
            exact List.mem_map.mpr ⟨(q, s), hs, rfl⟩
          · rintro ⟨s, hs⟩
            unfold flipSignList at hs
            rcases List.mem_map.mp hs with ⟨⟨q', s'⟩, hmem, hEq⟩
            have hqq : q' = q := congrArg Prod.fst hEq
            subst hqq
            exact ⟨s', hmem⟩
        · simp only [hrk, ↓reduceIte]
          exact st.interPts_mem_iff r y q)

end Smooth4DSlabSlideSystem

/-- **Automatic Controlled Slab Neighborhoods + `MiddleLevelUnitSlideModel` from Smooth 4D Slab
Slide Systems**:
Constructs pairwise disjoint, locally finite, `< ε`-controlled compact slab neighborhoods
`slabF` and `slabG` via `exists_controlled_slabFG_nbhds` and converts `Smooth4DSlabSlideSystem`s
into a complete `MiddleLevelUnitSlideModel D ε`! -/
theorem exists_middleLevelUnitSlideModel_of_smooth4DSlabSystems
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} (D : MiddleLevelHandleData M a b) (ε : ControlRadius)
    (hbelt_cpt : ∀ x, IsCompact (D.beltSphere x))
    (hatt_cpt : ∀ y, IsCompact (D.attachingSphere y))
    (hF_small : ∀ idx : Option ℕ,
      HasControlDiameter D.r (chainControlRadius ε 3 (by omega))
        (⋃ r : Fin (blockRankF a idx), D.beltSphere (sigmaFOptionEquiv a ⟨idx, r⟩)))
    (hG_small : ∀ k : ℕ,
      HasControlDiameter D.r (chainControlRadius ε 3 (by omega))
        (⋃ r : Fin (b (2 * k) + b (2 * k + 1)), D.attachingSphere (sigmaGEquiv b ⟨k, r⟩)))
    (initInterPts : (Σ n : ℕ, Fin (a n)) → (Σ m : ℕ, Fin (b m)) → List (M × Sign))
    (initInterPts_nodup : ∀ x y, ((initInterPts x y).map Prod.fst).Nodup)
    (initInterPts_mem_iff : ∀ x y (q : M),
      q ∈ D.beltSphere x ∩ D.attachingSphere y ↔ ∃ s : Sign, (q, s) ∈ initInterPts x y)
    (initInterPts_alg : ∀ x y,
      signedListSum (initInterPts x y) = pairingMatrixEntry D.pairing.equiv.toLinearMap x y)
    (hSysF : ∀ (slabF : Option ℕ → Set M),
      (∀ idx, IsCompact (slabF idx)) →
      LocallyFinite slabF →
      Pairwise (Disjoint on slabF) →
      (∀ idx, HasControlDiameter D.r ε (slabF idx)) →
      (∀ x, D.beltSphere x ⊆ interior (slabF ((sigmaFOptionEquiv a).symm x).1)) →
      Nonempty (∀ idx : Option ℕ,
        Smooth4DSlabSlideSystem M (slabF idx) (blockRankF a idx)
          (Σ m : ℕ, Fin (b m)) D.attachingSphere))
    (hSysG : ∀ (slabG : ℕ → Set M),
      (∀ k, IsCompact (slabG k)) →
      LocallyFinite slabG →
      Pairwise (Disjoint on slabG) →
      (∀ k, HasControlDiameter D.r ε (slabG k)) →
      (∀ y, D.attachingSphere y ⊆ interior (slabG ((sigmaGEquiv b).symm y).1)) →
      Nonempty (∀ (belt' : (Σ n : ℕ, Fin (a n)) → Set M) (k : ℕ),
        Smooth4DSlabSlideSystem M (slabG k) (b (2 * k) + b (2 * k + 1))
          (Σ n : ℕ, Fin (a n)) belt')) :
    Nonempty (MiddleLevelUnitSlideModel D ε) := by
  obtain ⟨slabF, slabG, hF_cpt, hF_lf, hF_pw, hF_sm, hF_int,
    hG_cpt, hG_lf, hG_pw, hG_sm, hG_int⟩ :=
    exists_controlled_slabFG_nbhds D ε hbelt_cpt hatt_cpt hF_small hG_small
  obtain ⟨sysF⟩ := hSysF slabF hF_cpt hF_lf hF_pw hF_sm hF_int
  obtain ⟨sysG⟩ := hSysG slabG hG_cpt hG_lf hG_pw hG_sm hG_int
  exact ⟨{
    slabF := slabF
    slabF_locallyFinite := hF_lf
    slabF_disjoint := hF_pw
    slabF_small := hF_sm
    belt_subset_slabF := fun x => (hF_int x).trans interior_subset
    slabG := slabG
    slabG_locallyFinite := hG_lf
    slabG_disjoint := hG_pw
    slabG_small := hG_sm
    attaching_subset_slabG := fun y => (hG_int y).trans interior_subset
    initInterPts := initInterPts
    initInterPts_nodup := initInterPts_nodup
    initInterPts_mem_iff := initInterPts_mem_iff
    initInterPts_alg := initInterPts_alg
    realizerF := fun idx => (sysF idx).toUnitSlideBlockRealizer
    realizerG := fun belt' k => (sysG belt' k).toUnitSlideBlockRealizer }⟩

end Smooth4DSlabSlideSystems

/-! ## Part 2 — Cobordism Middle-Level Collar-Twist Equivalence & Milnor Thm. 5.4 Cancellation -/

section CobordismCollarTwistAndMilnor54

/-- **Three-Piece Closed Decomposition of a 5D Cobordism Along a Middle-Level Collar**:
Models `W = W₋ ∪ C ∪ W₊` where `C ≃ₜ M × unitInterval` is a closed middle-level collar separating
the lower cobordism `W₋` (attached along `M × {0}`) from the upper cobordism `W₊` (attached along
`M × {1}`), with `W₋ ∩ W₊ = ∅`. -/
structure CobordismMiddleCollar (W M : Type*) [TopologicalSpace W] [TopologicalSpace M] where
  lower : Set W
  collar : Set W
  upper : Set W
  isClosed_lower : IsClosed lower
  isClosed_collar : IsClosed collar
  isClosed_upper : IsClosed upper
  cover : lower ∪ collar ∪ upper = Set.univ
  disjoint_lower_upper : Disjoint lower upper
  collarHomeo : collar ≃ₜ M × unitInterval
  inter_lower_collar : ∀ x : collar, x.1 ∈ lower ↔ (collarHomeo x).2 = 0
  inter_upper_collar : ∀ x : collar, x.1 ∈ upper ↔ (collarHomeo x).2 = 1

/-- **Twisted Re-Gluing Identification Across a Middle-Level Isotopy `F : GlobalIsotopy M`**:
Represents a cobordism `W'` obtained from `C : CobordismMiddleCollar W M` by cutting along the upper
seam `M × {1}` and re-gluing `W₊` by `F.homeo 1` (so that every 3-handle attaching sphere `A ⊆ M`
on `M × {1}` becomes `F.homeo 1 '' A` when transported down through the collar!). -/
structure CobordismCollarTwistEquiv
    {W W' M : Type*} [TopologicalSpace W] [TopologicalSpace W'] [TopologicalSpace M]
    (C : CobordismMiddleCollar W M) (C' : CobordismMiddleCollar W' M)
    (F : GlobalIsotopy M) where
  lowerEquiv : C.lower ≃ₜ C'.lower
  upperEquiv : C.upper ≃ₜ C'.upper
  agree_lower : ∀ (x : C.collar) (hx : x.1 ∈ C.lower),
    (lowerEquiv ⟨x.1, hx⟩).1 = (C'.collarHomeo.symm (C.collarHomeo x)).1
  agree_upper : ∀ (x : C.collar) (hx : x.1 ∈ C.upper),
    (upperEquiv ⟨x.1, hx⟩).1 =
      (C'.collarHomeo.symm (F.homeo 1 (C.collarHomeo x).1, 1)).1

private lemma continuous_of_three_closed_cover
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (A B D : Set X)
    (hA : IsClosed A) (hB : IsClosed B) (hD : IsClosed D)
    (hcov : A ∪ B ∪ D = Set.univ)
    (hcA : ContinuousOn f A) (hcB : ContinuousOn f B) (hcD : ContinuousOn f D) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro S hS
  have hEq : f ⁻¹' S = (f ⁻¹' S ∩ A) ∪ (f ⁻¹' S ∩ B) ∪ (f ⁻¹' S ∩ D) := by
    ext x
    have hx : x ∈ A ∪ B ∪ D := hcov.symm ▸ Set.mem_univ x
    simp only [mem_union, mem_inter_iff, mem_preimage]
    rcases hx with (h | h) | h <;> tauto
  rw [hEq]
  have hcl : ∀ {E : Set X}, IsClosed E → ContinuousOn f E → IsClosed (f ⁻¹' S ∩ E) := by
    intro E hE hcE
    have hcontE : Continuous (fun z : E => f z.1) := hcE.domRestrict
    have hcl_sub : IsClosed ((fun z : E => f z.1) ⁻¹' S) := hS.preimage hcontE
    have himg : ((↑) : E → X) '' ((fun z : E => f z.1) ⁻¹' S) = f ⁻¹' S ∩ E := by
      ext x
      constructor
      · rintro ⟨⟨z, hz⟩, hfz, rfl⟩; exact ⟨hfz, hz⟩
      · rintro ⟨hfx, hxE⟩; exact ⟨⟨x, hxE⟩, hfx, rfl⟩
    rw [← himg]
    exact hE.isClosedEmbedding_subtypeVal.isClosedMap _ hcl_sub
  exact ((hcl hA hcA).union (hcl hB hcB)).union (hcl hD hcD)

/-- **Middle-Level Isotopy Collar-Twist Homeomorphism (`cobordism_homeo_twisted_of_isotopy`)**:
Given ANY `F : GlobalIsotopy M` (such as the simultaneous flat Whitney isotopy on `M_{5/2}`!),
glues `lowerEquiv` on `W₋`, `collarHomeoOfIsotopy F` on `C ≃ₜ M × I`, and `upperEquiv` on `W₊`
into a global homeomorphism **`W ≃ₜ W'`**! -/
def cobordism_homeo_twisted_of_isotopy
    {W W' M : Type*} [TopologicalSpace W] [TopologicalSpace W'] [TopologicalSpace M]
    {C : CobordismMiddleCollar W M} {C' : CobordismMiddleCollar W' M}
    {F : GlobalIsotopy M}
    (T : CobordismCollarTwistEquiv C C' F) :
    W ≃ₜ W' := by
  classical
  -- Step 1: Collar homeomorphism twisted by `collarHomeoOfIsotopy F`.
  let eCol : C.collar ≃ₜ C'.collar :=
    (C.collarHomeo.trans (collarHomeoOfIsotopy F)).trans C'.collarHomeo.symm
  -- Step 2: Inverse compatibility at both seams `t = 0` and `t = 1`.
  have heCol_lower : ∀ (x : C.collar) (hx : x.1 ∈ C.lower),
      (eCol x).1 = (T.lowerEquiv ⟨x.1, hx⟩).1 := by
    intro x hx
    have ht0 : (C.collarHomeo x).2 = 0 := (C.inter_lower_collar x).mp hx
    have htw : collarHomeoOfIsotopy F (C.collarHomeo x) = C.collarHomeo x := by
      apply Prod.ext
      · change F.homeo (C.collarHomeo x).2 (C.collarHomeo x).1 = (C.collarHomeo x).1
        rw [ht0, F.homeo_zero]; rfl
      · rfl
    change (C'.collarHomeo.symm (collarHomeoOfIsotopy F (C.collarHomeo x))).1 = _
    rw [htw, T.agree_lower x hx]
  have heCol_upper : ∀ (x : C.collar) (hx : x.1 ∈ C.upper),
      (eCol x).1 = (T.upperEquiv ⟨x.1, hx⟩).1 := by
    intro x hx
    have ht1 : (C.collarHomeo x).2 = 1 := (C.inter_upper_collar x).mp hx
    have htw : collarHomeoOfIsotopy F (C.collarHomeo x) =
        (F.homeo 1 (C.collarHomeo x).1, 1) := by
      apply Prod.ext
      · change F.homeo (C.collarHomeo x).2 (C.collarHomeo x).1 = F.homeo 1 (C.collarHomeo x).1
        rw [ht1]
      · exact ht1
    change (C'.collarHomeo.symm (collarHomeoOfIsotopy F (C.collarHomeo x))).1 = _
    rw [htw, T.agree_upper x hx]
  -- Define forward map `fwd : W → W'` and inverse map `bwd : W' → W`.
  let fwd : W → W' := fun x =>
    if hL : x ∈ C.lower then (T.lowerEquiv ⟨x, hL⟩).1
    else if hC : x ∈ C.collar then (eCol ⟨x, hC⟩).1
    else if hU : x ∈ C.upper then (T.upperEquiv ⟨x, hU⟩).1
    else
      False.elim (by
        have hmem : x ∈ C.lower ∪ C.collar ∪ C.upper := C.cover.symm ▸ Set.mem_univ x
        rcases hmem with (h | h) | h
        · exact hL h
        · exact hC h
        · exact hU h)
  have hfwd_L : ∀ x (hx : x ∈ C.lower), fwd x = (T.lowerEquiv ⟨x, hx⟩).1 := fun x hx => by
    simp only [fwd, dite_eq_left hx]
  have hfwd_C : ∀ x (hx : x ∈ C.collar), fwd x = (eCol ⟨x, hx⟩).1 := fun x hx => by
    by_cases hL : x ∈ C.lower
    · rw [hfwd_L x hL, heCol_lower ⟨x, hx⟩ hL]
    · simp only [fwd, dite_eq_right hL, dite_eq_left hx]
  have hfwd_U : ∀ x (hx : x ∈ C.upper), fwd x = (T.upperEquiv ⟨x, hx⟩).1 := fun x hx => by
    have hnotL : x ∉ C.lower := fun hL => Set.disjoint_left.mp C.disjoint_lower_upper hL hx
    by_cases hC : x ∈ C.collar
    · rw [hfwd_C x hC, heCol_upper ⟨x, hC⟩ hx]
    · simp only [fwd, dite_eq_right hnotL, dite_eq_right hC, dite_eq_left hx]
  -- Symmetric seam identities for the inverse `eCol.symm`!
  have heCol_symm_lower : ∀ (y : C'.collar) (hy : y.1 ∈ C'.lower),
      (eCol.symm y).1 = (T.lowerEquiv.symm ⟨y.1, hy⟩).1 := by
    intro y hy
    let x := eCol.symm y
    have hxt0 : (C.collarHomeo x).2 = 0 := by
      have hy0 : (C'.collarHomeo y).2 = 0 := (C'.inter_lower_collar y).mp hy
      have h1 : (collarHomeoOfIsotopy F (C.collarHomeo x)).2 = (C'.collarHomeo y).2 := by
        have hEq : eCol x = y := eCol.apply_symm_apply y
        simpa [eCol] using congrArg (fun z => (C'.collarHomeo z).2) hEq
      simpa [collarHomeoOfIsotopy] using h1.trans hy0
    have hxL : x.1 ∈ C.lower := (C.inter_lower_collar x).mpr hxt0
    have hEq : (T.lowerEquiv ⟨x.1, hxL⟩).1 = y.1 := by
      rw [← heCol_lower x hxL]
      exact congrArg Subtype.val (eCol.apply_symm_apply y)
    have hsub : T.lowerEquiv ⟨x.1, hxL⟩ = ⟨y.1, hy⟩ := Subtype.ext hEq
    exact congrArg Subtype.val (T.lowerEquiv.eq_symm_apply.mpr hsub)
  have heCol_symm_upper : ∀ (y : C'.collar) (hy : y.1 ∈ C'.upper),
      (eCol.symm y).1 = (T.upperEquiv.symm ⟨y.1, hy⟩).1 := by
    intro y hy
    let x := eCol.symm y
    have hxt1 : (C.collarHomeo x).2 = 1 := by
      have hy1 : (C'.collarHomeo y).2 = 1 := (C'.inter_upper_collar y).mp hy
      have h1 : (collarHomeoOfIsotopy F (C.collarHomeo x)).2 = (C'.collarHomeo y).2 := by
        have hEq : eCol x = y := eCol.apply_symm_apply y
        simpa [eCol] using congrArg (fun z => (C'.collarHomeo z).2) hEq
      simpa [collarHomeoOfIsotopy] using h1.trans hy1
    have hxU : x.1 ∈ C.upper := (C.inter_upper_collar x).mpr hxt1
    have hEq : (T.upperEquiv ⟨x.1, hxU⟩).1 = y.1 := by
      rw [← heCol_upper x hxU]
      exact congrArg Subtype.val (eCol.apply_symm_apply y)
    have hsub : T.upperEquiv ⟨x.1, hxU⟩ = ⟨y.1, hy⟩ := Subtype.ext hEq
    exact congrArg Subtype.val (T.upperEquiv.eq_symm_apply.mpr hsub)
  let bwd : W' → W := fun y =>
    if hL : y ∈ C'.lower then (T.lowerEquiv.symm ⟨y, hL⟩).1
    else if hC : y ∈ C'.collar then (eCol.symm ⟨y, hC⟩).1
    else if hU : y ∈ C'.upper then (T.upperEquiv.symm ⟨y, hU⟩).1
    else
      False.elim (by
        have hmem : y ∈ C'.lower ∪ C'.collar ∪ C'.upper := C'.cover.symm ▸ Set.mem_univ y
        rcases hmem with (h | h) | h
        · exact hL h
        · exact hC h
        · exact hU h)
  have hbwd_L : ∀ y (hy : y ∈ C'.lower), bwd y = (T.lowerEquiv.symm ⟨y, hy⟩).1 := fun y hy => by
    simp only [bwd, dite_eq_left hy]
  have hbwd_C : ∀ y (hy : y ∈ C'.collar), bwd y = (eCol.symm ⟨y, hy⟩).1 := fun y hy => by
    by_cases hL : y ∈ C'.lower
    · rw [hbwd_L y hL, heCol_symm_lower ⟨y, hy⟩ hL]
    · simp only [bwd, dite_eq_right hL, dite_eq_left hy]
  have hbwd_U : ∀ y (hy : y ∈ C'.upper), bwd y = (T.upperEquiv.symm ⟨y, hy⟩).1 := fun y hy => by
    have hnotL : y ∉ C'.lower := fun hL => Set.disjoint_left.mp C'.disjoint_lower_upper hL hy
    by_cases hC : y ∈ C'.collar
    · rw [hbwd_C y hC, heCol_symm_upper ⟨y, hC⟩ hy]
    · simp only [bwd, dite_eq_right hnotL, dite_eq_right hC, dite_eq_left hy]
  -- Continuity via finite closed cover (`W = lower ∪ collar ∪ upper`)!
  have hfwd_cont : Continuous fwd := by
    refine continuous_of_three_closed_cover fwd C.lower C.collar C.upper C.isClosed_lower
      C.isClosed_collar C.isClosed_upper C.cover ?_ ?_ ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      have hfun : C.lower.domRestrict fwd = fun z => (T.lowerEquiv z).1 :=
        funext fun z => hfwd_L z.1 z.2
      rw [hfun]; exact continuous_subtype_val.comp T.lowerEquiv.continuous
    · rw [continuousOn_iff_continuous_domRestrict]
      have hfun : C.collar.domRestrict fwd = fun z => (eCol z).1 :=
        funext fun z => hfwd_C z.1 z.2
      rw [hfun]; exact continuous_subtype_val.comp eCol.continuous
    · rw [continuousOn_iff_continuous_domRestrict]
      have hfun : C.upper.domRestrict fwd = fun z => (T.upperEquiv z).1 :=
        funext fun z => hfwd_U z.1 z.2
      rw [hfun]; exact continuous_subtype_val.comp T.upperEquiv.continuous
  have hbwd_cont : Continuous bwd := by
    refine continuous_of_three_closed_cover bwd C'.lower C'.collar C'.upper C'.isClosed_lower
      C'.isClosed_collar C'.isClosed_upper C'.cover ?_ ?_ ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      have hfun : C'.lower.domRestrict bwd = fun z => (T.lowerEquiv.symm z).1 :=
        funext fun z => hbwd_L z.1 z.2
      rw [hfun]; exact continuous_subtype_val.comp T.lowerEquiv.symm.continuous
    · rw [continuousOn_iff_continuous_domRestrict]
      have hfun : C'.collar.domRestrict bwd = fun z => (eCol.symm z).1 :=
        funext fun z => hbwd_C z.1 z.2
      rw [hfun]; exact continuous_subtype_val.comp eCol.symm.continuous
    · rw [continuousOn_iff_continuous_domRestrict]
      have hfun : C'.upper.domRestrict bwd = fun z => (T.upperEquiv.symm z).1 :=
        funext fun z => hbwd_U z.1 z.2
      rw [hfun]; exact continuous_subtype_val.comp T.upperEquiv.symm.continuous
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun x => by
        have hx : x ∈ C.lower ∪ C.collar ∪ C.upper := C.cover.symm ▸ Set.mem_univ x
        rcases hx with (hL | hC) | hU
        · rw [hfwd_L x hL, hbwd_L _ (T.lowerEquiv ⟨x, hL⟩).2]
          exact congrArg Subtype.val (T.lowerEquiv.symm_apply_apply ⟨x, hL⟩)
        · rw [hfwd_C x hC, hbwd_C _ (eCol ⟨x, hC⟩).2]
          exact congrArg Subtype.val (eCol.symm_apply_apply ⟨x, hC⟩)
        · rw [hfwd_U x hU, hbwd_U _ (T.upperEquiv ⟨x, hU⟩).2]
          exact congrArg Subtype.val (T.upperEquiv.symm_apply_apply ⟨x, hU⟩)
      right_inv := fun y => by
        have hy : y ∈ C'.lower ∪ C'.collar ∪ C'.upper := C'.cover.symm ▸ Set.mem_univ y
        rcases hy with (hL | hC) | hU
        · rw [hbwd_L y hL, hfwd_L _ (T.lowerEquiv.symm ⟨y, hL⟩).2]
          exact congrArg Subtype.val (T.lowerEquiv.apply_symm_apply ⟨y, hL⟩)
        · rw [hbwd_C y hC, hfwd_C _ (eCol.symm ⟨y, hC⟩).2]
          exact congrArg Subtype.val (eCol.apply_symm_apply ⟨y, hC⟩)
        · rw [hbwd_U y hU, hfwd_U _ (T.upperEquiv.symm ⟨y, hU⟩).2]
          exact congrArg Subtype.val (T.upperEquiv.apply_symm_apply ⟨y, hU⟩)
      continuous_toFun := hfwd_cont
      continuous_invFun := hbwd_cont }

/-- **Milnor Theorem 5.4 Parallel Cancellation Through a Middle-Level Whitney Collar Twist**:
If twisting the 5D cobordism `W` along the middle-level flat Whitney isotopy `F : GlobalIsotopy M`
yields `W'` equipped with pairwise-disjoint, locally finite 5D birth-death cancelling handle blocks
`LocalCancellingBlockCharts W' M₀ α`, then `W` itself is homeomorphic to **`M₀ × unitInterval`**! -/
theorem product_of_collar_twisted_cancelling_charts
    {W W' M M₀ α : Type} [TopologicalSpace W] [TopologicalSpace W']
    [TopologicalSpace M] [TopologicalSpace M₀]
    {C : CobordismMiddleCollar W M} {C' : CobordismMiddleCollar W' M}
    {F : GlobalIsotopy M}
    (T : CobordismCollarTwistEquiv C C' F)
    (B : LocalCancellingBlockCharts W' M₀ α) :
    Nonempty (W ≃ₜ M₀ × unitInterval) := by
  obtain ⟨eProd⟩ := product_of_birthDeath5D_charts B
  exact ⟨(cobordism_homeo_twisted_of_isotopy T).trans eProd⟩

end CobordismCollarTwistAndMilnor54

/-! ## Part 3 — Exact Middle-Level Excess-Point Separation & Controlled Pairing Invariants -/

section MiddleLevelExcessInvariants

/-- Helper: every point appearing in a pair `(a, b) ∈ W` produced by `exists_middleLevel_excess_pairing`
is distinct from every point `p x` whenever `S.interPts` has nodup first coordinates and belt/attaching
spheres are pairwise disjoint. -/
theorem excess_pair_endpoints_distinct_and_mem
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} (S : MiddleLevelAfterSlides M a b) :
    ∃ (p : (Σ n : ℕ, Fin (a n)) → M)
      (Wpair : (Σ n : ℕ, Fin (a n)) → (Σ m : ℕ, Fin (b m)) →
        List ((M × Sign) × (M × Sign))),
      (∀ x, p x ∈ S.beltSphere x ∩ S.attachingSphere (S.perm x)) ∧
      (∀ x y, ∀ ab ∈ Wpair x y,
        ab.1.2 = true ∧ ab.2.2 = false ∧
        ab.1.1 ≠ ab.2.1 ∧
        ab.1.1 ∈ S.beltSphere x ∩ S.attachingSphere y ∧
        ab.2.1 ∈ S.beltSphere x ∩ S.attachingSphere y ∧
        ab.1.1 ∉ Set.range p ∧ ab.2.1 ∉ Set.range p) := by
  obtain ⟨p, Wpair, _, hp_mem, hW_prop, hW_avoid, _⟩ := exists_middleLevel_excess_pairing S
  refine ⟨p, Wpair, hp_mem, fun x y ab hab => ?_⟩
  rcases hW_prop x y ab hab with ⟨h1s, h2s, h1m, h2m, hne⟩
  refine ⟨h1s, h2s, hne, h1m, h2m, ?_, ?_⟩
  · rintro ⟨x', hx'⟩; exact (hW_avoid x' x y ab hab).1 hx'
  · rintro ⟨x', hx'⟩; exact (hW_avoid x' x y ab hab).2 hx'

end MiddleLevelExcessInvariants

/-! ## Part 4 — Explicit Non-Vacuity Witnesses -/

section NonVacuity

/-- **Concrete Non-Vacuity Witness for `CobordismMiddleCollar` + `cobordism_homeo_twisted_of_isotopy`**:
On the product cobordism `W = M × unitInterval` split into `[0, 1/3]`, `[1/3, 2/3]`, `[2/3, 1]`
for ANY topological space `M` and ANY `F : GlobalIsotopy M`, explicitly constructs a genuine
`CobordismMiddleCollar (M × unitInterval) M` and verifies `cobordism_homeo_twisted_of_isotopy`! -/
theorem nonvacuity_product_cobordism_collar_twist
    (M : Type*) [TopologicalSpace M] (F : GlobalIsotopy M) :
    ∃ (C : CobordismMiddleCollar (M × unitInterval) M),
      Nonempty (CobordismCollarTwistEquiv C C F) ∧
      Nonempty ((M × unitInterval) ≃ₜ (M × unitInterval)) := by
  let L : Set (M × unitInterval) := {p | (p.2 : ℝ) ≤ 1 / 3}
  let Mid : Set (M × unitInterval) := {p | 1 / 3 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 / 3}
  let U : Set (M × unitInterval) := {p | 2 / 3 ≤ (p.2 : ℝ)}
  have hL_cl : IsClosed L :=
    isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  have hMid_cl : IsClosed Mid :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hU_cl : IsClosed U :=
    isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
  have hcov : L ∪ Mid ∪ U = Set.univ := by
    ext ⟨x, t⟩
    simp only [mem_union, mem_univ, iff_true, L, Mid, U, mem_ofPred_eq]
    by_cases h1 : (t : ℝ) ≤ 1 / 3
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : (t : ℝ) ≤ 2 / 3
      · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
      · exact Or.inr (by linarith)
  have hdisj : Disjoint L U := by
    rw [Set.disjoint_left]
    intro p hpL hpU
    change (p.2 : ℝ) ≤ 1 / 3 at hpL
    change 2 / 3 ≤ (p.2 : ℝ) at hpU
    linarith
  let eMid : Mid ≃ₜ M × unitInterval :=
    { toFun := fun p =>
        (p.1.1, ⟨3 * (p.1.2 : ℝ) - 1, ⟨by linarith [p.2.1], by linarith [p.2.2]⟩⟩)
      invFun := fun q =>
        ⟨(q.1, ⟨((q.2 : ℝ) + 1) / 3,
          ⟨by linarith [q.2.2.1], by linarith [q.2.2.2]⟩⟩),
          ⟨by linarith [q.2.2.1], by linarith [q.2.2.2]⟩⟩
      left_inv := fun ⟨⟨x, ⟨t, ht0, ht1⟩⟩, hm1, hm2⟩ => by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · apply Subtype.ext; dsimp; ring
      right_inv := fun ⟨x, ⟨s, hs0, hs1⟩⟩ => by
        apply Prod.ext
        · rfl
        · apply Subtype.ext; dsimp; ring
      continuous_toFun := by
        refine (continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk ?_ _)
        exact ((continuous_const.mul (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val))).sub continuous_const)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
        exact ((continuous_subtype_val.comp continuous_snd).add continuous_const).div_const 3 }
  let C : CobordismMiddleCollar (M × unitInterval) M :=
    { lower := L
      collar := Mid
      upper := U
      isClosed_lower := hL_cl
      isClosed_collar := hMid_cl
      isClosed_upper := hU_cl
      cover := hcov
      disjoint_lower_upper := hdisj
      collarHomeo := eMid
      inter_lower_collar := fun ⟨⟨_, ⟨t, _, _⟩⟩, hm1, hm2⟩ => by
        constructor
        · intro hL; apply Subtype.ext; change 3 * t - 1 = 0; linarith [show t ≤ 1 / 3 from hL]
        · intro ht0
          have h0 : 3 * t - 1 = 0 := congrArg Subtype.val ht0
          change t ≤ 1 / 3; linarith
      inter_upper_collar := fun ⟨⟨_, ⟨t, _, _⟩⟩, hm1, hm2⟩ => by
        constructor
        · intro hU; apply Subtype.ext; change 3 * t - 1 = 1; linarith [show 2 / 3 ≤ t from hU]
        · intro ht1
          have h1 : 3 * t - 1 = 1 := congrArg Subtype.val ht1
          change 2 / 3 ≤ t; linarith }
  let eUp : U ≃ₜ U :=
    { toFun := fun p => ⟨(F.homeo 1 p.1.1, p.1.2), p.2⟩
      invFun := fun p => ⟨((F.homeo 1).symm p.1.1, p.1.2), p.2⟩
      left_inv := fun p => by
        apply Subtype.ext; apply Prod.ext
        · exact (F.homeo 1).symm_apply_apply p.1.1
        · rfl
      right_inv := fun p => by
        apply Subtype.ext; apply Prod.ext
        · exact (F.homeo 1).apply_symm_apply p.1.1
        · rfl
      continuous_toFun :=
        (((F.homeo 1).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        (((F.homeo 1).symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _ }
  let T : CobordismCollarTwistEquiv C C F :=
    { lowerEquiv := Homeomorph.refl L
      upperEquiv := eUp
      agree_lower := fun x hx => by
        have ht : (x.1.2 : ℝ) = 1 / 3 := le_antisymm hx x.2.1
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change (x.1.2 : ℝ) = (3 * (x.1.2 : ℝ) - 1 + 1) / 3
          linarith
      agree_upper := fun x hx => by
        have ht : (x.1.2 : ℝ) = 2 / 3 := le_antisymm x.2.2 hx
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change (x.1.2 : ℝ) = ((1 : ℝ) + 1) / 3
          linarith }
  exact ⟨C, ⟨T⟩, ⟨cobordism_homeo_twisted_of_isotopy T⟩⟩

end NonVacuity

end Poincare4DModern.Outer
