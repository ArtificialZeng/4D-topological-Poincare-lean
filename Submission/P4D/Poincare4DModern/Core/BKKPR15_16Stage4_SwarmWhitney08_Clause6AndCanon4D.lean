import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney08A_CanonAndCentral4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 08 — Clause 6 Upgrade (`cap_inter_central`, Signed Cap-Loop Fillings Avoiding `bodyObstacle_v4`) & `SwarmCliffordModelLiftEq` Canonical Witness

Main assembly module of Worker #8 for Frontier #2 v4 (`P1AWhitneyCompletionHyp_v4_canon`), building
on `SwarmWhitney08A_CanonAndCentral4D` (`SwarmCliffordModelLiftEq` canonical witness, clean-chart
shrinking, unconditional `Q.BadCentral`, and orientation-preserving radial cap reparametrization):

1. **Section 1 — Finite Opposite-Sign Involution & Genuine `manifoldTransverseSign4D` Bridge**:
   - `swarmW08_exists_oppositeSign_involution`: on any finite type `α` with `s : α → Bool` and
     `(∑ a : α, if s a then (1 : ℤ) else -1) = 0`, constructs a fixed-point-free opposite-sign
     involution `inv : α → α`.
   - `swarmW08_boolSign_eq_manifoldTransverseSign4D`: for any transverse intersection `α x = β y`,
     `(if decide (0 < manifoldTransverseSign4D orient α β x y) then 1 else -1) =
     manifoldTransverseSign4D orient α β x y`.

2. **Section 2 — Unconditional `ControlledWhitneyPairing` & Clause-6 Signed Triviality Builders**:
   - `swarmW08_controlledWhitneyPairing_of_cap`: unconditionally produces
     `ControlledWhitneyPairing r δ K (f x₁) (f x₂)` inside ANY `δ`-small cap `f` avoiding `K`
     (discharging the `stage4PieceRadius_A3 η_fill` Whitney-pairing field inside
     `SignedDeltaAlgebraicallyTrivial` and `SignedDiscSelfIntersectionTrivial4D` with ZERO extra
     assumptions!).
   - `swarmW08_signedDistinct_of_involution`, `swarmW08_signedDistinct_of_sum_zero`,
     `swarmW08_signedSelf_of_involution`, `swarmW08_signedSelf_of_sum_zero`: construct literal
     `SignedDeltaAlgebraicallyTrivial` and `SignedDiscSelfIntersectionTrivial4D` records whose
     `sign` fields match genuine `manifoldTransverseSign4D P.orient`!

3. **Section 3 — Controlled `whitneySegLoop` Filling Discs & `bodyObstacle_v4` Avoidance**:
   - `swarmW08_whitneySegLoop_small_outer` & `swarmW08_exists_whitneySegLoop_fill_avoid_Oext`:
     **100% unconditional for EVERY `Q : P1APreparedStage3Output_piece η_fill P`**! Uses
     `Q.toOG.one_connected_compl_eta` to fill EVERY cap `whitneySegLoop` by an `η_fill`-controlled
     continuous disc `D : C(ClosedD2, M)` avoiding
     `O_ext = stage3WhitneyObstacle P Q.S.F' ∪ ⋃ m, (Q.S.outerCollar m).collarMap '' outerCollarClosedHalf`.
   - `swarmW08_fillingDisc_of_segHomotopy`: collapses any continuous endpoint-preserving homotopy
     `H : Icc 0 1 × Icc 0 1 → M` between `t ↦ f (closedD2Seg x₁ x₂ t)` and
     `t ↦ g (closedD2Seg y₁ y₂ t)` into a continuous filling disc `D : C(ClosedD2, M)` with EXACT
     pointwise boundary `whitneySegLoop` and `Set.range D ⊆ Set.range H` (for contraction /
     parallel-sheet finger-disc fillings avoiding `bodyObstacle_v4`).
   - `swarmW08_locallyFinite_fillingDiscs_of_anchors` &
     `swarmW08_exists_cleanCharts_avoid_fillingDiscs`: shrinks Module 05's `swarmW05CleanCornerChart`
     at every Whitney corner so that ALL lifted Clifford body thickenings and punctures
     `body.thickening ∪ range torusPuncture.framing` are **100% disjoint** from ANY locally finite
     family of filling discs in `M \ stage3WhitneyObstacle` (such as all `G'–G'` Whitney filling
     discs constructed before choosing the corner chart scale!), while preserving cleanliness,
     `ModelWhitneyQuarter` normal form, AND `SwarmCliffordModelLiftEq`!

4. **Section 4 — Open-Interior Cap Hits, `EmbeddedCappedSurface4D` Reparametrization, & `CrossGeneric_v4`**:
   - `swarmW08_cap_inter_open`: proves `‖(x : Euc 2)‖ < 1` at every cap intersection from
     `cap_foreign_body_clear`, `open_disj_bdy`, `body.basis_pairwiseDisjoint`, and
     `cap_open_disj_other_basis`.
   - `EmbeddedCappedSurface4D.swarmW08ReparamCaps`: reparametrizes the caps of an
     `EmbeddedCappedSurface4D`, preserving `body`, `carrier`, and `capB`.
   - `swarmW08_crossGeneric_v4_of_fields`: packages `CrossGeneric_v4` and exports `CrossGeneric`
     and `finite_whitneyBad`.

5. **Section 5 — Master `P1APreparedStage3Output_piece` → `P1APreparedStage3Output_v4` +
   `SwarmCliffordModelLiftEq` Upgrade Bridges**:
   - `swarmW08_upgrade_piece_to_v4_canon`: turns a `P1APreparedStage3Output_piece` built on clean
     corner charts + `swarmLiftCliffordModel` (plus the exact minimal non-derivable geometric
     clauses) into a full `(Qv : P1APreparedStage3Output_v4 η_fill P) × SwarmCliffordModelLiftEq Qv`.
   - `swarmW08_upgrade_piece_to_v4_canon_of_w05`: direct specialization to Module 05's
     `swarmW05CleanCornerChart` + `swarmW05CliffordModel`.
   - `swarmW08_upgrade_piece_to_v4_canon_of_empty`: 100% unconditional non-vacuity upgrade for any
     empty-index `Q : P1APreparedStage3Output_piece η_fill P` (`IsEmpty Q.S.κ`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: Finite Opposite-Sign Involution & Genuine `manifoldTransverseSign4D` Bridge -/

section SignedCombinatorics

/-- On ANY finite type `α`, if `s : α → Bool` has vanishing signed sum
`(∑ a : α, if s a then (1 : ℤ) else -1) = 0`, then there exists a fixed-point-free opposite-sign
involution `inv : α → α`. -/
theorem swarmW08_exists_oppositeSign_involution {α : Type*} [Fintype α] [DecidableEq α]
    (s : α → Bool) (hsum : (∑ a : α, if s a then (1 : ℤ) else -1) = 0) :
    ∃ inv : α → α, Function.Involutive inv ∧ (∀ a, inv a ≠ a) ∧ ∀ a, s (inv a) = !(s a) := by
  let P : Finset α := Finset.univ.filter fun a => s a = true
  let N : Finset α := Finset.univ.filter fun a => s a = false
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_left]
    intro a haP haN
    have h1 : s a = true := (Finset.mem_filter.mp haP).2
    have h2 : s a = false := (Finset.mem_filter.mp haN).2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hunion : P ∪ N = Finset.univ := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, P, N]
    cases s a
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hsum_split : (∑ a : α, if s a then (1 : ℤ) else -1) = (P.card : ℤ) - (N.card : ℤ) := by
    rw [← hunion, Finset.sum_union hdisj]
    have hP : (∑ a ∈ P, if s a then (1 : ℤ) else -1) = (P.card : ℤ) := by
      have : ∀ a ∈ P, (if s a then (1 : ℤ) else -1) = 1 := fun a ha => by
        simp [(Finset.mem_filter.mp ha).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hN : (∑ a ∈ N, if s a then (1 : ℤ) else -1) = -(N.card : ℤ) := by
      have : ∀ a ∈ N, (if s a then (1 : ℤ) else -1) = -1 := fun a ha => by
        simp [(Finset.mem_filter.mp ha).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    rw [hP, hN, sub_eq_add_neg]
  have hcard : P.card = N.card := by
    have hZ : (P.card : ℤ) = (N.card : ℤ) := by linarith
    exact Int.ofNat.inj hZ
  have hcard_ty : Fintype.card {a : α // a ∈ P} = Fintype.card {a : α // a ∈ N} := by
    simpa [Fintype.card_coe] using hcard
  let e : {a : α // a ∈ P} ≃ {a : α // a ∈ N} := Fintype.equivOfCardEq hcard_ty
  let inv : α → α := fun a =>
    if h : s a = true then
      (e ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩⟩).1
    else
      (e.symm ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, Bool.eq_false_iff.mpr h⟩⟩).1
  have hsign : ∀ a, s (inv a) = !(s a) := fun a => by
    dsimp only [inv]
    split_ifs with h
    · have hmem := (e ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩⟩).2
      rw [(Finset.mem_filter.mp hmem).2, h]; rfl
    · have hmem := (e.symm ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, Bool.eq_false_iff.mpr h⟩⟩).2
      rw [(Finset.mem_filter.mp hmem).2, Bool.eq_false_iff.mpr h]; rfl
  refine ⟨inv, ?_, ?_, hsign⟩
  · intro a
    dsimp only [inv]
    by_cases h : s a = true
    · rw [dite_eq_left h]
      set b := e ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩⟩
      have hbF : s b.1 = false := (Finset.mem_filter.mp b.2).2
      have hnb : ¬ s b.1 = true := by rw [hbF]; decide
      rw [dite_eq_right hnb]
      have hb_eq : (⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ b.1, Bool.eq_false_iff.mpr hnb⟩⟩ :
          {x : α // x ∈ N}) = b := Subtype.ext rfl
      rw [hb_eq, e.symm_apply_apply]
    · rw [dite_eq_right h]
      set b := e.symm ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, Bool.eq_false_iff.mpr h⟩⟩
      have hbT : s b.1 = true := (Finset.mem_filter.mp b.2).2
      rw [dite_eq_left hbT]
      have hb_eq : (⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ b.1, hbT⟩⟩ :
          {x : α // x ∈ P}) = b := Subtype.ext rfl
      rw [hb_eq, e.apply_symm_apply]
  · intro a hfix
    have hs := hsign a
    rw [hfix] at hs
    cases h : s a <;> simp [h] at hs

/-- At any transverse intersection point `α x = β y`, `manifoldTransverseSign4D orient α β x y` is
either `1` or `-1`, so converting via `decide (0 < ·)` recovers it verbatim. -/
theorem swarmW08_boolSign_eq_manifoldTransverseSign4D
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α β : Euc 2 → M} {x y : Euc 2}
    (hEq : α x = β y) (htr : IsManifoldTransverseAt 4 α β x y) :
    (if decide (0 < manifoldTransverseSign4D orient α β x y) then (1 : ℤ) else -1) =
      manifoldTransverseSign4D orient α β x y := by
  have hcs := orient.chartSign_eq_pm_one (chartAt Euc4 (α x))
    (IsManifold.chart_mem_maximalAtlas (α x)) (α x) (mem_chart_source Euc4 (α x))
  have hts := transverseSign_eq_one_or_neg_one_of_isTransverseAt (show 2 + 2 = 4 by norm_num)
    (congrArg (chartAt Euc4 (α x)) hEq) (fun _ => htr hEq)
  have hpm : manifoldTransverseSign4D orient α β x y = 1 ∨
      manifoldTransverseSign4D orient α β x y = -1 := by
    dsimp only [manifoldTransverseSign4D]
    rcases hcs with h1 | h1 <;> rcases hts with h2 | h2
    · left; rw [h1, h2]; norm_num
    · right; rw [h1, h2]; norm_num
    · right; rw [h1, h2]; norm_num
    · left; rw [h1, h2]; norm_num
  rcases hpm with h1 | h2
  · rw [h1]; decide
  · rw [h2]; decide

end SignedCombinatorics

/-! ## Section 2: Unconditional `ControlledWhitneyPairing` & Clause-6 Signed Triviality Builders -/

section SignedTriviality

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- **Unconditional `ControlledWhitneyPairing` inside ANY cap**:
For ANY continuous map `f : C(ClosedD2, M)` avoiding an obstacle `A` with `HasControlDiameter r δ`,
and ANY two points `x₁, x₂ : ClosedD2`, the straight-segment disc `z ↦ f (closedD2Seg x₁ x₂ ((1 - z₀)/2))`
is a literal `ControlledWhitneyPairing r δ A (f x₁) (f x₂)`! -/
def swarmW08_controlledWhitneyPairing_of_cap {δ : ControlRadius} {A : Set M}
    (f : C(ClosedD2, M)) (hA : Disjoint (Set.range f) A)
    (hSmall : HasControlDiameter r δ (Set.range f)) (x₁ x₂ : ClosedD2) :
    ControlledWhitneyPairing r δ A (f x₁) (f x₂) := by
  have ht_bounds : ∀ z : ClosedD2, 0 ≤ (1 - (z : Euc 2) 0) / 2 ∧ (1 - (z : Euc 2) 0) / 2 ≤ 1 := fun z => by
    have h0 : |(z : Euc 2) 0| ≤ 1 := by
      have h1 : |(z : Euc 2) 0| ≤ ‖(z : Euc 2)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z : Euc 2) (0 : Fin 2)
      exact h1.trans (mem_closedBall_zero_iff.mp z.2)
    have h0' := abs_le.mp h0
    exact ⟨by linarith, by linarith⟩
  let seg : C(ClosedD2, ClosedD2) :=
    ⟨fun z => closedD2Seg x₁ x₂ ((1 - (z : Euc 2) 0) / 2) (ht_bounds z).1 (ht_bounds z).2, by
      refine Continuous.subtype_mk ?_ _
      have ht : Continuous (fun z : ClosedD2 => (1 - (z : Euc 2) 0) / 2) :=
        (continuous_const.sub
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val)).div_const 2
      exact ((continuous_const.sub ht).smul continuous_const).add (ht.smul continuous_const)⟩
  let D : C(ClosedD2, M) := f.comp seg
  have hsub : Set.range D ⊆ Set.range f := by
    rintro _ ⟨z, rfl⟩; exact ⟨seg z, rfl⟩
  let negBase : BoundaryS1 := ⟨-(basePointS1 : Euc 2), by
    rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp basePointS1.2⟩
  refine
    { disc := D
      hits_first := ⟨basePointS1, ?_⟩
      hits_second := ⟨negBase, ?_⟩
      disjoint_obstacle := hA.mono_left hsub
      small := hSmall.mono hsub }
  · dsimp only [D, seg, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    congr 1; apply Subtype.ext
    have hb0 : (basePointS1 : Euc 2) 0 = 1 := rfl
    simp [closedD2Seg, boundaryS1ToD2, hb0]
  · dsimp only [D, seg, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    congr 1; apply Subtype.ext
    have hb0 : (negBase : Euc 2) 0 = -1 := by
      change (-(basePointS1 : Euc 2)) 0 = -1
      have : (basePointS1 : Euc 2) 0 = 1 := rfl
      simp [this]
    simp [closedD2Seg, boundaryS1ToD2, hb0]

lemma swarmW08_preparedCapCore_eq {Q : P1APreparedStage3Output_piece η_fill P}
    {capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j)}
    (capSmooth_eq : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      (capSmooth k j).disc.framing = preparedCapFraming (Q.transverseSurface k) j)
    (k : Q.S.κ) (j : PreparedCapIndex (Q.transverseSurface k)) :
    (capSmooth k j).disc.core = preparedCapCore (Q.transverseSurface k) j := by
  ext x
  change (capSmooth k j).disc.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = _
  rw [capSmooth_eq k j]
  cases j <;> rfl

lemma swarmW08_preparedCapCore_sub_carrier (Q : P1APreparedStage3Output_piece η_fill P)
    (k : Q.S.κ) (j : PreparedCapIndex (Q.transverseSurface k)) :
    Set.range (preparedCapCore (Q.transverseSurface k) j) ⊆ (Q.transverseSurface k).carrier := by
  rcases j with i | i
  · exact ((Q.transverseSurface k).capA i).range_core_subset.trans
      ((subset_iUnion (fun a => Set.range ((Q.transverseSurface k).capA a).framing) i).trans
        (subset_union_right.trans subset_union_left))
  · exact ((Q.transverseSurface k).capB i).range_core_subset.trans
      ((subset_iUnion (fun a => Set.range ((Q.transverseSurface k).capB a).framing) i).trans
        subset_union_right)

lemma swarmW08_preparedCapCore_disjoint_obs (Q : P1APreparedStage3Output_piece η_fill P)
    (k : Q.S.κ) (j : PreparedCapIndex (Q.transverseSurface k)) :
    Disjoint (Set.range (preparedCapCore (Q.transverseSurface k) j))
      (stage3WhitneyObstacle P Q.S.F') :=
  (Q.transverseSurface k).disjoint_K.mono_left (swarmW08_preparedCapCore_sub_carrier Q k j)

lemma swarmW08_preparedCapCore_small (Q : P1APreparedStage3Output_piece η_fill P)
    (k : Q.S.κ) (j : PreparedCapIndex (Q.transverseSurface k)) :
    HasControlDiameter r (stage4PieceRadius_A3 η_fill)
      (Set.range (preparedCapCore (Q.transverseSurface k) j)) :=
  (Q.transverse_small k).mono (swarmW08_preparedCapCore_sub_carrier Q k j)

/-- Finiteness of coincidence pairs of two distinct transverse caps. -/
lemma swarmW08_distinct_cap_coinc_finite (Q : P1APreparedStage3Output_piece η_fill P)
    (capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j))
    (capSmooth_eq : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      (capSmooth k j).disc.framing = preparedCapFraming (Q.transverseSurface k) j)
    {k l : Q.S.κ} {j : PreparedCapIndex (Q.transverseSurface k)}
    {j' : PreparedCapIndex (Q.transverseSurface l)}
    (hTrans : ∀ x y : ClosedD2,
      IsManifoldTransverseAt 4 (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) x.1 y.1) :
    {p : ClosedD2 × ClosedD2 |
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface l) j' p.2}.Finite := by
  have hfin : {p : Euc 2 × Euc 2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧
      discCoreMap4D (capSmooth k j).disc p.1 = discCoreMap4D (capSmooth l j').disc p.2}.Finite :=
    finite_manifold_transverse_intersections (by norm_num)
      (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _)
      (swarmW03_contMDiff_discCoreMap4D _).contMDiffOn
      (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _)
      (swarmW03_contMDiff_discCoreMap4D _).contMDiffOn
      (fun x hx y hy => hTrans ⟨x, hx⟩ ⟨y, hy⟩)
  let f : ClosedD2 × ClosedD2 → Euc 2 × Euc 2 := fun p => (p.1.1, p.2.1)
  have hf : Function.Injective f := fun p q hpq =>
    Prod.ext (Subtype.ext (congrArg Prod.fst hpq)) (Subtype.ext (congrArg Prod.snd hpq))
  refine (hfin.preimage hf.injOn).subset ?_
  rintro ⟨x, y⟩ hEq
  refine ⟨x.2, y.2, ?_⟩
  rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core,
    swarmW08_preparedCapCore_eq capSmooth_eq k j,
    swarmW08_preparedCapCore_eq capSmooth_eq l j']
  exact hEq

/-- Finiteness of off-diagonal self-intersection pairs of a self-transverse cap. -/
lemma swarmW08_self_cap_coinc_finite (Q : P1APreparedStage3Output_piece η_fill P)
    (capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j))
    (capSmooth_eq : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      (capSmooth k j).disc.framing = preparedCapFraming (Q.transverseSurface k) j)
    (hTrans : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k))
      (j' : PreparedCapIndex (Q.transverseSurface l)) (x y : ClosedD2),
      (⟨k, (j, x)⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠ ⟨l, (j', y)⟩ →
      IsManifoldTransverseAt 4 (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) x.1 y.1)
    (k : Q.S.κ) (j : PreparedCapIndex (Q.transverseSurface k)) :
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface k) j p.2}.Finite := by
  have hbad := swarmW08_cap_bad_finite Q capSmooth capSmooth_eq hTrans k j
  refine (hbad.prod hbad).subset ?_
  rintro ⟨x, y⟩ ⟨hne, hEq⟩
  have hEq' : (capSmooth k j).disc.core x = (capSmooth k j).disc.core y := by
    rw [swarmW08_preparedCapCore_eq capSmooth_eq k j]; exact hEq
  have hsig : (⟨k, (j, x)⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠
      ⟨k, (j, y)⟩ := fun h => hne (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
  exact ⟨⟨k, j, y, hsig, hEq'⟩, ⟨k, j, x, hsig.symm, hEq'.symm⟩⟩

/-- **Clause 6 Distinct-Cap Signed Triviality Builder (from an Opposite-Sign Involution)**:
Builds the literal `SignedDeltaAlgebraicallyTrivial` record with `sign` matching genuine
`manifoldTransverseSign4D P.orient` AND unconditional `ControlledWhitneyPairing` at
`stage4PieceRadius_A3 η_fill`! -/
def swarmW08_signedDistinct_of_involution (Q : P1APreparedStage3Output_piece η_fill P)
    (capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j))
    (capSmooth_eq : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      (capSmooth k j).disc.framing = preparedCapFraming (Q.transverseSurface k) j)
    {k l : Q.S.κ} {j : PreparedCapIndex (Q.transverseSurface k)}
    {j' : PreparedCapIndex (Q.transverseSurface l)}
    (hTrans : ∀ x y : ClosedD2,
      IsManifoldTransverseAt 4 (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) x.1 y.1)
    (inv : {p : ClosedD2 × ClosedD2 |
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface l) j' p.2} →
      {p : ClosedD2 × ClosedD2 |
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface l) j' p.2})
    (hinv : Function.Involutive inv)
    (hnofix : ∀ p, inv p ≠ p)
    (hopp : ∀ p,
      decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) (inv p).1.1.1 (inv p).1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) p.1.1.1 p.1.2.1))) :
    SignedDeltaAlgebraicallyTrivial r (stage4PieceRadius_A3 η_fill)
      (stage3WhitneyObstacle P Q.S.F')
      (preparedCapCore (Q.transverseSurface k) j)
      (preparedCapCore (Q.transverseSurface l) j') where
  points := {p : ClosedD2 × ClosedD2 |
    preparedCapCore (Q.transverseSurface k) j p.1 =
    preparedCapCore (Q.transverseSurface l) j' p.2}
  finite := swarmW08_distinct_cap_coinc_finite Q capSmooth capSmooth_eq hTrans
  eq_coincidence := rfl
  sign p := decide (0 < manifoldTransverseSign4D P.orient
    (discCoreMap4D (capSmooth k j).disc)
    (discCoreMap4D (capSmooth l j').disc) p.1.1.1 p.1.2.1)
  pairInvolution := inv
  involutive := hinv
  no_fixed := hnofix
  opposite_sign := hopp
  controlled_whitney p :=
    ⟨swarmW08_controlledWhitneyPairing_of_cap
      (preparedCapCore (Q.transverseSurface k) j)
      (swarmW08_preparedCapCore_disjoint_obs Q k j)
      (swarmW08_preparedCapCore_small Q k j) p.1.1 (inv p).1.1⟩

theorem swarmW08_signedDistinct_of_involution_sign_eq (Q : P1APreparedStage3Output_piece η_fill P)
    (capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j))
    (capSmooth_eq : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      (capSmooth k j).disc.framing = preparedCapFraming (Q.transverseSurface k) j)
    {k l : Q.S.κ} {j : PreparedCapIndex (Q.transverseSurface k)}
    {j' : PreparedCapIndex (Q.transverseSurface l)}
    (hTrans : ∀ x y : ClosedD2,
      IsManifoldTransverseAt 4 (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) x.1 y.1)
    (inv : {p : ClosedD2 × ClosedD2 |
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface l) j' p.2} →
      {p : ClosedD2 × ClosedD2 |
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface l) j' p.2})
    (hinv : Function.Involutive inv)
    (hnofix : ∀ p, inv p ≠ p)
    (hopp : ∀ p,
      decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) (inv p).1.1.1 (inv p).1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) p.1.1.1 p.1.2.1)))
    (p : (swarmW08_signedDistinct_of_involution Q capSmooth capSmooth_eq hTrans inv hinv hnofix hopp).points) :
    (if (swarmW08_signedDistinct_of_involution Q capSmooth capSmooth_eq hTrans inv hinv hnofix hopp).sign p
      then (1 : ℤ) else -1) =
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) p.1.1.1 p.1.2.1 := by
  have hEq : discCoreMap4D (capSmooth k j).disc p.1.1.1 =
      discCoreMap4D (capSmooth l j').disc p.1.2.1 := by
    rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core,
      swarmW08_preparedCapCore_eq capSmooth_eq k j,
      swarmW08_preparedCapCore_eq capSmooth_eq l j']
    exact p.2
  exact swarmW08_boolSign_eq_manifoldTransverseSign4D P.orient hEq (hTrans p.1.1 p.1.2)

/-- **Clause 6 Distinct-Cap Signed Triviality from Vanishing Geometric Intersection Sum**:
Whenever `∑ p, manifoldTransverseSign4D P.orient ... = 0` over the finite transverse coincidence set,
exists a genuine-sign `SignedDeltaAlgebraicallyTrivial`! -/
theorem swarmW08_signedDistinct_of_sum_zero (Q : P1APreparedStage3Output_piece η_fill P)
    (capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j))
    (capSmooth_eq : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      (capSmooth k j).disc.framing = preparedCapFraming (Q.transverseSurface k) j)
    {k l : Q.S.κ} {j : PreparedCapIndex (Q.transverseSurface k)}
    {j' : PreparedCapIndex (Q.transverseSurface l)}
    (hTrans : ∀ x y : ClosedD2,
      IsManifoldTransverseAt 4 (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) x.1 y.1)
    (hSum : (∑ p ∈ (swarmW08_distinct_cap_coinc_finite Q capSmooth capSmooth_eq hTrans).toFinset,
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) p.1.1 p.2.1) = 0) :
    ∃ T : SignedDeltaAlgebraicallyTrivial r (stage4PieceRadius_A3 η_fill)
        (stage3WhitneyObstacle P Q.S.F')
        (preparedCapCore (Q.transverseSurface k) j)
        (preparedCapCore (Q.transverseSurface l) j'),
      ∀ p : T.points,
        (if T.sign p then (1 : ℤ) else -1) =
          manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth l j').disc) p.1.1.1 p.1.2.1 := by
  classical
  let hfin := swarmW08_distinct_cap_coinc_finite Q capSmooth capSmooth_eq hTrans
  let : Fintype {p : ClosedD2 × ClosedD2 |
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface l) j' p.2} := hfin.fintype
  let s : {p : ClosedD2 × ClosedD2 |
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface l) j' p.2} → Bool := fun p =>
    decide (0 < manifoldTransverseSign4D P.orient
      (discCoreMap4D (capSmooth k j).disc)
      (discCoreMap4D (capSmooth l j').disc) p.1.1.1 p.1.2.1)
  have hsum_bool : (∑ p, if s p then (1 : ℤ) else -1) = 0 := by
    have hcongr : ∀ p : {p : ClosedD2 × ClosedD2 |
        preparedCapCore (Q.transverseSurface k) j p.1 =
        preparedCapCore (Q.transverseSurface l) j' p.2},
        (if s p then (1 : ℤ) else -1) =
          manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth l j').disc) p.1.1.1 p.1.2.1 := fun p => by
      have hEq : discCoreMap4D (capSmooth k j).disc p.1.1.1 =
          discCoreMap4D (capSmooth l j').disc p.1.2.1 := by
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core,
          swarmW08_preparedCapCore_eq capSmooth_eq k j,
          swarmW08_preparedCapCore_eq capSmooth_eq l j']
        exact p.2
      exact swarmW08_boolSign_eq_manifoldTransverseSign4D P.orient hEq (hTrans p.1.1 p.1.2)
    simp_rw [hcongr]
    refine (Finset.sum_bij (fun p _ => p.1)
      (fun p _ => hfin.mem_toFinset.mpr p.2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun p hp => ⟨⟨p, hfin.mem_toFinset.mp hp⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)).trans hSum
  obtain ⟨inv, hinv, hnofix, hopp⟩ := swarmW08_exists_oppositeSign_involution s hsum_bool
  exact ⟨swarmW08_signedDistinct_of_involution Q capSmooth capSmooth_eq hTrans inv hinv hnofix hopp,
    swarmW08_signedDistinct_of_involution_sign_eq Q capSmooth capSmooth_eq hTrans inv hinv hnofix hopp⟩

/-- **Clause 6 Self-Intersection Signed Triviality Builder (from an Opposite-Sign Involution)**:
Builds the literal `SignedDiscSelfIntersectionTrivial4D` record with `sign` matching genuine
`manifoldTransverseSign4D P.orient` AND unconditional `ControlledWhitneyPairing` at
`stage4PieceRadius_A3 η_fill`! -/
def swarmW08_signedSelf_of_involution (Q : P1APreparedStage3Output_piece η_fill P)
    (capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j))
    (capSmooth_eq : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      (capSmooth k j).disc.framing = preparedCapFraming (Q.transverseSurface k) j)
    (hTrans : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k))
      (j' : PreparedCapIndex (Q.transverseSurface l)) (x y : ClosedD2),
      (⟨k, (j, x)⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠ ⟨l, (j', y)⟩ →
      IsManifoldTransverseAt 4 (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) x.1 y.1)
    (k : Q.S.κ) (j : PreparedCapIndex (Q.transverseSurface k))
    (inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface k) j p.2} →
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface k) j p.2})
    (hinv : Function.Involutive inv)
    (hnofix : ∀ p, inv p ≠ p)
    (hopp : ∀ p,
      decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth k j).disc) (inv p).1.1.1 (inv p).1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth k j).disc) p.1.1.1 p.1.2.1))) :
    SignedDiscSelfIntersectionTrivial4D r (stage4PieceRadius_A3 η_fill)
      (stage3WhitneyObstacle P Q.S.F')
      (preparedCapCore (Q.transverseSurface k) j) where
  points := {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
    preparedCapCore (Q.transverseSurface k) j p.1 =
    preparedCapCore (Q.transverseSurface k) j p.2}
  eq_offdiag_coincidence := rfl
  finite := swarmW08_self_cap_coinc_finite Q capSmooth capSmooth_eq hTrans k j
  sign p := decide (0 < manifoldTransverseSign4D P.orient
    (discCoreMap4D (capSmooth k j).disc)
    (discCoreMap4D (capSmooth k j).disc) p.1.1.1 p.1.2.1)
  pairInvolution := inv
  involutive := hinv
  no_fixed := hnofix
  opposite_sign := hopp
  controlled_whitney p :=
    ⟨swarmW08_controlledWhitneyPairing_of_cap
      (preparedCapCore (Q.transverseSurface k) j)
      (swarmW08_preparedCapCore_disjoint_obs Q k j)
      (swarmW08_preparedCapCore_small Q k j) p.1.1 (inv p).1.1⟩

theorem swarmW08_signedSelf_of_involution_sign_eq (Q : P1APreparedStage3Output_piece η_fill P)
    (capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j))
    (capSmooth_eq : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      (capSmooth k j).disc.framing = preparedCapFraming (Q.transverseSurface k) j)
    (hTrans : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k))
      (j' : PreparedCapIndex (Q.transverseSurface l)) (x y : ClosedD2),
      (⟨k, (j, x)⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠ ⟨l, (j', y)⟩ →
      IsManifoldTransverseAt 4 (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) x.1 y.1)
    (k : Q.S.κ) (j : PreparedCapIndex (Q.transverseSurface k))
    (inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface k) j p.2} →
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface k) j p.2})
    (hinv : Function.Involutive inv)
    (hnofix : ∀ p, inv p ≠ p)
    (hopp : ∀ p,
      decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth k j).disc) (inv p).1.1.1 (inv p).1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth k j).disc) p.1.1.1 p.1.2.1)))
    (p : (swarmW08_signedSelf_of_involution Q capSmooth capSmooth_eq hTrans k j inv hinv hnofix hopp).points) :
    (if (swarmW08_signedSelf_of_involution Q capSmooth capSmooth_eq hTrans k j inv hinv hnofix hopp).sign p
      then (1 : ℤ) else -1) =
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth k j).disc) p.1.1.1 p.1.2.1 := by
  have hEq : discCoreMap4D (capSmooth k j).disc p.1.1.1 =
      discCoreMap4D (capSmooth k j).disc p.1.2.1 := by
    rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core,
      swarmW08_preparedCapCore_eq capSmooth_eq k j]
    exact p.2.2
  have hsig : (⟨k, (j, p.1.1)⟩ : Σ m : Q.S.κ, PreparedCapIndex (Q.transverseSurface m) × ClosedD2) ≠
      ⟨k, (j, p.1.2)⟩ := fun h => p.2.1 (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
  exact swarmW08_boolSign_eq_manifoldTransverseSign4D P.orient hEq (hTrans k k j j p.1.1 p.1.2 hsig)

/-- **Clause 6 Self-Intersection Signed Triviality from Vanishing Geometric Self-Intersection Sum**. -/
theorem swarmW08_signedSelf_of_sum_zero (Q : P1APreparedStage3Output_piece η_fill P)
    (capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j))
    (capSmooth_eq : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      (capSmooth k j).disc.framing = preparedCapFraming (Q.transverseSurface k) j)
    (hTrans : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k))
      (j' : PreparedCapIndex (Q.transverseSurface l)) (x y : ClosedD2),
      (⟨k, (j, x)⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠ ⟨l, (j', y)⟩ →
      IsManifoldTransverseAt 4 (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) x.1 y.1)
    (k : Q.S.κ) (j : PreparedCapIndex (Q.transverseSurface k))
    (hSum : (∑ p ∈ (swarmW08_self_cap_coinc_finite Q capSmooth capSmooth_eq hTrans k j).toFinset,
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth k j).disc) p.1.1 p.2.1) = 0) :
    ∃ T : SignedDiscSelfIntersectionTrivial4D r (stage4PieceRadius_A3 η_fill)
        (stage3WhitneyObstacle P Q.S.F')
        (preparedCapCore (Q.transverseSurface k) j),
      ∀ p : T.points,
        (if T.sign p then (1 : ℤ) else -1) =
          manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth k j).disc) p.1.1.1 p.1.2.1 := by
  classical
  let hfin := swarmW08_self_cap_coinc_finite Q capSmooth capSmooth_eq hTrans k j
  let : Fintype {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface k) j p.2} := hfin.fintype
  let s : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface k) j p.2} → Bool := fun p =>
    decide (0 < manifoldTransverseSign4D P.orient
      (discCoreMap4D (capSmooth k j).disc)
      (discCoreMap4D (capSmooth k j).disc) p.1.1.1 p.1.2.1)
  have hsum_bool : (∑ p, if s p then (1 : ℤ) else -1) = 0 := by
    have hcongr : ∀ p : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        preparedCapCore (Q.transverseSurface k) j p.1 =
        preparedCapCore (Q.transverseSurface k) j p.2},
        (if s p then (1 : ℤ) else -1) =
          manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth k j).disc) p.1.1.1 p.1.2.1 := fun p => by
      have hEq : discCoreMap4D (capSmooth k j).disc p.1.1.1 =
          discCoreMap4D (capSmooth k j).disc p.1.2.1 := by
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core,
          swarmW08_preparedCapCore_eq capSmooth_eq k j]
        exact p.2.2
      have hsig : (⟨k, (j, p.1.1)⟩ : Σ m : Q.S.κ, PreparedCapIndex (Q.transverseSurface m) × ClosedD2) ≠
          ⟨k, (j, p.1.2)⟩ := fun h => p.2.1 (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
      exact swarmW08_boolSign_eq_manifoldTransverseSign4D P.orient hEq (hTrans k k j j p.1.1 p.1.2 hsig)
    simp_rw [hcongr]
    refine (Finset.sum_bij (fun p _ => p.1)
      (fun p _ => hfin.mem_toFinset.mpr p.2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun p hp => ⟨⟨p, hfin.mem_toFinset.mp hp⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)).trans hSum
  obtain ⟨inv, hinv, hnofix, hopp⟩ := swarmW08_exists_oppositeSign_involution s hsum_bool
  exact ⟨swarmW08_signedSelf_of_involution Q capSmooth capSmooth_eq hTrans k j inv hinv hnofix hopp,
    swarmW08_signedSelf_of_involution_sign_eq Q capSmooth capSmooth_eq hTrans k j inv hinv hnofix hopp⟩

end SignedTriviality

/-! ## Section 3: Controlled `whitneySegLoop` Filling Discs & `bodyObstacle_v4` Avoidance -/

section CapLoopFillings

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- The piece scale `stage4PieceRadius_A3 η_fill` sits strictly inside a 3-step chain below
`p1aRebasedOuterRadius η_fill`, giving star-union headroom for every 2-cap Whitney loop! -/
lemma swarmW08_stage4PieceRadius_le_chain3_outer (η_fill : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 η_fill t ≤
      chainControlRadius (p1aRebasedOuterRadius η_fill) 3 (by omega) t := by
  have h53 : stage4PieceRadius_A3 η_fill t ≤
      chainControlRadius (stage4LoopFillRadius_A3 η_fill) 3 (by omega) t :=
    chainControlRadius_antitone_N (stage4LoopFillRadius_A3 η_fill) (by omega) (by omega) (by omega) t
  have hloop_outer : ∀ u, stage4LoopFillRadius_A3 η_fill u ≤ p1aRebasedOuterRadius η_fill u := fun u =>
    (stage4LoopFillRadius_le_capSep_A3 η_fill u).trans
      ((stage4CapSepRadius_le_target_A3 η_fill u).trans
        ((chainControlRadius_le_self _ (by omega) u).trans
          (gropeHeightRaisingRadius_le_self (p1aRebasedOuterRadius η_fill) u)))
  exact h53.trans (chainControlRadius_mono_radius hloop_outer (by omega) t)

/-- Every `whitneySegLoop` on two prepared caps lies inside the union of their core ranges. -/
lemma swarmW08_whitneySegLoop_range_subset {X : Type} [TopologicalSpace X]
    (f g : C(ClosedD2, X)) (x₁ x₂ y₁ y₂ : ClosedD2)
    (h₁ : f x₁ = g y₁) (h₂ : f x₂ = g y₂) :
    Set.range (whitneySegLoop f g x₁ x₂ y₁ y₂ h₁ h₂) ⊆ Set.range f ∪ Set.range g := by
  rintro _ ⟨z, rfl⟩
  unfold whitneySegLoop
  dsimp only [ContinuousMap.coe_mk]
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

/-- Every `whitneySegLoop` on two intersecting prepared caps of `Q` has control diameter
`< p1aRebasedOuterRadius η_fill` AND avoids `stage3WhitneyObstacle P Q.S.F' ∪ ⋃ outerCollarClosedHalf`! -/
theorem swarmW08_whitneySegLoop_small_and_avoid_Oext
    (Q : P1APreparedStage3Output_piece η_fill P)
    (k l : Q.S.κ)
    (j : PreparedCapIndex (Q.transverseSurface k))
    (j' : PreparedCapIndex (Q.transverseSurface l))
    (x₁ x₂ y₁ y₂ : ClosedD2)
    (h₁ : preparedCapCore (Q.transverseSurface k) j x₁ =
      preparedCapCore (Q.transverseSurface l) j' y₁)
    (h₂ : preparedCapCore (Q.transverseSurface k) j x₂ =
      preparedCapCore (Q.transverseSurface l) j' y₂) :
    HasControlDiameter r (p1aRebasedOuterRadius η_fill)
      (Set.range (whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
        (preparedCapCore (Q.transverseSurface l) j') x₁ x₂ y₁ y₂ h₁ h₂)) ∧
    Disjoint (Set.range (whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
        (preparedCapCore (Q.transverseSurface l) j') x₁ x₂ y₁ y₂ h₁ h₂))
      (stage3WhitneyObstacle P Q.S.F' ∪
        ⋃ m : Q.S.κ, (Q.S.outerCollar m).collarMap '' outerCollarClosedHalf) := by
  have hsub := swarmW08_whitneySegLoop_range_subset
    (preparedCapCore (Q.transverseSurface k) j)
    (preparedCapCore (Q.transverseSurface l) j') x₁ x₂ y₁ y₂ h₁ h₂
  have hsub_carr : Set.range (preparedCapCore (Q.transverseSurface k) j) ∪
      Set.range (preparedCapCore (Q.transverseSurface l) j') ⊆
      (Q.transverseSurface k).carrier ∪ (Q.transverseSurface l).carrier :=
    union_subset_union (swarmW08_preparedCapCore_sub_carrier Q k j)
      (swarmW08_preparedCapCore_sub_carrier Q l j')
  have hmeet : ((Q.transverseSurface k).carrier ∩ (Q.transverseSurface l).carrier).Nonempty :=
    ⟨preparedCapCore (Q.transverseSurface k) j x₁,
      swarmW08_preparedCapCore_sub_carrier Q k j ⟨x₁, rfl⟩,
      swarmW08_preparedCapCore_sub_carrier Q l j' ⟨y₁, h₁.symm⟩⟩
  have hstar : HasControlDiameter r (p1aRebasedOuterRadius η_fill)
      ((Q.transverseSurface k).carrier ∪ ⋃ _ : Unit, (Q.transverseSurface l).carrier) :=
    hasControlDiameter_star_union
      (hasControlDiameter_mono_radius (swarmW08_stage4PieceRadius_le_chain3_outer η_fill)
        (Q.transverse_small k))
      (fun _ => hasControlDiameter_mono_radius (swarmW08_stage4PieceRadius_le_chain3_outer η_fill)
        (Q.transverse_small l))
      (fun _ => hmeet)
  simp only [Set.iUnion_const] at hstar
  refine ⟨hstar.mono (hsub.trans hsub_carr), ?_⟩
  refine Disjoint.mono_left (hsub.trans hsub_carr) ?_
  exact Disjoint.union_left
    ((Q.transverseSurface k).disjoint_K.union_right (Q.transverse_outer_clear k))
    ((Q.transverseSurface l).disjoint_K.union_right (Q.transverse_outer_clear l))

/-- **Unconditional `O_ext`-Avoiding `whitneySegLoop` Filling Disc Theorem**:
For **EVERY** `Q : P1APreparedStage3Output_piece η_fill P`, **EVERY** pair of caps `(k, j), (l, j')`,
and **EVERY** pair of coincidences `(x₁, y₁), (x₂, y₂)`, `Q.toOG.one_connected_compl_eta` produces
an `η_fill`-controlled continuous filling disc `D : C(ClosedD2, M)` of `whitneySegLoop` completely
avoiding `stage3WhitneyObstacle P Q.S.F' ∪ ⋃ m, (Q.S.outerCollar m).collarMap '' outerCollarClosedHalf`! -/
theorem swarmW08_exists_whitneySegLoop_fill_avoid_Oext
    (Q : P1APreparedStage3Output_piece η_fill P)
    (k l : Q.S.κ)
    (j : PreparedCapIndex (Q.transverseSurface k))
    (j' : PreparedCapIndex (Q.transverseSurface l))
    (x₁ x₂ y₁ y₂ : ClosedD2)
    (h₁ : preparedCapCore (Q.transverseSurface k) j x₁ =
      preparedCapCore (Q.transverseSurface l) j' y₁)
    (h₂ : preparedCapCore (Q.transverseSurface k) j x₂ =
      preparedCapCore (Q.transverseSurface l) j' y₂) :
    ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
          (preparedCapCore (Q.transverseSurface l) j') x₁ x₂ y₁ y₂ h₁ h₂ z) ∧
      Disjoint (Set.range D)
        (stage3WhitneyObstacle P Q.S.F' ∪
          ⋃ m : Q.S.κ, (Q.S.outerCollar m).collarMap '' outerCollarClosedHalf) ∧
      HasControlDiameter r η_fill (Set.range D) := by
  let γ := whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
    (preparedCapCore (Q.transverseSurface l) j') x₁ x₂ y₁ y₂ h₁ h₂
  obtain ⟨hγ_small, hγ_avoid⟩ :=
    swarmW08_whitneySegLoop_small_and_avoid_Oext Q k l j j' x₁ x₂ y₁ y₂ h₁ h₂
  let O_ext : Set M := stage3WhitneyObstacle P Q.S.F' ∪
    ⋃ m : Q.S.κ, (Q.S.outerCollar m).collarMap '' outerCollarClosedHalf
  have hO_eq : O_ext = Q.toOG.obstacleWExt := rfl
  let γSub : C(BoundaryS1, {y : M // y ∉ Q.toOG.obstacleWExt}) :=
    ⟨fun z => ⟨γ z, Set.disjoint_left.mp hγ_avoid ⟨z, rfl⟩⟩,
      γ.continuous.subtype_mk _⟩
  have hγSub_small : HasControlDiameter (fun x : {y : M // y ∉ Q.toOG.obstacleWExt} => r x.1)
      (p1aRebasedOuterRadius η_fill) (Set.range γSub) := by
    rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
    exact hγ_small (γ z₁) ⟨z₁, rfl⟩ (γ z₂) ⟨z₂, rfl⟩
  obtain ⟨Dsub, hDbdy, hDsmall⟩ := Q.toOG.one_connected_compl_eta γSub hγSub_small
  let D : C(ClosedD2, M) := ⟨fun u => (Dsub u).1, continuous_subtype_val.comp Dsub.continuous⟩
  refine ⟨D, fun z => congrArg Subtype.val (hDbdy z), ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ huO
    exact (Dsub u).2 huO
  · rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩
    exact hDsmall (Dsub u₁) ⟨u₁, rfl⟩ (Dsub u₂) ⟨u₂, rfl⟩

/-- Decomposition of `Disjoint S Q.bodyObstacle_v4` into `O_ext`-avoidance plus Clifford-torus
avoidance at every corner label `m`. -/
lemma swarmW08_disjoint_bodyObstacle_v4_iff (Q : P1APreparedStage3Output_piece η_fill P)
    (S : Set M) :
    Disjoint S Q.bodyObstacle_v4 ↔
      Disjoint S (stage3WhitneyObstacle P Q.S.F' ∪
        ⋃ m : Q.S.κ, (Q.S.outerCollar m).collarMap '' outerCollarClosedHalf) ∧
      ∀ m : Q.S.κ, Disjoint S
        ((Q.transverseSurface m).body.thickening ∪ Set.range (Q.torusPuncture m).framing) := by
  unfold P1APreparedStage3Output_piece.bodyObstacle_v4
  rw [disjoint_union_right, disjoint_iUnion_right]

/-- **Endpoint-Preserving Segment Homotopy → Exact `whitneySegLoop` Filling Disc**:
Given ANY continuous homotopy `H : Icc 0 1 × Icc 0 1 → M` from `t ↦ f (closedD2Seg x₁ x₂ t)`
to `t ↦ g (closedD2Seg y₁ y₂ t)` keeping both endpoints constant (`H (s, 0) = f x₁` and
`H (s, 1) = f x₂`), constructs an exact continuous filling disc `D : C(ClosedD2, M)` with:
- `∀ z : BoundaryS1, D (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ h₁ h₂ z`,
- `Set.range D ⊆ Set.range H`!
This directly converts parallel-sheet / contraction finger-disc homotopies into Clause-6 fillings
avoiding `Q.bodyObstacle_v4`! -/
theorem swarmW08_fillingDisc_of_segHomotopy
    {X : Type} [TopologicalSpace X]
    (f g : C(ClosedD2, X)) (x₁ x₂ y₁ y₂ : ClosedD2)
    (h₁ : f x₁ = g y₁) (h₂ : f x₂ = g y₂)
    (H : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, X))
    (hTop : ∀ t : Set.Icc (0 : ℝ) 1,
      H (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) = f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2))
    (hBot : ∀ t : Set.Icc (0 : ℝ) 1,
      H (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) = g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2))
    (hLeft : ∀ s : Set.Icc (0 : ℝ) 1, H (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = f x₁)
    (hRight : ∀ s : Set.Icc (0 : ℝ) 1, H (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = f x₂) :
    ∃ D : C(ClosedD2, X),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ h₁ h₂ z) ∧
      Set.range D ⊆ Set.range H := by
  classical
  have hu_sq : ∀ u : ClosedD2, (u : Euc 2) 0 ^ 2 + (u : Euc 2) 1 ^ 2 ≤ 1 := fun u => by
    have h := EuclideanSpace.norm_sq_eq (u : Euc 2)
    rw [Fin.sum_univ_two] at h
    have hle : ‖(u : Euc 2)‖ ^ 2 ≤ 1 := by
      have h1 := mem_closedBall_zero_iff.mp u.2
      nlinarith [norm_nonneg (u : Euc 2)]
    simp only [Real.norm_eq_abs, sq_abs] at h
    linarith
  have hu0_abs : ∀ u : ClosedD2, |(u : Euc 2) 0| ≤ 1 := fun u => by
    have hsq : (u : Euc 2) 0 ^ 2 ≤ 1 := by nlinarith [hu_sq u, sq_nonneg ((u : Euc 2) 1)]
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg ((u : Euc 2) 0)]
  let tFun : ClosedD2 → Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨(1 - (u : Euc 2) 0) / 2, by
      have h := abs_le.mp (hu0_abs u); exact ⟨by linarith, by linarith⟩⟩
  have ht_cont : Continuous tFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val)).div_const 2
  let sRaw : ClosedD2 → ℝ := fun u =>
    if |(u : Euc 2) 0| < 1 then
      (1 - (u : Euc 2) 1 / Real.sqrt (1 - (u : Euc 2) 0 ^ 2)) / 2
    else 0
  have hs_mem : ∀ u : ClosedD2, sRaw u ∈ Set.Icc (0 : ℝ) 1 := fun u => by
    dsimp only [sRaw]
    split_ifs with hlt
    · have h1m_pos : 0 < 1 - (u : Euc 2) 0 ^ 2 := by
        rw [← sq_abs ((u : Euc 2) 0)]
        nlinarith [abs_nonneg ((u : Euc 2) 0)]
      have hrt_pos : 0 < Real.sqrt (1 - (u : Euc 2) 0 ^ 2) := Real.sqrt_pos.mpr h1m_pos
      have hu1_le : |(u : Euc 2) 1| ≤ Real.sqrt (1 - (u : Euc 2) 0 ^ 2) := by
        have hsq : (u : Euc 2) 1 ^ 2 ≤ 1 - (u : Euc 2) 0 ^ 2 := by linarith [hu_sq u]
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq
      have hdiv_abs : |(u : Euc 2) 1 / Real.sqrt (1 - (u : Euc 2) 0 ^ 2)| ≤ 1 := by
        rw [abs_div, abs_of_pos hrt_pos, div_le_one hrt_pos]
        exact hu1_le
      have hdiv := abs_le.mp hdiv_abs
      exact ⟨by linarith, by linarith⟩
    · exact ⟨le_rfl, zero_le_one⟩
  let sFun : ClosedD2 → Set.Icc (0 : ℝ) 1 := fun u => ⟨sRaw u, hs_mem u⟩
  let F : ClosedD2 → X := fun u => H (sFun u, tFun u)
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hlt : |(u : Euc 2) 0| < 1
    · -- Interior `|u₀| < 1`: both `sFun` and `tFun` are continuous on the open set `{|v₀| < 1}`.
      let W : Set ClosedD2 := {v : ClosedD2 | |(v : Euc 2) 0| < 1}
      have hW_open : IsOpen W :=
        isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val).abs
          continuous_const
      let sMid : ClosedD2 → ℝ := fun v =>
        (1 - (v : Euc 2) 1 / Real.sqrt (1 - (v : Euc 2) 0 ^ 2)) / 2
      have hsMid_cont : ContinuousAt sMid u := by
        have h0 : ContinuousAt (fun v : ClosedD2 => (v : Euc 2) 0) u :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val).continuousAt
        have h1 : ContinuousAt (fun v : ClosedD2 => (v : Euc 2) 1) u :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val).continuousAt
        have hden_pos : 0 < Real.sqrt (1 - (u : Euc 2) 0 ^ 2) := by
          apply Real.sqrt_pos.mpr
          rw [← sq_abs ((u : Euc 2) 0)]
          nlinarith [abs_nonneg ((u : Euc 2) 0)]
        have hden : ContinuousAt (fun v : ClosedD2 => Real.sqrt (1 - (v : Euc 2) 0 ^ 2)) u :=
          (continuousAt_const.sub (h0.pow 2)).sqrt
        exact (continuousAt_const.sub (h1.div hden hden_pos.ne')).div_const 2
      have hsRaw_cont : ContinuousAt sRaw u :=
        hsMid_cont.congr (Filter.mem_of_superset (hW_open.mem_nhds hlt) fun v hv => by
          change sMid v = sRaw v
          dsimp only [sRaw, sMid]
          split_ifs
          · rfl
          · exact absurd hv ‹_›)
      have hsFun_cont : ContinuousAt sFun u := tendsto_subtype_rng.mpr hsRaw_cont
      exact H.continuous.continuousAt.comp (hsFun_cont.prodMk ht_cont.continuousAt)
    · -- Poles `|u₀| = 1`: `tFun u ∈ {0, 1}` where `H (·, tFun u)` is constant; use the Tube Lemma!
      have hu0_eq : |(u : Euc 2) 0| = 1 := le_antisymm (hu0_abs u) (not_lt.mp hlt)
      have hconst : ∀ s : Set.Icc (0 : ℝ) 1, H (s, tFun u) = F u := by
        rcases eq_or_eq_neg_of_abs_eq hu0_eq with hpos | hneg
        · have ht0 : tFun u = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (by
            change (1 - (u : Euc 2) 0) / 2 = 0; rw [hpos]; ring)
          intro s; dsimp only [F]; rw [ht0, hLeft s, hLeft (sFun u)]
        · have ht1 : tFun u = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (by
            change (1 - (u : Euc 2) 0) / 2 = 1; rw [hneg]; ring)
          intro s; dsimp only [F]; rw [ht1, hRight s, hRight (sFun u)]
      rw [ContinuousAt, _root_.tendsto_nhds]
      intro V hV hFu
      have hsub : (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ ({tFun u} : Set (Set.Icc (0 : ℝ) 1)) ⊆
          H ⁻¹' V := by
        rintro ⟨s, t⟩ ⟨_, ht⟩
        rw [Set.mem_singleton_iff] at ht
        subst ht
        change H (s, tFun u) ∈ V
        rw [hconst s]
        exact hFu
      obtain ⟨U₁, U₂, _, hU₂_open, hU₁, hU₂, hProd⟩ :=
        generalized_tube_lemma isCompact_univ isCompact_singleton (hV.preimage H.continuous) hsub
      exact Filter.eventually_of_mem
        (ht_cont.continuousAt.preimage_mem_nhds (hU₂_open.mem_nhds (hU₂ (Set.mem_singleton _))))
        fun v hv => hProd ⟨hU₁ (Set.mem_univ (sFun v)), hv⟩
  refine ⟨⟨F, hF_cont⟩, ?_, fun _ ⟨u, hu⟩ => hu ▸ ⟨(sFun u, tFun u), rfl⟩⟩
  intro z
  change H (sFun (boundaryS1ToD2 z), tFun (boundaryS1ToD2 z)) =
    whitneySegLoop f g x₁ x₂ y₁ y₂ h₁ h₂ z
  have hz_sq : (z : Euc 2) 0 ^ 2 + (z : Euc 2) 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (z : Euc 2)
    rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.mp z.2] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  unfold whitneySegLoop
  dsimp only [ContinuousMap.coe_mk]
  by_cases hlt : |(z : Euc 2) 0| < 1
  · have h1m : 1 - (z : Euc 2) 0 ^ 2 = (z : Euc 2) 1 ^ 2 := by linarith
    have hrt : Real.sqrt (1 - (z : Euc 2) 0 ^ 2) = |(z : Euc 2) 1| := by
      rw [h1m, Real.sqrt_sq_eq_abs]
    have hz1_ne : (z : Euc 2) 1 ≠ 0 := by
      intro h0
      have hsq1 : (z : Euc 2) 0 ^ 2 = 1 := by nlinarith
      rw [← sq_abs] at hsq1
      nlinarith [abs_nonneg ((z : Euc 2) 0)]
    split_ifs with hz1_ge
    · have hz1_pos : 0 < (z : Euc 2) 1 := lt_of_le_of_ne hz1_ge hz1_ne.symm
      have hs0 : sFun (boundaryS1ToD2 z) = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
        apply Subtype.ext
        change sRaw (boundaryS1ToD2 z) = 0
        dsimp only [sRaw, boundaryS1ToD2]
        simp only [hlt, ↓reduceIte]
        rw [hrt, abs_of_pos hz1_pos, div_self hz1_pos.ne']
        ring
      rw [hs0, hTop]
      rfl
    · push Not at hz1_ge
      have hs1 : sFun (boundaryS1ToD2 z) = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
        apply Subtype.ext
        change sRaw (boundaryS1ToD2 z) = 1
        dsimp only [sRaw, boundaryS1ToD2]
        simp only [hlt, ↓reduceIte]
        rw [hrt, abs_of_neg hz1_ge, div_neg, div_self hz1_ge.ne]
        ring
      rw [hs1, hBot]
      rfl
  · have hz0_abs : |(z : Euc 2) 0| = 1 :=
      le_antisymm (hu0_abs (boundaryS1ToD2 z)) (not_lt.mp hlt)
    rcases eq_or_eq_neg_of_abs_eq hz0_abs with hpos | hneg
    · have ht0 : tFun (boundaryS1ToD2 z) = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (by
        change (1 - (z : Euc 2) 0) / 2 = 0; rw [hpos]; ring)
      rw [ht0, hLeft]
      split_ifs
      · congr 1; apply Subtype.ext; simp [closedD2Seg, hpos]
      · rw [h₁]; congr 1; apply Subtype.ext; simp [closedD2Seg, hpos]
    · have ht1 : tFun (boundaryS1ToD2 z) = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (by
        change (1 - (z : Euc 2) 0) / 2 = 1; rw [hneg]; ring)
      rw [ht1, hRight]
      split_ifs
      · congr 1; apply Subtype.ext; simp [closedD2Seg, hneg]
      · rw [h₂]; congr 1; apply Subtype.ext; simp [closedD2Seg, hneg]

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- **Automatic Local Finiteness of Controlled Filling Discs Anchored on a Locally Finite Family**:
Any family of `η`-controlled filling discs `D : J → C(ClosedD2, M)` anchored on a locally finite
family `F : I → Set M` (with finite fiber `{j | anchor j = i}` over each `i`) is automatically
locally finite, so `⋃ j, Set.range (D j)` is **CLOSED**! -/
theorem swarmW08_locallyFinite_fillingDiscs_of_anchors
    {I J : Type*} {η : ControlRadius}
    (hr_cont : Continuous r)
    (hr_prop : Tendsto r (cocompact M) (cocompact HalfLine))
    {F : I → Set M} (hF_lf : LocallyFinite F)
    (anchor : J → I) (hfin_fiber : ∀ i : I, (anchor ⁻¹' {i}).Finite)
    (D : J → C(ClosedD2, M))
    (hmeet : ∀ j : J, (Set.range (D j) ∩ F (anchor j)).Nonempty)
    (hsmall : ∀ j : J, HasControlDiameter r η (Set.range (D j))) :
    LocallyFinite (fun j : J => Set.range (D j)) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hF_pull : LocallyFinite (fun j : J => F (anchor j)) := by
    intro x
    obtain ⟨U, hU, hfin⟩ := hF_lf x
    refine ⟨U, hU, (hfin.biUnion fun i _ => hfin_fiber i).subset ?_⟩
    intro j hj
    exact mem_biUnion hj rfl
  refine locallyFinite_of_proper_r_proximity hr_cont hr_prop hF_pull ?_
  intro R
  obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic η R
  refine ⟨R + C, fun j x hx hxr => ?_⟩
  obtain ⟨y, hyD, hyF⟩ := hmeet j
  have hd : dist (r x) (r y) ≤ C := (hsmall j x hx y hyD).le.trans (hC _ hxr)
  have hd' : |(r x).1 - (r y).1| ≤ C := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hd
  exact ⟨y, hyF, by linarith [(abs_le.mp hd').1]⟩

/-- **Pre-Clifford Clean-Chart Shrinking to Avoid Locally Finite Filling Discs**:
Given `S : Stage3CleanDualOutput P δ_3`, `δ : ControlRadius`, `cornerSide : S.κ → Bool`, and ANY
locally finite family of filling discs `D : J → C(ClosedD2, M)` avoiding
`stage3WhitneyObstacle P S.F'` (for instance, all `G'–G'` Whitney filling discs in `M \ O_ext`!):
shrinks Module 05's `swarmW05CleanCornerChart` at every corner `k` to a clean corner chart `T k`
whose lifted shifted Clifford model `W k := swarmLiftCliffordModel (T k).chart ...` satisfies:
- `T k` is clean on `closedBall 0 4` for `stage3WhitneyObstacle P S.F'`,
- `(T k).chart.imgBall` — and therefore BOTH `(W k).model.toThickened.thickening` AND
  `Set.range (W k).punctureCap.disc.framing` AND both raw meridians — is **100% DISJOINT** from
  `Set.range (D j)` for **ALL `k : S.κ` AND ALL `j : J`**! -/
theorem swarmW08_exists_cleanCharts_avoid_fillingDiscs
    {δ_geom δ_3 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (S : Stage3CleanDualOutput P δ_3) (δ : ControlRadius) (cornerSide : S.κ → Bool)
    {J : Type*} (D : J → C(ClosedD2, M))
    (hD_obs : ∀ j : J, Disjoint (Set.range (D j)) (stage3WhitneyObstacle P S.F'))
    (hD_lf : LocallyFinite (fun j : J => Set.range (D j))) :
    ∃ (c : S.κ → ℝ) (hc0 : ∀ k, 0 < c k) (hc1 : ∀ k, c k ≤ 1),
      let T (k : S.κ) := (swarmW05CleanCornerChart S δ cornerSide k).swarmW08Shrink (hc0 k) (hc1 k)
      (∀ k, ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
        (T k).chart.scaledEmbed z ∈ stage3WhitneyObstacle P S.F' → z ∈ PlaneA ∪ PlaneB) ∧
      (∀ k j, Disjoint (T k).chart.imgBall (Set.range (D j))) ∧
      (∀ k (hClean : ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
          (T k).chart.scaledEmbed z ∈ stage3WhitneyObstacle P S.F' → z ∈ PlaneA ∪ PlaneB),
        let W := swarmLiftCliffordModel (T k).chart (T k).scale_four
          (swarmW05_K_subset_obstacle S)
          (swarmW08_cleanChart_body_clear (T k).chart hClean)
          (swarmW08_cleanChart_puncture_clear (T k).chart hClean)
        ∀ j : J, Disjoint (W.model.toThickened.thickening ∪ Set.range W.punctureCap.disc.framing)
          (Set.range (D j))) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let Z : Set M := ⋃ j : J, Set.range (D j)
  have hZ_closed : IsClosed Z :=
    hD_lf.isClosed_iUnion fun j => (isCompact_range (D j).continuous).isClosed
  have hEx : ∀ k : S.κ, ∃ (ck : ℝ) (h0 : 0 < ck) (h1 : ck ≤ 1),
      Disjoint ((swarmW05CleanCornerChart S δ cornerSide k).swarmW08Shrink h0 h1).chart.imgBall Z := by
    intro k
    have hp_notZ : (S.F' (S.whitneyPair k).firstDisc).core
        ((S.whitneyPair k).firstPoint (cornerSide k)) ∉ Z := by
      intro hmem
      obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
      have hp_obs : (S.F' (S.whitneyPair k).firstDisc).core
          ((S.whitneyPair k).firstPoint (cornerSide k)) ∈ stage3WhitneyObstacle P S.F' :=
        Or.inr (mem_iUnion.mpr ⟨_, ⟨_, rfl⟩⟩)
      exact Set.disjoint_left.mp (hD_obs j) hj hp_obs
    exact swarmW08_exists_shrink_disjoint_closed (swarmW05CleanCornerChart S δ cornerSide k)
      hZ_closed hp_notZ
  choose c hc0 hc1 hdisjZ using hEx
  refine ⟨c, hc0, hc1, ?_, ?_, ?_⟩
  · intro k
    exact (swarmW05CleanCornerChart S δ cornerSide k).swarmW08Shrink_clean (hc0 k) (hc1 k)
      (swarmW05CleanCornerChart_clean S δ cornerSide k)
  · intro k j
    exact (hdisjZ k).mono_right (subset_iUnion (fun j => Set.range (D j)) j)
  · intro k hClean W j
    have hsub4 : W.model.toThickened.thickening ∪ Set.range W.punctureCap.disc.framing ⊆
        ((swarmW05CleanCornerChart S δ cornerSide k).swarmW08Shrink (hc0 k) (hc1 k)).chart.imgBall := by
      have hB : W.model.toThickened.thickening ⊆
          ((swarmW05CleanCornerChart S δ cornerSide k).swarmW08Shrink (hc0 k) (hc1 k)).chart.imgBall :=
        W.body_in_ball2.trans
          ((Set.image_mono ((Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans
            Metric.ball_subset_closedBall)).trans
          (((swarmW05CleanCornerChart S δ cornerSide k).swarmW08Shrink (hc0 k) (hc1 k)).chart.scaledEmbed_subset_imgBall
            ((swarmW05CleanCornerChart S δ cornerSide k).swarmW08Shrink (hc0 k) (hc1 k)).scale_four.le))
      have hP : Set.range W.punctureCap.disc.framing ⊆
          ((swarmW05CleanCornerChart S δ cornerSide k).swarmW08Shrink (hc0 k) (hc1 k)).chart.imgBall :=
        W.puncture_in_ball2.trans
          ((Set.image_mono ((Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans
            Metric.ball_subset_closedBall)).trans
          (((swarmW05CleanCornerChart S δ cornerSide k).swarmW08Shrink (hc0 k) (hc1 k)).chart.scaledEmbed_subset_imgBall
            ((swarmW05CleanCornerChart S δ cornerSide k).swarmW08Shrink (hc0 k) (hc1 k)).scale_four.le))
      exact union_subset hB hP
    exact ((hdisjZ k).mono_right (subset_iUnion (fun j => Set.range (D j)) j)).mono_left hsub4

end CapLoopFillings

/-! ## Section 4: Open-Interior Cap Hits, `EmbeddedCappedSurface4D` Reparametrization, & `CrossGeneric_v4` -/

section CapOpenAndReparam

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- **Open-Interior Cap Intersection Theorem**:
Every cap-cap and cap-self intersection preimage `x ∈ swarmW08CapBad Q capSmooth k j` satisfies
`‖(x : Euc 2)‖ < 1` whenever caps avoid foreign bodies (`cap_foreign_body_clear`) and same-body
open cap interiors avoid the other basis attaching circles! -/
theorem swarmW08_cap_inter_open (Q : P1APreparedStage3Output_piece η_fill P)
    (capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j))
    (capSmooth_eq : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      (capSmooth k j).disc.framing = preparedCapFraming (Q.transverseSurface k) j)
    (hForeignBody : ∀ k l, k ≠ l → ∀ (j : PreparedCapIndex (Q.transverseSurface k)),
      Disjoint (Set.range (preparedCapFraming (Q.transverseSurface k) j))
        (Q.transverseSurface l).body.thickening)
    (hOtherBasis : ∀ k (j j' : PreparedCapIndex (Q.transverseSurface k)), j ≠ j' →
      Disjoint ((capSmooth k j').disc.core '' {y : ClosedD2 | ‖(y : Euc 2)‖ < 1})
        (Set.range (preparedCapBoundary (Q.transverseSurface k) j).map))
    (k : Q.S.κ) (j : PreparedCapIndex (Q.transverseSurface k))
    (x : ClosedD2) (hx : x ∈ swarmW08CapBad Q capSmooth k j) :
    ‖(x : Euc 2)‖ < 1 := by
  by_contra hge
  have hx1 : ‖(x : Euc 2)‖ = 1 := le_antisymm (norm_le_one_of_closedD2 x) (not_lt.mp hge)
  let zx : BoundaryS1 := ⟨x.1, mem_sphere_zero_iff_norm.mpr hx1⟩
  have hzx : boundaryS1ToD2 zx = x := Subtype.ext rfl
  let px : attachingRegion := ⟨(boundaryS1ToD2 zx, ⟨0, mem_closedBall_self zero_le_one⟩), zx.2⟩
  have hx_bdy : (capSmooth k j).disc.core x =
      (preparedCapBoundary (Q.transverseSurface k) j).map px := by
    rw [← hzx]
    exact (capSmooth k j).disc.core_agrees_boundary zx
  have hx_thick : (capSmooth k j).disc.core x ∈ (Q.transverseSurface k).body.thickening := by
    rw [hx_bdy]
    rcases j with i | i
    · exact (Q.transverseSurface k).body.basisA_subset i ⟨px, rfl⟩
    · exact (Q.transverseSurface k).body.basisB_subset i ⟨px, rfl⟩
  rcases hx with ⟨l, j', y, hne, hEq⟩
  by_cases hkl : k = l
  · subst l
    by_cases hjj : j = j'
    · subst j'
      have hxy : x ≠ y := fun h => hne (by subst h; rfl)
      by_cases hy_lt : ‖(y : Euc 2)‖ < 1
      · have hy_open : (capSmooth k j).disc.core y ∈
            (capSmooth k j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} :=
          ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hy_lt, rfl⟩
        exact Set.disjoint_left.mp (capSmooth k j).open_disj_bdy hy_open (hEq ▸ hx_bdy ▸ ⟨px, rfl⟩)
      · have hy1 : ‖(y : Euc 2)‖ = 1 := le_antisymm (norm_le_one_of_closedD2 y) (not_lt.mp hy_lt)
        let zy : BoundaryS1 := ⟨y.1, mem_sphere_zero_iff_norm.mpr hy1⟩
        have hzy : boundaryS1ToD2 zy = y := Subtype.ext rfl
        let py : attachingRegion := ⟨(boundaryS1ToD2 zy, ⟨0, mem_closedBall_self zero_le_one⟩), zy.2⟩
        have hy_bdy : (capSmooth k j).disc.core y =
            (preparedCapBoundary (Q.transverseSurface k) j).map py := by
          rw [← hzy]
          exact (capSmooth k j).disc.core_agrees_boundary zy
        have hpxy : px = py :=
          (preparedCapBoundary (Q.transverseSurface k) j).isEmbedding.injective
            (hx_bdy.symm.trans (hEq.trans hy_bdy))
        have hxy' : boundaryS1ToD2 zx = boundaryS1ToD2 zy :=
          congrArg (fun p : attachingRegion => p.1.1) hpxy
        rw [hzx, hzy] at hxy'
        exact hxy hxy'
    · by_cases hy_lt : ‖(y : Euc 2)‖ < 1
      · exact Set.disjoint_left.mp (hOtherBasis k j j' hjj) ⟨y, hy_lt, rfl⟩
          (hEq ▸ hx_bdy ▸ ⟨px, rfl⟩)
      · have hy1 : ‖(y : Euc 2)‖ = 1 := le_antisymm (norm_le_one_of_closedD2 y) (not_lt.mp hy_lt)
        let zy : BoundaryS1 := ⟨y.1, mem_sphere_zero_iff_norm.mpr hy1⟩
        have hzy : boundaryS1ToD2 zy = y := Subtype.ext rfl
        let py : attachingRegion := ⟨(boundaryS1ToD2 zy, ⟨0, mem_closedBall_self zero_le_one⟩), zy.2⟩
        have hy_bdy : (capSmooth k j').disc.core y =
            (preparedCapBoundary (Q.transverseSurface k) j').map py := by
          rw [← hzy]
          exact (capSmooth k j').disc.core_agrees_boundary zy
        have hdisj := (Q.transverseSurface k).body.basis_pairwiseDisjoint hjj
        have hmem1 : (capSmooth k j).disc.core x ∈
            Sum.elim (fun i => Set.range ((Q.transverseSurface k).body.basisA i).map)
              (fun i => Set.range ((Q.transverseSurface k).body.basisB i).map) j := by
          rw [hx_bdy]; cases j <;> exact ⟨px, rfl⟩
        have hmem2 : (capSmooth k j).disc.core x ∈
            Sum.elim (fun i => Set.range ((Q.transverseSurface k).body.basisA i).map)
              (fun i => Set.range ((Q.transverseSurface k).body.basisB i).map) j' := by
          rw [hEq, hy_bdy]; cases j' <;> exact ⟨py, rfl⟩
        exact Set.disjoint_left.mp hdisj hmem1 hmem2
  · have hy_fram : (capSmooth k j).disc.core x ∈
        Set.range (preparedCapFraming (Q.transverseSurface l) j') := by
      rw [hEq, ← capSmooth_eq l j']
      exact (capSmooth l j').disc.range_core_subset ⟨y, rfl⟩
    exact Set.disjoint_left.mp (hForeignBody l k (Ne.symm hkl) j') hy_fram hx_thick

/-- Reparametrize all caps of an `EmbeddedCappedSurface4D b` using `SwarmW08CapParam` (given
`SmoothCap4D` witnesses), preserving the EXACT `body`, EXACT `carrier`, and leaving `capB`
unchanged when `a (Sum.inr _) = SwarmW08CapParam.refl`. -/
def EmbeddedCappedSurface4D.swarmW08ReparamCaps {Obs : Set M} {b : FramedDiskBoundary M Obs}
    (T : EmbeddedCappedSurface4D b)
    (capSmooth : ∀ j : PreparedCapIndex T, SmoothCap4D (preparedCapBoundary T j))
    (capSmooth_eq : ∀ j : PreparedCapIndex T, (capSmooth j).disc.framing = preparedCapFraming T j)
    (a : PreparedCapIndex T → SwarmW08CapParam) :
    EmbeddedCappedSurface4D b where
  body := T.body
  capA i := ((capSmooth (Sum.inl i)).swarmW08Reparam (a (Sum.inl i))).disc
  capB i := ((capSmooth (Sum.inr i)).swarmW08Reparam (a (Sum.inr i))).disc
  capA_int_disjoint_core i := by
    change Disjoint (((capSmooth (Sum.inl i)).swarmW08Reparam (a (Sum.inl i))).disc.core ''
      {x : ClosedD2 | ‖(x : Euc 2)‖ < 1}) T.body.coreSurface
    rw [(capSmooth (Sum.inl i)).swarmW08Reparam_core_open (a (Sum.inl i))]
    have hEq : (capSmooth (Sum.inl i)).disc.core = (T.capA i).core := by
      ext x
      change (capSmooth (Sum.inl i)).disc.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [capSmooth_eq (Sum.inl i)]; rfl
    rw [hEq]
    exact T.capA_int_disjoint_core i
  capB_int_disjoint_core i := by
    change Disjoint (((capSmooth (Sum.inr i)).swarmW08Reparam (a (Sum.inr i))).disc.core ''
      {x : ClosedD2 | ‖(x : Euc 2)‖ < 1}) T.body.coreSurface
    rw [(capSmooth (Sum.inr i)).swarmW08Reparam_core_open (a (Sum.inr i))]
    have hEq : (capSmooth (Sum.inr i)).disc.core = (T.capB i).core := by
      ext x
      change (capSmooth (Sum.inr i)).disc.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [capSmooth_eq (Sum.inr i)]; rfl
    rw [hEq]
    exact T.capB_int_disjoint_core i

omit [SecondCountableTopology M] in
lemma EmbeddedCappedSurface4D.swarmW08ReparamCaps_carrier {Obs : Set M} {b : FramedDiskBoundary M Obs}
    (T : EmbeddedCappedSurface4D b)
    (capSmooth : ∀ j : PreparedCapIndex T, SmoothCap4D (preparedCapBoundary T j))
    (capSmooth_eq : ∀ j : PreparedCapIndex T, (capSmooth j).disc.framing = preparedCapFraming T j)
    (a : PreparedCapIndex T → SwarmW08CapParam) :
    (T.swarmW08ReparamCaps capSmooth capSmooth_eq a).carrier = T.carrier := by
  unfold EmbeddedCappedSurface4D.carrier EmbeddedCappedSurface4D.swarmW08ReparamCaps
  dsimp only
  congr 1
  · congr 1
    ext x; simp only [mem_iUnion]
    exact exists_congr fun i => by
      rw [(capSmooth (Sum.inl i)).swarmW08Reparam_range_framing, capSmooth_eq (Sum.inl i)]; rfl
  · ext x; simp only [mem_iUnion]
    exact exists_congr fun i => by
      rw [(capSmooth (Sum.inr i)).swarmW08Reparam_range_framing, capSmooth_eq (Sum.inr i)]; rfl

/-- Clean constructor & projection bundle for `Q.CrossGeneric_v4`. -/
theorem swarmW08_crossGeneric_v4_of_fields (Q : P1APreparedStage3Output_piece η_fill P)
    (hCross : Q.CrossGeneric)
    (hSelf : ∀ (k : Q.S.κ) (x y : ClosedD2), x ≠ y →
      IsManifoldTransverseAt 4 (discCoreMap4D (Q.S.whitney k))
        (discCoreMap4D (Q.S.whitney k)) x.1 y.1)
    (hNoTriple : ∀ (k l m : Q.S.κ) (x y z : ClosedD2),
      (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
      (Q.S.whitney k).core x = (Q.S.whitney l).core y →
      (Q.S.whitney k).core x ≠ (Q.S.whitney m).core z) :
    Q.CrossGeneric_v4 ∧ Q.CrossGeneric ∧ ∀ k : Q.S.κ, (Q.whitneyBad k).Finite := by
  have hV4 : Q.CrossGeneric_v4 := by
    refine ⟨fun k l x y hne => ?_, hNoTriple⟩
    by_cases hkl : k = l
    · subst l
      exact hSelf k x y (fun h => hne (by subst h; rfl))
    · exact hCross k l hkl x y
  exact ⟨hV4, hV4.toCrossGeneric, fun k => Q.finite_whitneyBad hV4.toCrossGeneric k⟩

end CapOpenAndReparam

/-! ## Section 5: Master `P1APreparedStage3Output_piece` → `P1APreparedStage3Output_v4` +
`SwarmCliffordModelLiftEq` Upgrade Bridges -/

section MasterV4Upgrade

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- **Master Canonical v4-Upgrade Bridge**:
Upgrades ANY `Q : P1APreparedStage3Output_piece η_fill P` whose Clifford body and puncture come
from `swarmLiftCliffordModel` at clean corner charts (together with Clauses 2, 3, `CrossGeneric_v4`,
Clause 5 geometric clearances, `cap_transverse`, `cap_inter_central`, and genuine-sign cap-loop
involution + `bodyObstacle_v4`-avoiding filling discs) into a COMPLETE
**`(Qv : P1APreparedStage3Output_v4 η_fill P) × SwarmCliffordModelLiftEq Qv`**!

Automatically discharged WITHOUT being requested as hypotheses:
- ALL 5 fields of Clause 1 (`torusPuncture_cap`, `_eq`, `_inj`, `_open_disj_body`, `_seam_smooth`),
- **`badCentral : Q.BadCentral`** (unconditionally via `Q.swarmW08_badCentral`!),
- ALL 6 Clifford-model fields of Clause 5 (`clifford_model`, `_bSigma_map`, `_thickening_eq`,
  `_puncture_eq`, `_basisA_map`, `_basisB_map`),
- `capSmooth` & `capSmooth_eq` (from `Q.transverse_cap_smooth`),
- literal `SignedDeltaAlgebraicallyTrivial` & `SignedDiscSelfIntersectionTrivial4D` with exact
  `manifoldTransverseSign4D P.orient` signs and unconditional `stage4PieceRadius_A3`-controlled
  `ControlledWhitneyPairing`,
- ALL 4 fields of **`SwarmCliffordModelLiftEq Qv`**! -/
def swarmW08_upgrade_piece_to_v4_canon
    (Q : P1APreparedStage3Output_piece η_fill P)
    -- Clean corner charts + canonical `swarmLiftCliffordModel` identification:
    (hClean : ∀ k, ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
      (Q.cornerChart k).chart.scaledEmbed z ∈ stage3WhitneyObstacle P Q.S.F' →
        z ∈ PlaneA ∪ PlaneB)
    (hb : ∀ k,
      (swarmLiftCliffordModel (Q.cornerChart k).chart (Q.cornerChart k).scale_four
        (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P Q.S.F')
        (swarmW08_cleanChart_body_clear (Q.cornerChart k).chart (hClean k))
        (swarmW08_cleanChart_puncture_clear (Q.cornerChart k).chart (hClean k))).b_Sigma =
      Q.b_Sigma k)
    (hModel : ∀ k, HEq
      (swarmLiftCliffordModel (Q.cornerChart k).chart (Q.cornerChart k).scale_four
        (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P Q.S.F')
        (swarmW08_cleanChart_body_clear (Q.cornerChart k).chart (hClean k))
        (swarmW08_cleanChart_puncture_clear (Q.cornerChart k).chart (hClean k))).model
      (Q.transverse_model k))
    (hPunc : ∀ k,
      (swarmLiftCliffordModel (Q.cornerChart k).chart (Q.cornerChart k).scale_four
        (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P Q.S.F')
        (swarmW08_cleanChart_body_clear (Q.cornerChart k).chart (hClean k))
        (swarmW08_cleanChart_puncture_clear (Q.cornerChart k).chart (hClean k))).punctureCap.disc.framing =
      (Q.torusPuncture k).framing)
    -- Clauses 2 & 3:
    (torusPuncture_collar_clear : ∀ k l,
      Disjoint (Set.range (Q.torusPuncture k).framing) (Set.range (Q.S.outerCollar l).collarMap))
    (torusPuncture_foreign_clear : ∀ k l, k ≠ l →
      Disjoint (Set.range (Q.torusPuncture k).framing)
        ((Q.transverseSurface l).body.thickening ∪ Set.range (Q.torusPuncture l).framing))
    (cap_foreign_body_clear : ∀ k l, k ≠ l → ∀ (j : PreparedCapIndex (Q.transverseSurface k)),
      Disjoint (Set.range (preparedCapFraming (Q.transverseSurface k) j))
        (Q.transverseSurface l).body.thickening)
    (cap_puncture_clear : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k)),
      Disjoint (Set.range (preparedCapFraming (Q.transverseSurface k) j))
        (Set.range (Q.torusPuncture l).framing))
    -- Clause 4 (`badCentral` is discharged unconditionally!):
    (crossGeneric_v4 : Q.CrossGeneric_v4)
    -- Clause 5 geometric fields (Clifford model fields are discharged unconditionally!):
    (body_foreign_whitney_clear : ∀ k l, k ≠ l →
      Disjoint (Q.transverseSurface k).body.thickening (Set.range (Q.S.whitney l).core))
    (body_own_whitney_model : ∀ k,
      Set.range (Q.S.whitney k).core ∩
        ((Q.transverseSurface k).body.thickening ∪ Set.range (Q.torusPuncture k).framing) ⊆
        (Q.cornerChart k).chart.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4))
    (capB_matches_model_collar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      preparedCapFraming (Q.transverseSurface k) (Sum.inr ((0 : Fin 1).cast (Q.genus_one k).symm)) p =
        (Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p))
    -- Clause 6 substantive geometric data:
    (capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j))
    (capSmooth_eq : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      (capSmooth k j).disc.framing = preparedCapFraming (Q.transverseSurface k) j)
    (cap_transverse : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k))
      (j' : PreparedCapIndex (Q.transverseSurface l)) (x y : ClosedD2),
      (⟨k, (j, x)⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠ ⟨l, (j', y)⟩ →
      IsManifoldTransverseAt 4 (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) x.1 y.1)
    (cap_inter_central : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k))
      (j' : PreparedCapIndex (Q.transverseSurface l)) (x y : ClosedD2),
      (⟨k, (j, x)⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠ ⟨l, (j', y)⟩ →
      (capSmooth k j).disc.core x = (capSmooth l j').disc.core y →
      ‖(x : Euc 2)‖ < 1 / 2 ∧ ‖(y : Euc 2)‖ < 1 / 2)
    (hDistinctPairFill : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k))
      (j' : PreparedCapIndex (Q.transverseSurface l)),
      (⟨k, j⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k)) ≠ ⟨l, j'⟩ →
      ∃ inv : {p : ClosedD2 × ClosedD2 |
          preparedCapCore (Q.transverseSurface k) j p.1 =
          preparedCapCore (Q.transverseSurface l) j' p.2} →
        {p : ClosedD2 × ClosedD2 |
          preparedCapCore (Q.transverseSurface k) j p.1 =
          preparedCapCore (Q.transverseSurface l) j' p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p,
          decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth l j').disc) (inv p).1.1.1 (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth l j').disc) p.1.1.1 p.1.2.1))) ∧
        (∀ p : {p : ClosedD2 × ClosedD2 |
            preparedCapCore (Q.transverseSurface k) j p.1 =
            preparedCapCore (Q.transverseSurface l) j' p.2},
          ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
              (preparedCapCore (Q.transverseSurface l) j')
              p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
          Disjoint (Set.range D) Q.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D)))
    (hSelfPairFill : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          preparedCapCore (Q.transverseSurface k) j p.1 =
          preparedCapCore (Q.transverseSurface k) j p.2} →
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          preparedCapCore (Q.transverseSurface k) j p.1 =
          preparedCapCore (Q.transverseSurface k) j p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p,
          decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth k j).disc) (inv p).1.1.1 (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth k j).disc) p.1.1.1 p.1.2.1))) ∧
        (∀ p, ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
              (preparedCapCore (Q.transverseSurface k) j)
              p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
          Disjoint (Set.range D) Q.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D))) :
    {Qv : P1APreparedStage3Output_v4 η_fill P // Qv.Q = Q ∧ SwarmCliffordModelLiftEq Qv} := by
  let W (k : Q.S.κ) :=
    swarmLiftCliffordModel (Q.cornerChart k).chart (Q.cornerChart k).scale_four
      (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P Q.S.F')
      (swarmW08_cleanChart_body_clear (Q.cornerChart k).chart (hClean k))
      (swarmW08_cleanChart_puncture_clear (Q.cornerChart k).chart (hClean k))
  have hC15 := swarmW08_clause1_and_clause5_of_liftedModel Q W hb hModel hPunc
  let Qv : P1APreparedStage3Output_v4 η_fill P :=
    { Q := Q
      torusPuncture_cap := hC15.choose
      torusPuncture_cap_eq := hC15.choose_spec.1
      torusPuncture_inj := hC15.choose_spec.2.1
      torusPuncture_open_disj_body := hC15.choose_spec.2.2.1
      torusPuncture_seam_smooth := hC15.choose_spec.2.2.2.1
      torusPuncture_collar_clear := torusPuncture_collar_clear
      torusPuncture_foreign_clear := torusPuncture_foreign_clear
      cap_foreign_body_clear := cap_foreign_body_clear
      cap_puncture_clear := cap_puncture_clear
      crossGeneric_v4 := crossGeneric_v4
      badCentral := Q.swarmW08_badCentral
      body_foreign_whitney_clear := body_foreign_whitney_clear
      body_own_whitney_model := body_own_whitney_model
      clifford_model := W
      clifford_model_bSigma_map := hC15.choose_spec.2.2.2.2.1
      clifford_model_thickening_eq := hC15.choose_spec.2.2.2.2.2.1
      clifford_model_puncture_eq := hC15.choose_spec.2.2.2.2.2.2.1
      clifford_model_basisA_map := hC15.choose_spec.2.2.2.2.2.2.2.1
      clifford_model_basisB_map := hC15.choose_spec.2.2.2.2.2.2.2.2
      capB_matches_model_collar := capB_matches_model_collar
      capSmooth := capSmooth
      capSmooth_eq := capSmooth_eq
      cap_transverse := cap_transverse
      cap_inter_central := cap_inter_central
      caps_alg_trivial_distinct_signed := fun k l j j' hne => by
        obtain ⟨inv, hinv, hnofix, hopp, hfill⟩ := hDistinctPairFill k l j j' hne
        have hTr : ∀ x y : ClosedD2,
            IsManifoldTransverseAt 4 (discCoreMap4D (capSmooth k j).disc)
              (discCoreMap4D (capSmooth l j').disc) x.1 y.1 := fun x y =>
          cap_transverse k l j j' x y fun h => hne (congrArg
            (fun z : Σ m : Q.S.κ, PreparedCapIndex (Q.transverseSurface m) × ClosedD2 =>
              (⟨z.1, z.2.1⟩ : Σ m : Q.S.κ, PreparedCapIndex (Q.transverseSurface m))) h)
        exact ⟨swarmW08_signedDistinct_of_involution Q capSmooth capSmooth_eq hTr inv hinv hnofix hopp,
          swarmW08_signedDistinct_of_involution_sign_eq Q capSmooth capSmooth_eq hTr inv hinv hnofix hopp,
          hfill⟩
      caps_self_trivial_signed := fun k j => by
        obtain ⟨inv, hinv, hnofix, hopp, hfill⟩ := hSelfPairFill k j
        exact ⟨swarmW08_signedSelf_of_involution Q capSmooth capSmooth_eq cap_transverse k j inv hinv hnofix hopp,
          swarmW08_signedSelf_of_involution_sign_eq Q capSmooth capSmooth_eq cap_transverse k j inv hinv hnofix hopp,
          hfill⟩ }
  exact ⟨Qv, rfl, swarmW08_liftEq_of_cleanLift Qv hClean fun _ => rfl⟩

/-- **Specialization of `swarmW08_upgrade_piece_to_v4_canon` to Module 05's
`swarmW05CleanCornerChart` + `swarmW05CliffordModel`**:
cleanliness `hClean` is discharged automatically by `swarmW05CleanCornerChart_clean`! -/
def swarmW08_upgrade_piece_to_v4_canon_of_w05
    (Q : P1APreparedStage3Output_piece η_fill P)
    (hChart : ∀ k, Q.cornerChart k =
      swarmW05CleanCornerChart Q.S (stage4PieceRadius_A3 η_fill) Q.cornerSide k)
    (hb : ∀ k, (swarmW05CliffordModel Q.S (stage4PieceRadius_A3 η_fill) Q.cornerSide k).b_Sigma =
      Q.b_Sigma k)
    (hModel : ∀ k, HEq (swarmW05CliffordModel Q.S (stage4PieceRadius_A3 η_fill) Q.cornerSide k).model
      (Q.transverse_model k))
    (hPunc : ∀ k,
      (swarmW05CliffordModel Q.S (stage4PieceRadius_A3 η_fill) Q.cornerSide k).punctureCap.disc.framing =
      (Q.torusPuncture k).framing)
    (torusPuncture_collar_clear : ∀ k l,
      Disjoint (Set.range (Q.torusPuncture k).framing) (Set.range (Q.S.outerCollar l).collarMap))
    (torusPuncture_foreign_clear : ∀ k l, k ≠ l →
      Disjoint (Set.range (Q.torusPuncture k).framing)
        ((Q.transverseSurface l).body.thickening ∪ Set.range (Q.torusPuncture l).framing))
    (cap_foreign_body_clear : ∀ k l, k ≠ l → ∀ (j : PreparedCapIndex (Q.transverseSurface k)),
      Disjoint (Set.range (preparedCapFraming (Q.transverseSurface k) j))
        (Q.transverseSurface l).body.thickening)
    (cap_puncture_clear : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k)),
      Disjoint (Set.range (preparedCapFraming (Q.transverseSurface k) j))
        (Set.range (Q.torusPuncture l).framing))
    (crossGeneric_v4 : Q.CrossGeneric_v4)
    (body_foreign_whitney_clear : ∀ k l, k ≠ l →
      Disjoint (Q.transverseSurface k).body.thickening (Set.range (Q.S.whitney l).core))
    (body_own_whitney_model : ∀ k,
      Set.range (Q.S.whitney k).core ∩
        ((Q.transverseSurface k).body.thickening ∪ Set.range (Q.torusPuncture k).framing) ⊆
        (Q.cornerChart k).chart.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4))
    (capB_matches_model_collar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      preparedCapFraming (Q.transverseSurface k) (Sum.inr ((0 : Fin 1).cast (Q.genus_one k).symm)) p =
        (Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p))
    (capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j))
    (capSmooth_eq : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      (capSmooth k j).disc.framing = preparedCapFraming (Q.transverseSurface k) j)
    (cap_transverse : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k))
      (j' : PreparedCapIndex (Q.transverseSurface l)) (x y : ClosedD2),
      (⟨k, (j, x)⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠ ⟨l, (j', y)⟩ →
      IsManifoldTransverseAt 4 (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) x.1 y.1)
    (cap_inter_central : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k))
      (j' : PreparedCapIndex (Q.transverseSurface l)) (x y : ClosedD2),
      (⟨k, (j, x)⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠ ⟨l, (j', y)⟩ →
      (capSmooth k j).disc.core x = (capSmooth l j').disc.core y →
      ‖(x : Euc 2)‖ < 1 / 2 ∧ ‖(y : Euc 2)‖ < 1 / 2)
    (hDistinctPairFill : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k))
      (j' : PreparedCapIndex (Q.transverseSurface l)),
      (⟨k, j⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k)) ≠ ⟨l, j'⟩ →
      ∃ inv : {p : ClosedD2 × ClosedD2 |
          preparedCapCore (Q.transverseSurface k) j p.1 =
          preparedCapCore (Q.transverseSurface l) j' p.2} →
        {p : ClosedD2 × ClosedD2 |
          preparedCapCore (Q.transverseSurface k) j p.1 =
          preparedCapCore (Q.transverseSurface l) j' p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p,
          decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth l j').disc) (inv p).1.1.1 (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth l j').disc) p.1.1.1 p.1.2.1))) ∧
        (∀ p : {p : ClosedD2 × ClosedD2 |
            preparedCapCore (Q.transverseSurface k) j p.1 =
            preparedCapCore (Q.transverseSurface l) j' p.2},
          ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
              (preparedCapCore (Q.transverseSurface l) j')
              p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
          Disjoint (Set.range D) Q.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D)))
    (hSelfPairFill : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          preparedCapCore (Q.transverseSurface k) j p.1 =
          preparedCapCore (Q.transverseSurface k) j p.2} →
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          preparedCapCore (Q.transverseSurface k) j p.1 =
          preparedCapCore (Q.transverseSurface k) j p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p,
          decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth k j).disc) (inv p).1.1.1 (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth k j).disc) p.1.1.1 p.1.2.1))) ∧
        (∀ p, ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
              (preparedCapCore (Q.transverseSurface k) j)
              p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
          Disjoint (Set.range D) Q.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D))) :
    {Qv : P1APreparedStage3Output_v4 η_fill P // Qv.Q = Q ∧ SwarmCliffordModelLiftEq Qv} := by
  have hClean : ∀ k, ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
      (Q.cornerChart k).chart.scaledEmbed z ∈ stage3WhitneyObstacle P Q.S.F' →
        z ∈ PlaneA ∪ PlaneB := fun k z hz hObs => by
    rw [hChart k] at hObs
    exact swarmW05CleanCornerChart_clean Q.S (stage4PieceRadius_A3 η_fill) Q.cornerSide k z hz hObs
  have hFields : ∀ k,
      let W₁ := swarmLiftCliffordModel (Q.cornerChart k).chart (Q.cornerChart k).scale_four
        (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P Q.S.F')
        (swarmW08_cleanChart_body_clear (Q.cornerChart k).chart (hClean k))
        (swarmW08_cleanChart_puncture_clear (Q.cornerChart k).chart (hClean k))
      let W₂ := swarmW05CliffordModel Q.S (stage4PieceRadius_A3 η_fill) Q.cornerSide k
      W₁.b_Sigma = W₂.b_Sigma ∧ HEq W₁.model W₂.model ∧
        W₁.punctureCap.disc.framing = W₂.punctureCap.disc.framing := fun k => by
    unfold swarmW05CliffordModel
    have hC : (Q.cornerChart k).chart =
        (swarmW05CleanCornerChart Q.S (stage4PieceRadius_A3 η_fill) Q.cornerSide k).chart :=
      congrArg SmoothTransverseChart.chart (hChart k)
    have hAux : ∀ {C₁ C₂ : SmoothChart4D M K} (_hc : C₁ = C₂)
        (hR₁ : 4 * C₁.scale < C₁.radius) (hR₂ : 4 * C₂.scale < C₂.radius)
        (hK₁ hK₂ : K ⊆ stage3WhitneyObstacle P Q.S.F')
        (hB₁ : Disjoint (C₁.scaledEmbed '' swarmModelStage.toThickened.thickening)
          (stage3WhitneyObstacle P Q.S.F'))
        (hB₂ : Disjoint (C₂.scaledEmbed '' swarmModelStage.toThickened.thickening)
          (stage3WhitneyObstacle P Q.S.F'))
        (hP₁ : Disjoint (C₁.scaledEmbed '' Set.range swarmModelPuncture.framing)
          (stage3WhitneyObstacle P Q.S.F'))
        (hP₂ : Disjoint (C₂.scaledEmbed '' Set.range swarmModelPuncture.framing)
          (stage3WhitneyObstacle P Q.S.F')),
        (swarmLiftCliffordModel C₁ hR₁ hK₁ hB₁ hP₁).b_Sigma =
          (swarmLiftCliffordModel C₂ hR₂ hK₂ hB₂ hP₂).b_Sigma ∧
        HEq (swarmLiftCliffordModel C₁ hR₁ hK₁ hB₁ hP₁).model
          (swarmLiftCliffordModel C₂ hR₂ hK₂ hB₂ hP₂).model ∧
        (swarmLiftCliffordModel C₁ hR₁ hK₁ hB₁ hP₁).punctureCap.disc.framing =
          (swarmLiftCliffordModel C₂ hR₂ hK₂ hB₂ hP₂).punctureCap.disc.framing := by
      intro C₁ C₂ hc hR₁ hR₂ hK₁ hK₂ hB₁ hB₂ hP₁ hP₂
      subst hc
      exact ⟨rfl, HEq.rfl, rfl⟩
    exact hAux hC _ _ _ _ _ _ _ _
  have hb' : ∀ k,
      (swarmLiftCliffordModel (Q.cornerChart k).chart (Q.cornerChart k).scale_four
        (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P Q.S.F')
        (swarmW08_cleanChart_body_clear (Q.cornerChart k).chart (hClean k))
        (swarmW08_cleanChart_puncture_clear (Q.cornerChart k).chart (hClean k))).b_Sigma =
      Q.b_Sigma k := fun k => (hFields k).1.trans (hb k)
  have hModel' : ∀ k, HEq
      (swarmLiftCliffordModel (Q.cornerChart k).chart (Q.cornerChart k).scale_four
        (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P Q.S.F')
        (swarmW08_cleanChart_body_clear (Q.cornerChart k).chart (hClean k))
        (swarmW08_cleanChart_puncture_clear (Q.cornerChart k).chart (hClean k))).model
      (Q.transverse_model k) := fun k => (hFields k).2.1.trans (hModel k)
  have hPunc' : ∀ k,
      (swarmLiftCliffordModel (Q.cornerChart k).chart (Q.cornerChart k).scale_four
        (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P Q.S.F')
        (swarmW08_cleanChart_body_clear (Q.cornerChart k).chart (hClean k))
        (swarmW08_cleanChart_puncture_clear (Q.cornerChart k).chart (hClean k))).punctureCap.disc.framing =
      (Q.torusPuncture k).framing := fun k => (hFields k).2.2.trans (hPunc k)
  exact swarmW08_upgrade_piece_to_v4_canon Q hClean hb' hModel' hPunc'
    torusPuncture_collar_clear torusPuncture_foreign_clear
    cap_foreign_body_clear cap_puncture_clear crossGeneric_v4
    body_foreign_whitney_clear body_own_whitney_model capB_matches_model_collar
    capSmooth capSmooth_eq cap_transverse cap_inter_central hDistinctPairFill hSelfPairFill

/-- **Unconditional Empty-Index v4 + `SwarmCliffordModelLiftEq` Upgrade (Non-Vacuity Witness)**:
For ANY `Q : P1APreparedStage3Output_piece η_fill P` with `IsEmpty Q.S.κ`, upgrades `Q`
unconditionally to `(Qv : P1APreparedStage3Output_v4 η_fill P) × SwarmCliffordModelLiftEq Qv`
matching Frontier #3's `swarm_v4_torus_empty_index`! -/
def swarmW08_upgrade_piece_to_v4_canon_of_empty
    (Q : P1APreparedStage3Output_piece η_fill P) (hEmpty : IsEmpty Q.S.κ) :
    {Qv : P1APreparedStage3Output_v4 η_fill P // Qv.Q = Q ∧ SwarmCliffordModelLiftEq Qv} :=
  swarmW08_upgrade_piece_to_v4_canon Q
    (fun k => hEmpty.elim k) (fun k => hEmpty.elim k) (fun k => hEmpty.elim k) (fun k => hEmpty.elim k)
    (fun k => hEmpty.elim k) (fun k => hEmpty.elim k) (fun k => hEmpty.elim k) (fun k => hEmpty.elim k)
    ⟨fun k => hEmpty.elim k, fun k => hEmpty.elim k⟩
    (fun k => hEmpty.elim k) (fun k => hEmpty.elim k) (fun k => hEmpty.elim k)
    (fun k => hEmpty.elim k) (fun k => hEmpty.elim k) (fun k => hEmpty.elim k)
    (fun k => hEmpty.elim k) (fun k => hEmpty.elim k) (fun k => hEmpty.elim k)

end MasterV4Upgrade

#print axioms swarmW08_exists_oppositeSign_involution
#print axioms swarmW08_boolSign_eq_manifoldTransverseSign4D
#print axioms swarmW08_controlledWhitneyPairing_of_cap
#print axioms swarmW08_signedDistinct_of_involution
#print axioms swarmW08_signedDistinct_of_involution_sign_eq
#print axioms swarmW08_signedDistinct_of_sum_zero
#print axioms swarmW08_signedSelf_of_involution
#print axioms swarmW08_signedSelf_of_involution_sign_eq
#print axioms swarmW08_signedSelf_of_sum_zero
#print axioms swarmW08_stage4PieceRadius_le_chain3_outer
#print axioms swarmW08_whitneySegLoop_small_and_avoid_Oext
#print axioms swarmW08_exists_whitneySegLoop_fill_avoid_Oext
#print axioms swarmW08_disjoint_bodyObstacle_v4_iff
#print axioms swarmW08_fillingDisc_of_segHomotopy
#print axioms swarmW08_locallyFinite_fillingDiscs_of_anchors
#print axioms swarmW08_exists_cleanCharts_avoid_fillingDiscs
#print axioms swarmW08_cap_inter_open
#print axioms EmbeddedCappedSurface4D.swarmW08ReparamCaps
#print axioms EmbeddedCappedSurface4D.swarmW08ReparamCaps_carrier
#print axioms swarmW08_crossGeneric_v4_of_fields
#print axioms swarmW08_upgrade_piece_to_v4_canon
#print axioms swarmW08_upgrade_piece_to_v4_canon_of_w05
#print axioms swarmW08_upgrade_piece_to_v4_canon_of_empty

end Poincare4DModern.Core
