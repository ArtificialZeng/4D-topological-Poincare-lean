import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3_05A_DodgeAndTolerances4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #68 — Swarm V5 Final M3 Part 5: Clause-6 Cancellation & Full 30-Field Closer

Closes fields #29 (`distinct_pair_fill`) and #30 (`self_pair_fill`) of `SwarmV5TubedCapsPackage m2.S3'`
via a clean disjoint `PairTag` partition (`uu`, `su h`, `us h'`, `ss h₁ h₂`):
- **`uu`**: verbatim from `fb.U.{distinct,self}_pair_fill` (since `ψ = id` near `swarmV5FinalUSegSet`
  and all excised caps stay strictly outside `swarmV5FinalUSegSet`),
- **`su h`**: transported from `rep.sym_pair_fill_U_repaired` via constant-pushoff stability +
  `setup.fill_SU` (`04A` punctured-sphere + 2D segment-dodging upgrade),
- **`us h'`**: obtained from `su` by symmetry (`Prod.swap` + `manifoldTransverseSign4D_swap` +
  `04A.swarmV5FinalM3_swap_whitneySegLoop_disc`),
- **`ss h₁ h₂`**: transported from `rep.sym_pair_fill_sym_repaired` (uniformly covering `m₁ ≠ m₂`,
  `m₁ = m₂` with distinct pushoffs `v₁ ≠ v₂`, and same inner cap `h₁ = h₂` off-diagonal) +
  `setup.fill_SS`.

Exports flagship theorems:
1. `swarmV5FinalM3_exists_of_repairedFill`: constructs literal `SwarmV5TubedCapsPackage m2.S3'`
   (all 30/30 fields!) from `(fb, pre, m2, rep : SwarmV5FinalM2SymFillRepaired fb pre m2)`.
2. `swarmV5FinalM3_m4_p1aWhitneyCompletionHyp_v5_canon_of_M2_repaired`: constructs literal
   `P1AWhitneyCompletionHyp_v5_canon` modulo only `SwarmV5FinalM2RepairedHyp`.

All results depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section PartitionHelpers

/-- Glue fixed-point-free, sign-reversing, property-preserving involutions across fibers of `tag`. -/
lemma swarmV5FinalM3_partition_involution
    {S α : Type*} (tag : S → α) (sgn : S → Bool) (P : S → S → Prop)
    (hfib : ∀ a : α, ∃ inv : {p : S // tag p = a} → {p : S // tag p = a},
      Function.Involutive inv ∧ (∀ q, inv q ≠ q) ∧
      (∀ q, sgn (inv q).1 = !(sgn q.1)) ∧ (∀ q, P q.1 (inv q).1)) :
    ∃ inv : S → S, Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, sgn (inv p) = !(sgn p)) ∧ (∀ p, P p (inv p)) := by
  classical
  choose invA hI hF hS hP using hfib
  refine ⟨fun p => (invA (tag p) ⟨p, rfl⟩).1, ?_, ?_, fun p => hS (tag p) ⟨p, rfl⟩,
    fun p => hP (tag p) ⟨p, rfl⟩⟩
  · intro p
    let q := invA (tag p) ⟨p, rfl⟩
    have hinv_eq : ∀ (a b : α) (hab : a = b) (x : {s : S // tag s = a}),
        (invA a x).1 = (invA b ⟨x.1, x.2.trans hab⟩).1 := by
      rintro a _ rfl x; rfl
    change (invA (tag q.1) ⟨q.1, rfl⟩).1 = p
    rw [hinv_eq (tag q.1) (tag p) q.2 ⟨q.1, rfl⟩]
    exact congrArg Subtype.val (hI (tag p) ⟨p, rfl⟩)
  · intro p hp
    exact hF (tag p) ⟨p, rfl⟩ (Subtype.ext hp)

/-- Transport a fixed-point-free, sign-reversing, property-preserving involution along `e : A ≃ B`. -/
lemma swarmV5FinalM3_equiv_involution
    {A B : Type*} (e : A ≃ B) (invB : B → B)
    (hI : Function.Involutive invB) (hF : ∀ b, invB b ≠ b)
    (sgnA : A → Bool) (P : A → A → Prop)
    (hS : ∀ b, sgnA (e.symm (invB b)) = !(sgnA (e.symm b)))
    (hP : ∀ b, P (e.symm b) (e.symm (invB b))) :
    ∃ invA : A → A, Function.Involutive invA ∧ (∀ a, invA a ≠ a) ∧
      (∀ a, sgnA (invA a) = !(sgnA a)) ∧ (∀ a, P a (invA a)) :=
  ⟨fun a => e.symm (invB (e a)),
   fun a => by simp [hI (e a)],
   fun a ha => hF (e a) (e.symm.injective (ha.trans (e.symm_apply_apply a).symm)),
   fun a => by simpa [e.symm_apply_apply] using hS (e a),
   fun a => by simpa [e.symm_apply_apply] using hP (e a)⟩

end PartitionHelpers

section Clause6Closer

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- Exhaustive disjoint intersection-pair tag between caps `(k, b)` and `(l, b')`. -/
inductive SwarmV5FinalM3PairTag
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (k l : fb.B.S3.S.κ) (b b' : Bool) where
  | uu : SwarmV5FinalM3PairTag m2 k l b b'
  | su : swarmV5FinalM3HitsOnU m2 k b → SwarmV5FinalM3PairTag m2 k l b b'
  | us : swarmV5FinalM3HitsOnU m2 l b' → SwarmV5FinalM3PairTag m2 k l b b'
  | ss : swarmV5FinalM3HitsOnU m2 k b → swarmV5FinalM3HitsOnU m2 l b' → SwarmV5FinalM3PairTag m2 k l b b'

abbrev SwarmV5FinalM3PairSet
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {rep : SwarmV5FinalM2SymFillRepaired fb pre m2}
    (S : SwarmV5FinalM3Clause6Setup fb pre m2 rep)
    (k l : fb.B.S3.S.κ) (b b' : Bool) : Set (ClosedD2 × ClosedD2) :=
  {p | (k, b, p.1) ≠ (l, b', p.2) ∧ (S.caps k b).D_cap.core p.1 = (S.caps l b').D_cap.core p.2}

abbrev swarmV5FinalM3CapIsOuter
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {rep : SwarmV5FinalM2SymFillRepaired fb pre m2}
    (S : SwarmV5FinalM3Clause6Setup fb pre m2 rep)
    (k : fb.B.S3.S.κ) (b : Bool) (x : ClosedD2) : Prop :=
  ∀ h : swarmV5FinalM3HitsOnU m2 k b, (S.caps k b).ρ_exc h ≤ ‖x.1 - (S.ψ k b).symm h.1.2.1.1‖

abbrev swarmV5FinalM3CapIsInner
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {rep : SwarmV5FinalM2SymFillRepaired fb pre m2}
    (S : SwarmV5FinalM3Clause6Setup fb pre m2 rep)
    (k : fb.B.S3.S.κ) (b : Bool) (h : swarmV5FinalM3HitsOnU m2 k b) (x : ClosedD2) : Prop :=
  ‖x.1 - (S.ψ k b).symm h.1.2.1.1‖ < 1 / 2 * (S.caps k b).ρ_exc h

lemma swarmV5FinalM3_capIsInner_uniq
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {rep : SwarmV5FinalM2SymFillRepaired fb pre m2}
    (S : SwarmV5FinalM3Clause6Setup fb pre m2 rep)
    {k : fb.B.S3.S.κ} {b : Bool} {h₁ h₂ : swarmV5FinalM3HitsOnU m2 k b} {x : ClosedD2}
    (h1 : swarmV5FinalM3CapIsInner S k b h₁ x) (h2 : swarmV5FinalM3CapIsInner S k b h₂ x) : h₁ = h₂ := by
  by_contra hne
  exact Set.disjoint_left.mp ((S.caps k b).pw hne)
    (Metric.mem_closedBall.mpr (by
      change dist x.1 ((S.ψ k b).symm h₁.1.2.1.1) ≤ (S.caps k b).ρ_exc h₁
      rw [dist_eq_norm]; linarith [show ‖x.1 - (S.ψ k b).symm h₁.1.2.1.1‖ < 1 / 2 * (S.caps k b).ρ_exc h₁ from h1, (S.caps k b).ρ_pos h₁]))
    (Metric.mem_closedBall.mpr (by
      change dist x.1 ((S.ψ k b).symm h₂.1.2.1.1) ≤ (S.caps k b).ρ_exc h₂
      rw [dist_eq_norm]; linarith [show ‖x.1 - (S.ψ k b).symm h₂.1.2.1.1‖ < 1 / 2 * (S.caps k b).ρ_exc h₂ from h2, (S.caps k b).ρ_pos h₂]))

lemma swarmV5FinalM3_capIsInner_not_outer
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {rep : SwarmV5FinalM2SymFillRepaired fb pre m2}
    (S : SwarmV5FinalM3Clause6Setup fb pre m2 rep)
    {k : fb.B.S3.S.κ} {b : Bool} {h : swarmV5FinalM3HitsOnU m2 k b} {x : ClosedD2}
    (hin : swarmV5FinalM3CapIsInner S k b h x) (hout : swarmV5FinalM3CapIsOuter S k b x) : False :=
  by linarith [hin, hout h, (S.caps k b).ρ_pos h]

private lemma swarmV5FinalM3_exists_inner_of_not_outer_left
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {rep : SwarmV5FinalM2SymFillRepaired fb pre m2}
    (S : SwarmV5FinalM3Clause6Setup fb pre m2 rep)
    {k l : fb.B.S3.S.κ} {b b' : Bool} (p : SwarmV5FinalM3PairSet S k l b b')
    (hx : ¬ swarmV5FinalM3CapIsOuter S k b p.1.1) :
    ∃ h, swarmV5FinalM3CapIsInner S k b h p.1.1 := by
  dsimp only [swarmV5FinalM3CapIsOuter] at hx; push Not at hx; obtain ⟨h, hh⟩ := hx
  by_contra hni; push Not at hni
  exact swarmV5FinalM3_no_tube_inter S.caps p.2.1 h (hni h) hh p.2.2

private lemma swarmV5FinalM3_exists_inner_of_not_outer_right
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {rep : SwarmV5FinalM2SymFillRepaired fb pre m2}
    (S : SwarmV5FinalM3Clause6Setup fb pre m2 rep)
    {k l : fb.B.S3.S.κ} {b b' : Bool} (p : SwarmV5FinalM3PairSet S k l b b')
    (hy : ¬ swarmV5FinalM3CapIsOuter S l b' p.1.2) :
    ∃ h', swarmV5FinalM3CapIsInner S l b' h' p.1.2 := by
  dsimp only [swarmV5FinalM3CapIsOuter] at hy; push Not at hy; obtain ⟨h', hh'⟩ := hy
  by_contra hni; push Not at hni
  exact swarmV5FinalM3_no_tube_inter S.caps p.2.1.symm h' (hni h') hh' p.2.2.symm

open Classical in
def swarmV5FinalM3PairTagOf
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {rep : SwarmV5FinalM2SymFillRepaired fb pre m2}
    (S : SwarmV5FinalM3Clause6Setup fb pre m2 rep)
    (k l : fb.B.S3.S.κ) (b b' : Bool) (p : SwarmV5FinalM3PairSet S k l b b') :
    SwarmV5FinalM3PairTag m2 k l b b' :=
  if h1 : swarmV5FinalM3CapIsOuter S k b p.1.1 then
    if h2 : swarmV5FinalM3CapIsOuter S l b' p.1.2 then .uu
    else .us (swarmV5FinalM3_exists_inner_of_not_outer_right S p h2).choose
  else
    if h2 : swarmV5FinalM3CapIsOuter S l b' p.1.2 then
      .su (swarmV5FinalM3_exists_inner_of_not_outer_left S p h1).choose
    else
      .ss (swarmV5FinalM3_exists_inner_of_not_outer_left S p h1).choose
          (swarmV5FinalM3_exists_inner_of_not_outer_right S p h2).choose

lemma swarmV5FinalM3_pairTagOf_eq_uu
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {rep : SwarmV5FinalM2SymFillRepaired fb pre m2}
    (S : SwarmV5FinalM3Clause6Setup fb pre m2 rep)
    {k l : fb.B.S3.S.κ} {b b' : Bool} (p : SwarmV5FinalM3PairSet S k l b b') :
    swarmV5FinalM3PairTagOf S k l b b' p = .uu ↔
      swarmV5FinalM3CapIsOuter S k b p.1.1 ∧ swarmV5FinalM3CapIsOuter S l b' p.1.2 := by
  unfold swarmV5FinalM3PairTagOf; split_ifs with h1 h2 h3
  · exact ⟨fun _ => ⟨h1, h2⟩, fun _ => rfl⟩
  · exact ⟨fun hc => (by cases hc), fun ⟨_, ho⟩ => h2 ho⟩
  · exact ⟨fun hc => (by cases hc), fun ⟨ho, _⟩ => h1 ho⟩
  · exact ⟨fun hc => (by cases hc), fun ⟨ho, _⟩ => h1 ho⟩

lemma swarmV5FinalM3_pairTagOf_eq_su
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {rep : SwarmV5FinalM2SymFillRepaired fb pre m2}
    (S : SwarmV5FinalM3Clause6Setup fb pre m2 rep)
    {k l : fb.B.S3.S.κ} {b b' : Bool} (p : SwarmV5FinalM3PairSet S k l b b')
    (h : swarmV5FinalM3HitsOnU m2 k b) :
    swarmV5FinalM3PairTagOf S k l b b' p = .su h ↔
      swarmV5FinalM3CapIsInner S k b h p.1.1 ∧ swarmV5FinalM3CapIsOuter S l b' p.1.2 := by
  unfold swarmV5FinalM3PairTagOf; split_ifs with h1 h2 h3
  · exact ⟨fun hc => (by cases hc), fun ⟨hi, _⟩ => swarmV5FinalM3_capIsInner_not_outer S hi h1⟩
  · exact ⟨fun hc => (by cases hc), fun ⟨hi, _⟩ => swarmV5FinalM3_capIsInner_not_outer S hi h1⟩
  · constructor
    · rintro ⟨⟩; exact ⟨(swarmV5FinalM3_exists_inner_of_not_outer_left S p h1).choose_spec, h3⟩
    · rintro ⟨hi, _⟩; congr 1
      exact swarmV5FinalM3_capIsInner_uniq S
        (swarmV5FinalM3_exists_inner_of_not_outer_left S p h1).choose_spec hi
  · exact ⟨fun hc => (by cases hc), fun ⟨_, ho⟩ => h3 ho⟩

lemma swarmV5FinalM3_pairTagOf_eq_us
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {rep : SwarmV5FinalM2SymFillRepaired fb pre m2}
    (S : SwarmV5FinalM3Clause6Setup fb pre m2 rep)
    {k l : fb.B.S3.S.κ} {b b' : Bool} (p : SwarmV5FinalM3PairSet S k l b b')
    (h' : swarmV5FinalM3HitsOnU m2 l b') :
    swarmV5FinalM3PairTagOf S k l b b' p = .us h' ↔
      swarmV5FinalM3CapIsOuter S k b p.1.1 ∧ swarmV5FinalM3CapIsInner S l b' h' p.1.2 := by
  unfold swarmV5FinalM3PairTagOf; split_ifs with h1 h2 h3
  · exact ⟨fun hc => (by cases hc), fun ⟨_, hi⟩ => swarmV5FinalM3_capIsInner_not_outer S hi h2⟩
  · constructor
    · rintro ⟨⟩; exact ⟨h1, (swarmV5FinalM3_exists_inner_of_not_outer_right S p h2).choose_spec⟩
    · rintro ⟨_, hi⟩; congr 1
      exact swarmV5FinalM3_capIsInner_uniq S
        (swarmV5FinalM3_exists_inner_of_not_outer_right S p h2).choose_spec hi
  · exact ⟨fun hc => (by cases hc), fun ⟨ho, _⟩ => h1 ho⟩
  · exact ⟨fun hc => (by cases hc), fun ⟨ho, _⟩ => h1 ho⟩

lemma swarmV5FinalM3_pairTagOf_eq_ss
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {rep : SwarmV5FinalM2SymFillRepaired fb pre m2}
    (S : SwarmV5FinalM3Clause6Setup fb pre m2 rep)
    {k l : fb.B.S3.S.κ} {b b' : Bool} (p : SwarmV5FinalM3PairSet S k l b b')
    (h : swarmV5FinalM3HitsOnU m2 k b) (h' : swarmV5FinalM3HitsOnU m2 l b') :
    swarmV5FinalM3PairTagOf S k l b b' p = .ss h h' ↔
      swarmV5FinalM3CapIsInner S k b h p.1.1 ∧ swarmV5FinalM3CapIsInner S l b' h' p.1.2 := by
  unfold swarmV5FinalM3PairTagOf; split_ifs with h1 h2 h3
  · exact ⟨fun hc => (by cases hc), fun ⟨hi, _⟩ => swarmV5FinalM3_capIsInner_not_outer S hi h1⟩
  · exact ⟨fun hc => (by cases hc), fun ⟨hi, _⟩ => swarmV5FinalM3_capIsInner_not_outer S hi h1⟩
  · exact ⟨fun hc => (by cases hc), fun ⟨_, hi⟩ => swarmV5FinalM3_capIsInner_not_outer S hi h3⟩
  · constructor
    · rintro ⟨⟩
      exact ⟨(swarmV5FinalM3_exists_inner_of_not_outer_left S p h1).choose_spec,
             (swarmV5FinalM3_exists_inner_of_not_outer_right S p h3).choose_spec⟩
    · rintro ⟨hi1, hi2⟩; congr 1
      · exact swarmV5FinalM3_capIsInner_uniq S
          (swarmV5FinalM3_exists_inner_of_not_outer_left S p h1).choose_spec hi1
      · exact swarmV5FinalM3_capIsInner_uniq S
          (swarmV5FinalM3_exists_inner_of_not_outer_right S p h3).choose_spec hi2

/-- Shorthand for the Clause-6 filling-disc existence predicate on `(p, q)` in `PairSet`. -/
def SwarmV5FinalM3PairFillProp
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {rep : SwarmV5FinalM2SymFillRepaired fb pre m2}
    (S : SwarmV5FinalM3Clause6Setup fb pre m2 rep)
    (k l : fb.B.S3.S.κ) (b b' : Bool) (p q : SwarmV5FinalM3PairSet S k l b b') : Prop :=
  ∃ D : C(ClosedD2, M),
    (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
      whitneySegLoop (S.caps k b).D_cap.core (S.caps l b').D_cap.core
        p.1.1 q.1.1 p.1.2 q.1.2 p.2.2 q.2.2 z) ∧
    Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
    HasControlDiameter r η_fill (Set.range D)

def swarmV5FinalM3PairSgn
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {rep : SwarmV5FinalM2SymFillRepaired fb pre m2}
    (S : SwarmV5FinalM3Clause6Setup fb pre m2 rep)
    (k l : fb.B.S3.S.κ) (b b' : Bool) (p : SwarmV5FinalM3PairSet S k l b b') : Bool :=
  decide (0 < manifoldTransverseSign4D P.orient
    (discCoreMap4D (S.caps k b).D_cap) (discCoreMap4D (S.caps l b').D_cap) p.1.1.1 p.1.2.1)

/-- Helper: on `z ∈ swarmV5FinalUSegSet`, `D_cap` agrees with `U` verbatim (and `=ᶠ` on `discCoreMap4D` if `‖z‖ < 1`). -/
lemma swarmV5FinalM3_cap_eq_U_on_segSet
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {rep : SwarmV5FinalM2SymFillRepaired fb pre m2}
    (S : SwarmV5FinalM3Clause6Setup fb pre m2 rep)
    (k : fb.B.S3.S.κ) (b : Bool) (z : ClosedD2) (hz : z ∈ swarmV5FinalUSegSet fb k b) :
    (∀ h : swarmV5FinalM3HitsOnU m2 k b,
      (S.caps k b).ρ_exc h < ‖z.1 - (S.ψ k b).symm h.1.2.1.1‖) ∧
    (S.caps k b).D_cap.core z = swarmV5FinalUCore fb k b z := by
  have hfix := S.ψ_fix_USeg_ev k b z hz
  have hstr : ∀ h : swarmV5FinalM3HitsOnU m2 k b,
      (S.caps k b).ρ_exc h < ‖z.1 - (S.ψ k b).symm h.1.2.1.1‖ := fun h => by
    have hge := S.sd.UU_avoid_cap k b h z hz
    rw [hfix.2.2] at hge
    exact lt_of_lt_of_le ((S.caps k b).ρ_lt_max h) hge
  refine ⟨hstr, ?_⟩
  rw [(S.caps k b).core_outer z fun h => (hstr h).le]
  congr 1; exact Subtype.ext hfix.2.1

/-- Type-SU fiber involution & upgraded filling discs (uniform across distinct AND self cap pairs!). -/
lemma swarmV5FinalM3_fiber_su
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {rep : SwarmV5FinalM2SymFillRepaired fb pre m2}
    (S : SwarmV5FinalM3Clause6Setup fb pre m2 rep)
    (k l : fb.B.S3.S.κ) (b b' : Bool) (h : swarmV5FinalM3HitsOnU m2 k b) :
    ∃ inv : {p : SwarmV5FinalM3PairSet S k l b b' // swarmV5FinalM3PairTagOf S k l b b' p = .su h} →
            {p : SwarmV5FinalM3PairSet S k l b b' // swarmV5FinalM3PairTagOf S k l b b' p = .su h},
      Function.Involutive inv ∧ (∀ q, inv q ≠ q) ∧
      (∀ q, swarmV5FinalM3PairSgn S k l b b' (inv q).1 = !(swarmV5FinalM3PairSgn S k l b b' q.1)) ∧
      (∀ q, SwarmV5FinalM3PairFillProp S k l b b' q.1 (inv q).1) := by
  let m := h.1.1
  let hW := swarmV5FinalM3HitUToW' h
  let u₀ := S.plan.u_g m hW
  let v := S.plan.vOff m hW
  let fl := (S.caps k b).flip_b h
  let c := (S.caps k b).c_cap h
  let ctr := (S.ψ k b).symm h.1.2.1.1
  let mapS : Euc 2 → SphereS2 := fun z => swarmW12SphereFlipHomeo u₀ fl (swarmW10StereoAtInv u₀ (c • (z - ctr)))
  obtain ⟨eUS, he_d, he_s⟩ := S.sd.stab_US m l b' v
    (lt_of_lt_of_le (S.plan.vOff_lt m hW) (min_le_left _ _))
  -- Build equivalence `F ≃ SUSet m2 m l b'`.
  let toB : {p : SwarmV5FinalM3PairSet S k l b b' // swarmV5FinalM3PairTagOf S k l b b' p = .su h} →
      swarmV5FinalM3SUSet m2 m l b' := fun q => by
    have ht := (swarmV5FinalM3_pairTagOf_eq_su S q.1 h).mp q.2
    let y_u : ClosedD2 := ⟨S.ψ l b' q.1.1.2.1, S.sd.toCapDodge.maps_closedD2 l b' q.1.1.2⟩
    have hEq : swarmV5FinalUCore fb l b' y_u = (m2.sym m).sphere.parallelPushoff v (mapS q.1.1.1.1) := by
      have := q.1.2.2.symm
      rw [(S.caps k b).core_inner h q.1.1.1 ht.1.le, (S.caps l b').core_outer q.1.1.2 ht.2] at this
      exact this
    let r0 := eUS.symm ⟨(y_u, mapS q.1.1.1.1), hEq⟩
    exact ⟨(r0.1.2, r0.1.1), r0.2.symm⟩
  let ofB_pt : swarmV5FinalM3SUSet m2 m l b' → ClosedD2 × ClosedD2 := fun p =>
    let q0 := (eUS ⟨(p.1.2, p.1.1), p.2.symm⟩).1
    let off := swarmV5FinalM3InnerCapInv u₀ fl c q0.2
    have hst := swarmV5FinalM3_inner_hit_strict_lt S.sd S.caps h
      (S.sd.poleSep_US m l b' p.1.2 p.1.1 p.2.symm)
      (lt_of_lt_of_le (he_d ⟨(p.1.2, p.1.1), p.2.symm⟩).2 (S.sd.δ_US_le_sep m l b'))
    (⟨ctr + off, mem_closedBall_zero_iff.mpr (by linarith [hst.2.2])⟩, q0.1)
  have hofB_props : ∀ p : swarmV5FinalM3SUSet m2 m l b',
      let xy := ofB_pt p
      let q0 := (eUS ⟨(p.1.2, p.1.1), p.2.symm⟩).1
      swarmV5FinalM3CapIsInner S k b h xy.1 ∧
      mapS xy.1.1 = q0.2 ∧
      dist xy.2 p.1.2 < S.sd.δ_US m l b' ∧
      dist q0.2 p.1.1 < S.sd.δ_US m l b' ∧
      ‖xy.2.1‖ < 1 / 2 ∧
      (∀ h', (S.caps l b').ρ_exc h' < ‖xy.2.1 - (S.ψ l b').symm h'.1.2.1.1‖) ∧
      (S.ψ l b' =ᶠ[𝓝 xy.2.1] id ∧ S.ψ l b' xy.2.1 = xy.2.1 ∧ (S.ψ l b').symm xy.2.1 = xy.2.1) ∧
      (k, b, xy.1) ≠ (l, b', xy.2) ∧
      (S.caps k b).D_cap.core xy.1 = (S.caps l b').D_cap.core xy.2 := fun p => by
    dsimp only [ofB_pt]
    set q0 := (eUS ⟨(p.1.2, p.1.1), p.2.symm⟩).1
    have hq0_eq : swarmV5FinalUCore fb l b' q0.1 = (m2.sym m).sphere.parallelPushoff v q0.2 :=
      (eUS ⟨(p.1.2, p.1.1), p.2.symm⟩).2
    have hd1 : dist q0.1 p.1.2 < S.sd.δ_US m l b' := (he_d ⟨(p.1.2, p.1.1), p.2.symm⟩).1
    have hd2 : dist q0.2 p.1.1 < S.sd.δ_US m l b' := (he_d ⟨(p.1.2, p.1.1), p.2.symm⟩).2
    have hst := swarmV5FinalM3_inner_hit_strict_lt S.sd S.caps h
      (S.sd.poleSep_US m l b' p.1.2 p.1.1 p.2.symm)
      (lt_of_lt_of_le hd2 (S.sd.δ_US_le_sep m l b'))
    have hx_cl : ctr + swarmV5FinalM3InnerCapInv u₀ fl c q0.2 ∈ ClosedD2 :=
      mem_closedBall_zero_iff.mpr (by linarith [hst.2.2])
    have hin : swarmV5FinalM3CapIsInner S k b h ⟨ctr + swarmV5FinalM3InnerCapInv u₀ fl c q0.2, hx_cl⟩ := by
      change ‖ctr + swarmV5FinalM3InnerCapInv u₀ fl c q0.2 - ctr‖ < 1 / 2 * (S.caps k b).ρ_exc h
      rw [add_sub_cancel_left]; exact hst.2.1
    have hmap : mapS (ctr + swarmV5FinalM3InnerCapInv u₀ fl c q0.2) = q0.2 := by
      dsimp only [mapS]; rw [add_sub_cancel_left]
      exact swarmV5FinalM3_innerCap_right_inv u₀ fl ((S.caps k b).c_pos h)
        (dist_pos.mp (lt_of_lt_of_le (by linarith [S.sd.poleSep_pos m]) hst.1))
    have hfix := S.ψ_fix_SU_ev m l b' p q0.1 hd1
    obtain ⟨hhalf, hcap⟩ := S.sd.US_avoid_cap m l b' p.1.2 q0.1 p.1.1 p.2.symm hd1
    have hstr : ∀ h', (S.caps l b').ρ_exc h' < ‖q0.1.1 - (S.ψ l b').symm h'.1.2.1.1‖ := fun h' => by
      have hg := hcap h'; rw [hfix.2.2] at hg; exact lt_of_lt_of_le ((S.caps l b').ρ_lt_max h') hg
    have hne : (k, b, (⟨ctr + swarmV5FinalM3InnerCapInv u₀ fl c q0.2, hx_cl⟩ : ClosedD2)) ≠ (l, b', q0.1) := fun he => by
      have hne_aux : ∀ {k₁ l₁ : fb.B.S3.S.κ} {b₁ b₂ : Bool} {x₁ x₂ : ClosedD2}
          (h1 : swarmV5FinalM3HitsOnU m2 k₁ b₁),
          swarmV5FinalM3CapIsInner S k₁ b₁ h1 x₁ → swarmV5FinalM3CapIsOuter S l₁ b₂ x₂ →
          (k₁, b₁, x₁) ≠ (l₁, b₂, x₂) := by
        intro k₁ l₁ b₁ b₂ x₁ x₂ h1 hi ho h3
        obtain ⟨rfl, hb3⟩ := Prod.mk.inj h3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb3
        exact swarmV5FinalM3_capIsInner_not_outer S hi ho
      exact hne_aux h hin (fun h' => (hstr h').le) he
    have hcore : (S.caps k b).D_cap.core ⟨ctr + swarmV5FinalM3InnerCapInv u₀ fl c q0.2, hx_cl⟩ =
        (S.caps l b').D_cap.core q0.1 := by
      rw [(S.caps k b).core_inner h _ hin.le, (S.caps l b').core_outer q0.1 fun h' => (hstr h').le]
      change (m2.sym m).sphere.parallelPushoff v (mapS _) = _
      rw [hmap, ← hq0_eq]; congr 1; exact Subtype.ext hfix.2.1.symm
    exact ⟨hin, hmap, hd1, hd2, hhalf, hstr, hfix, hne, hcore⟩
  let ofB : swarmV5FinalM3SUSet m2 m l b' →
      {p : SwarmV5FinalM3PairSet S k l b b' // swarmV5FinalM3PairTagOf S k l b b' p = .su h} := fun p =>
    ⟨⟨ofB_pt p, (hofB_props p).2.2.2.2.2.2.2.1, (hofB_props p).2.2.2.2.2.2.2.2⟩,
     (swarmV5FinalM3_pairTagOf_eq_su S _ h).mpr ⟨(hofB_props p).1, fun h' => ((hofB_props p).2.2.2.2.2.1 h').le⟩⟩
  let e : {p : SwarmV5FinalM3PairSet S k l b b' // swarmV5FinalM3PairTagOf S k l b b' p = .su h} ≃
      swarmV5FinalM3SUSet m2 m l b' :=
    { toFun := toB, invFun := ofB
      left_inv := fun q => by
        have ht := (swarmV5FinalM3_pairTagOf_eq_su S q.1 h).mp q.2
        let y_u : ClosedD2 := ⟨S.ψ l b' q.1.1.2.1, S.sd.toCapDodge.maps_closedD2 l b' q.1.1.2⟩
        have hEq : swarmV5FinalUCore fb l b' y_u = (m2.sym m).sphere.parallelPushoff v (mapS q.1.1.1.1) := by
          have := q.1.2.2.symm
          rw [(S.caps k b).core_inner h q.1.1.1 ht.1.le, (S.caps l b').core_outer q.1.1.2 ht.2] at this
          exact this
        let r0 := eUS.symm ⟨(y_u, mapS q.1.1.1.1), hEq⟩
        have her : (eUS r0).1 = (y_u, mapS q.1.1.1.1) := congrArg Subtype.val (eUS.apply_symm_apply _)
        have hdy : dist y_u r0.1.1 < S.sd.δ_US m l b' := by have := (he_d r0).1; rwa [her] at this
        have hy_eq : y_u = q.1.1.2 := Subtype.ext (by
          have hf := (S.ψ_fix_SU_ev m l b' ⟨(r0.1.2, r0.1.1), r0.2.symm⟩ y_u hdy).2.2
          rw [show (S.ψ l b').symm y_u.1 = q.1.1.2.1 from (S.ψ l b').symm_apply_apply _] at hf
          exact hf.symm)
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · apply Subtype.ext; change ctr + swarmV5FinalM3InnerCapInv u₀ fl c (eUS r0).1.2 = q.1.1.1.1
          rw [her]; dsimp only [mapS]
          rw [swarmV5FinalM3_innerCap_left_inv u₀ fl ((S.caps k b).c_pos h)]; abel
        · change (eUS r0).1.1 = q.1.1.2; rw [her]; exact hy_eq
      right_inv := fun p => by
        obtain ⟨_, hmap, _, _, _, _, hfix, _, _⟩ := hofB_props p
        apply Subtype.ext
        have hpair : ((⟨S.ψ l b' (ofB_pt p).2.1, S.sd.toCapDodge.maps_closedD2 l b' (ofB_pt p).2⟩ : ClosedD2),
            mapS (ofB_pt p).1.1) = (eUS ⟨(p.1.2, p.1.1), p.2.symm⟩).1 :=
          Prod.ext (Subtype.ext hfix.2.1) hmap
        dsimp only [toB, ofB]
        have hinv : eUS.symm ⟨(⟨S.ψ l b' (ofB_pt p).2.1, S.sd.toCapDodge.maps_closedD2 l b' (ofB_pt p).2⟩,
            mapS (ofB_pt p).1.1), by rw [hpair]; exact (eUS ⟨(p.1.2, p.1.1), p.2.symm⟩).2⟩ =
            ⟨(p.1.2, p.1.1), p.2.symm⟩ :=
          (congrArg eUS.symm (Subtype.ext hpair)).trans (eUS.symm_apply_apply _)
        exact Prod.ext (congrArg (fun t => t.1.2) hinv) (congrArg (fun t => t.1.1) hinv) }
  have hsgn_eq : ∀ p : swarmV5FinalM3SUSet m2 m l b',
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (S.caps k b).D_cap) (discCoreMap4D (S.caps l b').D_cap)
        (ofB_pt p).1.1 (ofB_pt p).2.1 =
      swarmV5FinalM3InnerSign P.orient u₀ fl *
        manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (m2.sym m).sphere p.1.1)
          (discCoreMap4D (swarmV5FinalUDisc fb l b'))
          (sphereLocalCoord4D p.1.1) p.1.2.1 := fun p => by
    obtain ⟨hin, hmap, _, _, hhalf, hstr, hfix, _, hcore⟩ := hofB_props p
    have hEvx := (S.caps k b).coreMap_inner_ev h (ofB_pt p).1 hin
    have hEvy : discCoreMap4D (S.caps l b').D_cap =ᶠ[𝓝 (ofB_pt p).2.1]
        discCoreMap4D (swarmV5FinalUDisc fb l b') :=
      ((S.caps l b').coreMap_outer_ev (ofB_pt p).2 (by linarith) hstr).trans
        (hfix.1.fun_comp (discCoreMap4D (swarmV5FinalUDisc fb l b')))
    rw [swarmV5FinalM3_inner_cap_sign_left P.orient u₀ fl (m2.sym m).sphere v.1
      ((S.caps k b).c_pos h) ctr _ _ (ofB_pt p).1.1 (ofB_pt p).2.1 hEvx]
    congr 1
    rw [swarmV5FinalM3_sign_congr_nhds P.orient Filter.EventuallyEq.rfl hEvy]
    change manifoldTransverseSign4D P.orient
      (fun u => (m2.sym m).sphere.extMap (sphereLocalParam4D (mapS (ofB_pt p).1.1) u, v.1))
      (discCoreMap4D (swarmV5FinalUDisc fb l b'))
      (sphereLocalCoord4D (mapS (ofB_pt p).1.1)) (ofB_pt p).2.1 = _
    rw [hmap]
    set r0 := (eUS ⟨(p.1.2, p.1.1), p.2.symm⟩).1
    have hE1 : (m2.sym m).sphere.extMap (sphereLocalParam4D r0.2 (sphereLocalCoord4D r0.2), v.1) =
        discCoreMap4D (swarmV5FinalUDisc fb l b') r0.1.1 := by
      rw [sphereLocalParam4D_sphereLocalCoord4D r0.2, (m2.sym m).sphere.extMap_eq r0.2 v,
        discCoreMap4D_eq_core, swarmV5FinalUDisc_core]
      exact (eUS ⟨(p.1.2, p.1.1), p.2.symm⟩).2.symm
    have hE2 : sphereLocalCoreMap4D (m2.sym m).sphere p.1.1 (sphereLocalCoord4D p.1.1) =
        discCoreMap4D (swarmV5FinalUDisc fb l b') p.1.2.1 := by
      unfold sphereLocalCoreMap4D; rw [sphereLocalParam4D_sphereLocalCoord4D p.1.1,
        (m2.sym m).sphere.extMap_eq p.1.1 ⟨0, mem_closedBall_self zero_le_one⟩,
        discCoreMap4D_eq_core, swarmV5FinalUDisc_core]; exact p.2
    rw [manifoldTransverseSign4D_swap P.orient hE1.symm,
        manifoldTransverseSign4D_swap P.orient hE2.symm]
    exact he_s ⟨(p.1.2, p.1.1), p.2.symm⟩
  have hnz : ∀ p : swarmV5FinalM3SUSet m2 m l b',
      manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (m2.sym m).sphere p.1.1)
        (discCoreMap4D (swarmV5FinalUDisc fb l b'))
        (sphereLocalCoord4D p.1.1) p.1.2.1 ≠ 0 := fun p => by
    have hE2 : sphereLocalCoreMap4D (m2.sym m).sphere p.1.1 (sphereLocalCoord4D p.1.1) =
        discCoreMap4D (swarmV5FinalUDisc fb l b') p.1.2.1 := by
      unfold sphereLocalCoreMap4D; rw [sphereLocalParam4D_sphereLocalCoord4D p.1.1,
        (m2.sym m).sphere.extMap_eq p.1.1 ⟨0, mem_closedBall_self zero_le_one⟩,
        discCoreMap4D_eq_core, swarmV5FinalUDisc_core]; exact p.2
    rw [manifoldTransverseSign4D_swap P.orient hE2.symm]
    exact swarmV5FinalM3_U_sym_local_sign_ne m2 m l b' p.1.2 p.1.1 p.2.symm
  refine swarmV5FinalM3_equiv_involution e (S.invSU m l b') (S.invSU_invol m l b')
    (S.invSU_fpfree m l b') (fun q => swarmV5FinalM3PairSgn S k l b b' q.1)
    (fun q₁ q₂ => SwarmV5FinalM3PairFillProp S k l b b' q₁.1 q₂.1) ?_ ?_
  · intro p
    change decide (0 < manifoldTransverseSign4D P.orient _ _ (ofB_pt (S.invSU m l b' p)).1.1
        (ofB_pt (S.invSU m l b' p)).2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient _ _ (ofB_pt p).1.1 (ofB_pt p).2.1))
    rw [hsgn_eq (S.invSU m l b' p), hsgn_eq p]
    exact swarmV5FinalM3_sign_mul_pm_one (swarmV5FinalM3InnerSign_eq_pm_one P.orient u₀ fl)
      (hnz p) (hnz (S.invSU m l b' p)) (S.invSU_sgn m l b' p)
  · intro p
    obtain ⟨hin1, hmap1, hd11, hd12, _, _, _, _, _⟩ := hofB_props p
    obtain ⟨hin2, hmap2, hd21, hd22, _, _, _, _, _⟩ := hofB_props (S.invSU m l b' p)
    exact S.fill_SU k b h l b' p (ofB_pt p).1 (ofB_pt (S.invSU m l b' p)).1
      (ofB_pt p).2 (ofB_pt (S.invSU m l b' p)).2 _ _ hin1 hin2
      (by change dist (mapS _) _ < _; rw [hmap1]; exact hd12)
      (by change dist (mapS _) _ < _; rw [hmap2]; exact hd22) hd11 hd21

/-- Type-US fiber via symmetry from `fiber_su` + `04A.swarmV5FinalM3_swap_whitneySegLoop_disc`. -/
lemma swarmV5FinalM3_fiber_us
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {rep : SwarmV5FinalM2SymFillRepaired fb pre m2}
    (S : SwarmV5FinalM3Clause6Setup fb pre m2 rep)
    (k l : fb.B.S3.S.κ) (b b' : Bool) (h' : swarmV5FinalM3HitsOnU m2 l b') :
    ∃ inv : {p : SwarmV5FinalM3PairSet S k l b b' // swarmV5FinalM3PairTagOf S k l b b' p = .us h'} →
            {p : SwarmV5FinalM3PairSet S k l b b' // swarmV5FinalM3PairTagOf S k l b b' p = .us h'},
      Function.Involutive inv ∧ (∀ q, inv q ≠ q) ∧
      (∀ q, swarmV5FinalM3PairSgn S k l b b' (inv q).1 = !(swarmV5FinalM3PairSgn S k l b b' q.1)) ∧
      (∀ q, SwarmV5FinalM3PairFillProp S k l b b' q.1 (inv q).1) := by
  obtain ⟨inv', hI, hF, hS, hP⟩ := swarmV5FinalM3_fiber_su S l k b' b h'
  let eSwap : {p : SwarmV5FinalM3PairSet S k l b b' // swarmV5FinalM3PairTagOf S k l b b' p = .us h'} ≃
      {p : SwarmV5FinalM3PairSet S l k b' b // swarmV5FinalM3PairTagOf S l k b' b p = .su h'} :=
    { toFun := fun q => ⟨⟨q.1.1.swap, q.1.2.1.symm, q.1.2.2.symm⟩,
        (swarmV5FinalM3_pairTagOf_eq_su S _ h').mpr ((swarmV5FinalM3_pairTagOf_eq_us S q.1 h').mp q.2).symm⟩
      invFun := fun q => ⟨⟨q.1.1.swap, q.1.2.1.symm, q.1.2.2.symm⟩,
        (swarmV5FinalM3_pairTagOf_eq_us S _ h').mpr ((swarmV5FinalM3_pairTagOf_eq_su S q.1 h').mp q.2).symm⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hS_eq : ∀ q : {p : SwarmV5FinalM3PairSet S l k b' b // swarmV5FinalM3PairTagOf S l k b' b p = .su h'},
      swarmV5FinalM3PairSgn S k l b b' (eSwap.symm q).1 = swarmV5FinalM3PairSgn S l k b' b q.1 := fun q => by
    dsimp only [swarmV5FinalM3PairSgn, eSwap]; congr 2
    have hEm : discCoreMap4D (S.caps l b').D_cap q.1.1.1.1 =
        discCoreMap4D (S.caps k b).D_cap q.1.1.2.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact q.1.2.2
    exact manifoldTransverseSign4D_swap P.orient hEm
  refine swarmV5FinalM3_equiv_involution eSwap inv' hI hF (fun q => swarmV5FinalM3PairSgn S k l b b' q.1)
    (fun q₁ q₂ => SwarmV5FinalM3PairFillProp S k l b b' q₁.1 q₂.1)
    (fun q => by rw [hS_eq (inv' q), hS_eq q]; exact hS q) fun q => ?_
  obtain ⟨D, hDb, hDav, hDsm⟩ := hP q
  obtain ⟨D', hD'b, hD'sub⟩ := swarmV5FinalM3_swap_whitneySegLoop_disc D hDb
  exact ⟨D', hD'b, hDav.mono_left hD'sub, hDsm.mono hD'sub⟩

/-- Type-SS fiber involution & upgraded filling discs (uniform across all 3 subcases!). -/
lemma swarmV5FinalM3_fiber_ss
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} {rep : SwarmV5FinalM2SymFillRepaired fb pre m2}
    (S : SwarmV5FinalM3Clause6Setup fb pre m2 rep)
    (k l : fb.B.S3.S.κ) (b b' : Bool)
    (h₁ : swarmV5FinalM3HitsOnU m2 k b) (h₂ : swarmV5FinalM3HitsOnU m2 l b') :
    ∃ inv : {p : SwarmV5FinalM3PairSet S k l b b' // swarmV5FinalM3PairTagOf S k l b b' p = .ss h₁ h₂} →
            {p : SwarmV5FinalM3PairSet S k l b b' // swarmV5FinalM3PairTagOf S k l b b' p = .ss h₁ h₂},
      Function.Involutive inv ∧ (∀ q, inv q ≠ q) ∧
      (∀ q, swarmV5FinalM3PairSgn S k l b b' (inv q).1 = !(swarmV5FinalM3PairSgn S k l b b' q.1)) ∧
      (∀ q, SwarmV5FinalM3PairFillProp S k l b b' q.1 (inv q).1) := by
  let m₁ := h₁.1.1; let m₂ := h₂.1.1
  let hW₁ := swarmV5FinalM3HitUToW' h₁; let hW₂ := swarmV5FinalM3HitUToW' h₂
  let u₁ := S.plan.u_g m₁ hW₁; let u₂ := S.plan.u_g m₂ hW₂
  let v₁ := S.plan.vOff m₁ hW₁; let v₂ := S.plan.vOff m₂ hW₂
  let fl₁ := (S.caps k b).flip_b h₁; let fl₂ := (S.caps l b').flip_b h₂
  let c₁ := (S.caps k b).c_cap h₁; let c₂ := (S.caps l b').c_cap h₂
  let ctr₁ := (S.ψ k b).symm h₁.1.2.1.1; let ctr₂ := (S.ψ l b').symm h₂.1.2.1.1
  let map1 : Euc 2 → SphereS2 := fun z => swarmW12SphereFlipHomeo u₁ fl₁ (swarmW10StereoAtInv u₁ (c₁ • (z - ctr₁)))
  let map2 : Euc 2 → SphereS2 := fun z => swarmW12SphereFlipHomeo u₂ fl₂ (swarmW10StereoAtInv u₂ (c₂ • (z - ctr₂)))
  let sameHit : Prop := (⟨m₁, hW₁⟩ : Σ n, swarmV5FinalM3HitsOnW' m2 n) = ⟨m₂, hW₂⟩
  let Qset : Set (SphereS2 × SphereS2) :=
    {q | (sameHit → q.1 ≠ q.2) ∧
      (m2.sym m₁).sphere.parallelPushoff v₁ q.1 = (m2.sym m₂).sphere.parallelPushoff v₂ q.2}
  have hv1 := lt_of_lt_of_le (S.plan.vOff_lt m₁ hW₁) (min_le_left _ _)
  have hv2 := lt_of_lt_of_le (S.plan.vOff_lt m₂ hW₂) (min_le_left _ _)
  -- Unified stability equiv `eSS : SSSet m2 m₁ m₂ ≃ Qset` across all 3 subcases.
  have heSS_ex : ∃ e : swarmV5FinalM3SSSet m2 m₁ m₂ ≃ Qset,
      (∀ p, dist (e p).1.1 p.1.1 < S.sd.δ_SS m₁ m₂ ∧ dist (e p).1.2 p.1.2 < S.sd.δ_SS m₁ m₂) ∧
      (∀ p, manifoldTransverseSign4D P.orient
          (fun u => (m2.sym m₁).sphere.extMap (sphereLocalParam4D (e p).1.1 u, v₁.1))
          (fun u => (m2.sym m₂).sphere.extMap (sphereLocalParam4D (e p).1.2 u, v₂.1))
          (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
        manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (m2.sym m₁).sphere p.1.1)
          (sphereLocalCoreMap4D (m2.sym m₂).sphere p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) := by
    by_cases hmm : m₁ = m₂
    · have haux : ∀ (m : fb.B.S3.S.κ) (hm : m = m₂) (hw₁ : swarmV5FinalM3HitsOnW' m2 m),
          ‖(S.plan.vOff m hw₁).1‖ < S.sd.ε_tol m →
          ∃ e : swarmV5FinalM3SSSet m2 m m₂ ≃
              {q : SphereS2 × SphereS2 |
                (((⟨m, hw₁⟩ : Σ n, swarmV5FinalM3HitsOnW' m2 n) = ⟨m₂, hW₂⟩) → q.1 ≠ q.2) ∧
                (m2.sym m).sphere.parallelPushoff (S.plan.vOff m hw₁) q.1 =
                  (m2.sym m₂).sphere.parallelPushoff v₂ q.2},
            (∀ p, dist (e p).1.1 p.1.1 < S.sd.δ_SS m m₂ ∧ dist (e p).1.2 p.1.2 < S.sd.δ_SS m m₂) ∧
            (∀ p, manifoldTransverseSign4D P.orient
                (fun u => (m2.sym m).sphere.extMap (sphereLocalParam4D (e p).1.1 u, (S.plan.vOff m hw₁).1))
                (fun u => (m2.sym m₂).sphere.extMap (sphereLocalParam4D (e p).1.2 u, v₂.1))
                (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
              manifoldTransverseSign4D P.orient
                (sphereLocalCoreMap4D (m2.sym m).sphere p.1.1)
                (sphereLocalCoreMap4D (m2.sym m₂).sphere p.1.2)
                (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) := by
        rintro _ rfl hw₁ hv1'
        let eDom : swarmV5FinalM3SSSet m2 m₂ m₂ ≃
            {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (m2.sym m₂).sphere.core p.1 = (m2.sym m₂).sphere.core p.2} :=
          { toFun := fun p => ⟨p.1, fun h => p.2.1 (by rw [h]), p.2.2⟩
            invFun := fun p => ⟨p.1, fun h => p.2.1 (Prod.mk.inj h).2, p.2.2⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        by_cases hhh : hw₁ = hW₂
        · subst hhh
          obtain ⟨e0, hd, hs⟩ := S.sd.stab_SS_same_eq m₂ v₂ hv2
          let eCod : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
              (m2.sym m₂).sphere.parallelPushoff v₂ q.1 = (m2.sym m₂).sphere.parallelPushoff v₂ q.2} ≃
              {q : SphereS2 × SphereS2 |
                (((⟨m₂, hW₂⟩ : Σ n, swarmV5FinalM3HitsOnW' m2 n) = ⟨m₂, hW₂⟩) → q.1 ≠ q.2) ∧
                (m2.sym m₂).sphere.parallelPushoff v₂ q.1 = (m2.sym m₂).sphere.parallelPushoff v₂ q.2} :=
            { toFun := fun q => ⟨q.1, fun _ => q.2.1, q.2.2⟩
              invFun := fun q => ⟨q.1, q.2.1 rfl, q.2.2⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          exact ⟨(eDom.trans e0).trans eCod, fun p => hd (eDom p), fun p => hs (eDom p)⟩
        · have hvne : S.plan.vOff m₂ hw₁ ≠ v₂ := fun hv => hhh (S.plan.vOff_inj m₂ hv)
          obtain ⟨e0, hd, hs⟩ := S.sd.stab_SS_same_ne m₂ (S.plan.vOff m₂ hw₁) v₂ hv1' hv2 hvne
          have hns : (⟨m₂, hw₁⟩ : Σ n, swarmV5FinalM3HitsOnW' m2 n) ≠ ⟨m₂, hW₂⟩ := fun he =>
            hhh (eq_of_heq (Sigma.ext_iff.mp he).2)
          let eCod : {q : SphereS2 × SphereS2 |
              (m2.sym m₂).sphere.parallelPushoff (S.plan.vOff m₂ hw₁) q.1 =
                (m2.sym m₂).sphere.parallelPushoff v₂ q.2} ≃
              {q : SphereS2 × SphereS2 |
                (((⟨m₂, hw₁⟩ : Σ n, swarmV5FinalM3HitsOnW' m2 n) = ⟨m₂, hW₂⟩) → q.1 ≠ q.2) ∧
                (m2.sym m₂).sphere.parallelPushoff (S.plan.vOff m₂ hw₁) q.1 =
                  (m2.sym m₂).sphere.parallelPushoff v₂ q.2} :=
            { toFun := fun q => ⟨q.1, fun h => (hns h).elim, q.2⟩
              invFun := fun q => ⟨q.1, q.2.2⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          exact ⟨(eDom.trans e0).trans eCod, fun p => hd (eDom p), fun p => hs (eDom p)⟩
      exact haux m₁ hmm hW₁ hv1
    · obtain ⟨e0, hd, hs⟩ := S.sd.stab_SS_ne m₁ m₂ hmm v₁ v₂ hv1 hv2
      let eDom : swarmV5FinalM3SSSet m2 m₁ m₂ ≃
          {p : SphereS2 × SphereS2 | (m2.sym m₁).sphere.core p.1 = (m2.sym m₂).sphere.core p.2} :=
        { toFun := fun p => ⟨p.1, p.2.2⟩
          invFun := fun p => ⟨p.1, fun h => hmm (Prod.mk.inj h).1, p.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      let eCod : {q : SphereS2 × SphereS2 |
          (m2.sym m₁).sphere.parallelPushoff v₁ q.1 = (m2.sym m₂).sphere.parallelPushoff v₂ q.2} ≃ Qset :=
        { toFun := fun q => ⟨q.1, fun h => (hmm (congrArg Sigma.fst h)).elim, q.2⟩
          invFun := fun q => ⟨q.1, q.2.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact ⟨(eDom.trans e0).trans eCod, fun p => hd (eDom p), fun p => hs (eDom p)⟩
  obtain ⟨eSS, he_d, he_s⟩ := heSS_ex
  let toB : {p : SwarmV5FinalM3PairSet S k l b b' // swarmV5FinalM3PairTagOf S k l b b' p = .ss h₁ h₂} →
      swarmV5FinalM3SSSet m2 m₁ m₂ := fun q => by
    have ht := (swarmV5FinalM3_pairTagOf_eq_ss S q.1 h₁ h₂).mp q.2
    have hEq : (m2.sym m₁).sphere.parallelPushoff v₁ (map1 q.1.1.1.1) =
        (m2.sym m₂).sphere.parallelPushoff v₂ (map2 q.1.1.2.1) := by
      have := q.1.2.2
      rw [(S.caps k b).core_inner h₁ q.1.1.1 ht.1.le, (S.caps l b').core_inner h₂ q.1.1.2 ht.2.le] at this
      exact this
    have hdiag : sameHit → map1 q.1.1.1.1 ≠ map2 q.1.1.2.1 := fun hs hu => by
      have hkb : (k, b) = (l, b') := congrArg (fun t : Σ n, swarmV5FinalM3HitsOnW' m2 n => t.2.1.1) hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
      have hheq : h₁ = h₂ := Subtype.ext (Prod.ext (congrArg Sigma.fst hs)
        (congrArg (fun t : Σ n, swarmV5FinalM3HitsOnW' m2 n => t.2.1.2) hs))
      subst hheq
      have hli := congrArg (swarmV5FinalM3InnerCapInv u₁ fl₁ c₁) hu
      rw [swarmV5FinalM3_innerCap_left_inv _ _ ((S.caps k b).c_pos h₁),
          swarmV5FinalM3_innerCap_left_inv _ _ ((S.caps k b).c_pos h₁)] at hli
      exact q.1.2.1 (by have : q.1.1.1 = q.1.1.2 := Subtype.ext (sub_left_injective hli); rw [this])
    exact eSS.symm ⟨(map1 q.1.1.1.1, map2 q.1.1.2.1), hdiag, hEq⟩
  let ofB_pt : swarmV5FinalM3SSSet m2 m₁ m₂ → ClosedD2 × ClosedD2 := fun p =>
    let q0 := (eSS p).1
    have hst1 := swarmV5FinalM3_inner_hit_strict_lt S.sd S.caps h₁
      (S.sd.poleSep_SS m₁ m₂ p.1.1 p.1.2 p.2.1 p.2.2)
      (lt_of_lt_of_le (he_d p).1 ((S.sd.δ_SS_le_sep m₁ m₂).trans (min_le_left _ _)))
    have hst2 := swarmV5FinalM3_inner_hit_strict_lt S.sd S.caps h₂
      (S.sd.poleSep_SS m₂ m₁ p.1.2 p.1.1 p.2.1.symm p.2.2.symm)
      (lt_of_lt_of_le (he_d p).2 ((S.sd.δ_SS_le_sep m₁ m₂).trans (min_le_right _ _)))
    (⟨ctr₁ + swarmV5FinalM3InnerCapInv u₁ fl₁ c₁ q0.1, mem_closedBall_zero_iff.mpr (by linarith [hst1.2.2])⟩,
     ⟨ctr₂ + swarmV5FinalM3InnerCapInv u₂ fl₂ c₂ q0.2, mem_closedBall_zero_iff.mpr (by linarith [hst2.2.2])⟩)
  have hofB_props : ∀ p : swarmV5FinalM3SSSet m2 m₁ m₂,
      swarmV5FinalM3CapIsInner S k b h₁ (ofB_pt p).1 ∧ swarmV5FinalM3CapIsInner S l b' h₂ (ofB_pt p).2 ∧
      map1 (ofB_pt p).1.1 = (eSS p).1.1 ∧ map2 (ofB_pt p).2.1 = (eSS p).1.2 ∧
      (k, b, (ofB_pt p).1) ≠ (l, b', (ofB_pt p).2) ∧
      (S.caps k b).D_cap.core (ofB_pt p).1 = (S.caps l b').D_cap.core (ofB_pt p).2 := fun p => by
    dsimp only [ofB_pt]
    have hst1 := swarmV5FinalM3_inner_hit_strict_lt S.sd S.caps h₁
      (S.sd.poleSep_SS m₁ m₂ p.1.1 p.1.2 p.2.1 p.2.2)
      (lt_of_lt_of_le (he_d p).1 ((S.sd.δ_SS_le_sep m₁ m₂).trans (min_le_left _ _)))
    have hst2 := swarmV5FinalM3_inner_hit_strict_lt S.sd S.caps h₂
      (S.sd.poleSep_SS m₂ m₁ p.1.2 p.1.1 p.2.1.symm p.2.2.symm)
      (lt_of_lt_of_le (he_d p).2 ((S.sd.δ_SS_le_sep m₁ m₂).trans (min_le_right _ _)))
    have hx1_cl : ctr₁ + swarmV5FinalM3InnerCapInv u₁ fl₁ c₁ (eSS p).1.1 ∈ ClosedD2 :=
      mem_closedBall_zero_iff.mpr (by linarith [hst1.2.2])
    have hx2_cl : ctr₂ + swarmV5FinalM3InnerCapInv u₂ fl₂ c₂ (eSS p).1.2 ∈ ClosedD2 :=
      mem_closedBall_zero_iff.mpr (by linarith [hst2.2.2])
    have hin1 : swarmV5FinalM3CapIsInner S k b h₁ ⟨ctr₁ + swarmV5FinalM3InnerCapInv u₁ fl₁ c₁ (eSS p).1.1, hx1_cl⟩ := by
      change ‖ctr₁ + _ - ctr₁‖ < _; rw [add_sub_cancel_left]; exact hst1.2.1
    have hin2 : swarmV5FinalM3CapIsInner S l b' h₂ ⟨ctr₂ + swarmV5FinalM3InnerCapInv u₂ fl₂ c₂ (eSS p).1.2, hx2_cl⟩ := by
      change ‖ctr₂ + _ - ctr₂‖ < _; rw [add_sub_cancel_left]; exact hst2.2.1
    have hm1 : map1 (ctr₁ + swarmV5FinalM3InnerCapInv u₁ fl₁ c₁ (eSS p).1.1) = (eSS p).1.1 := by
      dsimp only [map1]; rw [add_sub_cancel_left]
      exact swarmV5FinalM3_innerCap_right_inv u₁ fl₁ ((S.caps k b).c_pos h₁)
        (dist_pos.mp (lt_of_lt_of_le (by linarith [S.sd.poleSep_pos m₁]) hst1.1))
    have hm2 : map2 (ctr₂ + swarmV5FinalM3InnerCapInv u₂ fl₂ c₂ (eSS p).1.2) = (eSS p).1.2 := by
      dsimp only [map2]; rw [add_sub_cancel_left]
      exact swarmV5FinalM3_innerCap_right_inv u₂ fl₂ ((S.caps l b').c_pos h₂)
        (dist_pos.mp (lt_of_lt_of_le (by linarith [S.sd.poleSep_pos m₂]) hst2.1))
    have hne : (k, b, (⟨ctr₁ + swarmV5FinalM3InnerCapInv u₁ fl₁ c₁ (eSS p).1.1, hx1_cl⟩ : ClosedD2)) ≠
        (l, b', ⟨ctr₂ + swarmV5FinalM3InnerCapInv u₂ fl₂ c₂ (eSS p).1.2, hx2_cl⟩) := fun he => by
      have hne_aux : ∀ {k₁ l₁ : fb.B.S3.S.κ} {b₁ b₂ : Bool} {x₁ x₂ : ClosedD2}
          (h1 : swarmV5FinalM3HitsOnU m2 k₁ b₁) (h2 : swarmV5FinalM3HitsOnU m2 l₁ b₂),
          swarmV5FinalM3CapIsInner S k₁ b₁ h1 x₁ → swarmV5FinalM3CapIsInner S l₁ b₂ h2 x₂ →
          (k₁, b₁, x₁) = (l₁, b₂, x₂) →
          (⟨h1.1.1, swarmV5FinalM3HitUToW' h1⟩ : Σ n, swarmV5FinalM3HitsOnW' m2 n) =
            ⟨h2.1.1, swarmV5FinalM3HitUToW' h2⟩ ∧
          swarmW12SphereFlipHomeo (S.plan.u_g h1.1.1 (swarmV5FinalM3HitUToW' h1)) ((S.caps k₁ b₁).flip_b h1)
            (swarmW10StereoAtInv (S.plan.u_g h1.1.1 (swarmV5FinalM3HitUToW' h1))
              ((S.caps k₁ b₁).c_cap h1 • (x₁.1 - (S.ψ k₁ b₁).symm h1.1.2.1.1))) =
          swarmW12SphereFlipHomeo (S.plan.u_g h2.1.1 (swarmV5FinalM3HitUToW' h2)) ((S.caps l₁ b₂).flip_b h2)
            (swarmW10StereoAtInv (S.plan.u_g h2.1.1 (swarmV5FinalM3HitUToW' h2))
              ((S.caps l₁ b₂).c_cap h2 • (x₂.1 - (S.ψ l₁ b₂).symm h2.1.2.1.1))) := by
        intro k₁ l₁ b₁ b₂ x₁ x₂ h1 h2 hi1 hi2 h3
        obtain ⟨rfl, hb3⟩ := Prod.mk.inj h3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb3
        have hh := swarmV5FinalM3_capIsInner_uniq S hi1 hi2; subst hh; exact ⟨rfl, rfl⟩
      obtain ⟨hsh, hme⟩ := hne_aux h₁ h₂ hin1 hin2 he
      exact (eSS p).2.1 hsh (hm1.symm.trans (hme.trans hm2))
    have hcore : (S.caps k b).D_cap.core ⟨ctr₁ + swarmV5FinalM3InnerCapInv u₁ fl₁ c₁ (eSS p).1.1, hx1_cl⟩ =
        (S.caps l b').D_cap.core ⟨ctr₂ + swarmV5FinalM3InnerCapInv u₂ fl₂ c₂ (eSS p).1.2, hx2_cl⟩ := by
      rw [(S.caps k b).core_inner h₁ _ hin1.le, (S.caps l b').core_inner h₂ _ hin2.le]
      change (m2.sym m₁).sphere.parallelPushoff v₁ (map1 _) =
        (m2.sym m₂).sphere.parallelPushoff v₂ (map2 _)
      rw [hm1, hm2]; exact (eSS p).2.2
    exact ⟨hin1, hin2, hm1, hm2, hne, hcore⟩
  let e : {p : SwarmV5FinalM3PairSet S k l b b' // swarmV5FinalM3PairTagOf S k l b b' p = .ss h₁ h₂} ≃
      swarmV5FinalM3SSSet m2 m₁ m₂ :=
    { toFun := toB
      invFun := fun p => ⟨⟨ofB_pt p, (hofB_props p).2.2.2.2.1, (hofB_props p).2.2.2.2.2⟩,
        (swarmV5FinalM3_pairTagOf_eq_ss S _ h₁ h₂).mpr ⟨(hofB_props p).1, (hofB_props p).2.1⟩⟩
      left_inv := fun q => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
        · change ctr₁ + swarmV5FinalM3InnerCapInv u₁ fl₁ c₁ (eSS (toB q)).1.1 = q.1.1.1.1
          have heq : (eSS (toB q)).1 = (map1 q.1.1.1.1, map2 q.1.1.2.1) :=
            congrArg Subtype.val (eSS.apply_symm_apply _)
          rw [heq]; dsimp only [map1]
          rw [swarmV5FinalM3_innerCap_left_inv u₁ fl₁ ((S.caps k b).c_pos h₁)]; abel
        · change ctr₂ + swarmV5FinalM3InnerCapInv u₂ fl₂ c₂ (eSS (toB q)).1.2 = q.1.1.2.1
          have heq : (eSS (toB q)).1 = (map1 q.1.1.1.1, map2 q.1.1.2.1) :=
            congrArg Subtype.val (eSS.apply_symm_apply _)
          rw [heq]; dsimp only [map2]
          rw [swarmV5FinalM3_innerCap_left_inv u₂ fl₂ ((S.caps l b').c_pos h₂)]; abel
      right_inv := fun p => by
        obtain ⟨_, _, hm1, hm2, _, _⟩ := hofB_props p
        dsimp only [toB]
        exact (congrArg eSS.symm (Subtype.ext (Prod.ext hm1 hm2))).trans (eSS.symm_apply_apply p) }
  have hσ_pm : swarmV5FinalM3InnerSign P.orient u₁ fl₁ * swarmV5FinalM3InnerSign P.orient u₂ fl₂ = 1 ∨
      swarmV5FinalM3InnerSign P.orient u₁ fl₁ * swarmV5FinalM3InnerSign P.orient u₂ fl₂ = -1 := by
    rcases swarmV5FinalM3InnerSign_eq_pm_one P.orient u₁ fl₁ with h | h <;>
    rcases swarmV5FinalM3InnerSign_eq_pm_one P.orient u₂ fl₂ with h' | h' <;> rw [h, h'] <;> decide
  have hsgn_eq : ∀ p : swarmV5FinalM3SSSet m2 m₁ m₂,
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (S.caps k b).D_cap) (discCoreMap4D (S.caps l b').D_cap)
        (ofB_pt p).1.1 (ofB_pt p).2.1 =
      (swarmV5FinalM3InnerSign P.orient u₁ fl₁ * swarmV5FinalM3InnerSign P.orient u₂ fl₂) *
        manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (m2.sym m₁).sphere p.1.1)
          (sphereLocalCoreMap4D (m2.sym m₂).sphere p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) := fun p => by
    obtain ⟨hin1, hin2, hm1, hm2, _, hcore⟩ := hofB_props p
    have hEm : discCoreMap4D (S.caps k b).D_cap (ofB_pt p).1.1 =
        discCoreMap4D (S.caps l b').D_cap (ofB_pt p).2.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hcore
    rw [swarmV5FinalM3_inner_cap_sign_both P.orient u₁ u₂ fl₁ fl₂
      (m2.sym m₁).sphere (m2.sym m₂).sphere v₁.1 v₂.1
      ((S.caps k b).c_pos h₁) ((S.caps l b').c_pos h₂) ctr₁ ctr₂ _ _ _ _ hEm
      ((S.caps k b).coreMap_inner_ev h₁ _ hin1) ((S.caps l b').coreMap_inner_ev h₂ _ hin2)]
    congr 1
    change manifoldTransverseSign4D P.orient
      (fun u => (m2.sym m₁).sphere.extMap (sphereLocalParam4D (map1 (ofB_pt p).1.1) u, v₁.1))
      (fun u => (m2.sym m₂).sphere.extMap (sphereLocalParam4D (map2 (ofB_pt p).2.1) u, v₂.1))
      (sphereLocalCoord4D (map1 (ofB_pt p).1.1)) (sphereLocalCoord4D (map2 (ofB_pt p).2.1)) = _
    rw [hm1, hm2]; exact he_s p
  refine swarmV5FinalM3_equiv_involution e (S.invSS m₁ m₂) (S.invSS_invol m₁ m₂)
    (S.invSS_fpfree m₁ m₂) (fun q => swarmV5FinalM3PairSgn S k l b b' q.1)
    (fun q₁ q₂ => SwarmV5FinalM3PairFillProp S k l b b' q₁.1 q₂.1) ?_ ?_
  · intro p
    change decide (0 < manifoldTransverseSign4D P.orient _ _ (ofB_pt (S.invSS m₁ m₂ p)).1.1
        (ofB_pt (S.invSS m₁ m₂ p)).2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient _ _ (ofB_pt p).1.1 (ofB_pt p).2.1))
    rw [hsgn_eq (S.invSS m₁ m₂ p), hsgn_eq p]
    exact swarmV5FinalM3_sign_mul_pm_one hσ_pm
      (swarmV5FinalM3_sym_sym_local_sign_ne m2 m₁ m₂ p.1.1 p.1.2 p.2.1 p.2.2)
      (swarmV5FinalM3_sym_sym_local_sign_ne m2 m₁ m₂ _ _ (S.invSS m₁ m₂ p).2.1 (S.invSS m₁ m₂ p).2.2)
      (S.invSS_sgn m₁ m₂ p)
  · intro p
    obtain ⟨h11, h12, hm11, hm12, _, _⟩ := hofB_props p
    obtain ⟨h21, h22, hm21, hm22, _, _⟩ := hofB_props (S.invSS m₁ m₂ p)
    exact S.fill_SS k b h₁ l b' h₂ p (ofB_pt p).1 (ofB_pt (S.invSS m₁ m₂ p)).1
      (ofB_pt p).2 (ofB_pt (S.invSS m₁ m₂ p)).2 _ _ h11 h21 h12 h22
      (by change dist (map1 _) _ < _; rw [hm11]; exact (he_d p).1)
      (by change dist (map1 _) _ < _; rw [hm21]; exact (he_d (S.invSS m₁ m₂ p)).1)
      (by change dist (map2 _) _ < _; rw [hm12]; exact (he_d p).2)
      (by change dist (map2 _) _ < _; rw [hm22]; exact (he_d (S.invSS m₁ m₂ p)).2)


end Clause6Closer

end Poincare4DModern.Core
