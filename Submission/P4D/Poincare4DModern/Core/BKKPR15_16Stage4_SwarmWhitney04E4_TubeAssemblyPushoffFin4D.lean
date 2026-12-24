import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04E3_TubeChain4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 04E4 — from the tubing chain to the exact `whitney k` field; push-offs with finiteness

Two pieces of the Whitney-disc line of `SWARM_STAGE4_REPORT.md`.

1. **`swarmW04E_whitney_of_tubeData`.** Given tubing data `T : SwarmW04ETubeData` for a disc `D₀` on
   a framed boundary `b₀` (obstacle `K`) with respect to the Casson discs `A.F`, and a framed boundary
   `b_W` on the SAME map typed for the full Whitney obstacle `stage3WhitneyObstacle P A.F`, there is
   `W : CInfFramedDisc b_W` (the exact type of the obligation field `whitney k`) with bijective chart
   derivative, finitely many double points (all in the open disc) and thickening inside
   `D₀ ∪ ⋃ p, (F_{i p} ∪ g p)`. Extra inputs: the cores of `D₀` and of the push-offs miss the
   boundaries `⋃ ∂`. The proof uses the chain of Module 04E3 (core misses every `F'` core and lies in
   `D₀ ∪ int F_{i p} ∪ g p`), then the thinning of Module 04E1 against the closed obstacle.

2. **`swarmW04E_exists_pushoffs_fin`.** The push-off iteration of Module 04E2, now also tracking the
   finiteness of all intersections of the push-offs (self-intersections, with the original spheres,
   with each other). These are the fields `g_self_fin` and `g_g_fin` of `SwarmW04ETubeData`. The
   finiteness comes from the bijections returned by every step of the library engine
   `exists_good_parallel_sphere_pushoff` (via `SwarmW04EGenFamily.step`).

All results are unconditional (`[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Assembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}

/-- **Tubing data ⇒ the exact `whitney k` field.** -/
theorem swarmW04E_whitney_of_tubeData {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ) {S : Finset ι}
    {b₀ : FramedDiskBoundary M K} {D₀ : CInfFramedDisc b₀} {n : ℕ}
    (T : SwarmW04ETubeData P.orient A.F S D₀ n)
    (b_W : FramedDiskBoundary M (stage3WhitneyObstacle P A.F)) (hmap : ∀ p, b_W.map p = b₀.map p)
    (hD₀bdy : ∀ z : ClosedD2, D₀.core z ∉ ⋃ l, Set.range (P.boundary l).map)
    (hgbdy : ∀ (p : Fin n) (w : SphereS2), (T.g p).core w ∉ ⋃ l, Set.range (P.boundary l).map) :
    ∃ W : CInfFramedDisc b_W, SwarmW04EDiscBij W ∧
      (∀ z₁ z₂ : ClosedD2, z₁ ≠ z₂ → W.core z₁ = W.core z₂ →
        (z₁ : Euc 2) ∈ OpenD2 ∧ (z₂ : Euc 2) ∈ OpenD2) ∧
      {zz : ClosedD2 × ClosedD2 | zz.1 ≠ zz.2 ∧ W.core zz.1 = W.core zz.2}.Finite ∧
      Set.range W.framing ⊆ Set.range D₀.framing ∪
        ⋃ p, (Set.range (A.F (T.i p)).framing ∪ Set.range (T.g p).framing) := by
  obtain ⟨D, hbij, hclean, hdpfin, hdpopen, hfr, hcore⟩ := swarmW04E_tube_chain T
  have hZ : IsClosed (stage3WhitneyObstacle P A.F) :=
    P.isClosed_K_union_bdy.union (swarmW04E_isClosed_coreUnion A)
  have hcoreZ : ∀ x : ClosedD2, D.core x ∉ stage3WhitneyObstacle P A.F := by
    intro x hx
    rcases hx with (hK | hB) | hF
    · exact Set.disjoint_left.mp D.disjoint_K (D.range_core_subset ⟨x, rfl⟩) hK
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hB
      rcases hcore x with (h | h) | h
      · obtain ⟨z, hz⟩ := h
        exact hD₀bdy z (hz ▸ hB)
      · obtain ⟨p, hp⟩ := mem_iUnion.mp h
        by_cases hlp : l = T.i p
        · rw [hlp] at hl
          exact Set.disjoint_left.mp (A.F_int_disj_bdy (T.i p)) hp hl
        · exact Set.disjoint_left.mp (A.F_disj_bdy_ne (T.i p) l (Ne.symm hlp))
            (Set.image_subset_range _ _ hp) hl
      · obtain ⟨p, hp⟩ := mem_iUnion.mp h
        obtain ⟨w, hw⟩ := hp
        exact hgbdy p w (hw ▸ hB)
    · obtain ⟨i, y, hy⟩ := mem_iUnion.mp hF
      exact hclean x i y hy.symm
  have hb : ∀ p : attachingRegion, b₀.map p ∉ stage3WhitneyObstacle P A.F := fun p hp =>
    Set.disjoint_left.mp b_W.disjoint_obstacle ⟨p, hmap p⟩ hp
  obtain ⟨s, a, hs, hs1, ha, hdisj⟩ := swarmW04E_exists_thin_avoid D hZ hcoreZ hb
  set D₁ := swarmW04EThinDisc D hs hs1 ha with hD₁_def
  have hcore₁ : ∀ x : ClosedD2, (swarmW04CReobstacle D₁ b_W hmap hdisj).core x = D.core x :=
    fun x => swarmW04EThinDisc_core D hs hs1 ha x
  refine ⟨swarmW04CReobstacle D₁ b_W hmap hdisj, fun p => ?_, fun z₁ z₂ hne h => ?_, ?_, ?_⟩
  · rw [swarmW04CReobstacle_extMap]
    exact swarmW04EThinDisc_bij D hs hs1 ha hbij p
  · rw [hcore₁, hcore₁] at h
    exact hdpopen z₁ z₂ hne h
  · refine hdpfin.subset fun zz hzz => ⟨hzz.1, ?_⟩
    have h2 := hzz.2
    rw [hcore₁, hcore₁] at h2
    exact h2
  · rw [swarmW04CReobstacle_framing]
    exact (swarmW04EThinDisc_range_subset D hs hs1 ha).trans hfr

end Assembly

section PushoffFin

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {orient : SmoothOrientation4D M} {α : Type}
  {Dd : α → SwarmW04EDiscPack M K}

lemma swarmW04E_finite_of_equiv {X Y : Type*} {S : Set X} {T : Set Y} (hS : S.Finite)
    (e : Nonempty (S ≃ T)) : T.Finite := by
  obtain ⟨e⟩ := e
  have : Finite S := hS.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_equiv S e)

lemma swarmW04E_finite_swap {X Y Z : Type*} {f : X → Z} {g : Y → Z}
    (h : {ww : X × Y | f ww.1 = g ww.2}.Finite) : {ww : Y × X | g ww.1 = f ww.2}.Finite :=
  (h.image Prod.swap).subset fun ww hw => ⟨ww.swap, hw.symm, Prod.swap_swap _⟩

/-- The invariant of the push-off iteration after `k` steps. -/
structure SwarmW04EPushInv {σ : Type} {n : ℕ} (orient : SmoothOrientation4D M)
    (Dd : α → SwarmW04EDiscPack M K) (Gs : σ ⊕ Fin n → CInfFramedSphere M K) (src : Fin n → σ)
    (k : ℕ) (Gs' : σ ⊕ Fin n → CInfFramedSphere M K) : Prop where
  gen : SwarmW04EGenFamily orient Dd Gs' (swarmW04EActUpTo k)
  orig : ∀ l, Gs' (Sum.inl l) = Gs (Sum.inl l)
  rng : ∀ p : Fin n, p.1 < k →
    Set.range (Gs' (Sum.inr p)).framing ⊆ Set.range (Gs (Sum.inl (src p))).framing
  disc : ∀ p : Fin n, p.1 < k → ∀ a, Nonempty ({q : ClosedD2 × SphereS2 |
      (Dd a).2.core q.1 = (Gs (Sum.inl (src p))).core q.2} ≃
    {q : ClosedD2 × SphereS2 | (Dd a).2.core q.1 = (Gs' (Sum.inr p)).core q.2})
  self_fin : ∀ p : Fin n, p.1 < k → {ww : SphereS2 × SphereS2 |
    ww.1 ≠ ww.2 ∧ (Gs' (Sum.inr p)).core ww.1 = (Gs' (Sum.inr p)).core ww.2}.Finite
  orig_fin : ∀ p : Fin n, p.1 < k → ∀ l, {ww : SphereS2 × SphereS2 |
    (Gs' (Sum.inr p)).core ww.1 = (Gs (Sum.inl l)).core ww.2}.Finite
  push_fin : ∀ p q : Fin n, p.1 < k → q.1 < k → p ≠ q → {ww : SphereS2 × SphereS2 |
    (Gs' (Sum.inr p)).core ww.1 = (Gs' (Sum.inr q)).core ww.2}.Finite

/-- **Push-off family with finiteness.** As `swarmW04E_exists_pushoffs`, and in addition every
push-off has finitely many self-intersections and finitely many intersections with every original
sphere and with every other push-off. -/
theorem swarmW04E_exists_pushoffs_fin [Fintype α] {σ : Type} [Finite σ] [DecidableEq σ] {n : ℕ}
    {Gs : σ ⊕ Fin n → CInfFramedSphere M K}
    (hF : SwarmW04EGenFamily orient Dd Gs (swarmW04EActUpTo 0)) (src : Fin n → σ)
    (hGG : ∀ l l', l ≠ l' → {ww : SphereS2 × SphereS2 |
      (Gs (Sum.inl l)).core ww.1 = (Gs (Sum.inl l')).core ww.2}.Finite)
    (hGself : ∀ l, {ww : SphereS2 × SphereS2 |
      ww.1 ≠ ww.2 ∧ (Gs (Sum.inl l)).core ww.1 = (Gs (Sum.inl l)).core ww.2}.Finite) :
    ∃ Gs' : σ ⊕ Fin n → CInfFramedSphere M K, SwarmW04EPushInv orient Dd Gs src n Gs' := by
  classical
  have hfin : ∀ k : ℕ, {b : σ ⊕ Fin n | swarmW04EActUpTo k b}.Finite := fun _ => Set.toFinite _
  have key : ∀ k : ℕ, k ≤ n → ∃ Gs' : σ ⊕ Fin n → CInfFramedSphere M K,
      SwarmW04EPushInv orient Dd Gs src k Gs' := by
    intro k
    induction k with
    | zero =>
      exact fun _ => ⟨Gs, ⟨hF, fun _ => rfl, fun p hp => absurd hp (Nat.not_lt_zero _),
        fun p hp => absurd hp (Nat.not_lt_zero _), fun p hp => absurd hp (Nat.not_lt_zero _),
        fun p hp => absurd hp (Nat.not_lt_zero _), fun p q hp => absurd hp (Nat.not_lt_zero _)⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨Gs₁, hI⟩ := ih (Nat.le_of_succ_le hk)
      set pk : Fin n := ⟨k, hk⟩ with hpk_def
      set j₀ : σ ⊕ Fin n := Sum.inr pk with hj₀_def
      set i₀ : σ ⊕ Fin n := Sum.inl (src pk) with hi₀_def
      have hi₀ : swarmW04EActUpTo k i₀ := trivial
      have hj₀ : ¬ swarmW04EActUpTo k j₀ := fun h => lt_irrefl k h
      obtain ⟨g, hg_rng, -, hF₂, hg_eq, hg_eG, hg_self, hg_par⟩ :=
        hI.gen.step (hfin k) hi₀ hj₀ isClosed_empty (Set.disjoint_empty _)
      have hsrc : Gs₁ i₀ = Gs (Sum.inl (src pk)) := hI.orig _
      set Gs₂ := Function.update Gs₁ j₀ g with hGs₂_def
      have hnew : Gs₂ (Sum.inr pk) = g := Function.update_self _ _ _
      have hold : ∀ p : Fin n, p.1 < k → Gs₂ (Sum.inr p) = Gs₁ (Sum.inr p) := fun p hp => by
        refine Function.update_of_ne ?_ _ _
        intro h
        have := congrArg Fin.val (Sum.inr_injective h)
        simp only [hpk_def] at this; omega
      have horig : ∀ l, Gs₂ (Sum.inl l) = Gs (Sum.inl l) := fun l => by
        rw [hGs₂_def, Function.update_of_ne (by simp [hj₀_def]), hI.orig l]
      have hsplit : ∀ p : Fin n, p.1 < k + 1 → p = pk ∨ p.1 < k := fun p hp => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hp with h | h
        · exact Or.inr h
        · exact Or.inl (Fin.ext h)
      -- finiteness of the new push-off against original spheres
      have hg_orig : ∀ l, {ww : SphereS2 × SphereS2 | g.core ww.1 = (Gs (Sum.inl l)).core ww.2}.Finite := by
        intro l
        by_cases hl : l = src pk
        · subst hl
          rw [← hsrc]
          exact swarmW04E_finite_of_equiv (by rw [hsrc]; exact hGself _) hg_par
        · have hb : swarmW04EActUpTo k (Sum.inl l : σ ⊕ Fin n) := trivial
          have hne : (Sum.inl l : σ ⊕ Fin n) ≠ i₀ := by simp [hi₀_def, hl]
          have := hg_eG _ hb hne
          rw [hI.orig l] at this
          exact swarmW04E_finite_of_equiv (by rw [hsrc]; exact hGG _ _ (Ne.symm hl)) this
      -- finiteness of the new push-off against earlier push-offs
      have hg_push : ∀ q : Fin n, q.1 < k →
          {ww : SphereS2 × SphereS2 | g.core ww.1 = (Gs₁ (Sum.inr q)).core ww.2}.Finite := by
        intro q hq
        have hb : swarmW04EActUpTo k (Sum.inr q : σ ⊕ Fin n) := hq
        have hne : (Sum.inr q : σ ⊕ Fin n) ≠ i₀ := by simp [hi₀_def]
        have e := hg_eG _ hb hne
        refine swarmW04E_finite_of_equiv ?_ e
        rw [hsrc]
        exact swarmW04E_finite_swap (hI.orig_fin q hq (src pk))
      refine ⟨Gs₂, ⟨?_, horig, fun p hp => ?_, fun p hp a => ?_, fun p hp => ?_, fun p hp l => ?_,
        fun p q hp hq hpq => ?_⟩⟩
      · refine hF₂.congr_act fun b => ?_
        rcases b with l | p
        · exact ⟨fun _ => trivial, fun _ => Or.inl trivial⟩
        · change (p.1 < k ∨ Sum.inr p = j₀) ↔ p.1 < k + 1
          constructor
          · rintro (h | h)
            · omega
            · rw [hj₀_def] at h
              have := congrArg Fin.val (Sum.inr_injective h)
              simp [hpk_def] at this; omega
          · intro h
            rcases hsplit p h with h' | h'
            · right; rw [h']
            · exact Or.inl h'
      · rcases hsplit p hp with rfl | h
        · rw [hnew, ← hsrc]; exact hg_rng
        · rw [hold p h]; exact hI.rng p h
      · rcases hsplit p hp with rfl | h
        · rw [hnew, ← hsrc]; exact hg_eq a
        · rw [hold p h]; exact hI.disc p h a
      · rcases hsplit p hp with rfl | h
        · rw [hnew]
          exact swarmW04E_finite_of_equiv (by rw [hsrc]; exact hGself _) hg_self
        · rw [hold p h]; exact hI.self_fin p h
      · rcases hsplit p hp with rfl | h
        · rw [hnew]; exact hg_orig l
        · rw [hold p h]; exact hI.orig_fin p h l
      · rcases hsplit p hp with rfl | h₁ <;> rcases hsplit q hq with rfl | h₂
        · exact absurd rfl hpq
        · rw [hnew, hold q h₂]; exact hg_push q h₂
        · rw [hnew, hold p h₁]; exact swarmW04E_finite_swap (hg_push p h₁)
        · rw [hold p h₁, hold q h₂]; exact hI.push_fin p q h₁ h₂ hpq
  exact key n le_rfl

end PushoffFin

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarmW04E_whitney_of_tubeData
#print axioms Poincare4DModern.Core.swarmW04E_exists_pushoffs_fin
