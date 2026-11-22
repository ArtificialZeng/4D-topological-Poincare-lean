import I4SStage2Reduction

/-!
# LEAD-R17-H1-I4S2, T1: compiled route evidence for the Stage 2 residue

* `i4AllowedR22_*`: the frozen move predicate ignores the placement, so `.mixed s`
  (half-disk core, face in `V_s`) and `.half s` two-handles are allowed moves of
  `I4Stage2ArchFreeR23`.  Route B is NOT closed by the move predicate.
* `exists_spanning_avoiding`: against any proper submodule `G` of a finitely spanned
  `ℤ`-module there is a finite nonempty spanning set (one element larger than a given
  one) none of whose members lies in `G`.
* `controlled_step_forces_top`: an exact consequence of the FORM of the residue
  `I4S.I4Stage2ControlledGeneratorStep`: on every tail satisfying its hypotheses, every
  submodule containing all classes killable by an admissible interior site is `⊤`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.H1.Handle.I4T
open Poincare4D.H1 Poincare4D.H1.Handle I4C I4S
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## 1. Which placements the frozen target allows -/

theorem i4AllowedR22_iff (m : Mode) (p : Placement) (k : ℕ) :
    i4AllowedR22 m p k ↔ m = .subtract ∧ (k = 1 ∨ k = 2) := Iff.rfl

/-- Half-disk two-handles (core face in `V_s`, curved arc in the frontier) are allowed. -/
theorem i4AllowedR22_mixed_two (s : Side) : i4AllowedR22 .subtract (.mixed s) 2 :=
  ⟨rfl, Or.inr rfl⟩

/-- Side two-handles (core in `V_s`) are allowed. -/
theorem i4AllowedR22_half_two (s : Side) : i4AllowedR22 .subtract (.half s) 2 :=
  ⟨rfl, Or.inr rfl⟩

theorem i4AllowedR22_interior_two : i4AllowedR22 .subtract .interior 2 :=
  ⟨rfl, Or.inr rfl⟩

/-! ## 2. The adversarial spanning set -/

/-- Against a proper submodule there is a spanning set avoiding it, at most one
element larger than a given spanning set. -/
theorem exists_spanning_avoiding {M : Type*} [AddCommGroup M] [Module ℤ M]
    (G : Submodule ℤ M) (hG : G ≠ ⊤) (s₀ : Finset M)
    (hs₀ : Submodule.span ℤ (s₀ : Set M) = ⊤) :
    ∃ s : Finset M, s.Nonempty ∧ s.card ≤ s₀.card + 1 ∧
      Submodule.span ℤ (s : Set M) = ⊤ ∧ ∀ g ∈ s, g ∉ G := by
  classical
  obtain ⟨h, hh⟩ : ∃ h, h ∉ G := by
    by_contra hc
    push_neg at hc
    exact hG (eq_top_iff.mpr fun x _ => hc x)
  let f : M → M := fun x => if x ∈ G then x + h else x
  refine ⟨insert h (s₀.image f), Finset.insert_nonempty _ _, ?_, ?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  · apply eq_top_iff.mpr
    rw [← hs₀]
    apply Submodule.span_le.mpr
    intro x hx
    have hhs : h ∈ Submodule.span ℤ ((insert h (s₀.image f) : Finset M) : Set M) :=
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    have hfx : f x ∈ Submodule.span ℤ ((insert h (s₀.image f) : Finset M) : Set M) :=
      Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_coe.mp hx))))
    by_cases hxG : x ∈ G
    · have hx' : x = f x - h := by simp [f, hxG]
      show x ∈ (Submodule.span ℤ ((insert h (s₀.image f) : Finset M) : Set M) : Set M)
      rw [hx']
      exact Submodule.sub_mem _ hfx hhs
    · have hfx' : f x = x := by simp [f, hxG]
      rw [hfx'] at hfx
      exact hfx
  · intro g hg
    rw [Finset.mem_insert, Finset.mem_image] at hg
    rcases hg with rfl | ⟨x, _, rfl⟩
    · exact hh
    · by_cases hxG : x ∈ G
      · have hfx' : f x = x + h := by simp [f, hxG]
        rw [hfx']
        intro hxh
        apply hh
        have := G.sub_mem hxh hxG
        rwa [add_sub_cancel_left] at this
      · have hfx' : f x = x := by simp [f, hxG]
        rw [hfx']
        exact hxG

/-- If a member property must be met by every finite spanning set, every
submodule containing all members with the property is `⊤`. -/
theorem member_property_forces_top {M : Type*} [AddCommGroup M] [Module ℤ M]
    (Pm : M → Prop) (G : Submodule ℤ M) (hPG : ∀ g, Pm g → g ∈ G)
    (s₀ : Finset M) (hs₀ : Submodule.span ℤ (s₀ : Set M) = ⊤)
    (hres : ∀ s : Finset M, s.Nonempty → Submodule.span ℤ (s : Set M) = ⊤ → ∃ g ∈ s, Pm g) :
    G = ⊤ := by
  by_contra hG
  obtain ⟨s, hne, -, hspan, hav⟩ := exists_spanning_avoiding G hG s₀ hs₀
  obtain ⟨g, hg, hP⟩ := hres s hne hspan
  exact hav g hg (hPG g hP)

/-- The brief's example, compiled: `{(1,1),(0,1)}` spans `ℤ²` and avoids `ℤ × 0`. -/
theorem z2_adversarial_spanning :
    Submodule.span ℤ ({((1:ℤ), (1:ℤ)), ((0:ℤ), (1:ℤ))} : Set (ℤ × ℤ)) = ⊤ ∧
    ((1:ℤ), (1:ℤ)) ∉ Submodule.span ℤ ({((1:ℤ), (0:ℤ))} : Set (ℤ × ℤ)) ∧
    ((0:ℤ), (1:ℤ)) ∉ Submodule.span ℤ ({((1:ℤ), (0:ℤ))} : Set (ℤ × ℤ)) := by
  refine ⟨eq_top_iff.mpr fun v _ => ?_, ?_, ?_⟩
  · obtain ⟨a, b⟩ := v
    have h : ((a, b) : ℤ × ℤ) = a • ((1:ℤ), (1:ℤ)) + (b - a) • ((0:ℤ), (1:ℤ)) := by
      ext <;> simp
    rw [h]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    have := congrArg Prod.snd hc
    simp at this
  · rw [Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    have := congrArg Prod.snd hc
    simp at this

/-! ## 3. What the residue forces on an actual tail -/

/-- The member clause of the residue, for one class `g`. -/
def InteriorKillable (R : OriginalRealization U) (m n b₂ : ℕ) (X : Set (W U))
    (N : NeatFrontier U X) (g : integralRelativeHomology 2 (minusBoundary n X)) : Prop :=
  ∃ S : Fin 1 → HandleSiteR2 X N .subtract,
    (S 0).k = 2 ∧ (S 0).placement = .interior ∧
    ∃ O : Set (W U), IsOpen O ∧ (S 0).disk ⊆ O ∧
      closure O ⊆ band R m b₂ ∩ interiorStratum U ∧
      ∀ Res : HandleResultR2 X N .subtract S O,
        integralRelativeHomologyMap 2 (ContinuousMap.id X)
          (subset_minusBoundary_traceMinus n Res.nested) g = 0 ∧
        Stage2BandState R m n b₂ Res.tail

/-- Exact consequence of the residue's form: on any tail meeting its hypotheses, a
submodule containing every interior-killable class is everything.  Hence, if the
interior-killable classes lie in the frontier-disk subgroup `G₀` and `G₀ ≠ ⊤` on one
such tail, the residue is false (no further geometry needed for the logical step). -/
theorem controlled_step_forces_top (R : OriginalRealization U)
    (hStep : I4Stage2ControlledGeneratorStep R) {m n b₂ : ℕ} (hn : 0 < n)
    {X : Set (W U)} (N : NeatFrontier U X) (hX : IsClosed X)
    (hAbove : X ⊆ {x | R.inputs.level m < R.function x}) (hInv : InvUpTo 3 n X)
    (hMeet : ComponentsMeetFrontier U (minusSide n) X)
    (hFront : FrontierComponentsMeetSide U (minusSide n) X)
    (hState : Stage2BandState R m n b₂ X)
    (hNZ : ¬ Subsingleton (integralRelativeHomology 2 (minusBoundary n X)))
    {r : ℕ} (hGen : H2GenBound n r X)
    (G : Submodule ℤ (integralRelativeHomology 2 (minusBoundary n X)))
    (hKG : ∀ g, InteriorKillable R m n b₂ X N g → g ∈ G) : G = ⊤ := by
  obtain ⟨s₀, -, hs₀⟩ := hGen
  exact member_property_forces_top _ G hKG s₀ hs₀ fun s hne hspan =>
    hStep m n b₂ hn X N hX hAbove hInv hMeet hFront hState hNZ s hne hspan

/-- Conversely the residue holds at a tail as soon as EVERY class is interior-killable
(in particular `g = 0` is always a legal choice of member when `0 ∈ s`). -/
theorem controlled_step_at_of_all_killable (R : OriginalRealization U) {m n b₂ : ℕ}
    {X : Set (W U)} (N : NeatFrontier U X)
    (hAll : ∀ g, InteriorKillable R m n b₂ X N g)
    (s : Finset (integralRelativeHomology 2 (minusBoundary n X))) (hne : s.Nonempty) :
    ∃ g ∈ s, InteriorKillable R m n b₂ X N g := by
  obtain ⟨g, hg⟩ := hne
  exact ⟨g, hg, hAll g⟩

end Poincare4D.H1.Handle.I4T
