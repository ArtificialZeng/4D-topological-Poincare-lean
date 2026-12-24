import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.IntervalLocalTriviality
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.HalfIntervalTriviality

noncomputable section

/-! Actual finite gluing along the time subdivision from the local microbundle charts. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle

open Set Topology TopologicalSpace
open scoped ContinuousMap unitInterval

variable {E B T A : Type*} [TopologicalSpace E] [Zero E]
  [TopologicalSpace B] [TopologicalSpace T] [TopologicalSpace A]

/-- A trivial microbundle germ stays trivial after actual pullback. -/
theorem IsTrivial.pullback {ξ : Microbundle E B T} (hξ : ξ.IsTrivial) (f : C(A, B)) :
    (pullback ξ f).IsTrivial := by
  obtain ⟨g⟩ := hξ
  let h : GermEquiv (Microbundle.pullback (trivial E B) f) (trivial E A) :=
    { chart := (pullbackTrivialHomeomorph f).toOpenPartialHomeomorph
      section_mem_source := fun _ ↦ mem_univ _
      map_section := fun _ ↦ rfl
      projection_eq := fun _ _ ↦ rfl }
  exact ⟨(g.pullback f).trans h⟩

private theorem trivial_of_factor {A' : Type*} [TopologicalSpace A']
    (ξ : Microbundle E B T) (f : C(A, B)) (g : C(A', B)) (j : C(A, A'))
    (hj : g.comp j = f) (hg : (pullback ξ g).IsTrivial) :
    (pullback ξ f).IsTrivial := by
  subst f
  exact IsTrivial.of_germEquiv (pullbackCompositionGermEquiv ξ g j).symm (hg.pullback j)

/-- Restriction to an open base neighbourhood, retaining the entire closed time interval. -/
def intervalNeighbourhoodInclusion (V : Opens B) : C(V × unitInterval, B × unitInterval) :=
  ⟨fun p ↦ (p.1.val, p.2),
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd⟩

section FiniteDimensional

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem glue_interval_prefix (ξ : Microbundle F (B × unitInterval) T)
    (V : Opens B) (s t : unitInterval)
    (hs : (pullback ξ (intervalPieceInclusion V 0 s)).IsTrivial)
    (ht : (pullback ξ (intervalPieceInclusion V s t)).IsTrivial) :
    (pullback ξ (intervalPieceInclusion V 0 t)).IsTrivial := by
  let X := V × Icc (0 : unitInterval) t
  let f : C(X, B × unitInterval) := intervalPieceInclusion V 0 t
  let C₀ : Set X := {p | p.2.val ≤ s}
  let C₁ : Set X := {p | s ≤ p.2.val}
  let i₀ : C(C₀, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let i₁ : C(C₁, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let j₀ : C(C₀, V × Icc (0 : unitInterval) s) :=
    ⟨fun p ↦ (p.val.1, ⟨p.val.2.val, p.val.2.property.1, p.property⟩),
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)⟩
  let j₁ : C(C₁, V × Icc s t) :=
    ⟨fun p ↦ (p.val.1, ⟨p.val.2.val, p.property, p.val.2.property.2⟩),
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)⟩
  have h₀ : (pullback (pullback ξ f) i₀).IsTrivial := by
    apply IsTrivial.of_germEquiv (pullbackCompositionGermEquiv ξ f i₀)
    exact trivial_of_factor ξ (f.comp i₀) (intervalPieceInclusion V 0 s) j₀ rfl hs
  have h₁ : (pullback (pullback ξ f) i₁).IsTrivial := by
    apply IsTrivial.of_germEquiv (pullbackCompositionGermEquiv ξ f i₁)
    exact trivial_of_factor ξ (f.comp i₁) (intervalPieceInclusion V s t) j₁ rfl ht
  let r : C(X, X) :=
    ⟨fun p ↦ (p.1, ⟨min p.2.val s, le_min p.2.property.1 (bot_le : 0 ≤ s),
      (min_le_left _ _).trans p.2.property.2⟩),
      continuous_fst.prodMk
        (((continuous_subtype_val.comp continuous_snd).min continuous_const).subtype_mk _)⟩
  apply isTrivial_of_closed_retraction_cover (pullback ξ f) C₀ C₁
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd))
    (eq_univ_iff_forall.mpr fun p ↦ le_total p.2.val s) r
    (fun p hp ↦ Prod.ext rfl (Subtype.ext (min_eq_left hp)))
    (fun p ↦ min_le_right p.2.val s)
    (by intro p hp; change s ≤ min p.2.val s; exact le_min hp le_rfl) h₀ h₁

/-- Milnor's local interval triviality is produced by finite subdivision and actual
two-closed-piece gluing. Only the original local microbundle charts are inputs. -/
theorem exists_local_interval_trivialization
    (ξ : Microbundle F (B × unitInterval) T) (b : B) :
    ∃ V : Opens B, b ∈ V ∧ (pullback ξ (intervalNeighbourhoodInclusion V)).IsTrivial := by
  obtain ⟨V, hb, t, ht0, hmono, ⟨N, hN⟩, hpiece⟩ :=
    exists_local_finite_interval_trivializations ξ b
  have hprefix (n : ℕ) : (pullback ξ (intervalPieceInclusion V 0 (t (n + 1)))).IsTrivial := by
    induction n with
    | zero =>
      have h := hpiece 0
      rw [ht0] at h
      exact h
    | succ n ih =>
      exact glue_interval_prefix ξ V (t (n + 1)) (t (n + 1 + 1))
        ih (hpiece (n + 1))
  have hwhole : (pullback ξ (intervalPieceInclusion V 0 1)).IsTrivial := by
    have h := hprefix N
    rw [hN (N + 1) (Nat.le_succ _)] at h
    exact h
  let j : C(V × unitInterval, V × Icc (0 : unitInterval) 1) :=
    ⟨fun p ↦ (p.1, ⟨p.2, bot_le, le_top⟩),
      continuous_fst.prodMk (continuous_snd.subtype_mk _)⟩
  exact ⟨V, hb, trivial_of_factor ξ (intervalNeighbourhoodInclusion V)
    (intervalPieceInclusion V 0 1) j rfl hwhole⟩

end FiniteDimensional

end PunctureSmoothing.Microbundle
