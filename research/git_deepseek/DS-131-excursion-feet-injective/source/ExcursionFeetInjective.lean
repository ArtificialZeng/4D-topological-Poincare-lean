import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Disjoint
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Set.Defs

noncomputable section
set_option autoImplicit false
open Set Function

/-! # Injectivity of the new excursion endpoint feet

Let `gamma : Fin N → ℝ → M` be finitely many original disjoint core arcs,
each injective on `Icc 0 1`, with distinct parents having disjoint actual
images of `Icc 0 1`.  For each parent `i` let `l i u < r i u` be finitely
many nonempty excursion intervals inside `[0,1]`, strictly separated in the
sense `r i u < l i v` whenever `u < v`.

The new feet are the actual points `gamma i (l i u)` and `gamma i (r i u)`.
This module proves, with no desired global foot injectivity or disjoint
neighbourhood input and with no global injectivity of `gamma`, that these
finitely many dependent feet are globally injective.

The proof has two checkpoints.  First, the scalar endpoint time
`(u,b) ↦ if b then r i u else l i u` is injective from the strict separation
of the intervals and `l i u < r i u`.  Second, two feet with different
parents cannot coincide because they lie in the two disjoint actual images,
while two feet with the same parent are equal only if their scalar endpoint
times are equal (original `InjOn`), hence only if the dependent indices and
the endpoint bits agree. -/

/-- The scalar time of the endpoint selected by a dependent interval index
and a bit: `true` selects the right endpoint `r`, `false` the left endpoint
`l`. -/
def endpointTime {n : ℕ} (l r : Fin n → ℝ) : Fin n × Bool → ℝ :=
  fun p => if p.2 then r p.1 else l p.1

/-- Strictly ordered intervals have strictly ordered endpoint times.  Every
left endpoint is at most the right endpoint of its own interval, and the
right endpoint of the earlier interval is strictly below the left endpoint of
the later interval. -/
theorem endpointTime_lt_of_lt {n : ℕ} {l r : Fin n → ℝ}
    (hlt : ∀ u, l u < r u)
    (hsep : ∀ u v, u < v → r u < l v)
    {u v : Fin n} (huv : u < v) (b c : Bool) :
    (if b then r u else l u) < (if c then r v else l v) := by
  have hleft : (if b then r u else l u) ≤ r u := by
    cases b
    · exact le_of_lt (hlt u)
    · exact le_rfl
  have hright : l v ≤ (if c then r v else l v) := by
    cases c
    · exact le_rfl
    · exact le_of_lt (hlt v)
  exact lt_of_le_of_lt hleft (lt_of_lt_of_le (hsep u v huv) hright)

/-- **Checkpoint 1.**  The scalar endpoint time of finitely many strictly
separated nonempty intervals is injective. -/
theorem endpointTime_injective {n : ℕ} {l r : Fin n → ℝ}
    (hlt : ∀ u, l u < r u)
    (hsep : ∀ u v, u < v → r u < l v) :
    Injective (endpointTime l r) := by
  intro p q hpq
  rcases p with ⟨u, b⟩
  rcases q with ⟨v, c⟩
  have hpqif : (if b then r u else l u) = (if c then r v else l v) := by
    simpa [endpointTime] using hpq
  by_cases huv : u = v
  · subst v
    cases b <;> cases c
    · rfl
    · exact absurd (by simpa using hpqif) (ne_of_lt (hlt u))
    · exact absurd (by simpa using hpqif.symm) (ne_of_lt (hlt u))
    · rfl
  · rcases lt_or_gt_of_ne huv with huv | hvu
    · have h := endpointTime_lt_of_lt hlt hsep huv b c
      rw [hpqif] at h
      exact absurd h (lt_irrefl _)
    · have h := endpointTime_lt_of_lt hlt hsep hvu c b
      rw [hpqif] at h
      exact absurd h (lt_irrefl _)

/-- The dependent index of a new excursion foot: the original parent, one of
that parent's finitely many excursion intervals, and the endpoint bit. -/
abbrev FootIndex (N : ℕ) (n : Fin N → ℕ) : Type :=
  ((i : Fin N) × Fin (n i)) × Bool

/-- The actual foot in `M`: the original arc `gamma i` evaluated at the
chosen endpoint of the chosen excursion interval. -/
def foot {M : Type*} {N : ℕ} (gamma : Fin N → ℝ → M) (n : Fin N → ℕ)
    (l r : (i : Fin N) → Fin (n i) → ℝ) (p : FootIndex N n) : M :=
  gamma p.1.1 (endpointTime (l p.1.1) (r p.1.1) (p.1.2, p.2))

/-- **Checkpoint 2.**  The finitely many new endpoint feet cut from the same
original disjoint core arcs are globally injective.

No global injectivity of `gamma`, no desired global foot injectivity, and no
disjoint-neighbourhood conclusion are assumed.  Different parents are
separated by their given disjoint actual `Icc` images; the same parent is
handled by `gamma i` being injective on `Icc 0 1`, Checkpoint 1, and
dependent index extensionality. -/
theorem foot_injective {M : Type*} {N : ℕ}
    (gamma : Fin N → ℝ → M) (n : Fin N → ℕ)
    (l r : (i : Fin N) → Fin (n i) → ℝ)
    (hlt : ∀ i u, l i u < r i u)
    (hsep : ∀ i u v, u < v → r i u < l i v)
    (hleft : ∀ i u, 0 ≤ l i u)
    (hright : ∀ i u, r i u ≤ 1)
    (hgamma : ∀ i, InjOn (gamma i) (Icc (0 : ℝ) 1))
    (hdisj : ∀ i j, i ≠ j →
      Disjoint (gamma i '' Icc (0 : ℝ) 1) (gamma j '' Icc (0 : ℝ) 1)) :
    Injective (foot gamma n l r) := by
  intro p q hpq
  rcases p with ⟨⟨i, u⟩, b⟩
  rcases q with ⟨⟨j, v⟩, c⟩
  have hpq' : gamma i (if b then r i u else l i u) =
      gamma j (if c then r j v else l j v) := by
    simpa [foot, endpointTime] using hpq
  have hmem : ∀ (i : Fin N) (u : Fin (n i)) (b : Bool),
      (if b then r i u else l i u) ∈ Icc (0 : ℝ) 1 := by
    intro i u b
    cases b
    · exact ⟨hleft i u, le_trans (le_of_lt (hlt i u)) (hright i u)⟩
    · exact ⟨le_trans (hleft i u) (le_of_lt (hlt i u)), hright i u⟩
  by_cases hij : i = j
  · subst j
    have hscalar : (if b then r i u else l i u) =
        (if c then r i v else l i v) :=
      hgamma i (hmem i u b) (hmem i v c) hpq'
    have hpair : (u, b) = (v, c) := by
      apply endpointTime_injective (fun u => hlt i u)
        (fun u v huv => hsep i u v huv)
      simpa [endpointTime] using hscalar
    cases hpair
    rfl
  · have hx1 : gamma i (if b then r i u else l i u) ∈
        gamma i '' Icc (0 : ℝ) 1 :=
      mem_image_of_mem _ (hmem i u b)
    have hx2 : gamma i (if b then r i u else l i u) ∈
        gamma j '' Icc (0 : ℝ) 1 := by
      rw [hpq']
      exact mem_image_of_mem _ (hmem j v c)
    exfalso
    exact (Set.disjoint_left.mp (hdisj i j hij)) hx1 hx2

end
