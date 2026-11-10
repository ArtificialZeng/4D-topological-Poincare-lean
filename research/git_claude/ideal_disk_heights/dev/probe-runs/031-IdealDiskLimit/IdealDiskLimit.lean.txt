import IdealDiskLimitTarget
import IdealDiskHoles

/-!
# Ideal design P5b-3b: the limit elements meet the disks in at most one point (proof)

`idealDiskLimit_holds : idealDiskLimitTarget`.

The words a height is on form a chain (`onWord_comparable`), closed under prefixes, and the selected tubes are
nested along it (`chain_nested`).

* `limit_point`: a point of the disk of `(e, p)` in the limit set has `t` on `e`; `p` is the selected tube (another
  tube over `e` has its capsule in a different sub-solid-torus); the point is a hatch point (it lies in the tube
  selected one level deeper, a proper descendant); and for every deeper word on `t` the hatch point lies in the core
  tube of the selected descendant.
* Same word: both points are in the limit set `Γ` of the one disk (`mem_limit_gamma`), where the height is
  injective (`IsDiskHeight`).
* A proper prefix: the separation clause of the disk family gives different heights.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking.Whitehead (stageT spanMap spanDomain hatchHomeo truncDisk Ambient
  truncDisk_subset_spanDomain)
open DS045CantorGapIntervals (closedGap leftEndpoint rightEndpoint)
open Poincare4D.DigitPieceHeights (OnSide onSide_unique)

/-! ### The chain of words of a height -/

theorem onWord_prefix {e w : List Bool} {t : ℝ} (h : OnWord [] (e ++ w) t) : OnWord [] e t :=
  fun u d hu => h u d (hu.trans (List.prefix_append e w))

theorem onWord_rel {e w : List Bool} {t : ℝ} (h : OnWord [] (e ++ w) t) : OnWord e w t := by
  intro u' d hu'
  obtain ⟨v, hv⟩ := hu'
  exact h (e ++ u') d ⟨v, by rw [← hv]; simp⟩

theorem onWord_comparable {e e' : List Bool} {t : ℝ} (h : OnWord [] e t) (h' : OnWord [] e' t) :
    e <+: e' ∨ e' <+: e := by
  rcases prefix_or_split e e' with h1 | h1 | ⟨c, d, d', v, v', rfl, rfl, hdd⟩
  · exact Or.inl h1
  · exact Or.inr h1
  · exact absurd (onSide_unique (h c d ⟨v, by simp⟩) (h' c d' ⟨v', by simp⟩)) hdd

theorem chain_nested {sel : List Bool → List Step} {t : ℝ}
    (hsel : ∀ (e : List Bool) (d : Bool), OnWord [] (e ++ [d]) t → sel e <+: sel (e ++ [d])) (e : List Bool) :
    ∀ w : List Bool, OnWord [] (e ++ w) t → sel e <+: sel (e ++ w) := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro _
    exact ⟨[], by rw [List.append_nil, List.append_nil]⟩
  | append_singleton w d ih =>
    intro h
    rw [← List.append_assoc] at h ⊢
    exact (ih (onWord_prefix h)).trans (hsel (e ++ w) d h)

section

variable {P : List Bool → Set (List Step)} {ρ ε κ : List Bool → ℝ} {W : List Bool → List Step → ℝ}
  {θ : List Bool → List Step → ℝ × ℝ → ℝ}

/-- **A point of a placed disk in a limit set.** -/
theorem limit_point (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ) {t : ℝ}
    {sel : List Bool → List Step} (hdeep : ∀ n : ℕ, ∃ e : List Bool, e.length = n ∧ OnWord [] e t)
    (hselP : ∀ e : List Bool, OnWord [] e t → sel e ∈ P e)
    (hsel : ∀ (e : List Bool) (d : Bool), OnWord [] (e ++ [d]) t → sel e <+: sel (e ++ [d]))
    {e : List Bool} {p : List Step} (hp : p ∈ P e) {X : Ambient} (hX : X ∈ placedDisk p (θ e p))
    (hL : X ∈ limitSet t sel) :
    OnWord [] e t ∧ p = sel e ∧ ∃ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 ∧
      X = ((placeOf p (spanMap (hatchHomeo h z))).1, θ e p (hatchHomeo h z),
        (placeOf p (spanMap (hatchHomeo h z))).2) ∧
      θ e p (hatchHomeo h z) = t ∧
      ∀ w : List Bool, OnWord [] (e ++ w) t → ∃ r : List Step, sel (e ++ w) = p ++ r ∧
        r ∈ relBelow P e p w ∧ spanMap (hatchHomeo h z) ∈ coreTube (lastSign p) r := by
  obtain ⟨-, -, -, -, hhatch, hcore, -⟩ := idealDiskSpatial_holds
  obtain ⟨x, hx, rfl⟩ := mem_placedDisk hX
  obtain ⟨hLt, hLs⟩ := hL
  have hT : θ e p x = t := hLt
  have hxd := truncDisk_subset_spanDomain 2 hx
  have hone : OnWord [] e t := by
    intro u d hu
    have h1 := onSide_height hρ hF hp x u d hu
    rw [hT] at h1
    exact h1
  have hS : ∀ e₂ : List Bool, OnWord [] e₂ t → placeOf p (spanMap x) ∈ pathMap (sel e₂) '' stageT :=
    fun e₂ h₂ => hLs e₂ h₂
  have hpsel : p = sel e := by
    by_contra hne'
    obtain ⟨a, s₁, s₂, u, u', e1, e2, hn, hk⟩ := hP.anti e p hp (sel e) (hselP e hone) hne'
    have h1 : placeOf p (spanMap x) ∈ placeOf (a ++ s₁ :: u) '' (spanMap '' spanDomain) := by
      rw [← e1]
      exact ⟨_, ⟨x, hxd, rfl⟩, rfl⟩
    have h2 : placeOf p (spanMap x) ∈ pathMap (a ++ s₂ :: u') '' stageT := by
      rw [← e2]
      exact hS e hone
    exact Set.disjoint_left.1 (disjoint_capsule_tube a s₁ s₂ u u' hn hk) h1 h2
  have hpne : p ≠ [] := fun h => hne e (h ▸ hp)
  have hnest := chain_nested hsel e
  -- the selected tube one level deeper is a proper descendant
  obtain ⟨e₁, he₁len, he₁⟩ := hdeep (e.length + 1)
  have hpre : e <+: e₁ := by
    rcases onWord_comparable hone he₁ with h | h
    · exact h
    · exfalso
      have := h.length_le
      omega
  obtain ⟨w₁, rfl⟩ := hpre
  have hw₁ : w₁ ≠ [] := by
    rintro rfl
    rw [List.append_nil] at he₁len
    omega
  obtain ⟨r₁, hr₁⟩ := hnest w₁ he₁
  rw [← hpsel] at hr₁
  have hr₁ne : r₁ ≠ [] := by
    rintro rfl
    rw [List.append_nil] at hr₁
    obtain ⟨p₀, hp₀, r, hpr, hr, huniq⟩ := hP.ancestor e w₁ (sel (e ++ w₁)) (hselP _ he₁)
    have h0 : p = p₀ := huniq p hp ⟨[], by rw [List.append_nil]; exact hr₁⟩
    have h1 : p₀ ++ r = p₀ := by rw [← hpr, ← hr₁, h0]
    exact hr hw₁ (List.append_right_eq_self.1 h1)
  have hopen : placeOf p (spanMap x) ∈ pathMap p '' ((univ : Set Real.Angle) ×ˢ ball (0 : ℂ) 2) := by
    have h1 := hS _ he₁
    rw [← hr₁] at h1
    exact tube_append_subset_open p hr₁ne h1
  obtain ⟨h, z, hz, rfl⟩ := hhatch p hpne x hx hopen
  refine ⟨hone, hpsel, h, z, hz, rfl, hT, ?_⟩
  intro w hw
  obtain ⟨r, hr⟩ := hnest w hw
  rw [← hpsel] at hr
  refine ⟨r, hr.symm, ?_, ?_⟩
  · show p ++ r ∈ P (e ++ w)
    rw [hr]
    exact hselP _ hw
  · have h1 := hS _ hw
    rw [← hr] at h1
    exact hcore p hpne r _ hxd h1

/-- Such a hatch point lies in the limit set of its disk. -/
theorem mem_limit_gamma {t : ℝ} {sel : List Bool → List Step}
    (hdeep : ∀ n : ℕ, ∃ e : List Bool, e.length = n ∧ OnWord [] e t) {e : List Bool} {p : List Step}
    (hone : OnWord [] e t) {h₀ : Bool} {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ 2) (hT₀ : θ e p (hatchHomeo h₀ z₀) = t)
    (hall₀ : ∀ w : List Bool, OnWord [] (e ++ w) t → ∃ r : List Step, sel (e ++ w) = p ++ r ∧
      r ∈ relBelow P e p w ∧ spanMap (hatchHomeo h₀ z₀) ∈ coreTube (lastSign p) r) :
    hatchHomeo h₀ z₀ ∈ {q : ℝ × ℝ | ∃ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 ∧ q = hatchHomeo h z ∧
      ∀ j : ℕ, ∃ (w : List Bool) (r : List Step), w.length = j ∧ r ∈ relBelow P e p w ∧
        spanMap q ∈ coreTube (lastSign p) r ∧ OnWord e w (θ e p q)} := by
  refine ⟨h₀, z₀, hz₀, rfl, fun j => ?_⟩
  obtain ⟨ej, hlen, hej⟩ := hdeep (e.length + j)
  have hpre : e <+: ej := by
    rcases onWord_comparable hone hej with h | h
    · exact h
    · have h1 := h.length_le
      have h2 : ej = e := h.eq_of_length (by omega)
      rw [h2]
  obtain ⟨w, rfl⟩ := hpre
  obtain ⟨r, -, hrmem, hrcore⟩ := hall₀ w hej
  refine ⟨w, r, ?_, hrmem, hrcore, ?_⟩
  · rw [List.length_append] at hlen
    omega
  · rw [hT₀]
    exact onWord_rel hej

end

/-- **The limit elements meet the disks in at most one point** (frozen `idealDiskLimitTarget`). -/
theorem idealDiskLimit_holds : idealDiskLimitTarget := by
  intro P hP hne ρ ε κ W θ hρ hF t sel hdeep hselP hsel
  have key : ∀ (e e' : List Bool) (p p' : List Step), e <+: e' → p ∈ P e → p' ∈ P e' → ∀ X X' : Ambient,
      X ∈ placedDisk p (θ e p) → X ∈ limitSet t sel → X' ∈ placedDisk p' (θ e' p') → X' ∈ limitSet t sel →
      X = X' := by
    intro e e' p p' hpre hp hp' X X' hX hL hX' hL'
    obtain ⟨hone, hpsel, h, z, hz, rfl, hT, hall⟩ := limit_point hP hne hρ hF hdeep hselP hsel hp hX hL
    obtain ⟨hone', hpsel', h', z', hz', rfl, hT', hall'⟩ :=
      limit_point hP hne hρ hF hdeep hselP hsel hp' hX' hL'
    by_cases hee : e = e'
    · subst hee
      have hpp : p' = p := hpsel'.trans hpsel.symm
      subst hpp
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hinj⟩ := hF.2.1 e _ hp
      have hxx : hatchHomeo h z = hatchHomeo h' z' :=
        hinj (mem_limit_gamma hdeep hone hz hT hall) (mem_limit_gamma hdeep hone hz' hT' hall')
          (hT.trans hT'.symm)
      rw [hxx]
    · exfalso
      obtain ⟨w', rfl⟩ := hpre
      have hw' : w' ≠ [] := fun h => hee (by rw [h, List.append_nil])
      obtain ⟨w, d, rfl⟩ := list_exists_concat hw'
      rw [← List.append_assoc] at hp' hT' hone'
      obtain ⟨r₀, -, hr₀mem, hr₀core⟩ := hall w (onWord_prefix hone')
      have hon : OnWord e w (θ e p (hatchHomeo h z)) := by
        rw [hT]
        exact onWord_rel (onWord_prefix hone')
      exact (hF.2.2.1 e w d p hp r₀ hr₀mem h z hz hr₀core hon).2 p' hp' (hatchHomeo h' z')
        (hT.trans hT'.symm)
  intro X hXm X' hXm'
  obtain ⟨hL, hXu⟩ := hXm
  obtain ⟨hL', hXu'⟩ := hXm'
  obtain ⟨e, hXe⟩ := mem_iUnion.1 hXu
  obtain ⟨p, hp, hX⟩ := mem_iUnion₂.1 hXe
  obtain ⟨e', hXe'⟩ := mem_iUnion.1 hXu'
  obtain ⟨p', hp', hX'⟩ := mem_iUnion₂.1 hXe'
  have hone := (limit_point hP hne hρ hF hdeep hselP hsel hp hX hL).1
  have hone' := (limit_point hP hne hρ hF hdeep hselP hsel hp' hX' hL').1
  rcases onWord_comparable hone hone' with hpre | hpre
  · exact key e e' p p' hpre hp hp' X X' hX hL hX' hL'
  · exact (key e' e p' p hpre hp' hp X' X hX' hL' hX hL).symm

end Poincare4D.IdealDesign
