import IdealDiskDisjointTarget
import IdealDiskSets
import IdealDiskFamily
import IdealPathDesign

/-!
# Ideal design P5b-2b: the placed disks are flat and pairwise disjoint (proof)

`idealDiskDisjoint_holds : idealDiskDisjointTarget`.

Two words are comparable or first differ at one digit (`prefix_or_split`).

* **Incomparable words.** Every height of a disk over `e` is closer to the closed gap of `e` than the gap width,
  so it is on the side of every digit of `e` (`onSide_of_near_gap`). At the first different digit the two heights
  lie on different sides of one gap.
* **`e' = e ++ w'`.** Let `p₀ ∈ P e` be the ancestor of `p'`.
  - `p₀ ≠ p`: by (anti) the capsules lie in disjoint sub-solid-tori (`disjoint_capsules`).
  - `p₀ = p`, so `p' = p ++ r'` with `r' ≠ []` and `w' = w ++ [d]`. A common point lies in the open tube of `p`,
    so on the disk of `(e, p)` it is a hatch point; it lies in the tube of the ancestor `p ++ r₀` of `p'` over
    `e ++ w`, so the hatch point lies in `coreTube (lastSign p) r₀`; its height is a height of a disk over
    `e ++ w ++ [d]`, so it is on the word `w`. The separation clause of the disk family excludes this.
* **Flatness**: `isFlatTwoCell_lift4` and the flat lifted disk of `IsDiskHeight`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking (IsFlatTwoCell)
open Poincare4D.BingShrinking.Whitehead (stageT spanMap spanDomain hatchHomeo heightLift truncDisk Ambient
  truncDisk_subset_spanDomain)
open DS045CantorGapIntervals (closedGap leftEndpoint rightEndpoint)
open Poincare4D.DigitPieceHeights (OnSide onSide_unique)

/-- A disk family exists for every positive tolerance: `idealDiskFamily_holds` in terms of `IsDiskFamily`. -/
theorem exists_isDiskFamily {P : List Bool → Set (List Step)} (hP : IsPathDesign P) {ρ : List Bool → ℝ}
    (hρ : ∀ e, 0 < ρ e) :
    ∃ (ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
      IsDiskFamily P ρ ε κ W θ :=
  idealDiskFamily_holds P hP ρ hρ

/-! ### Lists -/

/-- Two lists are comparable or first differ at one entry. -/
theorem prefix_or_split {α : Type} : ∀ (l l' : List α), l <+: l' ∨ l' <+: l ∨
    ∃ (c : List α) (a b : α) (v v' : List α), l = c ++ a :: v ∧ l' = c ++ b :: v' ∧ a ≠ b
  | [], _ => Or.inl List.nil_prefix
  | _ :: _, [] => Or.inr (Or.inl List.nil_prefix)
  | a :: l, b :: l' => by
    by_cases hab : a = b
    · subst hab
      rcases prefix_or_split l l' with h | h | ⟨c, x, y, v, v', h1, h2, hxy⟩
      · exact Or.inl ((List.prefix_cons_inj a).2 h)
      · exact Or.inr (Or.inl ((List.prefix_cons_inj a).2 h))
      · exact Or.inr (Or.inr ⟨a :: c, x, y, v, v', congrArg (List.cons a) h1, congrArg (List.cons a) h2, hxy⟩)
    · exact Or.inr (Or.inr ⟨[], a, b, l, l', rfl, rfl, hab⟩)

theorem list_exists_concat {α : Type} {l : List α} (h : l ≠ []) : ∃ (q : List α) (a : α), l = q ++ [a] := by
  rcases List.eq_nil_or_concat l with h' | ⟨q, a, h'⟩
  · exact absurd h' h
  · exact ⟨q, a, by rw [h', List.concat_eq_append]⟩

/-! ### Points of placed disks -/

theorem mem_placedDisk {p : List Step} {θ : ℝ × ℝ → ℝ} {X : Ambient} (hX : X ∈ placedDisk p θ) :
    ∃ x ∈ truncDisk 2, X = ((placeOf p (spanMap x)).1, θ x, (placeOf p (spanMap x)).2) := by
  obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hX
  exact ⟨x, hx, rfl⟩

/-- A common point of two placed disks: the same space point and the same height. -/
theorem common_point {p p' : List Step} {θ θ' : ℝ × ℝ → ℝ} {X : Ambient} (h : X ∈ placedDisk p θ)
    (h' : X ∈ placedDisk p' θ') :
    ∃ x ∈ truncDisk 2, ∃ x' ∈ truncDisk 2, placeOf p (spanMap x) = placeOf p' (spanMap x') ∧ θ x = θ' x' := by
  obtain ⟨x, hx, rfl⟩ := mem_placedDisk h
  obtain ⟨x', hx', he⟩ := mem_placedDisk h'
  refine ⟨x, hx, x', hx', ?_, ?_⟩
  · have e1 : (placeOf p (spanMap x)).1 = (placeOf p' (spanMap x')).1 := by
      have := congrArg (fun X : Ambient => X.1) he
      exact this
    have e2 : (placeOf p (spanMap x)).2 = (placeOf p' (spanMap x')).2 := by
      have := congrArg (fun X : Ambient => X.2.2) he
      exact this
    exact Prod.ext e1 e2
  · have := congrArg (fun X : Ambient => X.2.1) he
    exact this

section

variable {P : List Bool → Set (List Step)} {ρ ε κ : List Bool → ℝ} {W : List Bool → List Step → ℝ}
  {θ : List Bool → List Step → ℝ × ℝ → ℝ}

/-- Every height of a disk over `e` is on the side of every digit of `e`. -/
theorem onSide_height (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    {e : List Bool} {p : List Step} (hp : p ∈ P e) (x : ℝ × ℝ) :
    ∀ (u : List Bool) (d : Bool), u ++ [d] <+: e → OnSide u d (θ e p x) := by
  obtain ⟨y, hy, hyd⟩ := hF.2.2.2 e p hp x
  have h1 := (hF.1 e).2.2
  have h2 := hρ e
  exact idealDiskSpatial_holds.1 e (θ e p x) y hy (by linarith)

/-- **Disjointness when one word is a prefix of the other.** -/
theorem disjoint_of_prefix (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    {e : List Bool} (w' : List Bool) {p p' : List Step} (hp : p ∈ P e) (hp' : p' ∈ P (e ++ w'))
    (hdiff : e ≠ e ++ w' ∨ p ≠ p') :
    Disjoint (placedDisk p (θ e p)) (placedDisk p' (θ (e ++ w') p')) := by
  obtain ⟨-, -, -, hdisjcap, hhatch, hcore, hlater⟩ := idealDiskSpatial_holds
  rw [Set.disjoint_left]
  intro X hX hX'
  obtain ⟨x, hx, x', hx', hS, hT⟩ := common_point hX hX'
  have hxd := truncDisk_subset_spanDomain 2 hx
  have hxd' := truncDisk_subset_spanDomain 2 hx'
  have hcap : placeOf p (spanMap x) ∈ placeOf p '' (spanMap '' spanDomain) := ⟨_, ⟨x, hxd, rfl⟩, rfl⟩
  have hcap' : placeOf p (spanMap x) ∈ placeOf p' '' (spanMap '' spanDomain) := by
    rw [hS]
    exact ⟨_, ⟨x', hxd', rfl⟩, rfl⟩
  obtain ⟨p₀, hp₀, r', hpr, hr', -⟩ := hP.ancestor e w' p' hp'
  by_cases hpp : p₀ = p
  · -- `p'` is a descendant of `p`
    have hpr' : p' = p ++ r' := by rw [hpr, hpp]
    have hw' : w' ≠ [] := by
      rintro rfl
      rcases hdiff with h | h
      · exact h (List.append_nil e).symm
      · have hp'' : p' ∈ P e := by rwa [List.append_nil] at hp'
        exact h (hP.eq_of_prefix hp hp'' ⟨r', hpr'.symm⟩)
    have hr'ne : r' ≠ [] := hr' hw'
    have hpne : p ≠ [] := fun h => hne e (h ▸ hp)
    obtain ⟨w, d, rfl⟩ := list_exists_concat hw'
    rw [← List.append_assoc] at hp' hT
    -- the ancestor of `p'` over `e ++ w` is `p ++ r₀`
    obtain ⟨p₁, hp₁, r₁, hpr₁, hr₁, -⟩ := hP.ancestor (e ++ w) [d] p' hp'
    have hr₁ne : r₁ ≠ [] := hr₁ (by simp)
    obtain ⟨p₂, hp₂, r₀, hpr₂, -, -⟩ := hP.ancestor e w p₁ hp₁
    have h2 : p₂ <+: p' := ⟨r₀ ++ r₁, by rw [hpr₁, hpr₂, List.append_assoc]⟩
    have h1 : p <+: p' := ⟨r', hpr'.symm⟩
    have hp2 : p₂ = p := by
      rcases List.prefix_or_prefix_of_prefix h2 h1 with h | h
      · exact hP.eq_of_prefix hp₂ hp h
      · exact (hP.eq_of_prefix hp hp₂ h).symm
    have hp₁eq : p₁ = p ++ r₀ := by rw [hpr₂, hp2]
    have hr₀mem : r₀ ∈ relBelow P e p w := by
      show p ++ r₀ ∈ P (e ++ w)
      rw [← hp₁eq]
      exact hp₁
    -- the common point lies in the open tube of `p`: a hatch point
    have hopen : placeOf p (spanMap x) ∈ pathMap p '' ((univ : Set Real.Angle) ×ˢ ball (0 : ℂ) 2) := by
      have := (hlater p r' hr'ne).1
      rw [← hpr'] at this
      exact this hcap'
    obtain ⟨h, z, hz, rfl⟩ := hhatch p hpne x hx hopen
    -- it lies in the tube of `p ++ r₀`
    have htube : placeOf p (spanMap (hatchHomeo h z)) ∈ pathMap (p ++ r₀) '' stageT := by
      have h3 := (hlater p₁ r₁ hr₁ne).2
      rw [← hpr₁] at h3
      have h4 := pathMap_image_append p₁ r₁.dropLast (h3 hcap')
      rwa [hp₁eq] at h4
    have hcoreT : spanMap (hatchHomeo h z) ∈ coreTube (lastSign p) r₀ :=
      hcore p hpne r₀ _ hxd htube
    -- its height is on the word `w`
    have hon : OnWord e w (θ e p (hatchHomeo h z)) := by
      intro u' d'' hu'
      obtain ⟨v, hv⟩ := hu'
      have hpre : (e ++ u') ++ [d''] <+: e ++ w ++ [d] := ⟨v ++ [d], by rw [← hv]; simp⟩
      have := onSide_height hρ hF hp' x' (e ++ u') d'' hpre
      rwa [← hT] at this
    exact (hF.2.2.1 e w d p hp r₀ hr₀mem h z hz hcoreT hon).2 p' hp' x' hT
  · -- different tubes over `e`: disjoint sub-solid-tori
    obtain ⟨a, t, t', u, u₀, e1, e2, hn, hk⟩ := hP.anti e p hp p₀ hp₀ (fun h => hpp h.symm)
    subst e1
    have e3 : p' = a ++ t' :: (u₀ ++ r') := by rw [hpr, e2, List.append_assoc, List.cons_append]
    rw [e3] at hcap'
    exact Set.disjoint_left.1 (hdisjcap a t t' u (u₀ ++ r') hn hk) hcap hcap'

end

/-- **The placed disks are flat and pairwise disjoint** (frozen `idealDiskDisjointTarget`). -/
theorem idealDiskDisjoint_holds : idealDiskDisjointTarget := by
  intro P hP hne ρ ε κ W θ hρ hF
  refine ⟨fun e p hp => ?_, fun e p hp e' p' hp' hdiff => ?_⟩
  · have hpne : p ≠ [] := fun h => hne e (h ▸ hp)
    obtain ⟨q, st, rfl⟩ := exists_concat hpne
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hflat, -⟩ := hF.2.1 e _ hp
    unfold placedDisk
    rw [placeOf_concat]
    exact isFlatTwoCell_lift4 q st hflat
  · rcases prefix_or_split e e' with ⟨w', rfl⟩ | ⟨w', rfl⟩ | ⟨c, d, d', v, v', rfl, rfl, hdd⟩
    · exact disjoint_of_prefix hP hne hρ hF w' hp hp' hdiff
    · refine (disjoint_of_prefix hP hne hρ hF w' hp' hp ?_).symm
      rcases hdiff with h | h
      · exact Or.inl (Ne.symm h)
      · exact Or.inr (Ne.symm h)
    · rw [Set.disjoint_left]
      intro X hX hX'
      obtain ⟨x, hx, x', hx', -, hT⟩ := common_point hX hX'
      have h1 := onSide_height hρ hF hp x c d ⟨v, by simp⟩
      have h2 := onSide_height hρ hF hp' x' c d' ⟨v', by simp⟩
      rw [hT] at h1
      exact hdd (onSide_unique h1 h2)

end Poincare4D.IdealDesign
