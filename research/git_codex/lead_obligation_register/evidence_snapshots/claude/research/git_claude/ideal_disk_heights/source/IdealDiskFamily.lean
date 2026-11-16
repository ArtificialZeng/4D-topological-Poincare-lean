import IdealDiskFamilyTarget
import IdealDiskHeights
import IdealPathDesign

/-!
# Ideal design P5a: the heights of all disks of a path design (proof)

`idealDiskFamily_holds : idealDiskFamilyTarget`.

* `clr`: a chosen clearance of one height from a closed gap on the tubes over a word (`1` when there is none); it
  is positive in both cases, so the recursion below needs no hypothesis.
* `tolv`: a chosen tolerance at a word: at most `ρ e` and at most the clearances of all disks over the proper
  prefixes `e.take i` from the closed gap of `e` (`exists_tol`: finitely many positive numbers).
* `stepData`: the disks over `e` from `idealDiskHeights_holds` with `ε = κ = tolv / 4`.
* `diskData`: well-founded recursion on the length of the word; `diskData_eq` is the unfolding.
* Separation: the tolerance at `e ++ w ++ [d]` is at most the clearance of the disk of `(e, p)` over `w`
  (`tolOf_le_clr`), and `ε + κ` is half the tolerance.
* Every height is within `κ` of `gapCentre e + boxHeight W`, whose distance to the closed gap is at most
  `W − gapHalfWidth e < ε` (`height_near_gap`).
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking (IsFlatTwoCell)
open Poincare4D.BingShrinking.Whitehead (spanMap hatchHomeo boxHeight abs_boxHeight_le)
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapCentre gapHalfWidth gapHalfWidth_pos gapCentre_sub
  gapCentre_add)
open DS045CantorGapIntervals (closedGap leftEndpoint rightEndpoint leftEndpoint_lt_rightEndpoint)

/-! ### One disk -/

/-- One disk exists: `idealDiskHeights_holds` in terms of `IsDiskHeight`. -/
theorem exists_isDiskHeight (e : List Bool) (s : Bool) {R : List Bool → Set (List Step)} (hR : IsRelDesign R)
    {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) : ∃ (W : ℝ) (θ : ℝ × ℝ → ℝ), IsDiskHeight e s R ε κ W θ :=
  idealDiskHeights_holds e s R hR ε κ hε hκ

/-- Every height of a disk is less than `ε + κ` away from the closed gap. -/
theorem height_near_gap {e : List Bool} {s : Bool} {R : List Bool → Set (List Step)} {ε κ W : ℝ}
    {θ : ℝ × ℝ → ℝ} (hd : IsDiskHeight e s R ε κ W θ) (x : ℝ × ℝ) :
    ∃ y ∈ closedGap e, |θ x - y| < ε + κ := by
  obtain ⟨h1, h2, -, -, -, h6, -⟩ := hd
  have hw := gapHalfWidth_pos e
  have hb := abs_le.1 (abs_boxHeight_le (W := W) (by linarith) x)
  have h6' := abs_le.1 (h6 x)
  have hl : leftEndpoint e = gapCentre e - gapHalfWidth e := (gapCentre_sub e).symm
  have hr : rightEndpoint e = gapCentre e + gapHalfWidth e := (gapCentre_add e).symm
  have hlr := leftEndpoint_lt_rightEndpoint e
  by_cases hA : gapCentre e + boxHeight W x < leftEndpoint e
  · refine ⟨leftEndpoint e, ⟨le_rfl, hlr.le⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  · by_cases hB : rightEndpoint e < gapCentre e + boxHeight W x
    · refine ⟨rightEndpoint e, ⟨hlr.le, le_rfl⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    · refine ⟨gapCentre e + boxHeight W x, ⟨not_lt.1 hA, not_lt.1 hB⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩

/-! ### Clearances -/

/-- `δ` is a clearance of the height `θ` from the closed gap `v` on the tubes over `w`. -/
def ClrProp (e : List Bool) (s : Bool) (R : List Bool → Set (List Step)) (θ : ℝ × ℝ → ℝ) (w v : List Bool)
    (δ : ℝ) : Prop :=
  ∀ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 → ∀ r ∈ R w, spanMap (hatchHomeo h z) ∈ coreTube s r →
    OnWord e w (θ (hatchHomeo h z)) → ∀ y ∈ closedGap v, δ ≤ |θ (hatchHomeo h z) - y|

open Classical in
/-- A chosen clearance (`1` when there is none). -/
def clr (e : List Bool) (s : Bool) (R : List Bool → Set (List Step)) (θ : ℝ × ℝ → ℝ) (w v : List Bool) : ℝ :=
  if h : ∃ δ : ℝ, 0 < δ ∧ ClrProp e s R θ w v δ then Classical.choose h else 1

theorem clr_pos (e : List Bool) (s : Bool) (R : List Bool → Set (List Step)) (θ : ℝ × ℝ → ℝ) (w v : List Bool) :
    0 < clr e s R θ w v := by
  unfold clr
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact one_pos

theorem clr_spec {e : List Bool} {s : Bool} {R : List Bool → Set (List Step)} {θ : ℝ × ℝ → ℝ} {w v : List Bool}
    (h : ∃ δ : ℝ, 0 < δ ∧ ClrProp e s R θ w v δ) : ClrProp e s R θ w v (clr e s R θ w v) := by
  unfold clr
  split_ifs
  exact (Classical.choose_spec h).2

/-! ### Finitely many positive numbers -/

theorem exists_pos_le_finite {α : Type} {S : Set α} (hS : S.Finite) {f : α → ℝ} (hf : ∀ a ∈ S, 0 < f a) :
    ∃ c : ℝ, 0 < c ∧ ∀ a ∈ S, c ≤ f a := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun a ha => absurd ha (notMem_empty a)⟩
  · obtain ⟨a₀, ha₀, hmin⟩ := hS.toFinset.exists_min_image f (hS.toFinset_nonempty.2 hne)
    exact ⟨f a₀, hf a₀ (hS.mem_toFinset.1 ha₀), fun a ha => hmin a (hS.mem_toFinset.2 ha)⟩

theorem exists_pos_le_range {α : Type} {S : ℕ → Set α} (hS : ∀ i, (S i).Finite) {f : ℕ → α → ℝ}
    (hf : ∀ i a, 0 < f i a) : ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ i < n, ∀ a ∈ S i, c ≤ f i a
  | 0 => ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1 => by
    obtain ⟨c, hc, hcn⟩ := exists_pos_le_range hS hf n
    obtain ⟨c', hc', hcn'⟩ := exists_pos_le_finite (hS n) (fun a _ => hf n a)
    refine ⟨min c c', lt_min hc hc', fun i hi a ha => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · exact (min_le_left _ _).trans (hcn i h a ha)
    · exact (min_le_right _ _).trans (hcn' a ha)

/-! ### Tolerances -/

/-- The heights over one word: for every path a width `W` and a height `θ`. -/
abbrev HData : Type := List Step → ℝ × (ℝ × ℝ → ℝ)

/-- `τ` is an admissible tolerance at the word `e`, given the heights over the shorter words. -/
def TolProp (P : List Bool → Set (List Step)) (ρ : List Bool → ℝ) (e : List Bool) (prev : List Bool → HData)
    (τ : ℝ) : Prop :=
  τ ≤ ρ e ∧ ∀ i < e.length, ∀ p₀ ∈ P (e.take i),
    τ ≤ clr (e.take i) (lastSign p₀) (relBelow P (e.take i) p₀) (prev (e.take i) p₀).2 ((e.drop i).dropLast) e

open Classical in
/-- A chosen tolerance (`1` when there is none). -/
def tolv (P : List Bool → Set (List Step)) (ρ : List Bool → ℝ) (e : List Bool) (prev : List Bool → HData) : ℝ :=
  if h : ∃ τ : ℝ, 0 < τ ∧ TolProp P ρ e prev τ then Classical.choose h else 1

theorem tolv_pos (P : List Bool → Set (List Step)) (ρ : List Bool → ℝ) (e : List Bool)
    (prev : List Bool → HData) : 0 < tolv P ρ e prev := by
  unfold tolv
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact one_pos

theorem tolv_spec {P : List Bool → Set (List Step)} {ρ : List Bool → ℝ} {e : List Bool}
    {prev : List Bool → HData} (h : ∃ τ : ℝ, 0 < τ ∧ TolProp P ρ e prev τ) :
    TolProp P ρ e prev (tolv P ρ e prev) := by
  unfold tolv
  split_ifs
  exact (Classical.choose_spec h).2

theorem exists_tol {P : List Bool → Set (List Step)} (hP : IsPathDesign P) {ρ : List Bool → ℝ} {e : List Bool}
    (hρ : 0 < ρ e) (prev : List Bool → HData) : ∃ τ : ℝ, 0 < τ ∧ TolProp P ρ e prev τ := by
  obtain ⟨c, hc, hcn⟩ := exists_pos_le_range (S := fun i => P (e.take i)) (fun i => hP.finite _)
    (f := fun i p₀ => clr (e.take i) (lastSign p₀) (relBelow P (e.take i) p₀) (prev (e.take i) p₀).2
      ((e.drop i).dropLast) e) (fun i p₀ => clr_pos _ _ _ _ _ _) e.length
  exact ⟨min c (ρ e), lt_min hc hρ, min_le_right _ _, fun i hi p₀ hp₀ => (min_le_left _ _).trans (hcn i hi p₀ hp₀)⟩

/-! ### The recursion -/

theorem exists_disk (P : List Bool → Set (List Step)) (ρ : List Bool → ℝ) (e : List Bool)
    (prev : List Bool → HData) (p : List Step) (h : IsRelDesign (relBelow P e p)) :
    ∃ (W : ℝ) (θ : ℝ × ℝ → ℝ), IsDiskHeight e (lastSign p) (relBelow P e p) (tolv P ρ e prev / 4)
      (tolv P ρ e prev / 4) W θ :=
  exists_isDiskHeight e (lastSign p) h (div_pos (tolv_pos P ρ e prev) (by norm_num))
    (div_pos (tolv_pos P ρ e prev) (by norm_num))

open Classical in
/-- The heights over the word `e`, given the heights over the shorter words. -/
def stepData (P : List Bool → Set (List Step)) (ρ : List Bool → ℝ) (e : List Bool) (prev : List Bool → HData) :
    HData := fun p =>
  if h : IsRelDesign (relBelow P e p) then
    (Classical.choose (exists_disk P ρ e prev p h),
      Classical.choose (Classical.choose_spec (exists_disk P ρ e prev p h)))
  else (0, fun _ => 0)

theorem stepData_spec {P : List Bool → Set (List Step)} {ρ : List Bool → ℝ} {e : List Bool}
    {prev : List Bool → HData} {p : List Step} (h : IsRelDesign (relBelow P e p)) :
    IsDiskHeight e (lastSign p) (relBelow P e p) (tolv P ρ e prev / 4) (tolv P ρ e prev / 4)
      (stepData P ρ e prev p).1 (stepData P ρ e prev p).2 := by
  have e1 : stepData P ρ e prev p = (Classical.choose (exists_disk P ρ e prev p h),
      Classical.choose (Classical.choose_spec (exists_disk P ρ e prev p h))) := by
    unfold stepData
    split_ifs
    rfl
  rw [e1]
  exact Classical.choose_spec (Classical.choose_spec (exists_disk P ρ e prev p h))

/-- The heights of all disks, by recursion on the length of the word. -/
def diskData (P : List Bool → Set (List Step)) (ρ : List Bool → ℝ) : List Bool → HData :=
  WellFounded.fix (measure (List.length : List Bool → ℕ)).wf
    (fun e rec => stepData P ρ e
      (fun e₀ => if h : e₀.length < e.length then rec e₀ h else fun _ => (0, fun _ => 0)))

/-- The earlier heights seen from the word `e`. -/
def prevOf (P : List Bool → Set (List Step)) (ρ : List Bool → ℝ) (e : List Bool) : List Bool → HData :=
  fun e₀ => if _h : e₀.length < e.length then diskData P ρ e₀ else fun _ => (0, fun _ => 0)

theorem diskData_eq (P : List Bool → Set (List Step)) (ρ : List Bool → ℝ) (e : List Bool) :
    diskData P ρ e = stepData P ρ e (prevOf P ρ e) := by
  unfold diskData
  rw [WellFounded.fix_eq]
  rfl

theorem prevOf_of_lt (P : List Bool → Set (List Step)) (ρ : List Bool → ℝ) {e e₀ : List Bool}
    (h : e₀.length < e.length) : prevOf P ρ e e₀ = diskData P ρ e₀ := by
  unfold prevOf
  split_ifs
  rfl

/-- The tolerance at a word. -/
def tolOf (P : List Bool → Set (List Step)) (ρ : List Bool → ℝ) (e : List Bool) : ℝ :=
  tolv P ρ e (prevOf P ρ e)

section

variable {P : List Bool → Set (List Step)} {ρ : List Bool → ℝ}

theorem tolOf_pos (e : List Bool) : 0 < tolOf P ρ e := tolv_pos _ _ _ _

theorem tolOf_spec (hP : IsPathDesign P) (hρ : ∀ e, 0 < ρ e) (e : List Bool) :
    TolProp P ρ e (prevOf P ρ e) (tolOf P ρ e) :=
  tolv_spec (exists_tol hP (hρ e) _)

theorem diskData_spec (hP : IsPathDesign P) {e : List Bool} {p : List Step} (hp : p ∈ P e) :
    IsDiskHeight e (lastSign p) (relBelow P e p) (tolOf P ρ e / 4) (tolOf P ρ e / 4)
      (diskData P ρ e p).1 (diskData P ρ e p).2 := by
  rw [diskData_eq]
  exact stepData_spec (hP.isRelDesign_relBelow hp)

/-- The tolerance at `e ++ w ++ [d]` is at most the clearance of the disk of `(e, p)` over `w`. -/
theorem tolOf_le_clr (hP : IsPathDesign P) (hρ : ∀ e, 0 < ρ e) (e w : List Bool) (d : Bool) {p : List Step}
    (hp : p ∈ P e) :
    tolOf P ρ (e ++ w ++ [d]) ≤
      clr e (lastSign p) (relBelow P e p) (diskData P ρ e p).2 w (e ++ w ++ [d]) := by
  have htake : (e ++ w ++ [d]).take e.length = e := by simp
  have hdrop : ((e ++ w ++ [d]).drop e.length).dropLast = w := by simp
  have hlt : e.length < (e ++ w ++ [d]).length := by
    rw [List.length_append, List.length_append, List.length_singleton]
    omega
  have hp' : p ∈ P ((e ++ w ++ [d]).take e.length) := by
    rw [htake]
    exact hp
  have hspec := (tolOf_spec hP hρ (e ++ w ++ [d])).2 e.length hlt p hp'
  rw [htake, hdrop, prevOf_of_lt P ρ hlt] at hspec
  exact hspec

end

/-- **The heights of all disks of a path design** (frozen `idealDiskFamilyTarget`). -/
theorem idealDiskFamily_holds : idealDiskFamilyTarget := by
  intro P hP ρ hρ
  have hsep : ∀ (e w : List Bool) (d : Bool), ∀ p ∈ P e, ∀ r ∈ relBelow P e p w, ∀ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 →
      spanMap (hatchHomeo h z) ∈ coreTube (lastSign p) r →
      OnWord e w ((diskData P ρ e p).2 (hatchHomeo h z)) →
      ∀ y ∈ closedGap (e ++ w ++ [d]), tolOf P ρ (e ++ w ++ [d]) / 4 + tolOf P ρ (e ++ w ++ [d]) / 4 <
        |(diskData P ρ e p).2 (hatchHomeo h z) - y| := by
    intro e w d p hp r hr h z hz hcore hon y hy
    have hd := diskData_spec (ρ := ρ) hP hp
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, -⟩ := hd
    have hex : ∃ δ : ℝ, 0 < δ ∧ ClrProp e (lastSign p) (relBelow P e p) (diskData P ρ e p).2 w
        (e ++ w ++ [d]) δ :=
      h15 w (e ++ w ++ [d]) (by
        rw [List.length_append, List.length_append, List.length_singleton])
    have h1 := clr_spec hex h z hz r hr hcore hon y hy
    have h2 := tolOf_le_clr hP hρ e w d hp
    have h3 := tolOf_pos (P := P) (ρ := ρ) (e ++ w ++ [d])
    linarith
  refine ⟨fun e => tolOf P ρ e / 4, fun e => tolOf P ρ e / 4, fun e p => (diskData P ρ e p).1,
    fun e p => (diskData P ρ e p).2, fun e => ?_, fun e p hp => diskData_spec hP hp, ?_, ?_⟩
  · have h1 := tolOf_pos (P := P) (ρ := ρ) e
    have h2 := (tolOf_spec hP hρ e).1
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro e w d p hp r hr h z hz hcore hon
    refine ⟨hsep e w d p hp r hr h z hz hcore hon, fun p' hp' x' heq => ?_⟩
    obtain ⟨y, hy, hyd⟩ := height_near_gap (diskData_spec (ρ := ρ) hP hp') x'
    have h1 := hsep e w d p hp r hr h z hz hcore hon y hy
    have heq' : (diskData P ρ e p).2 (hatchHomeo h z) = (diskData P ρ (e ++ w ++ [d]) p').2 x' := heq
    rw [heq'] at h1
    linarith
  · intro e p hp x
    exact height_near_gap (diskData_spec hP hp) x

end Poincare4D.IdealDesign
