import IdealDiskHolesTarget
import IdealDiskDisjoint

/-!
# Ideal design P5b-3a: the placed disks and the closed holes (proof)

`idealDiskHoles_holds : idealDiskHolesTarget`.

* **Other holes.** A common point of the disk of `(e, p)` and the closed hole of `(e', p')` has its height in the
  closed gap of `e'`, hence on every digit of `e'` (`onSide_of_near_gap` with distance zero).
  - `e'` extends `e` and `p'` descends from `p`: the point is a hatch point in the tube of `p'`, with height on
    the word; the gap avoidance of `IsDiskHeight` excludes the closed gap of `e'`.
  - `p'` descends from another tube over `e`: disjoint sub-solid-tori (`disjoint_capsule_tube`).
  - `e` properly extends `e'`: the height is strictly on one side of the gap of `e'`.
  - incomparable words: the two sides of the gap at the first different digit.
* **Own hole.** A point of the disk over the closed tube is on the truncated boundary or on a hatch
  (`truncDisk_inter_preimage`); hatch heights are strictly outside the closed gap; boundary heights are the gap
  centre.
* **Stage containment**: `later_capsule` and the near-gap clause of the family.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking.Whitehead (stageT spanMap spanDomain hatchHomeo heightLift truncDisk truncEdge Ambient
  tubeChart truncDisk_subset_spanDomain truncDisk_inter_preimage spanClosedTube)
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapCentre gapCentre_mem_closedGap)
open DS045CantorGapIntervals (closedGap leftEndpoint rightEndpoint leftEndpoint_lt_rightEndpoint)
open Poincare4D.DigitPieceHeights (OnSide onSide_unique)
open Poincare4D.ActualDesignOpenCharts (gaugeH twistH)

/-! ### Helpers -/

theorem not_mem_closedGap_of_onSide {w : List Bool} {d : Bool} {t : ℝ} (h : OnSide w d t) :
    t ∉ closedGap w := by
  intro ht
  have h1 : leftEndpoint w ≤ t := ht.1
  have h2 : t ≤ rightEndpoint w := ht.2
  cases d
  · have h3 : t < leftEndpoint w := h
    linarith
  · have h3 : rightEndpoint w < t := h
    linarith

theorem tube_append_subset_open (p : List Step) {r : List Step} (hr : r ≠ []) :
    pathMap (p ++ r) '' stageT ⊆ pathMap p '' openT := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨pathMap r x, ⟨mem_univ _, mem_ball_zero_iff.2 (pathMap_norm_lt hr hx)⟩, ?_⟩
  rw [pathMap_append, Function.comp_apply]

theorem tube_subset_subTorus (a : List Step) (t : Step) (u : List Step) :
    pathMap (a ++ t :: u) '' stageT ⊆ pathMap a '' subTorus t := by
  rw [pathMap_append, image_comp]
  exact image_mono (pathMap_cons_image_subset t u)

theorem disjoint_capsule_tube (a : List Step) (t t' : Step) (u u' : List Step) (hn : t.n = t'.n)
    (hk : (t.k : ℕ) ≠ (t'.k : ℕ)) :
    Disjoint (placeOf (a ++ t :: u) '' (spanMap '' spanDomain)) (pathMap (a ++ t' :: u') '' stageT) :=
  (disjoint_pathMap_image a ((subTorus_subset_openT t).trans openT_subset_stageT)
    ((subTorus_subset_openT t').trans openT_subset_stageT) (disjoint_subTorus hn hk)).mono
    (placeOf_capsule_subset a t u) (tube_subset_subTorus a t' u')

theorem coreTube_nil_subset (s : Bool) : coreTube s [] ⊆ spanClosedTube 2 := by
  rintro _ ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  refine ⟨twistH (gaugeH s x), ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩
  rw [norm_twist_gauge]
  exact mem_closedBall_zero_iff.1 hx.2

/-- A capsule point over the closed tube of the capsule lies in the closed tube of the path. -/
theorem placeOf_closedTube (p : List Step) (hp : p ≠ []) {x : ℝ × ℝ} (h : spanMap x ∈ spanClosedTube 2) :
    placeOf p (spanMap x) ∈ pathMap p '' stageT := by
  obtain ⟨q, st, rfl⟩ := exists_concat hp
  rw [placeOf_concat]
  obtain ⟨y, hy, hye⟩ := h
  refine ⟨(gaugeH st.s).symm (twistH.symm y), ?_, ?_⟩
  · refine ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩
    have hnorm := norm_twist_gauge st.s ((gaugeH st.s).symm (twistH.symm y))
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at hnorm
    rw [← hnorm]
    exact mem_closedBall_zero_iff.1 hy.2
  · rw [pathMap_append]
    show pathMap q (stepMap st ((gaugeH st.s).symm (twistH.symm y))) = pathMap q (outer st (spanMap x))
    rw [stepMap_eq, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, hye]

section

variable {P : List Bool → Set (List Step)} {ρ ε κ : List Bool → ℝ} {W : List Bool → List Step → ℝ}
  {θ : List Bool → List Step → ℝ × ℝ → ℝ}

/-- **Other holes, when the word of the hole extends the word of the disk.** -/
theorem hole_disjoint_of_prefix (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hF : IsDiskFamily P ρ ε κ W θ) {e : List Bool} (w' : List Bool) {p p' : List Step} (hp : p ∈ P e)
    (hp' : p' ∈ P (e ++ w')) (hdiff : e ≠ e ++ w' ∨ p ≠ p') :
    Disjoint (placedDisk p (θ e p)) (closedHole (e ++ w') p') := by
  obtain ⟨hK2, -, -, -, hhatch, hcore, -⟩ := idealDiskSpatial_holds
  rw [Set.disjoint_left]
  rintro X hX ⟨hXs, hXt⟩
  obtain ⟨x, hx, rfl⟩ := mem_placedDisk hX
  have hxd := truncDisk_subset_spanDomain 2 hx
  have hS : placeOf p (spanMap x) ∈ pathMap p' '' stageT := hXs
  have hT : θ e p x ∈ closedGap (e ++ w') := hXt
  have hcap : placeOf p (spanMap x) ∈ placeOf p '' (spanMap '' spanDomain) := ⟨_, ⟨x, hxd, rfl⟩, rfl⟩
  obtain ⟨p₀, hp₀, r', hpr, hr', -⟩ := hP.ancestor e w' p' hp'
  by_cases hpp : p₀ = p
  · have hpr' : p' = p ++ r' := by rw [hpr, hpp]
    have hw' : w' ≠ [] := by
      rintro rfl
      rcases hdiff with h | h
      · exact h (List.append_nil e).symm
      · have hp'' : p' ∈ P e := by rwa [List.append_nil] at hp'
        exact h (hP.eq_of_prefix hp hp'' ⟨r', hpr'.symm⟩)
    have hr'ne : r' ≠ [] := hr' hw'
    have hpne : p ≠ [] := fun h => hne e (h ▸ hp)
    rw [hpr'] at hS
    have hopen : placeOf p (spanMap x) ∈ pathMap p '' ((univ : Set Real.Angle) ×ˢ ball (0 : ℂ) 2) :=
      tube_append_subset_open p hr'ne hS
    obtain ⟨h, z, hz, rfl⟩ := hhatch p hpne x hx hopen
    have hcoreT : spanMap (hatchHomeo h z) ∈ coreTube (lastSign p) r' := hcore p hpne r' _ hxd hS
    have hr'mem : r' ∈ relBelow P e p w' := by
      show p ++ r' ∈ P (e ++ w')
      rw [← hpr']
      exact hp'
    have hlr := leftEndpoint_lt_rightEndpoint (e ++ w')
    have hall := hK2 (e ++ w') (θ e p (hatchHomeo h z)) (θ e p (hatchHomeo h z)) hT
      (by rw [sub_self, abs_zero]; linarith)
    have hon : OnWord e w' (θ e p (hatchHomeo h z)) := by
      intro u' d'' hu'
      obtain ⟨v, hv⟩ := hu'
      exact hall (e ++ u') d'' ⟨v, by rw [← hv]; simp⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, havoid, -⟩ := hF.2.1 e p hp
    exact havoid h z hz w' r' hr'mem hcoreT hon (e ++ w') (by rw [List.length_append]; omega) hT
  · obtain ⟨a, t, t', u, u₀, e1, e2, hn, hk⟩ := hP.anti e p hp p₀ hp₀ (fun h => hpp h.symm)
    subst e1
    have e3 : p' = a ++ t' :: (u₀ ++ r') := by rw [hpr, e2, List.append_assoc, List.cons_append]
    rw [e3] at hS
    exact Set.disjoint_left.1 (disjoint_capsule_tube a t t' u (u₀ ++ r') hn hk) hcap hS

/-- **Other holes.** -/
theorem hole_disjoint (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    {e e' : List Bool} {p p' : List Step} (hp : p ∈ P e) (hp' : p' ∈ P e') (hdiff : e ≠ e' ∨ p ≠ p') :
    Disjoint (placedDisk p (θ e p)) (closedHole e' p') := by
  by_cases hee : e = e'
  · subst hee
    have h := hole_disjoint_of_prefix hP hne hF (e := e) [] hp (by rw [List.append_nil]; exact hp')
      (Or.inr (hdiff.resolve_left (fun h => h rfl)))
    rwa [List.append_nil] at h
  · rcases prefix_or_split e e' with ⟨w', rfl⟩ | ⟨w, rfl⟩ | ⟨c, d, d', v, v', rfl, rfl, hdd⟩
    · exact hole_disjoint_of_prefix hP hne hF w' hp hp' (Or.inl hee)
    · -- the word of the disk properly extends the word of the hole
      rw [Set.disjoint_left]
      rintro X hX ⟨-, hXt⟩
      obtain ⟨x, hx, rfl⟩ := mem_placedDisk hX
      cases w with
      | nil => exact hee (List.append_nil e')
      | cons d v =>
        have h1 := onSide_height hρ hF hp x e' d ⟨v, by simp⟩
        exact not_mem_closedGap_of_onSide h1 hXt
    · rw [Set.disjoint_left]
      rintro X hX ⟨-, hXt⟩
      obtain ⟨x, hx, rfl⟩ := mem_placedDisk hX
      have h1 := onSide_height hρ hF hp x c d ⟨v, by simp⟩
      have hlr := leftEndpoint_lt_rightEndpoint (c ++ d' :: v')
      have hT : θ (c ++ d :: v) p x ∈ closedGap (c ++ d' :: v') := hXt
      have h2 := idealDiskSpatial_holds.1 (c ++ d' :: v') _ _ hT (by rw [sub_self, abs_zero]; linarith) c d'
        ⟨v', by simp⟩
      exact hdd (onSide_unique h1 h2)

/-- **The own hole.** -/
theorem own_hole (hne : ∀ e, ([] : List Step) ∉ P e) (hF : IsDiskFamily P ρ ε κ W θ) {e : List Bool}
    {p : List Step} (hp : p ∈ P e) : placedDisk p (θ e p) ∩ closedHole e p = placedEdge p (θ e p) := by
  obtain ⟨-, -, -, -, -, hcore, -⟩ := idealDiskSpatial_holds
  have hpne : p ≠ [] := fun h => hne e (h ▸ hp)
  obtain ⟨-, -, -, -, -, -, -, hedge, -, -, -, -, hsides, -⟩ := hF.2.1 e p hp
  ext X
  constructor
  · rintro ⟨hX, hXs, hXt⟩
    obtain ⟨x, hx, rfl⟩ := mem_placedDisk hX
    have hxd := truncDisk_subset_spanDomain 2 hx
    have hS : placeOf p (spanMap x) ∈ pathMap (p ++ []) '' stageT := by
      rw [List.append_nil]
      exact hXs
    have hct : spanMap x ∈ coreTube (lastSign p) [] := hcore p hpne [] x hxd hS
    have hclosed : spanMap x ∈ spanClosedTube 2 := coreTube_nil_subset (lastSign p) hct
    have hmem : x ∈ truncDisk 2 ∩ spanMap ⁻¹' spanClosedTube 2 := ⟨hx, hclosed⟩
    rw [truncDisk_inter_preimage (by norm_num) le_rfl] at hmem
    rcases hmem with (hE | hA) | hB
    · exact ⟨_, ⟨x, hE, rfl⟩, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := hA
      exact absurd hXt (not_mem_closedGap_of_onSide (hsides false z (mem_closedBall_zero_iff.1 hz)))
    · obtain ⟨z, hz, rfl⟩ := hB
      exact absurd hXt (not_mem_closedGap_of_onSide (hsides true z (mem_closedBall_zero_iff.1 hz)))
  · rintro ⟨_, ⟨x, hxE, rfl⟩, rfl⟩
    have hmem : x ∈ truncDisk 2 ∩ spanMap ⁻¹' spanClosedTube 2 := by
      rw [truncDisk_inter_preimage (by norm_num) le_rfl]
      exact Or.inl (Or.inl hxE)
    refine ⟨⟨_, ⟨x, hmem.1, rfl⟩, rfl⟩, ?_, ?_⟩
    · show placeOf p (spanMap x) ∈ pathMap p '' stageT
      exact placeOf_closedTube p hpne hmem.2
    · show θ e p x ∈ closedGap e
      rw [hedge x hxE]
      exact gapCentre_mem_closedGap e

/-- **Stage containment.** -/
theorem stage_containment (hP : IsPathDesign P) (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e)
    (hF : IsDiskFamily P ρ ε κ W θ) (e : List Bool) (d : Bool) {p : List Step} (hp : p ∈ P (e ++ [d])) :
    ∃ q ∈ P e, placedDisk p (θ (e ++ [d]) p) ⊆
      {X : Ambient | (X.1, X.2.2) ∈ pathMap q '' ((univ : Set Real.Angle) ×ˢ ball (0 : ℂ) 2) ∧
        ∃ y ∈ closedGap (e ++ [d]), |X.2.1 - y| < rightEndpoint (e ++ [d]) - leftEndpoint (e ++ [d])} := by
  obtain ⟨-, -, -, -, -, -, hlater⟩ := idealDiskSpatial_holds
  obtain ⟨q, hq, r, rfl, hr, -⟩ := hP.ancestor e [d] p hp
  have hrne : r ≠ [] := hr (by simp)
  refine ⟨q, hq, ?_⟩
  intro X hX
  obtain ⟨x, hx, rfl⟩ := mem_placedDisk hX
  refine ⟨(hlater q r hrne).1 ⟨_, ⟨x, truncDisk_subset_spanDomain 2 hx, rfl⟩, rfl⟩, ?_⟩
  obtain ⟨y, hy, hyd⟩ := hF.2.2.2 (e ++ [d]) (q ++ r) hp x
  have h1 := (hF.1 (e ++ [d])).2.2
  have h2 := hρ (e ++ [d])
  exact ⟨y, hy, by linarith⟩

end

/-- **The placed disks and the closed holes** (frozen `idealDiskHolesTarget`). -/
theorem idealDiskHoles_holds : idealDiskHolesTarget := by
  intro P hP hne ρ ε κ W θ hρ hF
  exact ⟨fun e p hp e' p' hp' hdiff => hole_disjoint hP hne hρ hF hp hp' hdiff,
    fun e p hp => own_hole hne hF hp, fun e d p hp => stage_containment hP hρ hF e d hp⟩

end Poincare4D.IdealDesign
