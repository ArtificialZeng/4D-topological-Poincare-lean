import DiskShrinkTarget
import MixedStages
import AngleShift
import IdealDiskHoles
import IdealDiskDisjoint

/-!
# The stages of a path design shrink relative to one disk (proof)

Proof of the frozen `diskShrinkTarget` (revision 2), from the stage criterion with a fixed slice
(`sliceStages_holds`). The criterion is applied to mixed stages adapted to the disk (`shrinksInside_of_sep`); the
statement for the stages `stage4 P` follows because `stage4 P (L k) ⊆ mixStage P N L k ⊆ stage4 P (N k)`
(`shrinksInside_stage4_of_mixStage`).

* **Stages.** Tubes of depth `N k = |e₀| + 1 + k`, cells of depth `L k`, where `L (k + 1)` is so large that the level
  window of a chart of the stage `k` is shorter than the separation constants of the disk for the words of length
  `k + 1` (`depthL`).
* **Charts.** The charts `chartOf` of Step 1, for the index set `dIdx` of the mixed stage, precomposed with the
  angular reparametrization `shiftOf` of the model which moves the model slice onto the slice angle of the chart.
* **The disk in a chart** (`chart_disk_point`, `chart_disk_pair`). A point of a charted torus on the disk is a hatch
  point of the disk, in the core tube of the relative path `r` of the chart (`p = p₀ ++ r`), at a height which is on
  the word of the chart (`onWord_of_mem_cellN`: the padded cells and the gap avoidance of the disk). The separation
  of the disk puts any two such points on one trace disk `hatchDisk _ h r β`; in the model this is the slice at the
  angle `β`.
* **Slice angles.** `β` for a chart which meets the disk, `π/2` for the others (`sliceAngle`); `π/2` is a fixed
  point of `branch false`, so the slice at `π/2` is a round disc of radius `2 · pathScale p` in every chart.
* **Small slices** (`chart_slice_small`): the trace formula `pathMap_meridian` for the relative path and the uniform
  continuity of the fixed map `pathMap p₀`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking (ShrinksInside)
open Poincare4D.BingShrinking.Whitehead (stageT Ambient solidTorus localTube spanMap spanDomain truncDisk hatchHomeo
  tubeChart truncDisk_subset_spanDomain isCompact_stageT)
open DS045CantorGapIntervals (wordMap closedGap leftEndpoint rightEndpoint finite_length_eq)
open Poincare4D.DigitPieceHeights (OnSide)
open Poincare4D.PieceQuotient (IsPieceSystem pieceStage)
open Poincare4D.SliceUnclasp (slice sliceStages_holds angleShift_holds pi_gt)
open Poincare4D.ActualDesignOpenCharts (gaugeH twistH)

/-! ### Heights and cells -/

/-- A height closer to the gap of `e` than the width of the gap lies in the cell of `e`. -/
theorem near_gap_mem_cellN (e : List Bool) {t y : ℝ} (hy : y ∈ closedGap e)
    (ht : |t - y| < rightEndpoint e - leftEndpoint e) : t ∈ cellN e := by
  have h1 := leftEndpoint_eq e
  have h2 := rightEndpoint_eq e
  have h3 := wordMap_affine e 1
  have h4 := cellPad_pos e.length
  obtain ⟨h5, h6⟩ := abs_lt.1 ht
  obtain ⟨h7, h8⟩ : leftEndpoint e ≤ y ∧ y ≤ rightEndpoint e := hy
  constructor
  · show wordMap e 0 - cellPad e.length ≤ t
    linarith
  · show t ≤ wordMap e 1 + cellPad e.length
    linarith

/-- Two cells with a common height: the shorter word is the head of the longer. -/
theorem take_eq_of_mem_cellN {e e' : List Bool} {t : ℝ} (hle : e.length ≤ e'.length) (h1 : t ∈ cellN e)
    (h2 : t ∈ cellN e') : e'.take e.length = e := by
  by_contra hne
  have hlen : (e'.take e.length).length = e.length := by
    rw [List.length_take]
    exact min_eq_left hle
  exact Set.disjoint_left.1 (cellN_disjoint_of_ne hlen hne) (cellN_take_subset e' e.length h2) h1

/-- A height of the cell of `u ++ [d]` off the gap of `u` is on the side `d` of that gap. -/
theorem onSide_of_mem_cellN {u : List Bool} {d : Bool} {t : ℝ} (h1 : t ∈ cellN (u ++ [d]))
    (h2 : t ∉ closedGap u) : OnSide u d t := by
  obtain ⟨-, -, g3, g4⟩ := gap_between u
  have h1' : loN (u ++ [d]) ≤ t ∧ t ≤ hiN (u ++ [d]) := h1
  cases d
  · show t < leftEndpoint u
    by_contra hlt
    exact h2 ⟨not_lt.1 hlt, h1'.2.trans g3⟩
  · show rightEndpoint u < t
    by_contra hlt
    exact h2 ⟨g4.trans h1'.1, not_lt.1 hlt⟩

/-- The length of the level window of a chart. -/
theorem win_length (e : List Bool) (d : Bool) :
    winHi e d - winLo e d = 3 / 2 * (1 / 3 : ℝ) ^ (e.length + 1) := by
  have h := cell_length (e ++ [d])
  rw [List.length_append, List.length_singleton] at h
  unfold winHi winLo
  linarith

/-- **A hatch point at a height of a cell is on the word of the cell.** -/
theorem onWord_of_mem_cellN {e : List Bool} {s : Bool} {R : List Bool → Set (List Step)} (hR : IsRelDesign R)
    {ε κ W : ℝ} {θ : ℝ × ℝ → ℝ} (hH : IsDiskHeight e s R ε κ W θ) {h : Bool} {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ∀ (w : List Bool), ∀ r ∈ R w, spanMap (hatchHomeo h z) ∈ coreTube s r →
      θ (hatchHomeo h z) ∈ cellN (e ++ w) → OnWord e w (θ (hatchHomeo h z)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, havoid, -⟩ := hH
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro r _ _ _ u d hu
    exact absurd (List.prefix_nil.1 hu) (by simp)
  | append_singleton w d ih =>
    intro r hr hcore hcell
    obtain ⟨q, hq, r', -, rfl⟩ := hR.ext w d r hr
    have hcq : spanMap (hatchHomeo h z) ∈ coreTube s q := coreTube_append_subset s q r' hcore
    have hcell1 : θ (hatchHomeo h z) ∈ cellN (e ++ w ++ [d]) := by rwa [List.append_assoc]
    have hcell' : θ (hatchHomeo h z) ∈ cellN (e ++ w) := cellN_concat_subset (e ++ w) d hcell1
    have ih' := ih q hq hcq hcell'
    have hgap : θ (hatchHomeo h z) ∉ closedGap (e ++ w) :=
      havoid h z hz w q hq hcq ih' (e ++ w) (by rw [List.length_append]; omega)
    have hside : OnSide (e ++ w) d (θ (hatchHomeo h z)) := onSide_of_mem_cellN hcell1 hgap
    intro u d' hu
    rcases List.prefix_concat_iff.1 hu with h1 | h1
    · obtain ⟨rfl, h2⟩ := List.append_inj' h1 rfl
      have h3 : d' = d := by simpa using h2
      rw [h3]
      exact hside
    · exact ih' u d' h1

/-! ### Hatch points and meridians -/

/-- A hatch point of the placed capsule of `p` is the image of the hatch point in the frame of `p`. -/
theorem placeOf_hatch {p : List Step} (hp : p ≠ []) (h : Bool) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    placeOf p (spanMap (hatchHomeo h z)) = pathMap p (hatchPoint (lastSign p) h z) := by
  obtain ⟨q, st, rfl⟩ := exists_concat hp
  rw [placeOf_concat, lastSign_concat, spanMap_hatchHomeo h hz, pathMap_append]
  show pathMap q (outer st (tubeChart (((hatchPar h : ℝ) : Real.Angle), z))) =
    pathMap q (pathMap [st] (hatchPoint st.s h z))
  rw [pathMap_cons, pathMap_nil]
  show _ = pathMap q (stepMap st (hatchPoint st.s h z))
  rw [stepMap_eq, twist_gauge_hatchPoint]

/-- The model angle of a point of a chart whose image under the path lies in a meridian. -/
theorem angle_of_meridian {st : Step} {r : List Step} {β : ℝ} {y : Real.Angle × ℂ} (hy : ‖y.2‖ ≤ 1)
    (h : pathMap r (outer st y) ∈ pathMap r '' meridian β) : y.1 = ((β : ℝ) : Real.Angle) := by
  obtain ⟨m, hm, hmeq⟩ := h
  have hout : outer st y ∈ openT := outer_unit_mem_openT st hy
  have e1 : m = outer st y := pathMap_injOn r (meridian_subset_stageT β hm) (openT_subset_stageT hout) hmeq
  have e2 : m.1 = ((β + idealShift : ℝ) : Real.Angle) := hm.1
  have e3 : (outer st y).1 = y.1 + ((idealShift : ℝ) : Real.Angle) := rfl
  rw [e1, e3, Real.Angle.coe_add] at e2
  exact add_right_cancel e2

/-- The separation clause of `IsDiskSep` for one word and one constant. -/
def SepAt (e : List Bool) (s : Bool) (R : List Bool → Set (List Step)) (θ : ℝ × ℝ → ℝ) (w : List Bool)
    (δ : ℝ) : Prop :=
  ∀ r ∈ R w, ∀ (h h' : Bool) (z z' : ℂ), ‖z‖ ≤ 2 → ‖z'‖ ≤ 2 →
    spanMap (hatchHomeo h z) ∈ coreTube s r → spanMap (hatchHomeo h' z') ∈ coreTube s r →
    OnWord e w (θ (hatchHomeo h z)) → OnWord e w (θ (hatchHomeo h' z')) →
    |θ (hatchHomeo h z) - θ (hatchHomeo h' z')| < δ →
    h = h' ∧ ∃ β ∈ anglesFrom r.length (hatchGood h), z ∈ hatchDisk s h r β ∧ z' ∈ hatchDisk s h r β

section Disk

variable {P : List Bool → Set (List Step)} {ρ ε κ : List Bool → ℝ} {W : List Bool → List Step → ℝ}
  {θ : List Bool → List Step → ℝ × ℝ → ℝ}

/-- A path over a word of length `j` has at least `j` steps. -/
theorem IsPathDesign.length_le (hP : IsPathDesign P) : ∀ (u : List Bool), ∀ p ∈ P u, u.length ≤ p.length := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro p _
    exact Nat.zero_le _
  | append_singleton u d ih =>
    intro p hp
    obtain ⟨q, hq, r, hr, rfl⟩ := hP.ext u d p hp
    have h1 := ih q hq
    have h2 : 0 < r.length := List.length_pos_of_ne_nil hr
    rw [List.length_append, List.length_append, List.length_singleton]
    omega

/-- The heights of a disk lie in the cell of its word. -/
theorem disk_height_mem_cellN (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e)
    (hF : IsDiskFamily P ρ ε κ W θ) {e : List Bool} {p : List Step} (hp : p ∈ P e) (x : ℝ × ℝ) :
    θ e p x ∈ cellN e := by
  obtain ⟨y, hy, hlt⟩ := hF.2.2.2 e p hp x
  exact near_gap_mem_cellN e hy (by linarith [(hF.1 e).2.2, hρ e])

/-- **A point of a charted torus on the disk.** The tube of the chart lies below the tube of the disk, the point is
a hatch point of the disk in the core tube of the relative path, and its height is on the word of the chart. -/
theorem chart_disk_point (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hF : IsDiskFamily P ρ ε κ W θ) {e₀ : List Bool} {p₀ : List Step} (hp₀ : p₀ ∈ P e₀)
    {ê : List Bool} {d : Bool} {p : List Step} {st : Step} {w : List Bool} (hw : w ≠ [])
    (hpw : p ∈ P (e₀ ++ w)) (hcell : cellN ê ⊆ cellN (e₀ ++ w)) {z : Ambient} (hz : z ∈ solidTorus 1)
    (hD : chartOf (ê, d, p, st) z ∈ placedDisk p₀ (θ e₀ p₀)) :
    ∃ r ∈ relBelow P e₀ p₀ w, p = p₀ ++ r ∧ ∃ (h : Bool) (ζ : ℂ), ‖ζ‖ ≤ 2 ∧
      spanMap (hatchHomeo h ζ) ∈ coreTube (lastSign p₀) r ∧
      OnWord e₀ w (θ e₀ p₀ (hatchHomeo h ζ)) ∧
      (chartOf (ê, d, p, st) z).2.1 = θ e₀ p₀ (hatchHomeo h ζ) ∧
      hatchPoint (lastSign p₀) h ζ = pathMap r (outer st (z.1, z.2.2)) := by
  obtain ⟨-, -, -, -, hhatch, hcore, -⟩ := idealDiskSpatial_holds
  obtain ⟨x, hx, hX⟩ := mem_placedDisk hD
  have hxd := truncDisk_subset_spanDomain 2 hx
  have hz1 : ‖z.2.2‖ ≤ 1 := (norm_snd_le z.2).trans hz
  have hout : outer st (z.1, z.2.2) ∈ openT := outer_unit_mem_openT st (x := (z.1, z.2.2)) hz1
  have hht : (chartOf (ê, d, p, st) z).2.1 = θ e₀ p₀ x := by rw [hX]
  have hcellt : θ e₀ p₀ x ∈ cellN (e₀ ++ w) := by
    rw [← hht]
    exact hcell (chartOf_image_subset_piece (ê, d, p, st) ⟨z, hz, rfl⟩).2
  have hsp : pathMap p (outer st (z.1, z.2.2)) = placeOf p₀ (spanMap x) := by
    rw [chartOf_apply] at hX
    have e1' := congrArg Prod.fst hX
    have e2' := congrArg (fun Y : Ambient => Y.2.2) hX
    have e1 : (pathMap p (outer st (z.1, z.2.2))).1 = (placeOf p₀ (spanMap x)).1 := e1'
    have e2 : (pathMap p (outer st (z.1, z.2.2))).2 = (placeOf p₀ (spanMap x)).2 := e2'
    exact Prod.ext e1 e2
  have hS : placeOf p₀ (spanMap x) ∈ pathMap p '' stageT := ⟨_, openT_subset_stageT hout, hsp⟩
  have hcap : placeOf p₀ (spanMap x) ∈ placeOf p₀ '' (spanMap '' spanDomain) := ⟨_, ⟨x, hxd, rfl⟩, rfl⟩
  obtain ⟨p₁, hp₁, r, hpr, hr, -⟩ := hP.ancestor e₀ w p hpw
  by_cases hpp : p₁ = p₀
  · rw [hpp] at hpr
    have hrne : r ≠ [] := hr hw
    have hp₀ne : p₀ ≠ [] := fun h => hne e₀ (h ▸ hp₀)
    have hS' : placeOf p₀ (spanMap x) ∈ pathMap (p₀ ++ r) '' stageT := by
      rw [← hpr]
      exact hS
    have hopen : placeOf p₀ (spanMap x) ∈ pathMap p₀ '' ((univ : Set Real.Angle) ×ˢ ball (0 : ℂ) 2) :=
      tube_append_subset_open p₀ hrne hS'
    obtain ⟨h, ζ, hζ, rfl⟩ := hhatch p₀ hp₀ne x hx hopen
    have hcoreT : spanMap (hatchHomeo h ζ) ∈ coreTube (lastSign p₀) r := hcore p₀ hp₀ne r _ hxd hS'
    have hrmem : r ∈ relBelow P e₀ p₀ w := by
      show p₀ ++ r ∈ P (e₀ ++ w)
      rw [← hpr]
      exact hpw
    have hon := onWord_of_mem_cellN (hP.isRelDesign_relBelow hp₀) (hF.2.1 e₀ p₀ hp₀) hζ w r hrmem hcoreT hcellt
    have e1 : pathMap p₀ (hatchPoint (lastSign p₀) h ζ) = pathMap p₀ (pathMap r (outer st (z.1, z.2.2))) := by
      rw [← placeOf_hatch hp₀ne h hζ, ← hsp, hpr, pathMap_append, Function.comp_apply]
    have hmem : hatchPoint (lastSign p₀) h ζ ∈ stageT :=
      ⟨mem_univ _, mem_closedBall_zero_iff.2 (by rw [norm_hatchPoint]; exact hζ)⟩
    have e2 := pathMap_injOn p₀ hmem (pathMap_mapsTo r (openT_subset_stageT hout)) e1
    exact ⟨r, hrmem, hpr, h, ζ, hζ, hcoreT, hon, hht, e2⟩
  · exfalso
    obtain ⟨a, t, t', u, u₁, e1, e2, hn, hk⟩ := hP.anti e₀ p₀ hp₀ p₁ hp₁ (fun h => hpp h.symm)
    subst e1
    have e3 : p = a ++ t' :: (u₁ ++ r) := by rw [hpr, e2, List.append_assoc, List.cons_append]
    rw [e3] at hS
    exact Set.disjoint_left.1 (disjoint_capsule_tube a t t' u (u₁ ++ r) hn hk) hcap hS

/-- **Two points of a charted torus on the disk have one model angle,** the angle of a trace disk of the hatch. -/
theorem chart_disk_pair (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hF : IsDiskFamily P ρ ε κ W θ) {e₀ : List Bool} {p₀ : List Step} (hp₀ : p₀ ∈ P e₀)
    {ê : List Bool} {d : Bool} {p : List Step} {st : Step} {w : List Bool} (hw : w ≠ [])
    (hpw : p ∈ P (e₀ ++ w)) (hcell : cellN ê ⊆ cellN (e₀ ++ w)) {δ : ℝ}
    (hδ : SepAt e₀ (lastSign p₀) (relBelow P e₀ p₀) (θ e₀ p₀) w δ) (hwin : winHi ê d - winLo ê d < δ)
    {z z' : Ambient} (hz : z ∈ solidTorus 1) (hz' : z' ∈ solidTorus 1)
    (hD : chartOf (ê, d, p, st) z ∈ placedDisk p₀ (θ e₀ p₀))
    (hD' : chartOf (ê, d, p, st) z' ∈ placedDisk p₀ (θ e₀ p₀)) :
    ∃ (h : Bool) (r : List Step) (β : ℝ), p = p₀ ++ r ∧ β ∈ anglesFrom r.length (hatchGood h) ∧
      z.1 = ((β : ℝ) : Real.Angle) ∧ z'.1 = ((β : ℝ) : Real.Angle) := by
  obtain ⟨r, hr, hpr, h, ζ, hζ, hcore, hon, hht, hpt⟩ := chart_disk_point hP hne hF hp₀ hw hpw hcell hz hD
  obtain ⟨r', -, hpr', h', ζ', hζ', hcore', hon', hht', hpt'⟩ :=
    chart_disk_point hP hne hF hp₀ hw hpw hcell hz' hD'
  have hrr : r' = r := List.append_cancel_left (hpr'.symm.trans hpr)
  subst hrr
  have c1 : winLo ê d ≤ (chartOf (ê, d, p, st) z).2.1 := (chartOf_mem (ê, d, p, st) hz).2.1
  have c2 : (chartOf (ê, d, p, st) z).2.1 ≤ winHi ê d := (chartOf_mem (ê, d, p, st) hz).2.2
  have c3 : winLo ê d ≤ (chartOf (ê, d, p, st) z').2.1 := (chartOf_mem (ê, d, p, st) hz').2.1
  have c4 : (chartOf (ê, d, p, st) z').2.1 ≤ winHi ê d := (chartOf_mem (ê, d, p, st) hz').2.2
  have hclose : |θ e₀ p₀ (hatchHomeo h ζ) - θ e₀ p₀ (hatchHomeo h' ζ')| < δ := by
    rw [← hht, ← hht']
    exact lt_of_le_of_lt (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩) hwin
  obtain ⟨rfl, β, hβ, hm, hm'⟩ := hδ r' hr h h' ζ ζ' hζ hζ' hcore hcore' hon hon' hclose
  have hz1 : ‖z.2.2‖ ≤ 1 := (norm_snd_le z.2).trans hz
  have hz1' : ‖z'.2.2‖ ≤ 1 := (norm_snd_le z'.2).trans hz'
  have hm1 : hatchPoint (lastSign p₀) h ζ ∈ pathMap r' '' meridian β := hm
  have hm1' : hatchPoint (lastSign p₀) h ζ' ∈ pathMap r' '' meridian β := hm'
  rw [hpt] at hm1
  rw [hpt'] at hm1'
  exact ⟨h, r', β, hpr, hβ, angle_of_meridian (y := (z.1, z.2.2)) hz1 hm1,
    angle_of_meridian (y := (z'.1, z'.2.2)) hz1' hm1'⟩

/-! ### The charts of the mixed stages -/

/-- The indices of the charts of the mixed stage of depth `k`: a word `ê` with `|ê| + 1 = L (k + 1)`, a digit, a
tube over the head of length `N k` of `ê ++ [d]`, and the first step of a tube below it over the head of length
`N (k + 1)`. -/
def dIdx (P : List Bool → Set (List Step)) (N L : ℕ → ℕ) (k : ℕ) : Set (List Bool × Bool × List Step × Step) :=
  {c | c.1.length + 1 = L (k + 1) ∧ c.2.2.1 ∈ P ((c.1 ++ [c.2.1]).take (N k)) ∧
    ∃ r : List Step, c.2.2.1 ++ c.2.2.2 :: r ∈ P ((c.1 ++ [c.2.1]).take (N (k + 1)))}

theorem finite_dIdx (hP : IsPathDesign P) (N L : ℕ → ℕ) (k : ℕ) : (dIdx P N L k).Finite := by
  have h : ((⋃ e ∈ {e : List Bool | e.length = L (k + 1) - 1}, ⋃ d ∈ (univ : Set Bool),
      ⋃ p ∈ P ((e ++ [d]).take (N k)),
      (fun st : Step => ((e, d, p, st) : List Bool × Bool × List Step × Step)) ''
        ((fun p' : List Step => (p'.drop p.length).headD ⟨1, 0, false⟩) '' P ((e ++ [d]).take (N (k + 1))))) :
      Set (List Bool × Bool × List Step × Step)).Finite :=
    (finite_length_eq _).biUnion fun e _ => finite_univ.biUnion fun d _ =>
      (hP.finite _).biUnion fun p _ => ((hP.finite _).image _).image _
  refine h.subset ?_
  rintro ⟨e, d, p, st⟩ ⟨h1, h2, r, h3⟩
  have h1' : e.length + 1 = L (k + 1) := h1
  exact mem_biUnion (show e ∈ {e : List Bool | e.length = L (k + 1) - 1} from by
      show e.length = L (k + 1) - 1
      omega)
    (mem_biUnion (mem_univ d) (mem_biUnion h2 ⟨st, ⟨p ++ st :: r, h3, headD_drop_append p st r _⟩, rfl⟩))

/-- The charted tori of one mixed stage are pairwise disjoint. -/
theorem chartOf_disjoint_mixed (hP : IsPathDesign P) {N L : ℕ → ℕ} {k : ℕ}
    {c c' : List Bool × Bool × List Step × Step} (hc : c ∈ dIdx P N L k) (hc' : c' ∈ dIdx P N L k)
    (hne : c ≠ c') : Disjoint (chartOf c '' solidTorus 1) (chartOf c' '' solidTorus 1) := by
  obtain ⟨e, d, p, st⟩ := c
  obtain ⟨e', d', p', st'⟩ := c'
  have hl : e.length + 1 = L (k + 1) := hc.1
  have hl' : e'.length + 1 = L (k + 1) := hc'.1
  have hp : p ∈ P ((e ++ [d]).take (N k)) := hc.2.1
  have hp' : p' ∈ P ((e' ++ [d']).take (N k)) := hc'.2.1
  obtain ⟨r, hr⟩ : ∃ r : List Step, p ++ st :: r ∈ P ((e ++ [d]).take (N (k + 1))) := hc.2.2
  obtain ⟨r', hr'⟩ : ∃ r : List Step, p' ++ st' :: r ∈ P ((e' ++ [d']).take (N (k + 1))) := hc'.2.2
  rw [Set.disjoint_left]
  rintro X ⟨q, hq, rfl⟩ ⟨q', hq', hX⟩
  have k1 : chartOf (e, d, p, st) q ∈ piece4 e p := chartOf_image_subset_piece (e, d, p, st) ⟨q, hq, rfl⟩
  have k2 : chartOf (e, d, p, st) q ∈ piece4 e' p' :=
    chartOf_image_subset_piece (e', d', p', st') ⟨q', hq', hX⟩
  by_cases he : e = e'
  · subst he
    by_cases hd : d = d'
    · subst hd
      by_cases hpp : p = p'
      · subst hpp
        have hst : st ≠ st' := by
          rintro rfl
          exact hne rfl
        obtain ⟨hn, hk⟩ := first_step_anti hP hr hr' hst
        have h1 : ‖q.2.2‖ ≤ 1 := (norm_snd_le q.2).trans hq
        have h1' : ‖q'.2.2‖ ≤ 1 := (norm_snd_le q'.2).trans hq'
        rw [chartOf_apply, chartOf_apply] at hX
        have e1' := congrArg Prod.fst hX
        have e2' := congrArg (fun Y : Ambient => Y.2.2) hX
        have e1 : (pathMap p (outer st' (q'.1, q'.2.2))).1 = (pathMap p (outer st (q.1, q.2.2))).1 := e1'
        have e2 : (pathMap p (outer st' (q'.1, q'.2.2))).2 = (pathMap p (outer st (q.1, q.2.2))).2 := e2'
        have h4 : outer st' (q'.1, q'.2.2) = outer st (q.1, q.2.2) :=
          pathMap_injOn p (openT_subset_stageT (outer_unit_mem_openT st' (x := (q'.1, q'.2.2)) h1'))
            (openT_subset_stageT (outer_unit_mem_openT st (x := (q.1, q.2.2)) h1)) (Prod.ext e1 e2)
        exact outer_unit_ne hn hk (x := (q.1, q.2.2)) (x' := (q'.1, q'.2.2)) h1 h1' h4.symm
      · exact Set.disjoint_left.1 (hP.disjoint_tubes hp hp' hpp) k1.1 k2.1
    · have hsep := win_sep e
      have a1 : winLo e d ≤ (chartOf (e, d, p, st) q).2.1 := (chartOf_mem (e, d, p, st) hq).2.1
      have a2 : (chartOf (e, d, p, st) q).2.1 ≤ winHi e d := (chartOf_mem (e, d, p, st) hq).2.2
      have a3 : winLo e d' ≤ (chartOf (e, d, p, st) q).2.1 := by
        have h := (chartOf_mem (e, d', p', st') hq').2.1
        rw [hX] at h
        exact h
      have a4 : (chartOf (e, d, p, st) q).2.1 ≤ winHi e d' := by
        have h := (chartOf_mem (e, d', p', st') hq').2.2
        rw [hX] at h
        exact h
      cases d <;> cases d'
      · exact hd rfl
      · linarith
      · linarith
      · exact hd rfl
  · exact Set.disjoint_left.1 (cellN_disjoint_of_ne (by omega) he) k1.2 k2.2

/-- A charted torus of the stage `k` lies in the stage `k`. -/
theorem chartOf_subset_mixStage {N L : ℕ → ℕ} (hNL : ∀ k, N k ≤ L k) (hL1 : ∀ k, L k + 1 ≤ L (k + 1)) {k : ℕ}
    {c : List Bool × Bool × List Step × Step} (hc : c ∈ dIdx P N L k) :
    chartOf c '' solidTorus 1 ⊆ mixStage P N L k := by
  obtain ⟨e, d, p, st⟩ := c
  have hl : e.length + 1 = L (k + 1) := hc.1
  have hp : p ∈ P ((e ++ [d]).take (N k)) := hc.2.1
  have h1 := hNL k
  have h2 := hL1 k
  have hNe : N k ≤ e.length := by omega
  have hLe : L k ≤ e.length := by omega
  intro X hX
  have hX' : X ∈ piece4 e p := chartOf_image_subset_piece (e, d, p, st) hX
  have hidx : (e.take (L k), p) ∈ mixIdx P N L k := by
    refine ⟨?_, ?_⟩
    · show (e.take (L k)).length = L k
      rw [List.length_take]
      exact min_eq_left hLe
    · show p ∈ P ((e.take (L k)).take (N k))
      rw [List.take_take, min_eq_left h1]
      rw [List.take_append_of_le_length hNe] at hp
      exact hp
  exact mem_biUnion hidx ⟨hX'.1, cellN_take_subset e (L k) hX'.2⟩

/-- Every component of the next stage lies in a charted local tube. -/
theorem mixStage_component_subset (hP : IsPathDesign P) {N L : ℕ → ℕ}
    (hsys : IsPieceSystem (mixIdx P N L) mixPiece) (hN1 : ∀ k, N (k + 1) = N k + 1) (hNL : ∀ k, N k ≤ L k)
    (hL1 : ∀ k, L k + 1 ≤ L (k + 1)) (k : ℕ) {x : Ambient} (hx : x ∈ mixStage P N L (k + 1)) :
    ∃ c ∈ dIdx P N L k, connectedComponentIn (mixStage P N L (k + 1)) x ⊆ chartOf c '' localTube := by
  obtain ⟨⟨e', p'⟩, ha, hxa⟩ := mem_iUnion₂.1 hx
  have hcomp : connectedComponentIn (mixStage P N L (k + 1)) x = mixPiece (e', p') := hsys.component ha hxa
  have hlen : e'.length = L (k + 1) := ha.1
  have hp' : p' ∈ P (e'.take (N (k + 1))) := ha.2
  have h2 := hL1 k
  have h3 := hNL (k + 1)
  have h4 := hN1 k
  obtain ⟨e, d, rfl⟩ : ∃ (e : List Bool) (d : Bool), e' = e ++ [d] := by
    rcases List.eq_nil_or_concat e' with h | ⟨e, d, h⟩
    · rw [h, List.length_nil] at hlen
      omega
    · exact ⟨e, d, by rw [h, List.concat_eq_append]⟩
  have hle : e.length + 1 = L (k + 1) := by
    rw [← hlen, List.length_append, List.length_singleton]
  have hp2 := hp'
  rw [take_eq_append (e := e ++ [d]) (show N k ≤ N (k + 1) by omega)] at hp2
  obtain ⟨p, hp, r, rfl, hr, -⟩ := hP.ancestor ((e ++ [d]).take (N k)) _ p' hp2
  have hw : ((e ++ [d]).take (N (k + 1))).drop (N k) ≠ [] := by
    intro h
    have h5 := congrArg List.length h
    rw [List.length_drop, List.length_take, List.length_append, List.length_singleton, List.length_nil] at h5
    omega
  obtain ⟨st, r', rfl⟩ := List.exists_cons_of_ne_nil (hr hw)
  refine ⟨(e, d, p, st), ⟨hle, hp, r', hp'⟩, ?_⟩
  rw [hcomp]
  exact piece_subset_chart e d p st r'

/-! ### The angular reparametrization and the slice angles -/

theorem good_bounds {α : ℝ} (hα : α ∈ goodAngles) : 25 / 64 < α ∧ α < 2 * π - 25 / 64 := by
  have h := pi_gt
  obtain ⟨h1, h2⟩ : π / 8 ≤ α ∧ α ≤ 15 * π / 8 := hα
  constructor <;> linarith

theorem exists_shift (α : ℝ) : ∃ g : Ambient ≃ₜ Ambient, α ∈ goodAngles →
    ((∀ p, (g p).2 = p.2) ∧ (∀ p, (g p).1 = ((α : ℝ) : Real.Angle) ↔ p ∈ slice) ∧
      g '' localTube = localTube) := by
  by_cases hα : α ∈ goodAngles
  · obtain ⟨g, hg⟩ := angleShift_holds.2 α (good_bounds hα).1 (good_bounds hα).2
    exact ⟨g, fun _ => hg⟩
  · exact ⟨Homeomorph.refl _, fun h => absurd h hα⟩

/-- The angular reparametrization of the model which moves the model slice to the angle `α`. -/
def shiftOf (α : ℝ) : Ambient ≃ₜ Ambient := (exists_shift α).choose

theorem shiftOf_spec {α : ℝ} (hα : α ∈ goodAngles) :
    (∀ p, (shiftOf α p).2 = p.2) ∧ (∀ p, (shiftOf α p).1 = ((α : ℝ) : Real.Angle) ↔ p ∈ slice) ∧
      shiftOf α '' localTube = localTube :=
  (exists_shift α).choose_spec hα

theorem shiftOf_mem_solidTorus {α : ℝ} (hα : α ∈ goodAngles) {z : Ambient} :
    shiftOf α z ∈ solidTorus 1 ↔ z ∈ solidTorus 1 := by
  show ‖(shiftOf α z).2‖ ≤ 1 ↔ ‖z.2‖ ≤ 1
  rw [(shiftOf_spec hα).1 z]

theorem shiftOf_image_solidTorus {α : ℝ} (hα : α ∈ goodAngles) : shiftOf α '' solidTorus 1 = solidTorus 1 := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (shiftOf_mem_solidTorus hα).2 hz
  · intro hq
    refine ⟨(shiftOf α).symm q, ?_, (shiftOf α).apply_symm_apply q⟩
    rw [← shiftOf_mem_solidTorus hα, Homeomorph.apply_symm_apply]
    exact hq

theorem half_pi_mem_good : π / 2 ∈ goodAngles := by
  have h := Real.pi_pos
  constructor <;> linarith

theorem half_pi_mem_anglesFrom : ∀ n : ℕ, π / 2 ∈ anglesFrom n (π / 2)
  | 0 => by
    rw [anglesFrom_zero]
    exact mem_singleton _
  | n + 1 => by
    rw [anglesFrom_succ]
    refine mem_iUnion.2 ⟨false, ?_⟩
    have hb : branch false (π / 2) = π / 2 := by
      unfold branch
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    rw [hb]
    exact half_pi_mem_anglesFrom n

/-- The admissible slice angles of a chart: `π/2`, or an angle of the trace of a hatch of the disk of `p₀` on the
relative path of the chart. -/
def Adm (p₀ : List Step) (c : List Bool × Bool × List Step × Step) (α : ℝ) : Prop :=
  α = π / 2 ∨ ∃ (h : Bool) (r : List Step), c.2.2.1 = p₀ ++ r ∧ α ∈ anglesFrom r.length (hatchGood h)

theorem Adm.good {p₀ : List Step} {c : List Bool × Bool × List Step × Step} {α : ℝ} (h : Adm p₀ c α) :
    α ∈ goodAngles := by
  rcases h with h | ⟨h, r, -, hα⟩
  · rw [h]
    exact half_pi_mem_good
  · exact anglesFrom_subset r.length (hatchGood_mem h) hα

/-- A good slice angle of a chart for the set `D`: admissible, and every point of the charted torus in `D` is
charted from the slice at that angle. -/
structure GoodSlice (p₀ : List Step) (D : Set Ambient) (c : List Bool × Bool × List Step × Step) (α : ℝ) :
    Prop where
  adm : Adm p₀ c α
  slice : ∀ z ∈ solidTorus 1, chartOf c z ∈ D → z.1 = ((α : ℝ) : Real.Angle)

open Classical in
/-- The slice angle of a chart. -/
def sliceAngle (p₀ : List Step) (D : Set Ambient) (c : List Bool × Bool × List Step × Step) : ℝ :=
  if h : ∃ α, GoodSlice p₀ D c α then h.choose else π / 2

theorem adm_sliceAngle (p₀ : List Step) (D : Set Ambient) (c : List Bool × Bool × List Step × Step) :
    Adm p₀ c (sliceAngle p₀ D c) := by
  unfold sliceAngle
  split_ifs with h
  · exact h.choose_spec.adm
  · exact Or.inl rfl

theorem goodSlice_sliceAngle {p₀ : List Step} {D : Set Ambient} {c : List Bool × Bool × List Step × Step}
    (h : ∃ α, GoodSlice p₀ D c α) : GoodSlice p₀ D c (sliceAngle p₀ D c) := by
  unfold sliceAngle
  split_ifs
  exact h.choose_spec

/-- The chart of an index, reparametrized so that its slice angle is the model slice. -/
def dChart (p₀ : List Step) (D : Set Ambient) (c : List Bool × Bool × List Step × Step) :
    OpenPartialHomeomorph Ambient Ambient :=
  (shiftOf (sliceAngle p₀ D c)).toOpenPartialHomeomorph.trans (chartOf c)

theorem dChart_apply (p₀ : List Step) (D : Set Ambient) (c : List Bool × Bool × List Step × Step) (z : Ambient) :
    dChart p₀ D c z = chartOf c (shiftOf (sliceAngle p₀ D c) z) := rfl

theorem dChart_coe (p₀ : List Step) (D : Set Ambient) (c : List Bool × Bool × List Step × Step) :
    (dChart p₀ D c : Ambient → Ambient) = chartOf c ∘ shiftOf (sliceAngle p₀ D c) := rfl

theorem dChart_source (p₀ : List Step) (D : Set Ambient) (c : List Bool × Bool × List Step × Step) :
    solidTorus 1 ⊆ (dChart p₀ D c).source := by
  intro z hz
  unfold dChart
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨mem_univ _, chartOf_source c ((shiftOf_mem_solidTorus (adm_sliceAngle p₀ D c).good).2 hz)⟩

theorem dChart_image_solidTorus (p₀ : List Step) (D : Set Ambient) (c : List Bool × Bool × List Step × Step) :
    dChart p₀ D c '' solidTorus 1 = chartOf c '' solidTorus 1 := by
  rw [dChart_coe, image_comp, shiftOf_image_solidTorus (adm_sliceAngle p₀ D c).good]

theorem dChart_image_localTube (p₀ : List Step) (D : Set Ambient) (c : List Bool × Bool × List Step × Step) :
    dChart p₀ D c '' localTube = chartOf c '' localTube := by
  rw [dChart_coe, image_comp, (shiftOf_spec (adm_sliceAngle p₀ D c).good).2.2]

/-! ### The disk meets a charted torus in one slice -/

/-- The word of a chart which meets the disk. -/
theorem chart_word (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    {e₀ : List Bool} {p₀ : List Step} (hp₀ : p₀ ∈ P e₀) {N L : ℕ → ℕ} (hN : ∀ k, N k = e₀.length + 1 + k)
    (hNL : ∀ k, N k ≤ L k) (hL1 : ∀ k, L k + 1 ≤ L (k + 1)) {k : ℕ} {ê : List Bool} {d : Bool} {p : List Step}
    {st : Step} (hc : (ê, d, p, st) ∈ dIdx P N L k) {z : Ambient} (hz : z ∈ solidTorus 1)
    (hD : chartOf (ê, d, p, st) z ∈ placedDisk p₀ (θ e₀ p₀)) :
    ∃ w : List Bool, w.length = k + 1 ∧ p ∈ P (e₀ ++ w) ∧ cellN ê ⊆ cellN (e₀ ++ w) := by
  have hl : ê.length + 1 = L (k + 1) := hc.1
  have hp : p ∈ P ((ê ++ [d]).take (N k)) := hc.2.1
  have h1 := hNL k
  have h2 := hL1 k
  have h3 := hN k
  have hNe : N k ≤ ê.length := by omega
  obtain ⟨x, -, hX⟩ := mem_placedDisk hD
  have hht : (chartOf (ê, d, p, st) z).2.1 = θ e₀ p₀ x := by rw [hX]
  have ht1 : θ e₀ p₀ x ∈ cellN e₀ := disk_height_mem_cellN hρ hF hp₀ x
  have ht2 : θ e₀ p₀ x ∈ cellN ê := by
    rw [← hht]
    exact (chartOf_image_subset_piece (ê, d, p, st) ⟨z, hz, rfl⟩).2
  have htake : ê.take e₀.length = e₀ := take_eq_of_mem_cellN (by omega) ht1 ht2
  have hsplit : ê.take (N k) = e₀ ++ (ê.take (N k)).drop e₀.length := by
    have h := take_eq_append (e := ê) (show e₀.length ≤ N k by omega)
    rw [htake] at h
    exact h
  rw [List.take_append_of_le_length hNe] at hp
  refine ⟨(ê.take (N k)).drop e₀.length, ?_, ?_, ?_⟩
  · rw [List.length_drop, List.length_take]
    omega
  · rw [← hsplit]
    exact hp
  · rw [← hsplit]
    exact cellN_take_subset ê (N k)

/-- **Every chart of the mixed stages has a good slice angle for the disk.** -/
theorem exists_goodSlice (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    {e₀ : List Bool} {p₀ : List Step} (hp₀ : p₀ ∈ P e₀) {N L : ℕ → ℕ} (hN : ∀ k, N k = e₀.length + 1 + k)
    (hNL : ∀ k, N k ≤ L k) (hL1 : ∀ k, L k + 1 ≤ L (k + 1)) {δw : List Bool → ℝ}
    (hδw : ∀ w : List Bool, SepAt e₀ (lastSign p₀) (relBelow P e₀ p₀) (θ e₀ p₀) w (δw w))
    (hwin : ∀ k, ∀ w : List Bool, w.length = k + 1 → 3 / 2 * (1 / 3 : ℝ) ^ L (k + 1) < δw w) {k : ℕ}
    {c : List Bool × Bool × List Step × Step} (hc : c ∈ dIdx P N L k) :
    ∃ α, GoodSlice p₀ (placedDisk p₀ (θ e₀ p₀)) c α := by
  by_cases hmeet : ∃ z ∈ solidTorus 1, chartOf c z ∈ placedDisk p₀ (θ e₀ p₀)
  · obtain ⟨z₁, hz₁, hD₁⟩ := hmeet
    obtain ⟨ê, d, p, st⟩ := c
    obtain ⟨w, hwl, hpw, hcell⟩ := chart_word hρ hF hp₀ hN hNL hL1 hc hz₁ hD₁
    have hw : w ≠ [] := by
      intro h
      rw [h] at hwl
      simp at hwl
    have hl : ê.length + 1 = L (k + 1) := hc.1
    have hwin' : winHi ê d - winLo ê d < δw w := by
      rw [win_length, hl]
      exact hwin k w hwl
    have key : ∀ {z z' : Ambient}, z ∈ solidTorus 1 → z' ∈ solidTorus 1 →
        chartOf (ê, d, p, st) z ∈ placedDisk p₀ (θ e₀ p₀) → chartOf (ê, d, p, st) z' ∈ placedDisk p₀ (θ e₀ p₀) →
        ∃ (h : Bool) (r : List Step) (β : ℝ), p = p₀ ++ r ∧ β ∈ anglesFrom r.length (hatchGood h) ∧
          z.1 = ((β : ℝ) : Real.Angle) ∧ z'.1 = ((β : ℝ) : Real.Angle) :=
      fun hz hz' hD hD' => chart_disk_pair hP hne hF hp₀ hw hpw hcell (hδw w) hwin' hz hz' hD hD'
    obtain ⟨h, r, β, hpr, hβ, e1, -⟩ := key hz₁ hz₁ hD₁ hD₁
    refine ⟨β, Or.inr ⟨h, r, hpr, hβ⟩, fun z hz hD => ?_⟩
    obtain ⟨-, -, β', -, -, e1', e2'⟩ := key hz₁ hz hD₁ hD
    exact e2'.trans (e1'.symm.trans e1)
  · exact ⟨π / 2, Or.inl rfl, fun z hz hD => absurd ⟨z, hz, hD⟩ hmeet⟩

/-! ### Small slices -/

/-- The image of a meridian at a trace angle is small. -/
theorem meridian_small (r : List Step) {α₀ α : ℝ} (hα₀ : α₀ ∈ goodAngles) (hα : α ∈ anglesFrom r.length α₀)
    {ξ ξ' : ℂ} (hξ : ‖ξ‖ ≤ 2) (hξ' : ‖ξ'‖ ≤ 2) :
    dist (pathMap r (((α + idealShift : ℝ) : Real.Angle), ξ))
      (pathMap r (((α + idealShift : ℝ) : Real.Angle), ξ')) ≤ 4 * (7 / 8192 : ℝ) ^ r.length := by
  obtain ⟨c, U, hU⟩ := pathMap_meridian r hα₀ α hα
  obtain ⟨hs0, hs1⟩ := pathScale_bounds r
  have h1 : dist (c + pathScale r • U ξ) (c + pathScale r • U ξ') = pathScale r * dist ξ ξ' := by
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hs0.le, LinearIsometryEquiv.dist_map]
  have h2 : dist ξ ξ' ≤ 4 := by
    calc dist ξ ξ' ≤ ‖ξ‖ + ‖ξ'‖ := dist_le_norm_add_norm ξ ξ'
      _ ≤ 4 := by linarith
  have h3 : pathScale r * dist ξ ξ' ≤ (7 / 8192 : ℝ) ^ r.length * 4 :=
    mul_le_mul hs1 h2 dist_nonneg (by positivity)
  rw [hU ξ, hU ξ', Prod.dist_eq]
  show max (dist ((α₀ + idealShift : ℝ) : Real.Angle) ((α₀ + idealShift : ℝ) : Real.Angle))
    (dist (c + pathScale r • U ξ) (c + pathScale r • U ξ')) ≤ _
  rw [dist_self, h1]
  exact max_le (by positivity) (by linarith)

/-- The charted slice at a trace angle of the relative path is small. -/
theorem chart_slice_small {q₀ r : List Step} (st : Step) {α₀ α : ℝ} (hα₀ : α₀ ∈ goodAngles)
    (hα : α ∈ anglesFrom r.length α₀) {δ η : ℝ}
    (hδ : ∀ b ∈ stageT, ∀ b' ∈ stageT, dist b b' < δ → dist (pathMap q₀ b) (pathMap q₀ b') < η)
    (hsmall : 4 * (7 / 8192 : ℝ) ^ r.length < δ) {v v' : ℂ} (hv : ‖v‖ ≤ 1) (hv' : ‖v'‖ ≤ 1) :
    dist (pathMap (q₀ ++ r) (outer st (((α : ℝ) : Real.Angle), v)))
      (pathMap (q₀ ++ r) (outer st (((α : ℝ) : Real.Angle), v'))) < η := by
  have ho : ∀ u : ℂ, outer st (((α : ℝ) : Real.Angle), u) =
      (((α + idealShift : ℝ) : Real.Angle), (outer st (((α : ℝ) : Real.Angle), u)).2) := fun u =>
    Prod.ext (by
      show ((α : ℝ) : Real.Angle) + ((idealShift : ℝ) : Real.Angle) = _
      rw [Real.Angle.coe_add]) rfl
  have hn : ∀ u : ℂ, ‖u‖ ≤ 1 → ‖(outer st (((α : ℝ) : Real.Angle), u)).2‖ ≤ 2 := fun u hu =>
    (mem_ball_zero_iff.1 (outer_unit_mem_openT st (x := (((α : ℝ) : Real.Angle), u)) hu).2).le
  have hT : ∀ u : ℂ, ‖u‖ ≤ 1 → pathMap r (outer st (((α : ℝ) : Real.Angle), u)) ∈ stageT := fun u hu =>
    pathMap_mapsTo r (openT_subset_stageT (outer_unit_mem_openT st (x := (((α : ℝ) : Real.Angle), u)) hu))
  rw [pathMap_append, Function.comp_apply, Function.comp_apply]
  refine hδ _ (hT v hv) _ (hT v' hv') ?_
  have hms := meridian_small r hα₀ hα (hn v hv) (hn v' hv')
  rw [← ho v, ← ho v'] at hms
  exact lt_of_le_of_lt hms hsmall

/-- The distance of two points of the model with small spatial and level parts. -/
theorem dist_ambient_lt {a a' : Real.Angle × ℂ} {t t' η : ℝ} (h1 : dist a a' < η) (h2 : dist t t' < η) :
    dist ((a.1, (t, a.2)) : Ambient) (a'.1, (t', a'.2)) < η := by
  rw [Prod.dist_eq] at h1
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_lt ((le_max_left _ _).trans_lt h1) (max_lt h2 ((le_max_right _ _).trans_lt h1))

/-! ### The criterion -/

/-- **The mixed stages shrink relative to the disk,** given depth functions for which the level windows of the
charts are shorter than the separation constants of the disk. -/
theorem shrinksInside_of_sep (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    {e₀ : List Bool} {p₀ : List Step} (hp₀ : p₀ ∈ P e₀) {N L : ℕ → ℕ} (hN : ∀ k, N k = e₀.length + 1 + k)
    (hNL : ∀ k, N k ≤ L k) (hL1 : ∀ k, L k + 1 ≤ L (k + 1))
    (hsys : IsPieceSystem (mixIdx P N L) mixPiece) {δw : List Bool → ℝ}
    (hδw : ∀ w : List Bool, SepAt e₀ (lastSign p₀) (relBelow P e₀ p₀) (θ e₀ p₀) w (δw w))
    (hwin : ∀ k, ∀ w : List Bool, w.length = k + 1 → 3 / 2 * (1 / 3 : ℝ) ^ L (k + 1) < δw w) :
    ShrinksInside (mixStage P N L) (placedDisk p₀ (θ e₀ p₀)) := by
  have hfin : ∀ k, Finite ↥(dIdx P N L k) := fun k => (finite_dIdx hP N L k).to_subtype
  let E : ∀ k, Fin (Nat.card ↥(dIdx P N L k)) ≃ ↥(dIdx P N L k) := fun k =>
    (Finite.equivFin ↥(dIdx P N L k)).symm
  refine sliceStages_holds (fun k => hsys.stage_anti (Nat.le_succ k))
    (fun k m => dChart p₀ (placedDisk p₀ (θ e₀ p₀)) (E k m).1) ?_ ?_ ?_ ?_ ?_ ?_
  · intro k m
    exact dChart_source _ _ _
  · intro k m
    rw [dChart_image_solidTorus]
    exact chartOf_subset_mixStage hNL hL1 (E k m).2
  · intro k m m' hmm
    show Disjoint (dChart p₀ (placedDisk p₀ (θ e₀ p₀)) (E k m).1 '' solidTorus 1)
      (dChart p₀ (placedDisk p₀ (θ e₀ p₀)) (E k m').1 '' solidTorus 1)
    rw [dChart_image_solidTorus, dChart_image_solidTorus]
    exact chartOf_disjoint_mixed hP (E k m).2 (E k m').2 (fun h => hmm ((E k).injective (Subtype.ext h)))
  · intro k m z hz hzD
    have hgs := goodSlice_sliceAngle (exists_goodSlice hP hne hρ hF hp₀ hN hNL hL1 hδw hwin (E k m).2)
    have hα := (adm_sliceAngle p₀ (placedDisk p₀ (θ e₀ p₀)) (E k m).1).good
    rw [dChart_apply] at hzD
    exact ((shiftOf_spec hα).2.1 z).1 (hgs.slice _ ((shiftOf_mem_solidTorus hα).2 hz) hzD)
  · intro k x hx
    obtain ⟨c, hc, hsub⟩ := mixStage_component_subset hP hsys (fun j => by rw [hN, hN]; omega) hNL hL1 k hx
    refine ⟨(E k).symm ⟨c, hc⟩, ?_⟩
    rw [dChart_image_localTube, Equiv.apply_symm_apply]
    exact hsub
  · intro η hη
    obtain ⟨δ₀, hδ₀, hδ₀'⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_stageT.uniformContinuousOn_of_continuous (pathMap_continuousOn p₀)) η hη
    have hδpos : 0 < min δ₀ η := lt_min hδ₀ hη
    obtain ⟨K₁, hK₁⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < min δ₀ η / 4 by positivity)
      (show (7 / 8192 : ℝ) < 1 by norm_num)
    obtain ⟨K₂, hK₂⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < η / (3 / 2) by positivity)
      (show (1 / 3 : ℝ) < 1 by norm_num)
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)] at hK₁
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 3 / 2)] at hK₂
    have hpow : ∀ n : ℕ, K₁ ≤ n → 4 * (7 / 8192 : ℝ) ^ n < min δ₀ η := fun n hn => by
      have h1 : (7 / 8192 : ℝ) ^ n ≤ (7 / 8192 : ℝ) ^ K₁ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      linarith
    have hδA : ∀ b ∈ stageT, ∀ b' ∈ stageT, dist b b' < min δ₀ η →
        dist (pathMap [] b) (pathMap [] b') < η := fun b _ b' _ hbb => by
      rw [pathMap_nil]
      exact lt_of_lt_of_le hbb (min_le_right _ _)
    have hδB : ∀ b ∈ stageT, ∀ b' ∈ stageT, dist b b' < min δ₀ η →
        dist (pathMap p₀ b) (pathMap p₀ b') < η := fun b hb b' hb' hbb =>
      hδ₀' b hb b' hb' (lt_of_lt_of_le hbb (min_le_left _ _))
    refine ⟨max (K₁ + p₀.length) K₂, fun k hk m q hq q' hq' => ?_⟩
    have hk1 : K₁ + p₀.length ≤ k := (le_max_left _ _).trans hk
    have hk2 : K₂ ≤ k := (le_max_right _ _).trans hk
    have hc : (E k m).1 ∈ dIdx P N L k := (E k m).2
    generalize (E k m).1 = c at hc ⊢
    obtain ⟨ê, d, p, st⟩ := c
    have hl : ê.length + 1 = L (k + 1) := hc.1
    have hp : p ∈ P ((ê ++ [d]).take (N k)) := hc.2.1
    have g1 := hNL k
    have g2 := hL1 k
    have g3 := hN k
    have hadm := adm_sliceAngle p₀ (placedDisk p₀ (θ e₀ p₀)) (ê, d, p, st)
    have hα := hadm.good
    obtain ⟨hs1, hs2, -⟩ := shiftOf_spec hα
    rw [dChart_apply, dChart_apply]
    have hyT : shiftOf (sliceAngle p₀ (placedDisk p₀ (θ e₀ p₀)) (ê, d, p, st)) q ∈ solidTorus 1 :=
      (shiftOf_mem_solidTorus hα).2 hq.2
    have hyT' : shiftOf (sliceAngle p₀ (placedDisk p₀ (θ e₀ p₀)) (ê, d, p, st)) q' ∈ solidTorus 1 :=
      (shiftOf_mem_solidTorus hα).2 hq'.2
    have hy1 := (hs2 q).2 hq.1
    have hy1' := (hs2 q').2 hq'.1
    generalize shiftOf (sliceAngle p₀ (placedDisk p₀ (θ e₀ p₀)) (ê, d, p, st)) q = y at hyT hy1 ⊢
    generalize shiftOf (sliceAngle p₀ (placedDisk p₀ (θ e₀ p₀)) (ê, d, p, st)) q' = y' at hyT' hy1' ⊢
    generalize sliceAngle p₀ (placedDisk p₀ (θ e₀ p₀)) (ê, d, p, st) = α at hadm hα hy1 hy1'
    have hv : ‖y.2.2‖ ≤ 1 := (norm_snd_le y.2).trans hyT
    have hv' : ‖y'.2.2‖ ≤ 1 := (norm_snd_le y'.2).trans hyT'
    have hplen : N k ≤ p.length := by
      have h := hP.length_le _ p hp
      rw [List.length_take, List.length_append, List.length_singleton] at h
      omega
    have hspat : dist (pathMap p (outer st (y.1, y.2.2))) (pathMap p (outer st (y'.1, y'.2.2))) < η := by
      rw [hy1, hy1']
      rcases hadm with hπ | ⟨h, r, hpr, hαr⟩
      · rw [hπ]
        have h5 := chart_slice_small (q₀ := []) (r := p) st half_pi_mem_good (half_pi_mem_anglesFrom p.length)
          hδA (hpow p.length (by omega)) hv hv'
        rwa [List.nil_append] at h5
      · have hpr' : p = p₀ ++ r := hpr
        have hrlen : K₁ ≤ r.length := by
          have h6 := congrArg List.length hpr'
          rw [List.length_append] at h6
          omega
        rw [hpr']
        exact chart_slice_small st (hatchGood_mem h) hαr hδB (hpow r.length hrlen) hv hv'
    have hlev : dist (winH (loN (ê ++ [d])) (hiN (ê ++ [d])) (loN_lt_hiN _) y.2.1)
        (winH (loN (ê ++ [d])) (hiN (ê ++ [d])) (loN_lt_hiN _) y'.2.1) < η := by
      have b1 := (chartOf_mem (ê, d, p, st) hyT).2
      have b2 := (chartOf_mem (ê, d, p, st) hyT').2
      rw [chartOf_apply] at b1 b2
      have c1 : winLo ê d ≤ winH (loN (ê ++ [d])) (hiN (ê ++ [d])) (loN_lt_hiN _) y.2.1 := b1.1
      have c2 : winH (loN (ê ++ [d])) (hiN (ê ++ [d])) (loN_lt_hiN _) y.2.1 ≤ winHi ê d := b1.2
      have c3 : winLo ê d ≤ winH (loN (ê ++ [d])) (hiN (ê ++ [d])) (loN_lt_hiN _) y'.2.1 := b2.1
      have c4 : winH (loN (ê ++ [d])) (hiN (ê ++ [d])) (loN_lt_hiN _) y'.2.1 ≤ winHi ê d := b2.2
      have hwl := win_length ê d
      have hpow3 : (1 / 3 : ℝ) ^ (ê.length + 1) ≤ (1 / 3 : ℝ) ^ K₂ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hab : |winH (loN (ê ++ [d])) (hiN (ê ++ [d])) (loN_lt_hiN _) y.2.1 -
          winH (loN (ê ++ [d])) (hiN (ê ++ [d])) (loN_lt_hiN _) y'.2.1| ≤ winHi ê d - winLo ê d :=
        abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
      rw [Real.dist_eq]
      linarith
    rw [chartOf_apply, chartOf_apply]
    exact dist_ambient_lt hspat hlev

end Disk

/-! ### Mixed stages and stages -/

section Compare

variable {P : List Bool → Set (List Step)}

/-- A mixed stage of depth `k` lies in the stage of depth `N k`. -/
theorem mixStage_subset_stage4 {N L : ℕ → ℕ} (hNL : ∀ k, N k ≤ L k) (k : ℕ) :
    mixStage P N L k ⊆ stage4 P (N k) := by
  intro X hX
  obtain ⟨⟨e, p⟩, ⟨hlen, hp⟩, hXp⟩ := mem_iUnion₂.1 hX
  have hlen' : e.length = L k := hlen
  have hp' : p ∈ P (e.take (N k)) := hp
  have hXp' : X ∈ piece4 e p := hXp
  refine mem_stage4.2 ⟨e.take (N k), ?_, p, hp', hXp'.1, cellN_take_subset e (N k) hXp'.2⟩
  rw [List.length_take]
  have h1 := hNL k
  exact min_eq_left (by omega)

/-- The stage of depth `L k` lies in the mixed stage of depth `k`. -/
theorem stage4_subset_mixStage (hP : IsPathDesign P) (N L : ℕ → ℕ) (k : ℕ) :
    stage4 P (L k) ⊆ mixStage P N L k := by
  intro X hX
  obtain ⟨e, he, p, hp, hXp⟩ := mem_stage4.1 hX
  have hp' : p ∈ P (e.take (N k) ++ e.drop (N k)) := by
    rw [List.take_append_drop]
    exact hp
  obtain ⟨q, hq, r, rfl, -, -⟩ := hP.ancestor (e.take (N k)) (e.drop (N k)) p hp'
  exact mem_biUnion (show (e, q) ∈ mixIdx P N L k from ⟨he, hq⟩) ⟨tube_append_subset q r hXp.1, hXp.2⟩

/-- The stages decrease. -/
theorem stage4_anti (hP : IsPathDesign P) {m n : ℕ} (h : m ≤ n) : stage4 P n ⊆ stage4 P m :=
  antitone_nat_of_succ_le (fun k => stage4_succ_subset hP k) h

/-- Shrinking of mixed stages gives shrinking of the stages. -/
theorem shrinksInside_stage4_of_mixStage (hP : IsPathDesign P) {N L : ℕ → ℕ} (hNL : ∀ k, N k ≤ L k)
    (hunb : ∀ n : ℕ, ∃ k, n ≤ N k) {A : Set Ambient} (h : ShrinksInside (mixStage P N L) A) :
    ShrinksInside (stage4 P) A := by
  intro i η hη
  obtain ⟨k, hk⟩ := hunb i
  obtain ⟨j, g, hgA, hgoff, hgcomp, hgsmall⟩ := h k η hη
  have h1 : mixStage P N L k ⊆ stage4 P i := (mixStage_subset_stage4 hNL k).trans (stage4_anti hP hk)
  have h2 : stage4 P (L j) ⊆ mixStage P N L j := stage4_subset_mixStage hP N L j
  refine ⟨L j, g, hgA, fun x hx => hgoff x fun hxk => hx (h1 hxk), ?_, ?_⟩
  · intro x hx
    by_cases hxk : x ∈ mixStage P N L k
    · exact connectedComponentIn_mono x h1 (hgcomp x hxk)
    · rw [hgoff x hxk]
      exact mem_connectedComponentIn hx
  · intro x hx x' hx'
    exact hgsmall x (h2 hx) x' (connectedComponentIn_mono x h2 hx')

end Compare

/-! ### The depth functions -/

/-- The tube depths of the disk-adapted stages. -/
def depthN (n₀ k : ℕ) : ℕ := n₀ + 1 + k

/-- The cell depths of the disk-adapted stages. -/
def depthL (n₀ : ℕ) (mj : ℕ → ℕ) (k : ℕ) : ℕ := n₀ + 1 + k + 1 + ∑ i ∈ Finset.range (k + 2), mj i

theorem depthL_succ (n₀ : ℕ) (mj : ℕ → ℕ) (k : ℕ) : depthL n₀ mj (k + 1) = depthL n₀ mj k + 1 + mj (k + 2) := by
  show n₀ + 1 + (k + 1) + 1 + ∑ i ∈ Finset.range (k + 2 + 1), mj i =
    n₀ + 1 + k + 1 + ∑ i ∈ Finset.range (k + 2), mj i + 1 + mj (k + 2)
  rw [Finset.sum_range_succ]
  omega

theorem le_depthL (n₀ : ℕ) (mj : ℕ → ℕ) (k : ℕ) : mj (k + 1) ≤ depthL n₀ mj (k + 1) := by
  have h : mj (k + 1) ≤ ∑ i ∈ Finset.range (k + 1 + 2), mj i :=
    Finset.single_le_sum (f := mj) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  unfold depthL
  omega

/-- **The stages shrink relative to a disk.** -/
theorem diskShrink_holds : diskShrinkTarget := by
  intro P hP hne ρ ε κ W θ hρ hF e₀ p₀ hp₀ hsep
  have hsep' : ∀ w : List Bool, ∃ δ : ℝ, 0 < δ ∧
      SepAt e₀ (lastSign p₀) (relBelow P e₀ p₀) (θ e₀ p₀) w δ := hsep
  choose δw hδw_pos hδw using hsep'
  have hdj : ∀ j : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ w ∈ {w : List Bool | w.length = j}, c ≤ δw w := fun j =>
    exists_pos_le_finite (finite_length_eq j) (fun w _ => hδw_pos w)
  choose dj hdj_pos hdj_le using hdj
  have hmj : ∀ j : ℕ, ∃ m : ℕ, 3 / 2 * (1 / 3 : ℝ) ^ m < dj j := fun j => by
    have hpos := hdj_pos j
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < dj j / (3 / 2) by positivity)
      (show (1 / 3 : ℝ) < 1 by norm_num)
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 3 / 2)] at hm
    exact ⟨m, by linarith⟩
  choose mj hmj using hmj
  have hNL : ∀ k, depthN e₀.length k ≤ depthL e₀.length mj k := fun k => by
    unfold depthN depthL
    omega
  have hL1 : ∀ k, depthL e₀.length mj k + 1 ≤ depthL e₀.length mj (k + 1) := fun k => by
    rw [depthL_succ]
    omega
  have hNm : Monotone (depthN e₀.length) := monotone_nat_of_le_succ fun k => by
    unfold depthN
    omega
  have hLm : Monotone (depthL e₀.length mj) := monotone_nat_of_le_succ fun k => by
    have h := hL1 k
    omega
  have hunb : ∀ n : ℕ, ∃ k, n ≤ depthN e₀.length k := fun n => ⟨n, by unfold depthN; omega⟩
  refine shrinksInside_stage4_of_mixStage hP hNL hunb ?_
  refine shrinksInside_of_sep hP hne hρ hF hp₀ (fun k => rfl) hNL hL1
    (mixedStages_holds P hP _ _ hNm hLm hNL hunb).1 hδw ?_
  intro k w hw
  have h1 : (1 / 3 : ℝ) ^ depthL e₀.length mj (k + 1) ≤ (1 / 3 : ℝ) ^ mj (k + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_depthL e₀.length mj k)
  have h2 := hmj (k + 1)
  have h3 := hdj_le (k + 1) w hw
  linarith

end Poincare4D.IdealDesign
