import WhiteheadTaggedRelevel
import CompactRadialClearance

/-!
# Upper-diagonal boxes: parent transport and future-box clearance (CL-TAGGED-UPPER-DIAGONAL-CONSUMER)

Freedman 1982, pp. 406–409. A word `e` of length `m` labels an `(m+1)`-st middle third; its UPPER-diagonal box uses
the PARENT spatial stage `m`: `upperBox e = {x | (x.1, x.2.2) ∈ rotStage |e| ∧ x.2.1 ∈ closedGap e}`. The original
capsule disk of the gap `v` is placed through its actual iterated parent chart, `placedDisk v θ =
parentLift |v| '' (heightLift θ '' truncDisk 2)` with `spatialParent n = rotChart^[n]` (packet
`coord/dispatch/tagged-height-next/`, root `da9dff16`; the definitions are those of its `TypeSmoke.lean`).

**Checkpoint 1** (`UpperDiagonal.checkpoint1`): the iterated parent chart is injective on `stageT`, carries
`rotStage m` onto `rotStage (n + m)`, and detects stage membership exactly. A point of the WHOLE retained disk
`truncDisk 2` whose image lies in a positive rotated stage is on the original boundary `truncEdge 2` or is a hatch
point (the boundary alternative is kept). Every upper box is compact.

**Checkpoint 2.**
* `UpperDiagonal.futureBoxConsumer` (`placedDisk_disjoint_futureUpperBoxes`): every placed disk misses ALL future upper
  boxes. Its hypotheses are only the producer's boundary level and its all-depth hatch avoidance.
* `isCompact_placedDisk`.
* `exists_finite_layer_clearance`: one positive radial clearance for a fixed deeper level, common to all tags and
  words of that length. The radius comes from compactness, via DeepSeek's DS063
  `exists_finite_uniform_radial_clearance` (imported, not re-proved).
* `UpperDiagonal.checkpoint2` (`exists_tagged_upper_diagonal_clearance`): the complete producer output, verbatim,
  together with compactness, future-union avoidance and finite-layer clearance.

Not claimed: identification with the signed/ramified designs; membership of the placed disks in `A`, which needs a
separate radial-range argument; the outer induction; physical disjointness of different tags (they agree off the
hatch interiors and on the boundary); a uniform margin against the infinite future union; smoothness; Casson
standardness; DET; the Poincaré theorem.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real Topology

section UpperDiagonalDefs

open DS045CantorGapIntervals Poincare4D.BingShrinking.Whitehead.CantorExit

/-- The iterated parent chart on the original `Angle × ℂ` coordinates. -/
def spatialParent (n : ℕ) : (Real.Angle × ℂ) → (Real.Angle × ℂ) := rotChart^[n]

/-- The parent chart applied to the spatial coordinates `(x.1, x.2.2)`, keeping the radial coordinate `x.2.1`. -/
def parentLift (n : ℕ) (x : Ambient) : Ambient :=
  ((spatialParent n (x.1, x.2.2)).1, x.2.1, (spatialParent n (x.1, x.2.2)).2)

/-- The upper-diagonal box of the word `e`: parent spatial stage `|e|`, radial closed gap `e`. -/
def upperBox (e : List Bool) : Set Ambient :=
  {x | (x.1, x.2.2) ∈ rotStage e.length ∧ x.2.1 ∈ closedGap e}

/-- All upper-diagonal boxes deeper than the gap `v`. -/
def futureUpperBoxes (v : List Bool) : Set Ambient :=
  {x | ∃ e : List Bool, v.length < e.length ∧ x ∈ upperBox e}

/-- The radial `r`-thickening of the upper box of `e`: the SAME spatial stage, heights within `r` of `closedGap e`. -/
def radialThickening (e : List Bool) (r : ℝ) : Set Ambient :=
  {x | (x.1, x.2.2) ∈ rotStage e.length ∧ ∃ a ∈ closedGap e, |x.2.1 - a| < r}

/-- The original capsule disk of the gap `v`, with height `θ`, placed through its `|v|` parent charts. -/
def placedDisk (v : List Bool) (θ : ℝ × ℝ → ℝ) : Set Ambient :=
  parentLift v.length '' (heightLift θ '' truncDisk 2)

/-- The complete result body of `exists_tagged_subinduction` at `5c819b3b`, verbatim (a proposition naming existing
output, not an assumption). -/
def TaggedOutput (I : Type*) (v : List Bool) (ε κ W : ℝ) (θ : I → ℝ × ℝ → ℝ) : Prop :=
      gapHalfWidth v < W ∧ W < gapHalfWidth v + ε ∧
      gapCentre v - W ∈ cantorExitLevels ∧ gapCentre v + W ∈ cantorExitLevels ∧
      (∀ t : I,
        Continuous (θ t) ∧
        (∀ p, |θ t p - (gapCentre v + boxHeight W p)| ≤ κ) ∧
        (∀ p, p ∉ interior (spanHatchLow 2) → p ∉ interior (spanHatchHigh 2) →
          θ t p = gapCentre v + boxHeight W p) ∧
        (∀ p ∈ truncEdge 2, θ t p = gapCentre v) ∧
        (∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), θ t (r, 0) ≠ θ t (r + 2 * π, 0)) ∧
        InjOn (heightLift (θ t)) spanDomain ∧
        IsFlatTwoCell (heightLift (θ t) '' truncDisk 2) ∧
        (∀ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 → ∀ j : ℕ, spanMap (hatchHomeo h z) ∈ rotStage (j + 1) →
          ∀ e : List Bool, e.length ≤ v.length + j + 1 → θ t (hatchHomeo h z) ∉ closedGap e) ∧
        Disjoint (heightLift (θ t) '' truncDisk 2) (spanOpenBox 2 (gapCentre v) (gapHalfWidth v)) ∧
        InjOn (θ t) {p | ∃ h : Bool, ∃ z : ℂ, ‖z‖ ≤ 2 ∧ p = hatchHomeo h z ∧ ∀ j : ℕ, spanMap p ∈ rotStage (j + 1)}) ∧
      InjOn (fun x : I × (ℝ × ℝ) => θ x.1 x.2)
        {x : I × (ℝ × ℝ) | ∃ h : Bool, ∃ z : ℂ, ‖z‖ ≤ 2 ∧ x.2 = hatchHomeo h z ∧
          ∀ j : ℕ, spanMap x.2 ∈ rotStage (j + 1)}

end UpperDiagonalDefs

/-! ### Checkpoint 1: the iterated parent chart -/

section ParentTransport

open DS045CantorGapIntervals Poincare4D.BingShrinking.Whitehead.CantorExit

theorem continuous_rotSrc : Continuous rotSrc := (continuous_fst.add continuous_const).prodMk continuous_snd

theorem rotSrc_mem_stageT {x : Real.Angle × ℂ} (hx : x ∈ stageT) : rotSrc x ∈ stageT := ⟨mem_univ _, hx.2⟩

theorem mapsTo_rotChart_stageT : MapsTo rotChart stageT stageT := fun _ hx =>
  tubeChart_mapsTo_stageT (rotSrc_mem_stageT hx)

/-- `rotChart` is continuous on `stageT`: the actual source restriction of `tubeChart`, composed with the rotation. -/
theorem continuousOn_rotChart : ContinuousOn rotChart stageT :=
  tubeChart.continuousOn.comp continuous_rotSrc.continuousOn (fun _ hx => rotSrc_mem_source hx)

theorem spatialParent_zero : spatialParent 0 = id := rfl

theorem spatialParent_succ_eq (n : ℕ) : spatialParent (n + 1) = rotChart ∘ spatialParent n :=
  Function.iterate_succ' rotChart n

theorem spatialParent_succ (n : ℕ) (x : Real.Angle × ℂ) : spatialParent (n + 1) x = rotChart (spatialParent n x) :=
  Function.iterate_succ_apply' rotChart n x

theorem mapsTo_spatialParent (n : ℕ) : MapsTo (spatialParent n) stageT stageT := by
  induction n with
  | zero => exact mapsTo_id _
  | succ n ih =>
    intro x hx
    rw [spatialParent_succ]
    exact mapsTo_rotChart_stageT (ih hx)

/-- **Clause 1**: the iterated parent chart is injective on the original solid torus. -/
theorem injOn_spatialParent (n : ℕ) : InjOn (spatialParent n) stageT := by
  induction n with
  | zero => exact injOn_id _
  | succ n ih =>
    intro x hx y hy h
    rw [spatialParent_succ, spatialParent_succ] at h
    exact ih hx hy (injOn_rotChart (mapsTo_spatialParent n hx) (mapsTo_spatialParent n hy) h)

theorem continuousOn_spatialParent (n : ℕ) : ContinuousOn (spatialParent n) stageT := by
  induction n with
  | zero => exact continuousOn_id
  | succ n ih =>
    rw [spatialParent_succ_eq]
    exact continuousOn_rotChart.comp ih (mapsTo_spatialParent n)

/-- **Clause 2**: `rotStage (n + m) = spatialParent n '' rotStage m`. -/
theorem rotStage_add (n m : ℕ) : rotStage (n + m) = spatialParent n '' rotStage m := by
  induction n with
  | zero => rw [Nat.zero_add, spatialParent_zero, image_id]
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by omega]
    show rotChart '' rotStage (n + m) = spatialParent (n + 1) '' rotStage m
    rw [ih, ← image_comp, spatialParent_succ_eq]

/-- **Clause 3**: for an original point, the parent image lies in stage `n + m` exactly when the point lies in
stage `m`. -/
theorem spatialParent_mem_rotStage_iff (n m : ℕ) {x : Real.Angle × ℂ} (hx : x ∈ stageT) :
    spatialParent n x ∈ rotStage (n + m) ↔ x ∈ rotStage m := by
  rw [rotStage_add]
  exact (injOn_spatialParent n).mem_image_iff (rotStage_subset_stageT m) hx

theorem rotStage_succ_subset_one (q : ℕ) : rotStage (q + 1) ⊆ rotStage 1 :=
  image_mono (rotStage_subset_stageT q)

/-- **Clause 4 (the whole retained disk)**: a point of `truncDisk 2` whose image lies in a positive rotated stage
lies on the original boundary `truncEdge 2`, or is a hatch point `hatchHomeo h z` with `‖z‖ ≤ 2`. -/
theorem truncDisk_stage_cases {q : ℕ} {p : ℝ × ℝ} (hp : p ∈ truncDisk 2) (hq : spanMap p ∈ rotStage (q + 1)) :
    p ∈ truncEdge 2 ∨ ∃ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 ∧ p = hatchHomeo h z := by
  have hT : spanMap p ∈ spanClosedTube 2 := by
    have h1 := rotStage_succ_subset_one q hq
    rw [rotStage_one] at h1
    exact h1
  have hmem : p ∈ truncDisk 2 ∩ spanMap ⁻¹' spanClosedTube 2 := ⟨hp, hT⟩
  rw [truncDisk_inter_preimage (by norm_num) le_rfl] at hmem
  rcases hmem with (hE | hA) | hB
  · exact Or.inl hE
  · rw [spanHatchLow_eq_image] at hA
    obtain ⟨z, hz, rfl⟩ := hA
    exact Or.inr ⟨false, z, mem_closedBall_zero_iff.1 hz, rfl⟩
  · rw [spanHatchHigh_eq_image] at hB
    obtain ⟨z, hz, rfl⟩ := hB
    exact Or.inr ⟨true, z, mem_closedBall_zero_iff.1 hz, rfl⟩

theorem isCompact_stageT : IsCompact stageT := isCompact_univ.prod (isCompact_closedBall _ _)

theorem isCompact_rotStage (n : ℕ) : IsCompact (rotStage n) := by
  induction n with
  | zero => exact isCompact_stageT
  | succ n ih => exact ih.image_of_continuousOn (continuousOn_rotChart.mono (rotStage_subset_stageT n))

/-- The reshuffle `((u, ζ), r) ↦ (u, r, ζ)` into the ambient coordinates. -/
def radialEmbed (y : (Real.Angle × ℂ) × ℝ) : Ambient := (y.1.1, y.2, y.1.2)

theorem continuous_radialEmbed : Continuous radialEmbed :=
  (continuous_fst.comp continuous_fst).prodMk (continuous_snd.prodMk (continuous_snd.comp continuous_fst))

theorem upperBox_eq_image (e : List Bool) : upperBox e = radialEmbed '' (rotStage e.length ×ˢ closedGap e) := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨((x.1, x.2.2), x.2.1), ⟨h1, h2⟩, rfl⟩
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩

/-- **Clause 5**: every upper box is compact. -/
theorem isCompact_upperBox (e : List Bool) : IsCompact (upperBox e) := by
  rw [upperBox_eq_image]
  exact ((isCompact_rotStage _).prod isCompact_Icc).image continuous_radialEmbed

end ParentTransport

/-! ### Checkpoint 2: future upper-box avoidance -/

section FutureBoxes

open DS045CantorGapIntervals Poincare4D.BingShrinking.Whitehead.CantorExit

/-- The spatial coordinates of a placed point are the parent image of the original spatial point. -/
theorem parentLift_heightLift_spatial (n : ℕ) (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    ((parentLift n (heightLift θ p)).1, (parentLift n (heightLift θ p)).2.2) = spatialParent n (spanMap p) := rfl

/-- The radial coordinate of a placed point is the height. -/
theorem parentLift_heightLift_height (n : ℕ) (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (parentLift n (heightLift θ p)).2.1 = θ p := rfl

theorem spanMap_mem_stageT_of_truncDisk {p : ℝ × ℝ} (hp : p ∈ truncDisk 2) : spanMap p ∈ stageT := by
  have h1 : |p.2| ≤ 1 := (truncDisk_subset_spanDomain 2 hp).1
  refine ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩
  have := norm_spanMap_snd_le h1
  linarith

theorem gapCentre_mem_closedGap (v : List Bool) : gapCentre v ∈ closedGap v := by
  have := leftEndpoint_lt_rightEndpoint v
  exact ⟨by unfold gapCentre; linarith, by unfold gapCentre; linarith⟩

/-- **Future upper-box avoidance** (the `FutureBoxConsumer` contract). The placed disk of the gap `v` misses every
upper box of depth `> |v|`. It uses only the original boundary level and the all-depth hatch avoidance, both outputs of
the sub-induction. A placed point in spatial stage `m > |v|` is, after removing the `|v|` injective parent maps, a local
point in stage `j + 1` with `j = m - |v| - 1`; it is on the original boundary (level `gapCentre v`, outside every other
closed gap) or a hatch point (level outside every closed gap of depth `≤ |v| + j + 1 = m`). -/
theorem placedDisk_disjoint_futureUpperBoxes (v : List Bool) (θ : ℝ × ℝ → ℝ)
    (hedge : ∀ p ∈ truncEdge 2, θ p = gapCentre v)
    (hgap : ∀ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 → ∀ j : ℕ, spanMap (hatchHomeo h z) ∈ rotStage (j + 1) →
      ∀ e : List Bool, e.length ≤ v.length + j + 1 → θ (hatchHomeo h z) ∉ closedGap e) :
    Disjoint (placedDisk v θ) (futureUpperBoxes v) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨e, hlen, hsp, hlev⟩
  have hsp' : spatialParent v.length (spanMap p) ∈ rotStage (v.length + (e.length - v.length - 1 + 1)) := by
    have hm : v.length + (e.length - v.length - 1 + 1) = e.length := by omega
    rw [hm]
    exact hsp
  have hloc := (spatialParent_mem_rotStage_iff v.length _ (spanMap_mem_stageT_of_truncDisk hp)).1 hsp'
  have hlev' : θ p ∈ closedGap e := hlev
  rcases truncDisk_stage_cases hp hloc with hE | ⟨h, z, hz, rfl⟩
  · -- the original boundary is at the centre of the gap `v`, outside every other closed gap
    rw [hedge p hE] at hlev'
    have hne : v ≠ e := fun h' => by rw [h'] at hlen; exact lt_irrefl _ hlen
    exact Set.disjoint_left.1 (closedGap_pairwise_disjoint hne) (gapCentre_mem_closedGap v) hlev'
  · -- a hatch point: the strengthened all-depth avoidance reaches depth `m`
    exact hgap h z hz _ hloc e (by omega) hlev'

theorem continuousOn_parentLift (n : ℕ) {S : Set Ambient} (hS : ∀ x ∈ S, (x.1, x.2.2) ∈ stageT) :
    ContinuousOn (parentLift n) S := by
  have hg : Continuous fun x : Ambient => (x.1, x.2.2) := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hc : ContinuousOn (fun x : Ambient => spatialParent n (x.1, x.2.2)) S :=
    (continuousOn_spatialParent n).comp hg.continuousOn hS
  exact (continuous_fst.comp_continuousOn hc).prodMk ((continuous_fst.comp continuous_snd).continuousOn.prodMk
    (continuous_snd.comp_continuousOn hc))

/-- Every placed disk of a continuous height is compact. -/
theorem isCompact_placedDisk (v : List Bool) {θ : ℝ × ℝ → ℝ} (hθ : Continuous θ) : IsCompact (placedDisk v θ) := by
  have h1 : IsCompact (heightLift θ '' truncDisk 2) :=
    (isCompact_truncDisk (by norm_num) le_rfl).image (continuous_heightLift hθ)
  refine h1.image_of_continuousOn (continuousOn_parentLift v.length ?_)
  rintro _ ⟨p, hp, rfl⟩
  exact spanMap_mem_stageT_of_truncDisk hp

end FutureBoxes

/-! ### Checkpoint 2: finite-layer radial clearance -/

section Clearance

open DS045CantorGapIntervals Poincare4D.BingShrinking.Whitehead.CantorExit

theorem isClosed_rotStage (n : ℕ) : IsClosed (rotStage n) := (isCompact_rotStage n).isClosed

/-- **Finite-layer radial clearance.** Take finitely many continuous heights over the gap `v` with the producer's
boundary level and all-depth hatch avoidance, and a deeper level `m > |v|`. Then ONE `r > 0` makes every placed disk
miss the radial `r`-thickening of every upper box of depth `m`. The radius comes from compactness, via DS063's
`exists_finite_uniform_radial_clearance` (imported, not re-proved), together with the future-box avoidance; no
clearance or disjointness is assumed. It is a margin for one finite level, not a uniform margin against the infinite
future union. -/
theorem exists_finite_layer_clearance {I : Type*} [Finite I] (v : List Bool) (θ : I → ℝ × ℝ → ℝ)
    (hθ : ∀ t, Continuous (θ t)) (hedge : ∀ t, ∀ p ∈ truncEdge 2, θ t p = gapCentre v)
    (hgap : ∀ t (h : Bool) (z : ℂ), ‖z‖ ≤ 2 → ∀ j : ℕ, spanMap (hatchHomeo h z) ∈ rotStage (j + 1) →
      ∀ e : List Bool, e.length ≤ v.length + j + 1 → θ t (hatchHomeo h z) ∉ closedGap e)
    (m : ℕ) (hm : v.length < m) :
    ∃ r : ℝ, 0 < r ∧ ∀ (t : I) (e : List Bool), e.length = m →
      Disjoint (placedDisk v (θ t)) (radialThickening e r) := by
  have : Finite {e : List Bool // e.length = m} := (finite_words_length_eq m).to_subtype
  obtain ⟨r, hr, hclear⟩ := DS063CompactRadialClearance.exists_finite_uniform_radial_clearance
    (I := I) (J := {e : List Bool // e.length = m})
    (fun t => placedDisk v (θ t)) (fun _ => rotStage m) (fun e => closedGap e.1)
    (fun x : Ambient => (x.1, x.2.2)) (fun x : Ambient => x.2.1)
    (fun t => isCompact_placedDisk v (hθ t)) (fun _ => isClosed_rotStage m) (fun _ => isClosed_Icc)
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)) (continuous_fst.comp continuous_snd)
    (fun t e x hx hsp hlev => Set.disjoint_left.1
      (placedDisk_disjoint_futureUpperBoxes v (θ t) (hedge t) (hgap t)) hx
      ⟨e.1, by rw [e.2]; exact hm, by rw [e.2]; exact hsp, hlev⟩)
  refine ⟨r, hr, fun t e he => Set.disjoint_left.2 ?_⟩
  rintro x hx ⟨hsp, a, ha, hxa⟩
  have hd := hclear t ⟨e, he⟩ x hx (by rw [← he]; exact hsp) a ha
  rw [Real.dist_eq] at hd
  linarith

/-- **The upper-diagonal consumer** (checkpoint 2 terminal). The complete output of `exists_tagged_subinduction`,
verbatim, together with:
* compactness of every placed disk;
* avoidance of the whole union of future upper boxes;
* for each deeper level `m`, one positive radial clearance, common to all tags and all `2^m` words of length `m`.
No inter-tag disk disjointness is asserted. -/
theorem exists_tagged_upper_diagonal_clearance (I : Type*) [Finite I] (v : List Bool) (ε κ : ℝ) (hε : 0 < ε)
    (hκ : 0 < κ) :
    ∃ (W : ℝ) (θ : I → ℝ × ℝ → ℝ),
      TaggedOutput I v ε κ W θ ∧
      (∀ t : I, IsCompact (placedDisk v (θ t)) ∧ Disjoint (placedDisk v (θ t)) (futureUpperBoxes v)) ∧
      (∀ m : ℕ, v.length < m → ∃ r : ℝ, 0 < r ∧
        ∀ (t : I) (e : List Bool), e.length = m → Disjoint (placedDisk v (θ t)) (radialThickening e r)) := by
  obtain ⟨W, θ, hout⟩ := exists_tagged_subinduction I v ε κ hε hκ
  have hout' : TaggedOutput I v ε κ W θ := hout
  obtain ⟨-, -, -, -, hdisk, -⟩ := hout'
  have hθ : ∀ t, Continuous (θ t) := fun t => (hdisk t).1
  have hedge : ∀ t, ∀ p ∈ truncEdge 2, θ t p = gapCentre v := fun t => (hdisk t).2.2.2.1
  have hgap : ∀ t (h : Bool) (z : ℂ), ‖z‖ ≤ 2 → ∀ j : ℕ, spanMap (hatchHomeo h z) ∈ rotStage (j + 1) →
      ∀ e : List Bool, e.length ≤ v.length + j + 1 → θ t (hatchHomeo h z) ∉ closedGap e :=
    fun t => (hdisk t).2.2.2.2.2.2.2.1
  exact ⟨W, θ, hout, fun t => ⟨isCompact_placedDisk v (hθ t),
    placedDisk_disjoint_futureUpperBoxes v (θ t) (hedge t) (hgap t)⟩,
    fun m hm => exists_finite_layer_clearance v θ hθ hedge hgap m hm⟩

end Clearance

namespace UpperDiagonal

open DS045CantorGapIntervals Poincare4D.BingShrinking.Whitehead.CantorExit

/-- The `Checkpoint1` contract of the packet, verbatim. -/
def Checkpoint1 : Prop :=
  (∀ n : ℕ, InjOn (spatialParent n) stageT) ∧
  (∀ n m : ℕ, rotStage (n + m) = spatialParent n '' rotStage m) ∧
  (∀ (n m : ℕ) (x : Real.Angle × ℂ), x ∈ stageT →
    (spatialParent n x ∈ rotStage (n + m) ↔ x ∈ rotStage m)) ∧
  (∀ (q : ℕ) (p : ℝ × ℝ), p ∈ truncDisk 2 →
    spanMap p ∈ rotStage (q + 1) →
    p ∈ truncEdge 2 ∨ ∃ (h : Bool) (z : ℂ),
      ‖z‖ ≤ 2 ∧ p = hatchHomeo h z) ∧
  (∀ e : List Bool, IsCompact (upperBox e))

/-- **Checkpoint 1.** -/
theorem checkpoint1 : Checkpoint1 :=
  ⟨injOn_spatialParent, rotStage_add, fun n m _ hx => spatialParent_mem_rotStage_iff n m hx,
    fun _ _ hp hq => truncDisk_stage_cases hp hq, isCompact_upperBox⟩


/-- The `FutureBoxConsumer` contract of the packet, verbatim. -/
def FutureBoxConsumer : Prop :=
  ∀ (v : List Bool) (θ : ℝ × ℝ → ℝ),
    (∀ p ∈ truncEdge 2, θ p = gapCentre v) →
    (∀ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 → ∀ j : ℕ,
      spanMap (hatchHomeo h z) ∈ rotStage (j + 1) →
      ∀ e : List Bool, e.length ≤ v.length + j + 1 →
      θ (hatchHomeo h z) ∉ closedGap e) →
    Disjoint (placedDisk v θ) (futureUpperBoxes v)

theorem futureBoxConsumer : FutureBoxConsumer := fun v θ hedge hgap =>
  placedDisk_disjoint_futureUpperBoxes v θ hedge hgap

/-- The `Checkpoint2` contract of the packet, verbatim. -/
def Checkpoint2 : Prop :=
  ∀ (I : Type) [Finite I] (v : List Bool) (ε κ : ℝ),
    0 < ε → 0 < κ →
    ∃ (W : ℝ) (θ : I → ℝ × ℝ → ℝ),
      TaggedOutput I v ε κ W θ ∧
      (∀ t : I, IsCompact (placedDisk v (θ t)) ∧
        Disjoint (placedDisk v (θ t)) (futureUpperBoxes v)) ∧
      (∀ m : ℕ, v.length < m → ∃ r : ℝ, 0 < r ∧
        ∀ (t : I) (e : List Bool), e.length = m →
          Disjoint (placedDisk v (θ t)) (radialThickening e r))

/-- **Checkpoint 2.** -/
theorem checkpoint2 : Checkpoint2 := fun I _ v ε κ hε hκ => exists_tagged_upper_diagonal_clearance I v ε κ hε hκ

end UpperDiagonal

end Poincare4D.BingShrinking.Whitehead
