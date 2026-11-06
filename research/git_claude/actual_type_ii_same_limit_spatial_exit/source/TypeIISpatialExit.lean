import TypeIISpatialExitTarget
import TypeIILimitGeometry
import TypeIIRelevelStep

/-!
# CL-ACTUAL-TYPE-II-SAME-LIMIT-SPATIAL-EXIT: proof

`spatialExit_holds` fixes the smaller tolerance `ηuse = min η (m / 4)`, where
`m = min (leftEndpoint e) (1 − rightEndpoint e)`. It then invokes the accepted `limitGeometry_holds` ONCE at `ηuse`
and keeps its entire tuple. The only field that changes is the outer bound `W < gapHalfWidth e + ηuse`, weakened to
`η`. `spatial_outputs` derives the ten new outputs about the SAME `θInf`. Its hypotheses are only fields of that SAME
tuple, together with the radial bound `θInf ∈ (0, 1)`.

* **Read.** `stagePlacement_of_le` at both actual lifts. Their spatial coordinates are the SAME `spanMap p`, so the
  read is `sourceRead` by `rfl`, and the height is kept.
* **Trace, persistence.** `desc_trace_iff` under the read.
* **Deep boxes.** The box height is the closed gap `e'`, which the accepted limit excludes on every hatch piece.
* **Compactness.** Finite unions of the compact pieces (`Fintype (Desc …)`), intersected.
* **EXIT.** `cantorExitLevels = (cantorSet ∩ Ioo 0 1) \ ⋃ closedGap`. A point outside the Cantor set lies in an
  open gap (`exists_openGap_of_mem_compl`), hence in its closed gap, which is excluded.
* **Labels.** Same-depth disjointness gives uniqueness. `desc_nested` gives coherence.
* **Separation and fiber law.** `StageInv`'s `8 ε j` gap and `θ j = b j i` on pieces, with the `2 ε j` limit error.
  `ε j → 0` comes from `Summable ε`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIISameLimitSpatialExit

open Set Metric Filter Topology
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualTypeIIStagePlacement (stagePlacement stageBox stagePlacement_of_le)
open Poincare4D.ActualTypeIIFirstHeight (tubeOf hatch sourceRead norm_heightLift_le hatch_subset_truncDisk)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece desc_trace_iff isCompact_descPiece
  disjoint_descPiece desc_nested descPiece_subset_interior)
open Poincare4D.ActualTypeIIRelevelStep (StageInv)
open DS045CantorGapIntervals (closedGap openGap leftEndpoint rightEndpoint)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth)

/-- **The physical point read**, for any height and any point of the domain. -/
theorem read_point (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (H : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hp : p ∈ spanDomain) :
    (stagePlacement T D w (heightLift H p)).2.1 = H p ∧
      ((stagePlacement T D w (heightLift H p)).1, (stagePlacement T D w (heightLift H p)).2.2) =
        sourceRead T D w L p := by
  have hH := norm_heightLift_le (H := H) hp
  have hL := norm_heightLift_le (H := fun _ => L) hp
  refine ⟨?_, ?_⟩
  · rw [stagePlacement_of_le T D w hH]
    rfl
  · unfold sourceRead
    rw [stagePlacement_of_le T D w hH, stagePlacement_of_le T D w hL]
    rfl

/-- **The all-depth spatial trace** of the physical point. -/
theorem trace_point (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (H : ℝ × ℝ → ℝ) (j : ℕ)
    (v : Desc T D w j) {p : ℝ × ℝ} (hp : p ∈ truncDisk 2) :
    ((stagePlacement T D w (heightLift H p)).1, (stagePlacement T D w (heightLift H p)).2.2) ∈
        tubeOf T (D + 1 + (j + 1)) v.val ↔ ∃ h : Bool, p ∈ descPiece T D w L j (h, v) := by
  rw [(read_point T D w L H hp.1).2]
  exact desc_trace_iff T D w L j v hp

/-- **The radial bound** `θInf ∈ (0, 1)` on the whole source, from the SAME budget at the smaller tolerance. -/
theorem mem_Ioo_of_budget {e : List Bool} {W κ ε₀ ηuse : ℝ} {θInf : ℝ × ℝ → ℝ}
    (hW1 : gapHalfWidth e < W) (hW : W < gapHalfWidth e + ηuse) (hbudget : κ + 2 * ε₀ < W - gapHalfWidth e)
    (hη : ηuse ≤ min (leftEndpoint e) (1 - rightEndpoint e) / 4)
    (hInf : ∀ p, |θInf p - (gapCentre e + boxHeight W p)| ≤ κ + 2 * ε₀) (p : ℝ × ℝ) :
    θInf p ∈ Ioo (0 : ℝ) 1 := by
  have hw₀ := CantorExit.gapHalfWidth_pos e
  have hW0 : 0 ≤ W := by linarith
  have hb := abs_le.1 (abs_boxHeight_le hW0 p)
  have hi := abs_le.1 (hInf p)
  have hl := CantorExit.gapCentre_sub e
  have hr := CantorExit.gapCentre_add e
  have h0 := DS045CantorGapIntervals.zero_lt_leftEndpoint e
  have h1 := DS045CantorGapIntervals.rightEndpoint_lt_one e
  have hm1 := min_le_left (leftEndpoint e) (1 - rightEndpoint e)
  have hm2 := min_le_right (leftEndpoint e) (1 - rightEndpoint e)
  constructor <;> linarith [hb.1, hb.2, hi.1, hi.2]

/-- **The ten spatial / EXIT outputs about the SAME limit**, from fields of the SAME retained tuple only. -/
theorem spatial_outputs {T : LevelTree} {D : ℕ} {w : Vertex T (D + 1)} {e : List Bool}
    {θ : ℕ → ℝ × ℝ → ℝ} {b : (j : ℕ) → Bool × Desc T D w j → ℝ} {ε : ℕ → ℝ} {θInf : ℝ × ℝ → ℝ}
    (hinvs : ∀ j : ℕ, StageInv T D w e j (θ j) (b j) (ε j))
    (hsum : Summable ε)
    (hbound : ∀ (j : ℕ) (p : ℝ × ℝ), |θInf p - θ j p| ≤ 2 * ε j)
    (hgap : ∀ (j : ℕ) (i : Bool × Desc T D w j), ∀ p ∈ descPiece T D w (gapCentre e) j i,
      ∀ v : List Bool, v.length < e.length + j + 3 → θInf p ∉ closedGap v)
    (hIoo : ∀ p, θInf p ∈ Ioo (0 : ℝ) 1) :
    (∀ p ∈ truncDisk 2, (stagePlacement T D w (heightLift θInf p)).2.1 = θInf p ∧
      ((stagePlacement T D w (heightLift θInf p)).1, (stagePlacement T D w (heightLift θInf p)).2.2) =
        sourceRead T D w (gapCentre e) p ∧ θInf p ∈ Ioo (0 : ℝ) 1) ∧
    (∀ (j : ℕ) (v : Desc T D w j) (p : ℝ × ℝ), p ∈ truncDisk 2 →
      (((stagePlacement T D w (heightLift θInf p)).1, (stagePlacement T D w (heightLift θInf p)).2.2) ∈
          tubeOf T (D + 1 + (j + 1)) v.val ↔ ∃ h : Bool, p ∈ descPiece T D w (gapCentre e) j (h, v))) ∧
    (∀ (j : ℕ) (v : Desc T D w j) (e' : List Bool), e'.length < e.length + j + 3 →
      Disjoint (stagePlacement T D w '' (heightLift θInf '' truncDisk 2))
        (stageBox T (D + 1 + j) v.val (gapCentre e') (gapHalfWidth e'))) ∧
    IsCompact (⋂ j : ℕ, ⋃ i : Bool × Desc T D w j, descPiece T D w (gapCentre e) j i) ∧
    (⋂ j : ℕ, ⋃ i : Bool × Desc T D w j, descPiece T D w (gapCentre e) j i) ⊆ truncDisk 2 ∧
    (∀ p ∈ truncDisk 2, (p ∈ (⋂ j : ℕ, ⋃ i : Bool × Desc T D w j, descPiece T D w (gapCentre e) j i) ↔
      ∀ j : ℕ, ∃ v : Desc T D w j,
        ((stagePlacement T D w (heightLift θInf p)).1, (stagePlacement T D w (heightLift θInf p)).2.2) ∈
          tubeOf T (D + 1 + (j + 1)) v.val)) ∧
    (∀ p ∈ (⋂ j : ℕ, ⋃ i : Bool × Desc T D w j, descPiece T D w (gapCentre e) j i), θInf p ∈ cantorExitLevels) ∧
    (∀ p ∈ (⋂ j : ℕ, ⋃ i : Bool × Desc T D w j, descPiece T D w (gapCentre e) j i),
      ∃! i : (j : ℕ) → Bool × Desc T D w j,
        (∀ j, p ∈ descPiece T D w (gapCentre e) j (i j)) ∧
        (∀ j, i j = ((i (j + 1)).1, par T D w j (i (j + 1)).2))) ∧
    (∀ (j : ℕ) (i i' : Bool × Desc T D w j) (p p' : ℝ × ℝ),
      p ∈ descPiece T D w (gapCentre e) j i → p' ∈ descPiece T D w (gapCentre e) j i' → i ≠ i' →
        4 * ε j ≤ |θInf p - θInf p'|) ∧
    (∀ p ∈ (⋂ j : ℕ, ⋃ i : Bool × Desc T D w j, descPiece T D w (gapCentre e) j i),
      ∀ p' ∈ (⋂ j : ℕ, ⋃ i : Bool × Desc T D w j, descPiece T D w (gapCentre e) j i),
        θInf p = θInf p' ↔
          ∀ j : ℕ, ∃ i : Bool × Desc T D w j,
            p ∈ descPiece T D w (gapCentre e) j i ∧ p' ∈ descPiece T D w (gapCentre e) j i) := by
  set L := gapCentre e with hLdef
  set Γ : Set (ℝ × ℝ) := ⋂ j : ℕ, ⋃ i : Bool × Desc T D w j, descPiece T D w L j i with hΓ
  have hmemΓ : ∀ {p}, p ∈ Γ → ∀ j, ∃ i : Bool × Desc T D w j, p ∈ descPiece T D w L j i := fun hp j =>
    mem_iUnion.1 (mem_iInter.1 hp j)
  -- separation (item 8) first, used by the fiber law
  have hsep : ∀ (j : ℕ) (i i' : Bool × Desc T D w j) (p p' : ℝ × ℝ),
      p ∈ descPiece T D w L j i → p' ∈ descPiece T D w L j i' → i ≠ i' → 4 * ε j ≤ |θInf p - θInf p'| := by
    intro j i i' p p' hp hp' hne
    obtain ⟨_, hconst, _, _, hs, _⟩ := hinvs j
    have e1 := hconst i p hp
    have e2 := hconst i' p' hp'
    have h8 := hs i i' hne
    have hb1 := abs_le.1 (hbound j p)
    have hb2 := abs_le.1 (hbound j p')
    rw [e1] at hb1
    rw [e2] at hb2
    rcases le_abs'.1 h8 with h | h
    · exact le_abs'.2 (Or.inl (by linarith [hb1.1, hb1.2, hb2.1, hb2.2]))
    · exact le_abs'.2 (Or.inr (by linarith [hb1.1, hb1.2, hb2.1, hb2.2]))
  -- uniqueness of the depth-j label of a point
  have huniq : ∀ (j : ℕ) (a a' : Bool × Desc T D w j) {p : ℝ × ℝ},
      p ∈ descPiece T D w L j a → p ∈ descPiece T D w L j a' → a = a' := fun j a a' p ha ha' =>
    by_contra fun hne => (disjoint_descPiece T D w L j hne).ne_of_mem ha ha' rfl
  have hfin : ∀ j : ℕ, IsCompact (⋃ i : Bool × Desc T D w j, descPiece T D w L j i) := fun j =>
    isCompact_iUnion fun i => isCompact_descPiece T D w L j i
  have hΓdisk : Γ ⊆ truncDisk 2 := (iInter_subset _ 0).trans (iUnion_subset fun i =>
    (descPiece_subset_interior T D w L 0 i).trans (interior_subset.trans (hatch_subset_truncDisk i.1)))
  have hnogap : ∀ {p}, p ∈ Γ → ∀ v : List Bool, θInf p ∉ closedGap v := by
    intro p hp v
    obtain ⟨i, hi⟩ := hmemΓ hp v.length
    exact hgap v.length i p hi v (by omega)
  refine ⟨fun p hp => ⟨(read_point T D w L θInf hp.1).1, (read_point T D w L θInf hp.1).2, hIoo p⟩,
    fun j v p hp => trace_point T D w L θInf j v hp, ?_, ?_, hΓdisk, ?_, ?_, ?_, hsep, ?_⟩
  · -- (3) deep stage boxes
    intro j v e' hlen
    rw [Set.disjoint_left]
    rintro x ⟨q, ⟨p, hp, rfl⟩, rfl⟩ ⟨hx1, hx2⟩
    obtain ⟨h, hpc⟩ := (trace_point T D w L θInf j v hp).1 hx1
    rw [(read_point T D w L θInf hp.1).1, CantorExit.gapCentre_sub, CantorExit.gapCentre_add] at hx2
    exact hgap j (h, v) p hpc e' hlen hx2
  · -- (4) compactness
    exact (hfin 0).of_isClosed_subset (isClosed_iInter fun j => (hfin j).isClosed) (iInter_subset _ 0)
  · -- (5) exact persistence
    intro p hp
    simp only [hΓ, mem_iInter, mem_iUnion]
    refine forall_congr' fun j => ⟨fun ⟨i, hi⟩ => ⟨i.2, (trace_point T D w L θInf j i.2 hp).2 ⟨i.1, hi⟩⟩,
      fun ⟨v, hv⟩ => ?_⟩
    obtain ⟨h, hh⟩ := (trace_point T D w L θInf j v hp).1 hv
    exact ⟨(h, v), hh⟩
  · -- (6) Cantor EXIT
    intro p hp
    have hI := hIoo p
    refine ⟨⟨?_, hI⟩, ?_⟩
    · by_contra hc
      obtain ⟨u, hu⟩ := DS045CantorGapIntervals.exists_openGap_of_mem_compl (Ioo_subset_Icc_self hI) hc
      exact hnogap hp u (Ioo_subset_Icc_self hu)
    · simp only [mem_iUnion, not_exists]
      exact hnogap hp
  · -- (7) unique coherent labels
    intro p hp
    choose i hi using hmemΓ hp
    refine ⟨i, ⟨hi, fun j => huniq j _ _ (hi j) ?_⟩, fun i' hi' => funext fun j => huniq j _ _ (hi'.1 j) (hi j)⟩
    exact interior_subset (desc_nested T D w L j (i (j + 1)).1 (i (j + 1)).2 (hi (j + 1)))
  · -- (9) the exact height-fiber law
    intro p hp p' hp'
    constructor
    · intro heq j
      obtain ⟨i, hi⟩ := hmemΓ hp j
      obtain ⟨i', hi'⟩ := hmemΓ hp' j
      by_cases hne : i = i'
      · subst hne
        exact ⟨i, hi, hi'⟩
      · have h4 := hsep j i i' p p' hi hi' hne
        rw [heq, sub_self, abs_zero] at h4
        have hpos : 0 < ε j := (hinvs j).2.2.2.1
        linarith
    · intro hall
      have hle : ∀ j, |θInf p - θInf p'| ≤ 4 * ε j := by
        intro j
        obtain ⟨i, hpi, hp'i⟩ := hall j
        have hconst := (hinvs j).2.1
        have hb1 := abs_le.1 (hbound j p)
        have hb2 := abs_le.1 (hbound j p')
        rw [hconst i p hpi] at hb1
        rw [hconst i p' hp'i] at hb2
        exact abs_le.2 ⟨by linarith [hb1.1, hb1.2, hb2.1, hb2.2], by linarith [hb1.1, hb1.2, hb2.1, hb2.2]⟩
      have hlim : Tendsto (fun j => 4 * ε j) atTop (𝓝 0) := by
        simpa using hsum.tendsto_atTop_zero.const_mul 4
      have h0 : |θInf p - θInf p'| ≤ 0 := ge_of_tendsto' hlim hle
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

/-- **The SAME limit disk: physical descendant trace and Cantor EXIT** (frozen
`originalSameLimitSpatialTraceTarget`). -/
theorem spatialExit_holds : originalSameLimitSpatialTraceTarget := by
  intro T D w e η hη
  set ηuse := min η (min (leftEndpoint e) (1 - rightEndpoint e) / 4) with hηuse_def
  have hm : 0 < min (leftEndpoint e) (1 - rightEndpoint e) :=
    lt_min (DS045CantorGapIntervals.zero_lt_leftEndpoint e)
      (by linarith [DS045CantorGapIntervals.rightEndpoint_lt_one e])
  have hηuse : 0 < ηuse := lt_min hη (by linarith)
  obtain ⟨h1, h2, h3, W, κ, θ₁, a, δ, c1, c2, c3, c4, c5, c6, c7, c8, c9, hδ, hmδ, c10, c11, c12, c13, c14, c15,
    c16, c17, c18, J, Fdisk, E, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, hid, ε₀, hinv, h4, h5,
    θ, b, εs, r, θInf, hθ0, hb0, hε0, hinvs, hsteps, hsum, htail, hcont, hunif, hbound, hfix, hgap,
    g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ :=
    Poincare4D.ActualTypeIILimitGeometry.limitGeometry_holds T D w e ηuse hηuse
  have hle : ηuse ≤ η := min_le_left _ _
  have c2' : W < gapHalfWidth e + η := by linarith
  have hIoo : ∀ p, θInf p ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_budget c1 c2 h5 (min_le_right _ _) g1
  exact ⟨h1, h2, h3, W, κ, θ₁, a, δ, c1, c2', c3, c4, c5, c6, c7, c8, c9, hδ, hmδ, c10, c11, c12, c13, c14, c15,
    c16, c17, c18, J, Fdisk, E, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, hid, ε₀, hinv, h4, h5,
    θ, b, εs, r, θInf, hθ0, hb0, hε0, hinvs, hsteps, hsum, htail, hcont, hunif, hbound, hfix, hgap,
    g1, g2, g3, g4, g5, g6, g7, g8, g9, spatial_outputs hinvs hsum hbound hgap hIoo⟩

end Poincare4D.ActualTypeIISameLimitSpatialExit
