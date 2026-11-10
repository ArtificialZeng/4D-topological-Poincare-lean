import IdealHoleConeTarget
import IdealDiskHoles
import IdealWhDisks
import IdealStepOne
import IdealStepTwo
import IdealHoles
import WhiteheadSpanningDiskCollarRetained

/-!
# Step 3 for a path design, leaf H3: the cone over the faces of a hole and the two comparison decompositions (proof)

Proof of the frozen `idealHoleConeTarget`.

* The edge longitude (`twist_gauge_lonW`, `placedEdge_eq`): `twistH ∘ gaugeH s` carries `(φ, lonW s φ)` to the point
  `(−φ, 2 · collarNormal (−φ))` of the October inner circle (`spanMap_innerCircleMap`, `truncEdge_eq`), and
  `pathMap (q ++ [st]) = placeMap q st ∘ tubeChart ∘ twistH ∘ gaugeH st.s`.
* Convexity (`norm_holeHom_le`, `holeRay_mem_closedHole`): the fibre of the hole is a convex cylinder.
* Heights (`endpoint_of_mem_stages`): a point of all stages whose height lies in the closed gap of `e` is at an end
  of the gap (the padded cells of the words below `e, d` approach the gap from one side only).
* The margin (`exists_tube_margin`, `face_margin_of_tube`, `exists_face_margin`): the tubes of depth `|e| + 1`
  below `p` are finitely many compact sets inside the open tube, so they lie at model norm `≤ r₀ < 2`; the elements
  in the closed hole lie in these tubes, with the same bound (review of H3, MINOR 2).
* The disk inside the tube (`disk_in_tube`): the edge at the height of the gap centre, and hatch points at a
  positive distance from the closed gap (`IsDiskHeight`, clearance clause for `w = []`, `v = e`).
* The relations: transitivity by the disjointness of the pieces of one depth, `no_disk_at_gap`, the injectivity of
  the parametrization of the radial copies and their disjointness from the disk; closed graphs by compactness (the
  graph of the model relation is the diagonal, `D × D`, and the image of a compact set of triples `(lam, X₀, Y₀)`,
  `0 ≤ lam ≤ lam₁`, whose part at `lam = 0` lies in `D × D`).
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking (restrictPiece IsFlatTwoCell)
open Poincare4D.BingShrinking.Whitehead (stageT spanMap spanDomain hatchHomeo heightLift truncDisk truncEdge Ambient
  tubeChart truncDisk_subset_spanDomain truncDisk_inter_preimage spanClosedTube collarNormal
  continuous_collarNormal norm_collarNormal innerCircleMap spanMap_innerCircleMap collarMap_one_mem_truncEdge
  exists_collarMap_one_eq)
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapCentre gapHalfWidth gapHalfWidth_pos)
open Poincare4D.ActualDesignOpenCharts (gaugeH twistH)
open Poincare4D.PieceQuotient (IsPieceSystem SamePiece)
open DS045CantorGapIntervals (wordMap wordMap_append wordMap_mono wordMap_nonneg wordMap_le_one closedGap
  leftEndpoint rightEndpoint leftEndpoint_lt_rightEndpoint zero_lt_leftEndpoint rightEndpoint_lt_one)

/-! ### The edge longitude -/

theorem twist_gauge_lonW (s : Bool) (φ : Real.Angle) :
    twistH (gaugeH s (φ, lonW s φ)) = (-φ, (2 : ℂ) * collarNormal (-φ)) := by
  have h1 : (φ, lonW s φ) = gaugeH s (twistH.symm (-φ, (2 : ℂ) * collarNormal (-φ))) := by
    apply Prod.ext
    · show φ = - -φ
      rw [neg_neg]
    · rfl
  have h2 : gaugeH s (φ, lonW s φ) = twistH.symm (-φ, (2 : ℂ) * collarNormal (-φ)) := by
    rw [h1]
    exact (gaugeH s).symm_apply_apply _
  rw [h2, Homeomorph.apply_symm_apply]

theorem norm_lonW (s : Bool) (φ : Real.Angle) : ‖lonW s φ‖ = 2 := by
  have h := norm_twist_gauge s (φ, lonW s φ)
  rw [twist_gauge_lonW] at h
  have h2 : ‖(2 : ℂ) * collarNormal (-φ)‖ = 2 := by
    rw [norm_mul, norm_collarNormal, mul_one]
    norm_num
  exact h.symm.trans h2

theorem continuous_lonW (s : Bool) : Continuous (lonW s) := by
  unfold lonW
  have h1 : Continuous fun φ : Real.Angle => ((-φ, (2 : ℂ) * collarNormal (-φ)) : Real.Angle × ℂ) :=
    continuous_neg.prodMk (continuous_const.mul (continuous_collarNormal.comp continuous_neg))
  exact continuous_snd.comp ((gaugeH s).continuous.comp (twistH.symm.continuous.comp h1))

/-- The path map of a nonempty path at a point of the edge longitude. -/
theorem pathMap_lonW (q : List Step) (st : Step) (φ : Real.Angle) :
    pathMap (q ++ [st]) (φ, lonW st.s φ) = placeMap q st (tubeChart (-φ, (2 : ℂ) * collarNormal (-φ))) := by
  rw [pathMap_append]
  show pathMap q (stepMap st (φ, lonW st.s φ)) = _
  rw [stepMap_eq, twist_gauge_lonW]
  rfl

/-- **The edge of a placed disk in the product chart of its tube.** -/
theorem placedEdge_eq {p : List Step} (hp : p ≠ []) {θ : ℝ × ℝ → ℝ} {m : ℝ} (hθ : ∀ y ∈ truncEdge 2, θ y = m) :
    placedEdge p θ = lift4 (pathMap p) '' {X₀ : Ambient | X₀.2.1 = m ∧ X₀.2.2 = lonW (lastSign p) X₀.1} := by
  obtain ⟨q, st, rfl⟩ : ∃ q st, p = q ++ [st] := ⟨p.dropLast, p.getLast hp, (List.dropLast_append_getLast hp).symm⟩
  rw [lastSign_concat]
  have hkey : ∀ u : Real.Angle, lift4 (placeOf (q ++ [st])) (heightLift θ (innerCircleMap 2 u)) =
      lift4 (pathMap (q ++ [st])) (-u, m, lonW st.s (-u)) := by
    intro u
    have hy : innerCircleMap 2 u ∈ truncEdge 2 := collarMap_one_mem_truncEdge (by norm_num) le_rfl u
    have hsp : spanMap (innerCircleMap 2 u) = tubeChart (u, (2 : ℂ) * collarNormal u) := by
      have := spanMap_innerCircleMap (R := 2) (by norm_num) le_rfl u
      simpa using this
    have hpm : pathMap (q ++ [st]) (-u, lonW st.s (-u)) = placeMap q st (spanMap (innerCircleMap 2 u)) := by
      rw [pathMap_lonW, neg_neg, hsp]
    show ((placeOf (q ++ [st]) (spanMap (innerCircleMap 2 u))).1, θ (innerCircleMap 2 u),
        (placeOf (q ++ [st]) (spanMap (innerCircleMap 2 u))).2) =
      ((pathMap (q ++ [st]) (-u, lonW st.s (-u))).1, m, (pathMap (q ++ [st]) (-u, lonW st.s (-u))).2)
    rw [hpm, hθ _ hy, placeOf_concat]
  ext X
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨u, rfl⟩ := exists_collarMap_one_eq (R := 2) (by norm_num) le_rfl hy
    exact ⟨(-u, m, lonW st.s (-u)), ⟨rfl, rfl⟩, (hkey u).symm⟩
  · rintro ⟨⟨φ, h, w⟩, ⟨hh, hw⟩, rfl⟩
    have hh' : h = m := hh
    have hw' : w = lonW st.s φ := hw
    subst hh' hw'
    refine ⟨heightLift θ (innerCircleMap 2 (-φ)), ⟨_, collarMap_one_mem_truncEdge (by norm_num) le_rfl (-φ), rfl⟩, ?_⟩
    rw [hkey (-φ), neg_neg]

/-! ### The homothety -/

theorem holeHom_one (s : Bool) (m : ℝ) (X : Ambient) : holeHom s m 1 X = X := by
  obtain ⟨φ, h, w⟩ := X
  unfold holeHom
  simp

theorem holeHom_zero (s : Bool) (m : ℝ) (X : Ambient) : holeHom s m 0 X = (X.1, m, lonW s X.1) := by
  unfold holeHom
  simp

theorem norm_holeHom_le (s : Bool) (m : ℝ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {X : Ambient}
    (hX : ‖X.2.2‖ ≤ 2) : ‖(holeHom s m lam X).2.2‖ ≤ 2 := by
  have he : (holeHom s m lam X).2.2 = ((1 - lam : ℝ) : ℂ) * lonW s X.1 + (lam : ℂ) * X.2.2 := by
    show lonW s X.1 + (lam : ℂ) * (X.2.2 - lonW s X.1) = _
    push_cast
    ring
  rw [he]
  calc ‖((1 - lam : ℝ) : ℂ) * lonW s X.1 + (lam : ℂ) * X.2.2‖
      ≤ ‖((1 - lam : ℝ) : ℂ) * lonW s X.1‖ + ‖(lam : ℂ) * X.2.2‖ := norm_add_le _ _
    _ = (1 - lam) * 2 + lam * ‖X.2.2‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg h0, norm_lonW]
    _ ≤ 2 := by nlinarith

/-- Beyond the faces: a point at norm `≤ r₀` stays in the closed tube for ratios up to `1 + (2 − r₀)/4`. -/
theorem norm_holeHom_le' (s : Bool) (m : ℝ) {r₀ lam : ℝ} (hr : r₀ ≤ 2) (h0 : 0 ≤ lam)
    (hlam : lam ≤ 1 + (2 - r₀) / 4) {X : Ambient} (hX : ‖X.2.2‖ ≤ r₀) : ‖(holeHom s m lam X).2.2‖ ≤ 2 := by
  rcases le_or_gt lam 1 with h1 | h1
  · exact norm_holeHom_le s m h0 h1 (hX.trans hr)
  · have he : (holeHom s m lam X).2.2 = X.2.2 + ((lam - 1 : ℝ) : ℂ) * (X.2.2 - lonW s X.1) := by
      show lonW s X.1 + (lam : ℂ) * (X.2.2 - lonW s X.1) = _
      push_cast
      ring
    rw [he]
    have h2 : ‖X.2.2 - lonW s X.1‖ ≤ r₀ + 2 := by
      calc ‖X.2.2 - lonW s X.1‖ ≤ ‖X.2.2‖ + ‖lonW s X.1‖ := norm_sub_le _ _
        _ ≤ r₀ + 2 := by rw [norm_lonW]; linarith
    have h3 : 0 ≤ r₀ := (norm_nonneg _).trans hX
    calc ‖X.2.2 + ((lam - 1 : ℝ) : ℂ) * (X.2.2 - lonW s X.1)‖
        ≤ ‖X.2.2‖ + ‖((lam - 1 : ℝ) : ℂ) * (X.2.2 - lonW s X.1)‖ := norm_add_le _ _
      _ = ‖X.2.2‖ + (lam - 1) * ‖X.2.2 - lonW s X.1‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      _ ≤ r₀ + (lam - 1) * (r₀ + 2) := by nlinarith
      _ ≤ 2 := by nlinarith

/-! ### The hole in the product chart -/

theorem lift4_spatial (f : Real.Angle × ℂ → Real.Angle × ℂ) (X₀ : Ambient) :
    ((lift4 f X₀).1, (lift4 f X₀).2.2) = f (X₀.1, X₀.2.2) := rfl

theorem lift4_height (f : Real.Angle × ℂ → Real.Angle × ℂ) (X₀ : Ambient) : (lift4 f X₀).2.1 = X₀.2.1 := rfl

theorem lift4_mem_closedHole {e : List Bool} (p : List Step) {X₀ : Ambient} (hw : ‖X₀.2.2‖ ≤ 2)
    (hh : X₀.2.1 ∈ closedGap e) : lift4 (pathMap p) X₀ ∈ closedHole e p :=
  ⟨⟨(X₀.1, X₀.2.2), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩, rfl⟩, hh⟩

theorem exists_model_of_mem_closedHole {e : List Bool} {p : List Step} {X : Ambient} (hX : X ∈ closedHole e p) :
    ∃ X₀ : Ambient, ‖X₀.2.2‖ ≤ 2 ∧ X₀.2.1 = X.2.1 ∧ lift4 (pathMap p) X₀ = X := by
  obtain ⟨⟨y, hy, hyX⟩, -⟩ := hX
  refine ⟨(y.1, X.2.1, y.2), mem_closedBall_zero_iff.1 hy.2, rfl, ?_⟩
  show ((pathMap p (y.1, y.2)).1, X.2.1, (pathMap p (y.1, y.2)).2) = X
  rw [show ((y.1, y.2) : Real.Angle × ℂ) = y from rfl, hyX]

theorem lift4_pathMap_inj (p : List Step) {X₀ Y₀ : Ambient} (hX : ‖X₀.2.2‖ ≤ 2) (hY : ‖Y₀.2.2‖ ≤ 2)
    (h : lift4 (pathMap p) X₀ = lift4 (pathMap p) Y₀) : X₀ = Y₀ := by
  have h1 : pathMap p (X₀.1, X₀.2.2) = pathMap p (Y₀.1, Y₀.2.2) := by
    have := congrArg (fun Z : Ambient => ((Z.1, Z.2.2) : Real.Angle × ℂ)) h
    exact this
  have h2' := congrArg (fun Z : Ambient => Z.2.1) h
  have h2 : X₀.2.1 = Y₀.2.1 := h2'
  have h3 := pathMap_injOn p (show ((X₀.1, X₀.2.2) : Real.Angle × ℂ) ∈ stageT from
    ⟨mem_univ _, mem_closedBall_zero_iff.2 hX⟩) (show ((Y₀.1, Y₀.2.2) : Real.Angle × ℂ) ∈ stageT from
    ⟨mem_univ _, mem_closedBall_zero_iff.2 hY⟩) h1
  obtain ⟨φ, t, w⟩ := X₀
  obtain ⟨φ', t', w'⟩ := Y₀
  have e1 : φ = φ' := congrArg Prod.fst h3
  have e2 : w = w' := congrArg Prod.snd h3
  have e3 : t = t' := h2
  rw [e1, e2, e3]

theorem gapCentre_eq (e : List Bool) : gapCentre e = (leftEndpoint e + rightEndpoint e) / 2 := rfl

theorem gapHalfWidth_eq (e : List Bool) : gapHalfWidth e = (rightEndpoint e - leftEndpoint e) / 2 := rfl

/-- The hole is convex towards the longitude. -/
theorem holeRay_mem_closedHole (e : List Bool) (p : List Step) {X₀ : Ambient} (hw : ‖X₀.2.2‖ ≤ 2)
    (hh : X₀.2.1 ∈ closedGap e) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    holeRay e p lam X₀ ∈ closedHole e p := by
  refine lift4_mem_closedHole p (norm_holeHom_le _ _ h0 h1 hw) ?_
  show gapCentre e + lam * (X₀.2.1 - gapCentre e) ∈ Icc (leftEndpoint e) (rightEndpoint e)
  obtain ⟨hl, hr⟩ := hh
  have hlr := leftEndpoint_lt_rightEndpoint e
  rw [gapCentre_eq]
  constructor <;> nlinarith

theorem holeRay_one (e : List Bool) (p : List Step) (X₀ : Ambient) : holeRay e p 1 X₀ = lift4 (pathMap p) X₀ := by
  unfold holeRay
  rw [holeHom_one]

/-! ### Heights of the points of all stages in a closed gap -/

theorem cellPad_lt {δ : ℝ} (hδ : 0 < δ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → cellPad n < δ := by
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 3 : ℝ) < 1 by norm_num)
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 : (1 / 3 : ℝ) ^ n ≤ (1 / 3 : ℝ) ^ n₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have h2 : (0 : ℝ) < (1 / 3 : ℝ) ^ n := by positivity
  unfold cellPad
  linarith

section Design

variable {P : List Bool → Set (List Step)}

/-- A point of all stages whose height lies in the closed gap of `e` is at an end of the gap. -/
theorem endpoint_of_mem_stages (hP : IsPathDesign P) {X : Ambient} (h : ∀ n : ℕ, SameStagePiece P n X X)
    {e : List Bool} (hX : X.2.1 ∈ closedGap e) : X.2.1 = leftEndpoint e ∨ X.2.1 = rightEndpoint e := by
  obtain ⟨E, Q, hEl, -, hXp, -, hstep, -, hpre⟩ := exists_chain hP h
  have hE : E e.length = e := chain_word (hXp e.length) (hEl e.length) hX
  obtain ⟨d, hd⟩ := hstep e.length
  rw [hE] at hd
  have hext : ∀ n : ℕ, e.length + 1 ≤ n → ∃ v : List Bool, E n = e ++ [d] ++ v := by
    intro n hn
    have h1 := hpre (e.length + 1) n hn
    rw [hd] at h1
    obtain ⟨v, hv⟩ := h1
    exact ⟨v, hv.symm⟩
  obtain ⟨hl, hr⟩ := hX
  cases d with
  | true =>
    right
    refine le_antisymm hr ?_
    by_contra hlt
    have hlt' : X.2.1 < rightEndpoint e := not_le.1 hlt
    obtain ⟨n₀, hn₀⟩ := cellPad_lt (show 0 < rightEndpoint e - X.2.1 by linarith)
    obtain ⟨v, hv⟩ := hext (max n₀ (e.length + 1)) (le_max_right _ _)
    have hpad := hn₀ (max n₀ (e.length + 1)) (le_max_left _ _)
    have hcell : wordMap (E (max n₀ (e.length + 1))) 0 - cellPad (E (max n₀ (e.length + 1))).length ≤ X.2.1 :=
      (hXp (max n₀ (e.length + 1))).2.1
    rw [hEl] at hcell
    rw [hv] at hcell
    have hw : rightEndpoint e ≤ wordMap (e ++ [true] ++ v) 0 := by
      rw [List.append_assoc, wordMap_append]
      apply wordMap_mono e
      show (2 / 3 : ℝ) ≤ wordMap ([true] ++ v) 0
      rw [List.singleton_append, wordMap_cons_eq]
      have h0 := wordMap_nonneg (le_refl (0 : ℝ)) v
      simp only [ite_true]
      linarith
    linarith
  | false =>
    left
    refine le_antisymm ?_ hl
    by_contra hlt
    have hlt' : leftEndpoint e < X.2.1 := not_le.1 hlt
    obtain ⟨n₀, hn₀⟩ := cellPad_lt (show 0 < X.2.1 - leftEndpoint e by linarith)
    obtain ⟨v, hv⟩ := hext (max n₀ (e.length + 1)) (le_max_right _ _)
    have hpad := hn₀ (max n₀ (e.length + 1)) (le_max_left _ _)
    have hcell : X.2.1 ≤ wordMap (E (max n₀ (e.length + 1))) 1 + cellPad (E (max n₀ (e.length + 1))).length :=
      (hXp (max n₀ (e.length + 1))).2.2
    rw [hEl] at hcell
    rw [hv] at hcell
    have hw : wordMap (e ++ [false] ++ v) 1 ≤ leftEndpoint e := by
      rw [List.append_assoc, wordMap_append]
      apply wordMap_mono e
      show wordMap ([false] ++ v) 1 ≤ (1 / 3 : ℝ)
      rw [List.singleton_append, wordMap_cons_eq]
      have h1 := wordMap_le_one (le_refl (1 : ℝ)) v
      simp only [Bool.false_eq_true, ite_false]
      linarith
    linarith

/-! ### The margin of the elements in the closed hole -/

theorem exists_margin {K : Set (Real.Angle × ℂ)} (hK : IsCompact K) (hsub : K ⊆ openT) :
    ∃ r₀ : ℝ, r₀ < 2 ∧ ∀ x ∈ K, ‖x.2‖ ≤ r₀ := by
  rcases K.eq_empty_or_nonempty with h | h
  · refine ⟨0, by norm_num, fun x hx => ?_⟩
    rw [h] at hx
    exact absurd hx (notMem_empty x)
  · obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn h (continuous_snd.norm).continuousOn
    exact ⟨‖x.2‖, mem_ball_zero_iff.1 (hsub hx).2, fun y hy => hmax hy⟩

/-- **The margin of the tubes** (review of H3, MINOR 2). Every tube of depth one below `p` lies, in the model of
the tube of `p`, at a positive distance from the boundary of the tube. -/
theorem exists_tube_margin (hP : IsPathDesign P) (e : List Bool) (p : List Step) :
    ∃ r₀ : ℝ, r₀ < 2 ∧ ∀ (d : Bool) (r : List Step), r ≠ [] → p ++ r ∈ P (e ++ [d]) →
      ∀ x ∈ pathMap r '' stageT, ‖x.2‖ ≤ r₀ := by
  set F : Set (List Step) := {p' | (p' ∈ P (e ++ [false]) ∨ p' ∈ P (e ++ [true])) ∧
    ∃ r : List Step, r ≠ [] ∧ p' = p ++ r} with hFdef
  have hFfin : F.Finite := ((hP.finite (e ++ [false])).union (hP.finite (e ++ [true]))).subset fun p' h => h.1
  set K : Set (Real.Angle × ℂ) := ⋃ p' ∈ F, pathMap (p'.drop p.length) '' stageT with hKdef
  have hKc : IsCompact K := hFfin.isCompact_biUnion fun p' _ => isCompact_tube _
  have hKsub : K ⊆ openT := by
    intro x hx
    obtain ⟨p', ⟨-, r, hr, rfl⟩, hxr⟩ := mem_iUnion₂.1 hx
    rw [List.drop_left] at hxr
    obtain ⟨t, v, rfl⟩ := List.exists_cons_of_ne_nil hr
    exact subTorus_subset_openT t (pathMap_cons_image_subset t v hxr)
  obtain ⟨r₀, hr₀, hbound⟩ := exists_margin hKc hKsub
  refine ⟨r₀, hr₀, fun d r hr hpr x hx => hbound x ?_⟩
  refine mem_biUnion (show p ++ r ∈ F from ⟨?_, r, hr, rfl⟩) ?_
  · cases d with
    | false => exact Or.inl hpr
    | true => exact Or.inr hpr
  · rw [List.drop_left]
    exact hx

/-- The points of all stages in the closed hole are face points inside the tubes of depth one below `p`: a bound
for the model norm on these tubes is a bound for them. -/
theorem face_margin_of_tube (hP : IsPathDesign P) {e : List Bool} {p : List Step} (hp : p ∈ P e) {r₀ : ℝ}
    (htube : ∀ (d : Bool) (r : List Step), r ≠ [] → p ++ r ∈ P (e ++ [d]) →
      ∀ x ∈ pathMap r '' stageT, ‖x.2‖ ≤ r₀) :
    ∀ X ∈ closedHole e p, (∀ n : ℕ, SameStagePiece P n X X) →
      ∃ X₀ ∈ faceModel e, ‖X₀.2.2‖ ≤ r₀ ∧ X = lift4 (pathMap p) X₀ := by
  intro X hX hall
  obtain ⟨E, Q, hEl, hQ, hXp, -, hstep, hQpre, -⟩ := exists_chain hP hall
  have hE : E e.length = e := chain_word (hXp e.length) (hEl e.length) hX.2
  have hQe : Q e.length = p := by
    by_contra hne
    have hq : Q e.length ∈ P e := by
      have := hQ e.length
      rwa [hE] at this
    have hXq : X ∈ piece4 e (Q e.length) := by
      have := hXp e.length
      rwa [hE] at this
    exact Set.disjoint_left.1 (hP.disjoint_tubes hq hp hne) hXq.1 hX.1
  obtain ⟨d, hd⟩ := hstep e.length
  rw [hE] at hd
  have hp' : Q (e.length + 1) ∈ P (e ++ [d]) := by
    have := hQ (e.length + 1)
    rwa [hd] at this
  have hpre : p <+: Q (e.length + 1) := by
    have := hQpre e.length
    rwa [hQe] at this
  obtain ⟨p₀, hp₀, r, hpr, hrne, huniq⟩ := hP.ancestor e [d] (Q (e.length + 1)) hp'
  have hpp₀ : p = p₀ := huniq p hp hpre
  subst hpp₀
  have hr : r ≠ [] := hrne (by simp)
  have hXp' : X ∈ piece4 (e ++ [d]) (p ++ r) := by
    have := hXp (e.length + 1)
    rwa [hd, hpr] at this
  obtain ⟨y, hy, hyX⟩ := hXp'.1
  rw [pathMap_append] at hyX
  obtain ⟨X₀, hX₀n, hX₀h, hX₀⟩ := exists_model_of_mem_closedHole hX
  have hsp : pathMap p (X₀.1, X₀.2.2) = (X.1, X.2.2) := by
    rw [← hX₀]
    rfl
  have heq : ((X₀.1, X₀.2.2) : Real.Angle × ℂ) = pathMap r y :=
    pathMap_injOn p (show ((X₀.1, X₀.2.2) : Real.Angle × ℂ) ∈ stageT from
      ⟨mem_univ _, mem_closedBall_zero_iff.2 hX₀n⟩) (pathMap_mapsTo r hy) (hsp.trans hyX.symm)
  have hmem : ((X₀.1, X₀.2.2) : Real.Angle × ℂ) ∈ pathMap r '' stageT := by
    rw [heq]
    exact ⟨y, hy, rfl⟩
  refine ⟨X₀, ⟨hX₀n, ?_⟩, htube d r hr (hpr ▸ hp') _ hmem, hX₀.symm⟩
  rw [hX₀h]
  exact endpoint_of_mem_stages hP hall hX.2

/-- **The face margin** (clause 4), with the same bound as the margin of the tubes of depth one below `p`. -/
theorem exists_face_margin (hP : IsPathDesign P) {e : List Bool} {p : List Step} (hp : p ∈ P e) :
    ∃ r₀ : ℝ, r₀ < 2 ∧
      (∀ (d : Bool) (r : List Step), r ≠ [] → p ++ r ∈ P (e ++ [d]) → ∀ x ∈ pathMap r '' stageT, ‖x.2‖ ≤ r₀) ∧
      ∀ X ∈ closedHole e p, (∀ n : ℕ, SameStagePiece P n X X) →
        ∃ X₀ ∈ faceModel e, ‖X₀.2.2‖ ≤ r₀ ∧ X = lift4 (pathMap p) X₀ := by
  obtain ⟨r₀, hr₀, htube⟩ := exists_tube_margin hP e p
  exact ⟨r₀, hr₀, htube, face_margin_of_tube hP hp htube⟩

/-! ### The disk inside the tube -/

variable {ρ ε κ : List Bool → ℝ} {W : List Bool → List Step → ℝ} {θ : List Bool → List Step → ℝ × ℝ → ℝ}

/-- The points of the disk of `(e, p)` over the tube of `p`: the edge at the height of the gap centre, and hatch
points whose heights keep a positive distance from the closed gap. -/
theorem disk_in_tube (hne : ∀ e, ([] : List Step) ∉ P e) (hF : IsDiskFamily P ρ ε κ W θ) {e : List Bool}
    {p : List Step} (hp : p ∈ P e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X ∈ placedDisk p (θ e p), (X.1, X.2.2) ∈ pathMap p '' stageT →
      X.2.1 = gapCentre e ∨ ∀ y ∈ closedGap e, δ ≤ |X.2.1 - y| := by
  obtain ⟨-, -, -, -, -, hcore, -⟩ := idealDiskSpatial_holds
  have hpne : p ≠ [] := fun h => hne e (h ▸ hp)
  obtain ⟨-, -, -, -, -, -, -, hedge, -, -, -, -, -, -, hclear, -⟩ := hF.2.1 e p hp
  obtain ⟨δ, hδ, hδ'⟩ := hclear [] e (by simp)
  refine ⟨δ, hδ, ?_⟩
  intro X hX hXs
  obtain ⟨x, hx, rfl⟩ := mem_placedDisk hX
  have hxd := truncDisk_subset_spanDomain 2 hx
  have hS : placeOf p (spanMap x) ∈ pathMap (p ++ []) '' stageT := by
    rw [List.append_nil]
    exact hXs
  have hct : spanMap x ∈ coreTube (lastSign p) [] := hcore p hpne [] x hxd hS
  have hclosed : spanMap x ∈ spanClosedTube 2 := coreTube_nil_subset (lastSign p) hct
  have hmem : x ∈ truncDisk 2 ∩ spanMap ⁻¹' spanClosedTube 2 := ⟨hx, hclosed⟩
  rw [truncDisk_inter_preimage (by norm_num) le_rfl] at hmem
  have hrel : ([] : List Step) ∈ relBelow P e p [] := by
    show p ++ [] ∈ P (e ++ [])
    rw [List.append_nil, List.append_nil]
    exact hp
  have hon : ∀ t : ℝ, OnWord e [] t := fun t u d hud => by simp at hud
  rcases hmem with (hE | hA) | hB
  · exact Or.inl (hedge x hE)
  · right
    obtain ⟨z, hz, rfl⟩ := hA
    exact hδ' false z (mem_closedBall_zero_iff.1 hz) [] hrel hct (hon _)
  · right
    obtain ⟨z, hz, rfl⟩ := hB
    exact hδ' true z (mem_closedBall_zero_iff.1 hz) [] hrel hct (hon _)

end Design

/-! ### The radial copies -/

theorem face_height {e : List Bool} {X₀ : Ambient} (hX₀ : X₀ ∈ faceModel e) :
    X₀.2.1 - gapCentre e = gapHalfWidth e ∨ X₀.2.1 - gapCentre e = -gapHalfWidth e := by
  rcases hX₀.2 with h | h
  · right
    rw [h, gapCentre_eq, gapHalfWidth_eq]
    ring
  · left
    rw [h, gapCentre_eq, gapHalfWidth_eq]
    ring

theorem face_height_mem {e : List Bool} {X₀ : Ambient} (hX₀ : X₀ ∈ faceModel e) : X₀.2.1 ∈ closedGap e := by
  have hlr := leftEndpoint_lt_rightEndpoint e
  rcases hX₀.2 with h | h
  · rw [h]
    exact ⟨le_refl _, hlr.le⟩
  · rw [h]
    exact ⟨hlr.le, le_refl _⟩

theorem holeRay_height (e : List Bool) (p : List Step) (lam : ℝ) (X₀ : Ambient) :
    (holeRay e p lam X₀).2.1 = gapCentre e + lam * (X₀.2.1 - gapCentre e) := rfl

theorem mem_closedGap_iff_centre (e : List Bool) (t : ℝ) :
    t ∈ closedGap e ↔ |t - gapCentre e| ≤ gapHalfWidth e := by
  rw [gapCentre_eq, gapHalfWidth_eq, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- A radial copy of a face point lies in the closed hole exactly for ratios `≤ 1` (heights). -/
theorem holeRay_height_mem_iff {e : List Bool} (p : List Step) {X₀ : Ambient} (hX₀ : X₀ ∈ faceModel e) {lam : ℝ}
    (h0 : 0 ≤ lam) : (holeRay e p lam X₀).2.1 ∈ closedGap e ↔ lam ≤ 1 := by
  have hj := gapHalfWidth_pos e
  rw [mem_closedGap_iff_centre, holeRay_height, add_sub_cancel_left, abs_mul, abs_of_nonneg h0]
  have habs : |X₀.2.1 - gapCentre e| = gapHalfWidth e := by
    rcases face_height hX₀ with h | h
    · rw [h, abs_of_pos hj]
    · rw [h, abs_neg, abs_of_pos hj]
  rw [habs]
  constructor
  · intro h
    by_contra hlt
    have : 1 < lam := not_le.1 hlt
    nlinarith
  · intro h
    nlinarith

/-- The parametrization of the radial copies is injective. -/
theorem holeRay_inj (e : List Bool) (p : List Step) {r₀ lam₁ : ℝ} (hr : r₀ ≤ 2) (hlam₁ : lam₁ ≤ 1 + (2 - r₀) / 4)
    {lam lam' : ℝ} (h0 : 0 < lam) (h1 : lam ≤ lam₁) (h0' : 0 < lam') (h1' : lam' ≤ lam₁) {X₀ Y₀ : Ambient}
    (hX : X₀ ∈ faceModel e) (hY : Y₀ ∈ faceModel e) (hXr : ‖X₀.2.2‖ ≤ r₀) (hYr : ‖Y₀.2.2‖ ≤ r₀)
    (h : holeRay e p lam X₀ = holeRay e p lam' Y₀) : lam = lam' ∧ X₀ = Y₀ := by
  have hZ := lift4_pathMap_inj p (norm_holeHom_le' (lastSign p) (gapCentre e) hr h0.le (h1.trans hlam₁) hXr)
    (norm_holeHom_le' (lastSign p) (gapCentre e) hr h0'.le (h1'.trans hlam₁) hYr) h
  have hφ' := congrArg (fun Z : Ambient => Z.1) hZ
  have hφ : X₀.1 = Y₀.1 := hφ'
  have hh' := congrArg (fun Z : Ambient => Z.2.1) hZ
  have hh : gapCentre e + lam * (X₀.2.1 - gapCentre e) = gapCentre e + lam' * (Y₀.2.1 - gapCentre e) := hh'
  have hw' := congrArg (fun Z : Ambient => Z.2.2) hZ
  have hw : lonW (lastSign p) X₀.1 + (lam : ℂ) * (X₀.2.2 - lonW (lastSign p) X₀.1) =
      lonW (lastSign p) Y₀.1 + (lam' : ℂ) * (Y₀.2.2 - lonW (lastSign p) Y₀.1) := hw'
  have hj := gapHalfWidth_pos e
  have hlam : lam = lam' ∧ X₀.2.1 = Y₀.2.1 := by
    rcases face_height hX with a | a <;> rcases face_height hY with b | b
    · rw [a, b] at hh
      have : lam = lam' := by nlinarith
      exact ⟨this, by linarith⟩
    · rw [a, b] at hh
      exfalso
      nlinarith [mul_pos h0 hj, mul_pos h0' hj]
    · rw [a, b] at hh
      exfalso
      nlinarith [mul_pos h0 hj, mul_pos h0' hj]
    · rw [a, b] at hh
      have : lam = lam' := by nlinarith
      exact ⟨this, by linarith⟩
  obtain ⟨hlam, hheight⟩ := hlam
  refine ⟨hlam, ?_⟩
  rw [← hlam, ← hφ] at hw
  have hne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
  have hw2 : X₀.2.2 - lonW (lastSign p) X₀.1 = Y₀.2.2 - lonW (lastSign p) X₀.1 :=
    mul_left_cancel₀ hne (add_left_cancel hw)
  have hw3 : X₀.2.2 = Y₀.2.2 := sub_left_injective hw2
  obtain ⟨φ, t, w⟩ := X₀
  obtain ⟨φ', t', w'⟩ := Y₀
  have e1 : φ = φ' := hφ
  have e2 : t = t' := hheight
  have e3 : w = w' := hw3
  rw [e1, e2, e3]

section Relations

variable {P : List Bool → Set (List Step)} {ρ ε κ : List Bool → ℝ} {W : List Bool → List Step → ℝ}
  {θ : List Bool → List Step → ℝ × ℝ → ℝ}

theorem ssp_symm {n : ℕ} {x y : Ambient} (h : SameStagePiece P n x y) : SameStagePiece P n y x := by
  obtain ⟨e, p, hl, hp, hx, hy⟩ := h
  exact ⟨e, p, hl, hp, hy, hx⟩

theorem ssp_left {n : ℕ} {x y : Ambient} (h : SameStagePiece P n x y) : SameStagePiece P n x x := by
  obtain ⟨e, p, hl, hp, hx, -⟩ := h
  exact ⟨e, p, hl, hp, hx, hx⟩

theorem ssp_trans (hP : IsPathDesign P) {n : ℕ} {x y z : Ambient} (h1 : SameStagePiece P n x y)
    (h2 : SameStagePiece P n y z) : SameStagePiece P n x z := by
  obtain ⟨e, p, hl, hp, hx, hy⟩ := h1
  obtain ⟨e', p', hl', hp', hy', hz⟩ := h2
  have hsame : e = e' ∧ p = p' := by
    by_contra hne
    have hne' : e ≠ e' ∨ p ≠ p' := by
      by_contra hcon
      exact hne ⟨by_contra fun h => hcon (Or.inl h), by_contra fun h => hcon (Or.inr h)⟩
    exact Set.disjoint_left.1 (piece4_disjoint hP (hl.trans hl'.symm) hp hp' hne') hy hy'
  obtain ⟨rfl, rfl⟩ := hsame
  exact ⟨e, p, hl, hp, hx, hz⟩

theorem isClosed_ssp (hP : IsPathDesign P) (n : ℕ) :
    IsClosed {q : Ambient × Ambient | SameStagePiece P n q.1 q.2} := by
  have h := (isPieceSystem_stage hP).isClosed_samePiece n
  have e : {q : Ambient × Ambient | SameStagePiece P n q.1 q.2} =
      {q : Ambient × Ambient | SamePiece (stageIdx P) stagePiece n q.1 q.2} := by
    ext q
    exact (samePiece_iff n q.1 q.2).symm
  rw [e]
  exact h

/-- The disk of `(e, p)` is compact. -/
theorem isCompact_placedDisk (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ) {e : List Bool}
    {p : List Step} (hp : p ∈ P e) : IsCompact (placedDisk p (θ e p)) :=
  isCompact_of_isFlatTwoCell ((idealDiskDisjoint_holds P hP hne ρ ε κ W θ hρ hF).1 e p hp)

theorem mem_iUnion_disk {e : List Bool} {p : List Step} (hp : p ∈ P e) {X : Ambient}
    (hX : X ∈ placedDisk p (θ e p)) : X ∈ ⋃ e : List Bool, ⋃ p ∈ P e, placedDisk p (θ e p) :=
  mem_iUnion.2 ⟨e, mem_iUnion₂.2 ⟨p, hp, hX⟩⟩

/-! ### The decomposition `𝒢_c` -/

theorem holeCRel_equivalence (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ) {e : List Bool}
    {p : List Step} (hp : p ∈ P e) : Equivalence (HoleCRel P θ e p) where
  refl := fun x => Or.inl rfl
  symm := by
    rintro x y (rfl | ⟨hx, hy⟩ | ⟨hx, hs⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨hy, hx⟩)
    · exact Or.inr (Or.inr ⟨closedHole_saturated hP hs hp hx, fun n => ssp_symm (hs n)⟩)
  trans := by
    rintro x y z (rfl | ⟨hx, hy⟩ | ⟨hx, hs⟩) hyz
    · exact hyz
    · rcases hyz with rfl | ⟨-, hz⟩ | ⟨hy', hs'⟩
      · exact Or.inr (Or.inl ⟨hx, hy⟩)
      · exact Or.inr (Or.inl ⟨hx, hz⟩)
      · exact absurd (mem_iUnion_disk hp hy)
          (no_disk_at_gap hP hne hρ hF (fun n => ssp_left (hs' n)) hy'.2)
    · rcases hyz with rfl | ⟨hy', -⟩ | ⟨-, hs'⟩
      · exact Or.inr (Or.inr ⟨hx, hs⟩)
      · exact absurd (mem_iUnion_disk hp hy')
          (no_disk_at_gap hP hne hρ hF (fun n => ssp_left (ssp_symm (hs n)))
            (closedHole_saturated hP hs hp hx).2)
      · exact Or.inr (Or.inr ⟨hx, fun n => ssp_trans hP (hs n) (hs' n)⟩)

theorem isClosed_holeCRel (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ) {e : List Bool}
    {p : List Step} (hp : p ∈ P e) : IsClosed {q : Ambient × Ambient | HoleCRel P θ e p q.1 q.2} := by
  have hD := (isCompact_placedDisk hP hne hρ hF hp).isClosed
  have e1 : {q : Ambient × Ambient | HoleCRel P θ e p q.1 q.2} =
      {q : Ambient × Ambient | q.1 = q.2} ∪ (placedDisk p (θ e p) ×ˢ placedDisk p (θ e p) ∪
        (Prod.fst ⁻¹' closedHole e p ∩ ⋂ n : ℕ, {q : Ambient × Ambient | SameStagePiece P n q.1 q.2})) := by
    ext q
    simp only [HoleCRel, mem_ofPred_eq, mem_union, mem_prod, mem_inter_iff, mem_preimage, mem_iInter]
  rw [e1]
  exact (isClosed_eq continuous_fst continuous_snd).union ((hD.prod hD).union
    (((isCompact_closedHole e p).isClosed.preimage continuous_fst).inter (isClosed_iInter (isClosed_ssp hP))))

/-! ### The radial copies and the disk -/

/-- A face point whose image lies in all stages is within the margin. -/
theorem face_norm_le {r₀ : ℝ} {e : List Bool} {p : List Step}
    (hmargin : ∀ X ∈ closedHole e p, (∀ n : ℕ, SameStagePiece P n X X) →
      ∃ X₀ ∈ faceModel e, ‖X₀.2.2‖ ≤ r₀ ∧ X = lift4 (pathMap p) X₀) {Y₀ : Ambient} (hY₀ : Y₀ ∈ faceModel e)
    (hs : ∀ n : ℕ, SameStagePiece P n (lift4 (pathMap p) Y₀) (lift4 (pathMap p) Y₀)) : ‖Y₀.2.2‖ ≤ r₀ := by
  obtain ⟨X₀, hX₀, hX₀r, hXY⟩ := hmargin _ (lift4_mem_closedHole p hY₀.1 (face_height_mem hY₀)) hs
  have := lift4_pathMap_inj p hY₀.1 hX₀.1 hXY
  rw [this]
  exact hX₀r

/-- The radial copies miss the disk. -/
theorem holeRay_notMem_disk {r₀ δ : ℝ} {e : List Bool} {p : List Step} (hr : r₀ ≤ 2)
    (hdisk : ∀ X ∈ placedDisk p (θ e p), (X.1, X.2.2) ∈ pathMap p '' stageT →
      X.2.1 = gapCentre e ∨ ∀ y ∈ closedGap e, δ ≤ |X.2.1 - y|) (hδ : 0 < δ) {lam : ℝ} (h0 : 0 < lam)
    (hlamr : lam ≤ 1 + (2 - r₀) / 4) (hlamδ : (lam - 1) * gapHalfWidth e < δ) {X₀ : Ambient}
    (hX₀ : X₀ ∈ faceModel e) (hX₀r : ‖X₀.2.2‖ ≤ r₀) : holeRay e p lam X₀ ∉ placedDisk p (θ e p) := by
  intro hmem
  have hj := gapHalfWidth_pos e
  have hnorm := norm_holeHom_le' (lastSign p) (gapCentre e) hr h0.le hlamr hX₀r
  have hsp : ((holeRay e p lam X₀).1, (holeRay e p lam X₀).2.2) ∈ pathMap p '' stageT :=
    ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 hnorm⟩, rfl⟩
  rcases hdisk _ hmem hsp with hm | hc
  · rw [holeRay_height] at hm
    have h2 : lam * (X₀.2.1 - gapCentre e) = 0 := by linarith
    rcases face_height hX₀ with a | a
    · rw [a] at h2
      nlinarith [mul_pos h0 hj]
    · rw [a] at h2
      nlinarith [mul_pos h0 hj]
  · rcases le_or_gt lam 1 with h1 | h1
    · have hin : (holeRay e p lam X₀).2.1 ∈ closedGap e := (holeRay_height_mem_iff p hX₀ h0.le).2 h1
      have := hc _ hin
      rw [sub_self, abs_zero] at this
      linarith
    · have := hc _ (face_height_mem hX₀)
      rw [holeRay_height] at this
      have habs : |gapCentre e + lam * (X₀.2.1 - gapCentre e) - X₀.2.1| = (lam - 1) * gapHalfWidth e := by
        rcases face_height hX₀ with a | a
        · have e1 : gapCentre e + lam * (X₀.2.1 - gapCentre e) - X₀.2.1 = (lam - 1) * gapHalfWidth e := by
            rw [← a]
            ring
          rw [e1, abs_of_nonneg (by nlinarith)]
        · have e1 : gapCentre e + lam * (X₀.2.1 - gapCentre e) - X₀.2.1 = -((lam - 1) * gapHalfWidth e) := by
            have a' : gapHalfWidth e = -(X₀.2.1 - gapCentre e) := by linarith
            rw [a']
            ring
          rw [e1, abs_neg, abs_of_nonneg (by nlinarith)]
      rw [habs] at this
      linarith

end Relations

/-! ### The model decomposition `𝒢_mod` -/

theorem isCompact_faceModel (e : List Bool) : IsCompact (faceModel e) := by
  have h : faceModel e = (univ : Set Real.Angle) ×ˢ
      (({leftEndpoint e, rightEndpoint e} : Set ℝ) ×ˢ closedBall (0 : ℂ) 2) := by
    ext X
    simp only [faceModel, mem_ofPred_eq, mem_prod, mem_univ, true_and, mem_insert_iff, mem_singleton_iff,
      mem_closedBall_zero_iff]
    tauto
  rw [h]
  exact isCompact_univ.prod ((((finite_singleton (rightEndpoint e)).insert (leftEndpoint e)).isCompact).prod
    (isCompact_closedBall _ _))

theorem continuousOn_lift4_pathMap (p : List Step) :
    ContinuousOn (lift4 (pathMap p)) {Z : Ambient | ‖Z.2.2‖ ≤ 2} := by
  have hf : ContinuousOn (fun Z : Ambient => pathMap p (Z.1, Z.2.2)) {Z : Ambient | ‖Z.2.2‖ ≤ 2} :=
    (pathMap_continuousOn p).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      fun Z hZ => ⟨mem_univ _, mem_closedBall_zero_iff.2 hZ⟩
  exact (continuous_fst.comp_continuousOn hf).prodMk
    ((continuous_fst.comp continuous_snd).continuousOn.prodMk (continuous_snd.comp_continuousOn hf))

theorem continuous_holeHom (s : Bool) (m : ℝ) :
    Continuous fun q : ℝ × Ambient => holeHom s m q.1 q.2 := by
  have hφ : Continuous fun q : ℝ × Ambient => q.2.1 := continuous_fst.comp continuous_snd
  have hL : Continuous fun q : ℝ × Ambient => lonW s q.2.1 := (continuous_lonW s).comp hφ
  have hh : Continuous fun q : ℝ × Ambient => q.2.2.1 := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hw : Continuous fun q : ℝ × Ambient => q.2.2.2 := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hl : Continuous fun q : ℝ × Ambient => ((q.1 : ℝ) : ℂ) := Complex.continuous_ofReal.comp continuous_fst
  exact hφ.prodMk ((continuous_const.add (continuous_fst.mul (hh.sub continuous_const))).prodMk
    (hL.add (hl.mul (hw.sub hL))))

section Model

variable {P : List Bool → Set (List Step)} {ρ ε κ : List Bool → ℝ} {W : List Bool → List Step → ℝ}
  {θ : List Bool → List Step → ℝ × ℝ → ℝ} {e : List Bool} {p : List Step} {r₀ δ lam₁ : ℝ}

theorem holeModRel_equivalence (hP : IsPathDesign P) (hr : r₀ ≤ 2)
    (hmargin : ∀ X ∈ closedHole e p, (∀ n : ℕ, SameStagePiece P n X X) →
      ∃ X₀ ∈ faceModel e, ‖X₀.2.2‖ ≤ r₀ ∧ X = lift4 (pathMap p) X₀)
    (hdisk : ∀ X ∈ placedDisk p (θ e p), (X.1, X.2.2) ∈ pathMap p '' stageT →
      X.2.1 = gapCentre e ∨ ∀ y ∈ closedGap e, δ ≤ |X.2.1 - y|) (hδ : 0 < δ)
    (hlr : lam₁ ≤ 1 + (2 - r₀) / 4) (hlδ : (lam₁ - 1) * gapHalfWidth e < δ) :
    Equivalence (HoleModRel P θ e p lam₁) where
  refl := fun _ => Or.inl rfl
  symm := by
    rintro x y (rfl | ⟨hx, hy⟩ | ⟨lam, h0, hl, X₀, hX₀, Y₀, hY₀, hs, rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨hy, hx⟩)
    · exact Or.inr (Or.inr ⟨lam, h0, hl, Y₀, hY₀, X₀, hX₀, fun n => ssp_symm (hs n), rfl, rfl⟩)
  trans := by
    have hj := gapHalfWidth_pos e
    have hmono : ∀ lam : ℝ, lam ≤ lam₁ → (lam - 1) * gapHalfWidth e < δ := fun lam hl =>
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hj.le) hlδ
    rintro x y z hxy hyz
    rcases hxy with rfl | ⟨hx, hy⟩ | ⟨lam, h0, hl, X₀, hX₀, Y₀, hY₀, hs, rfl, rfl⟩
    · exact hyz
    · rcases hyz with rfl | ⟨-, hz⟩ | ⟨lam', h0', hl', Y₀', hY₀', Z₀, hZ₀, hs', hyeq, rfl⟩
      · exact Or.inr (Or.inl ⟨hx, hy⟩)
      · exact Or.inr (Or.inl ⟨hx, hz⟩)
      · exfalso
        rw [hyeq] at hy
        exact holeRay_notMem_disk hr hdisk hδ h0' (hl'.trans hlr) (hmono lam' hl') hY₀'
          (face_norm_le hmargin hY₀' fun n => ssp_left (hs' n)) hy
    · rcases hyz with rfl | ⟨hy', -⟩ | ⟨lam', h0', hl', Y₀', hY₀', Z₀, hZ₀, hs', hyeq, rfl⟩
      · exact Or.inr (Or.inr ⟨lam, h0, hl, X₀, hX₀, Y₀, hY₀, hs, rfl, rfl⟩)
      · exfalso
        exact holeRay_notMem_disk hr hdisk hδ h0 (hl.trans hlr) (hmono lam hl) hY₀
          (face_norm_le hmargin hY₀ fun n => ssp_left (ssp_symm (hs n))) hy'
      · obtain ⟨rfl, rfl⟩ := holeRay_inj e p hr hlr h0 hl h0' hl' hY₀ hY₀'
          (face_norm_le hmargin hY₀ fun n => ssp_left (ssp_symm (hs n)))
          (face_norm_le hmargin hY₀' fun n => ssp_left (hs' n)) hyeq
        exact Or.inr (Or.inr ⟨lam, h0, hl, X₀, hX₀, Z₀, hZ₀, fun n => ssp_trans hP (hs n) (hs' n), rfl, rfl⟩)

theorem isClosed_holeModRel (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ) (hp : p ∈ P e)
    (hr : r₀ ≤ 2)
    (hmargin : ∀ X ∈ closedHole e p, (∀ n : ℕ, SameStagePiece P n X X) →
      ∃ X₀ ∈ faceModel e, ‖X₀.2.2‖ ≤ r₀ ∧ X = lift4 (pathMap p) X₀)
    (hlr : lam₁ ≤ 1 + (2 - r₀) / 4) :
    IsClosed {q : Ambient × Ambient | HoleModRel P θ e p lam₁ q.1 q.2} := by
  have hpne : p ≠ [] := fun h => hne e (h ▸ hp)
  obtain ⟨-, -, -, -, -, -, -, hedge, -⟩ := hF.2.1 e p hp
  have hD := (isCompact_placedDisk hP hne hρ hF hp).isClosed
  have hedgeD : placedEdge p (θ e p) ⊆ placedDisk p (θ e p) := by
    rw [← own_hole hne hF hp]
    exact inter_subset_left
  -- the compact set of triples
  set K₀ : Set (ℝ × Ambient × Ambient) := Icc (0 : ℝ) lam₁ ×ˢ (faceModel e ×ˢ faceModel e) with hK₀
  have hK₀c : IsCompact K₀ := isCompact_Icc.prod ((isCompact_faceModel e).prod (isCompact_faceModel e))
  set g : ℝ × Ambient × Ambient → Ambient × Ambient := fun t => (lift4 (pathMap p) t.2.1, lift4 (pathMap p) t.2.2)
    with hg
  have hgc : ContinuousOn g K₀ := by
    have h1 : ContinuousOn (fun t : ℝ × Ambient × Ambient => lift4 (pathMap p) t.2.1) K₀ :=
      (continuousOn_lift4_pathMap p).comp (continuous_fst.comp continuous_snd).continuousOn fun t ht => ht.2.1.1
    have h2 : ContinuousOn (fun t : ℝ × Ambient × Ambient => lift4 (pathMap p) t.2.2) K₀ :=
      (continuousOn_lift4_pathMap p).comp (continuous_snd.comp continuous_snd).continuousOn fun t ht => ht.2.2.1
    exact h1.prodMk h2
  set E' : Set (ℝ × Ambient × Ambient) :=
    ⋂ n : ℕ, K₀ ∩ g ⁻¹' {q : Ambient × Ambient | SameStagePiece P n q.1 q.2} with hE'
  have hE'cl : IsClosed E' :=
    isClosed_iInter fun n => hgc.preimage_isClosed_of_isClosed hK₀c.isClosed (isClosed_ssp hP n)
  have hE'sub : E' ⊆ K₀ := fun t ht => (mem_iInter.1 ht 0).1
  have hE'c : IsCompact E' := hK₀c.of_isClosed_subset hE'cl hE'sub
  have hE'mem : ∀ t ∈ E', ∀ n : ℕ, SameStagePiece P n (lift4 (pathMap p) t.2.1) (lift4 (pathMap p) t.2.2) :=
    fun t ht n => (mem_iInter.1 ht n).2
  set Φ : ℝ × Ambient × Ambient → Ambient × Ambient :=
    fun t => (holeRay e p t.1 t.2.1, holeRay e p t.1 t.2.2) with hΦ
  have hΦc : ContinuousOn Φ E' := by
    have hX : ∀ t ∈ E', ‖(holeHom (lastSign p) (gapCentre e) t.1 t.2.1).2.2‖ ≤ 2 := fun t ht =>
      norm_holeHom_le' _ _ hr (hE'sub ht).1.1 ((hE'sub ht).1.2.trans hlr)
        (face_norm_le hmargin (hE'sub ht).2.1 fun n => ssp_left (hE'mem t ht n))
    have hY : ∀ t ∈ E', ‖(holeHom (lastSign p) (gapCentre e) t.1 t.2.2).2.2‖ ≤ 2 := fun t ht =>
      norm_holeHom_le' _ _ hr (hE'sub ht).1.1 ((hE'sub ht).1.2.trans hlr)
        (face_norm_le hmargin (hE'sub ht).2.2 fun n => ssp_left (ssp_symm (hE'mem t ht n)))
    have h1 : ContinuousOn (fun t : ℝ × Ambient × Ambient => holeRay e p t.1 t.2.1) E' :=
      (continuousOn_lift4_pathMap p).comp
        ((continuous_holeHom (lastSign p) (gapCentre e)).comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousOn hX
    have h2 : ContinuousOn (fun t : ℝ × Ambient × Ambient => holeRay e p t.1 t.2.2) E' :=
      (continuousOn_lift4_pathMap p).comp
        ((continuous_holeHom (lastSign p) (gapCentre e)).comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).continuousOn hY
    exact h1.prodMk h2
  have hgraph : {q : Ambient × Ambient | HoleModRel P θ e p lam₁ q.1 q.2} =
      {q : Ambient × Ambient | q.1 = q.2} ∪ (placedDisk p (θ e p) ×ˢ placedDisk p (θ e p) ∪ Φ '' E') := by
    ext q
    constructor
    · rintro (h | h | ⟨lam, h0, hl, X₀, hX₀, Y₀, hY₀, hs, hx, hy⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨(lam, X₀, Y₀), mem_iInter.2 fun n => ⟨⟨⟨h0.le, hl⟩, hX₀, hY₀⟩, hs n⟩, ?_⟩)
        exact Prod.ext hx.symm hy.symm
    · rintro (h | h | ⟨⟨lam, X₀, Y₀⟩, ht, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · have hK := hE'sub ht
        rcases eq_or_lt_of_le hK.1.1 with h0 | h0
        · have hlam : lam = 0 := h0.symm
          have hzero : ∀ Z : Ambient, holeRay e p lam Z ∈ placedDisk p (θ e p) := by
            intro Z
            refine hedgeD ?_
            rw [placedEdge_eq hpne hedge, hlam]
            refine ⟨(Z.1, gapCentre e, lonW (lastSign p) Z.1), ⟨rfl, rfl⟩, ?_⟩
            show lift4 (pathMap p) _ = lift4 (pathMap p) (holeHom (lastSign p) (gapCentre e) 0 Z)
            rw [holeHom_zero]
          exact Or.inr (Or.inl ⟨hzero X₀, hzero Y₀⟩)
        · exact Or.inr (Or.inr ⟨lam, h0, hK.1.2, X₀, hK.2.1, Y₀, hK.2.2, hE'mem _ ht, rfl, rfl⟩)
  rw [hgraph]
  exact (isClosed_eq continuous_fst continuous_snd).union ((hD.prod hD).union (hE'c.image_of_continuousOn hΦc).isClosed)

theorem holeCRel_subset_mod (hP : IsPathDesign P) (hp : p ∈ P e)
    (hmargin : ∀ X ∈ closedHole e p, (∀ n : ℕ, SameStagePiece P n X X) →
      ∃ X₀ ∈ faceModel e, ‖X₀.2.2‖ ≤ r₀ ∧ X = lift4 (pathMap p) X₀) (h1 : 1 ≤ lam₁) {x y : Ambient}
    (h : HoleCRel P θ e p x y) : HoleModRel P θ e p lam₁ x y := by
  rcases h with rfl | hD | ⟨hx, hs⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hD)
  · have hy := closedHole_saturated hP hs hp hx
    obtain ⟨X₀, hX₀, -, hxe⟩ := hmargin x hx fun n => ssp_left (hs n)
    obtain ⟨Y₀, hY₀, -, hye⟩ := hmargin y hy fun n => ssp_left (ssp_symm (hs n))
    refine Or.inr (Or.inr ⟨1, one_pos, h1, X₀, hX₀, Y₀, hY₀, ?_, ?_, ?_⟩)
    · rw [← hxe, ← hye]
      exact hs
    · rw [holeRay_one]
      exact hxe
    · rw [holeRay_one]
      exact hye

theorem holeRay_mem_coreU (hr : r₀ ≤ 2) {lam : ℝ} (h0 : 0 < lam) (hlr : lam ≤ 1 + (2 - r₀) / 4) (hl2 : lam ≤ 2)
    {X₀ : Ambient} (hX₀ : X₀ ∈ faceModel e) (hX₀r : ‖X₀.2.2‖ ≤ r₀) : holeRay e p lam X₀ ∈ coreU := by
  have hnorm := norm_holeHom_le' (lastSign p) (gapCentre e) hr h0.le hlr hX₀r
  have hst : pathMap p ((holeHom (lastSign p) (gapCentre e) lam X₀).1,
      (holeHom (lastSign p) (gapCentre e) lam X₀).2.2) ∈ stageT :=
    pathMap_mapsTo p ⟨mem_univ _, mem_closedBall_zero_iff.2 hnorm⟩
  have hn2 : ‖(holeRay e p lam X₀).2.2‖ ≤ 2 := mem_closedBall_zero_iff.1 hst.2
  have hl0 := zero_lt_leftEndpoint e
  have hr1 := rightEndpoint_lt_one e
  have hlr' := leftEndpoint_lt_rightEndpoint e
  have hj := gapHalfWidth_pos e
  refine ⟨?_, lt_of_le_of_lt hn2 (by norm_num)⟩
  rw [holeRay_height]
  rcases face_height hX₀ with a | a
  · rw [a]
    have e1 := gapCentre_eq e
    have e2 := gapHalfWidth_eq e
    constructor <;> nlinarith
  · rw [a]
    have e1 := gapCentre_eq e
    have e2 := gapHalfWidth_eq e
    constructor <;> nlinarith

theorem holeModRel_saturated (hr : r₀ ≤ 2)
    (hmargin : ∀ X ∈ closedHole e p, (∀ n : ℕ, SameStagePiece P n X X) →
      ∃ X₀ ∈ faceModel e, ‖X₀.2.2‖ ≤ r₀ ∧ X = lift4 (pathMap p) X₀)
    (hdisk : ∀ X ∈ placedDisk p (θ e p), (X.1, X.2.2) ∈ pathMap p '' stageT →
      X.2.1 = gapCentre e ∨ ∀ y ∈ closedGap e, δ ≤ |X.2.1 - y|) (hδ : 0 < δ)
    (hlr : lam₁ ≤ 1 + (2 - r₀) / 4) (hlδ : (lam₁ - 1) * gapHalfWidth e < δ) {x y : Ambient}
    (h : HoleModRel P θ e p lam₁ x y) (hx : x ∈ closedHole e p ∪ placedDisk p (θ e p)) :
    y ∈ closedHole e p ∪ placedDisk p (θ e p) := by
  have hj := gapHalfWidth_pos e
  rcases h with rfl | ⟨-, hy⟩ | ⟨lam, h0, hl, X₀, hX₀, Y₀, hY₀, hs, rfl, rfl⟩
  · exact hx
  · exact Or.inr hy
  · left
    have hXr := face_norm_le hmargin hX₀ fun n => ssp_left (hs n)
    have hnotD := holeRay_notMem_disk hr hdisk hδ h0 (hl.trans hlr)
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hj.le) hlδ) hX₀ hXr
    have hxB : holeRay e p lam X₀ ∈ closedHole e p := hx.resolve_right hnotD
    have hlam1 : lam ≤ 1 := (holeRay_height_mem_iff p hX₀ h0.le).1 hxB.2
    exact holeRay_mem_closedHole e p hY₀.1 (face_height_mem hY₀) h0.le hlam1

end Model

/-- The quotient of the compact core by a closed equivalence relation of `Ambient`. -/
theorem exists_core_quotient (r : Ambient → Ambient → Prop) (hr : Equivalence r)
    (hcl : IsClosed {q : Ambient × Ambient | r q.1 q.2}) :
    ∃ (Y : Type) (_ : MetricSpace Y) (q : ↥coreK → Y), Continuous q ∧ Function.Surjective q ∧
      ∀ x y : ↥coreK, q x = q y ↔ r x y := by
  have hK : CompactSpace ↥coreK := isCompact_iff_compactSpace.1 isCompact_coreK
  obtain ⟨Y, hY, q, -, hq, hsurj, hfib⟩ := Poincare4D.CompactQuotient.compactQuotient_holds.1
    (fun x y : ↥coreK => r x y) ⟨fun x => hr.refl _, fun h => hr.symm h, fun h1 h2 => hr.trans h1 h2⟩
    (hcl.preimage (continuous_subtype_val.prodMap continuous_subtype_val))
  exact ⟨Y, hY, q, hq, hsurj, hfib⟩

/-- **The cone over the faces of a hole and the two comparison decompositions.** -/
theorem idealHoleCone_holds : idealHoleConeTarget := by
  refine ⟨fun s => ⟨norm_lonW s, continuous_lonW s⟩, ?_⟩
  intro P hP hne ρ ε κ W θ hρ hF e p hp
  have hpne : p ≠ [] := fun h => hne e (h ▸ hp)
  obtain ⟨-, -, -, -, -, -, -, hedge, -⟩ := hF.2.1 e p hp
  obtain ⟨r₀, hr₀, -, hmargin⟩ := exists_face_margin hP hp
  obtain ⟨δ, hδ, hdisk⟩ := disk_in_tube hne hF hp
  have hj := gapHalfWidth_pos e
  have hCe := holeCRel_equivalence hP hne hρ hF hp
  have hCc := isClosed_holeCRel hP hne hρ hF hp
  refine ⟨placedEdge_eq hpne hedge, ?_, ⟨r₀, hr₀, hmargin⟩, ⟨hCe, hCc, ?_, ?_⟩, ?_, ?_⟩
  · intro X₀ hw hh
    exact ⟨fun lam h0 h1 => holeRay_mem_closedHole e p hw hh h0 h1, holeRay_one e p X₀⟩
  · rintro x y (rfl | ⟨hx, hy⟩ | ⟨hx, hs⟩) hxy
    · exact absurd rfl hxy
    · exact ⟨placedDisk_subset_coreU hne hρ hF hp hx, placedDisk_subset_coreU hne hρ hF hp hy⟩
    · exact ⟨closedHole_subset_coreU e p hx, closedHole_subset_coreU e p (closedHole_saturated hP hs hp hx)⟩
  · intro Q _ f hf X₂ _ α₂ hα₂ x y hxy
    rcases hxy with h | ⟨hx, hy⟩ | ⟨-, hs⟩
    · rw [Subtype.ext h]
    · exact (hα₂.2.2 _ _).2 (Or.inr ⟨e, p, hp, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩)
    · have hxy' : restrictPiece f coreK x = restrictPiece f coreK y :=
        Subtype.ext ((hf.2.2.2 x y).2 (Or.inr hs))
      rw [hxy']
  · refine ⟨min (min (1 + (2 - r₀) / 4) (1 + δ / gapHalfWidth e)) 2, ?_, ?_⟩
    · have h1 : 0 < δ / gapHalfWidth e := div_pos hδ hj
      exact lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
    · intro lam₁ h1 hlt
      have hlr : lam₁ ≤ 1 + (2 - r₀) / 4 := (hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
      have hlδ' : lam₁ < 1 + δ / gapHalfWidth e := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hlδ : (lam₁ - 1) * gapHalfWidth e < δ := by
        have h2 : lam₁ - 1 < δ / gapHalfWidth e := by linarith
        calc (lam₁ - 1) * gapHalfWidth e < δ / gapHalfWidth e * gapHalfWidth e :=
              mul_lt_mul_of_pos_right h2 hj
          _ = δ := div_mul_cancel₀ δ hj.ne'
      have hl2 : lam₁ ≤ 2 := (hlt.trans_le (min_le_right _ _)).le
      have hMe := holeModRel_equivalence (θ := θ) (lam₁ := lam₁) hP hr₀.le hmargin hdisk hδ hlr hlδ
      have hMc := isClosed_holeModRel (lam₁ := lam₁) hP hne hρ hF hp hr₀.le hmargin hlr
      refine ⟨hMe, hMc, fun x y h => holeCRel_subset_mod hP hp hmargin h1.le h, ?_,
        fun x y h hx => holeModRel_saturated hr₀.le hmargin hdisk hδ hlr hlδ h hx, ?_,
        exists_core_quotient _ hMe hMc⟩
      · rintro x y (rfl | ⟨hx, hy⟩ | ⟨lam, h0, hl, X₀, hX₀, Y₀, hY₀, hs, rfl, rfl⟩) hxy
        · exact absurd rfl hxy
        · exact ⟨placedDisk_subset_coreU hne hρ hF hp hx, placedDisk_subset_coreU hne hρ hF hp hy⟩
        · exact ⟨holeRay_mem_coreU hr₀.le h0 (hl.trans hlr) (hl.trans hl2) hX₀
              (face_norm_le hmargin hX₀ fun n => ssp_left (hs n)),
            holeRay_mem_coreU hr₀.le h0 (hl.trans hlr) (hl.trans hl2) hY₀
              (face_norm_le hmargin hY₀ fun n => ssp_left (ssp_symm (hs n)))⟩
      · intro lam lam' h0 hl h0' hl' X₀ hX₀ Y₀ hY₀ hsX hsY heq
        exact holeRay_inj e p hr₀.le hlr h0 hl h0' hl' hX₀ hY₀ (face_norm_le hmargin hX₀ hsX)
          (face_norm_le hmargin hY₀ hsY) heq
  · exact exists_core_quotient _ hCe hCc

end Poincare4D.IdealDesign
