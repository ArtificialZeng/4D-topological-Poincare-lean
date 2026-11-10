import IdealDiskHeightsTarget
import IdealHatchPieces
import DigitPieceMargin

/-!
# Ideal design P4b: the heights of one disk of a path design (proof)

`idealDiskHeights_holds : idealDiskHeightsTarget`.

* **Labels** (`Lab`): a hatch and a chain of links `(digit, full relative path, angle)`, the newest first. The
  word of a label is `e ++ digits`, its piece is the `hatchHomeo`-image of the hatch disk of its path at its angle
  (`pieceK`; empty for labels whose angle is not reached). The children for the digit `d` are the links
  `(d, path ++ r', γ)` with `path ++ r'` a path of the design over `digits ++ [d]`, `r' ≠ []` and `γ` reached from
  the label's angle in `|r'|` steps (`subSet`, finite).
* **The piece system** (`diskSystem`): pieces are compact; a child piece lies in the interior of its parent
  (`hatchDisk_nest`); two children are disjoint, by different angles of one path or by (anti) and the sibling clause
  of `idealHatchPieces_holds`.
* **The engine**: `digitPieceMargin_holds` with margin depth `1`, from the base stage of the prototype
  `exists_rotated_subinduction` (two root pieces, the hatches, at the exit levels `gapCentre e ∓ W`).
* **The exact trace** (`exact_trace`): by induction on the word, a hatch point in the tube of `r ∈ R w` with height
  on the word `w` lies in a realized piece with path `r` and digits `w`. The step is the engine's exactness.
* **Clearance**: the union of the realized pieces with digits `w` is compact and the limit height avoids each closed
  gap of word length `≤ |e| + |w| + 1` on it.
* **Injectivity**: two limit points in one realized piece of depth `j` are `(7/8192)^j / 16` close.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real Topology
open Poincare4D.BingShrinking (IsFlatTwoCell)
open Poincare4D.BingShrinking.Whitehead (spanMap hatchHomeo boxHeight spanHatchLow spanHatchHigh truncEdge
  truncDisk heightLift spanDomain spanOpenBox continuous_boxHeight boxHeight_of_hatchLow boxHeight_of_hatchHigh
  boxHeight_of_truncEdge boxHeight_clasp_lt injOn_heightLift_iff isFlatTwoCell_heightLift_truncDisk
  truncDisk_inter_preimage spanMap_truncEdge_not_mem_openTube disjoint_truncInner_truncEdge
  spanHatchLow_subset_truncInner spanHatchHigh_subset_truncInner truncInner spanClosedTube hatchHomeoA hatchHomeoB
  paramPiece paramPiece_disjoint pieceSet pieceCenter hatchAngle dist_hatchHomeo_le pi_gt')
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth gapHalfWidth_pos
  gapCentre_sub gapCentre_add exists_symmetric_cantor_exits exists_ball_avoiding_gaps)
open DS045CantorGapIntervals (closedGap leftEndpoint rightEndpoint leftEndpoint_lt_rightEndpoint)
open Poincare4D.DigitPieceHeights (OnSide side DigitPieceSystem StageInvM digitPieceMargin_holds)

/-! ### Words and relative designs -/

theorem OnWord.init {e w : List Bool} {d : Bool} {t : ℝ} (h : OnWord e (w ++ [d]) t) : OnWord e w t :=
  fun u d' hu => h u d' (hu.trans (List.prefix_append w [d]))

theorem OnWord.last {e w : List Bool} {d : Bool} {t : ℝ} (h : OnWord e (w ++ [d]) t) : OnSide (e ++ w) d t :=
  h w d (List.prefix_refl _)

/-- A path over a word of length `j` has at least `j` steps. -/
theorem IsRelDesign.length_le {R : List Bool → Set (List Step)} (hR : IsRelDesign R) :
    ∀ (w : List Bool), ∀ r ∈ R w, w.length ≤ r.length := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro r _; exact Nat.zero_le _
  | append_singleton w d ih =>
    intro r hr
    obtain ⟨q, hq, r', hr', rfl⟩ := hR.ext w d r hr
    have h1 := ih q hq
    have h2 : 0 < r'.length := List.length_pos_of_ne_nil hr'
    rw [List.length_append, List.length_append, List.length_singleton]
    omega

/-- Non-vacuity: one unary tower is a relative design. -/
theorem isRelDesign_unary : IsRelDesign (fun w => {List.replicate w.length (⟨1, 0, false⟩ : Step)}) where
  nil := rfl
  finite := fun w => finite_singleton _
  ext := by
    intro w d r hr
    rw [mem_singleton_iff] at hr
    refine ⟨List.replicate w.length ⟨1, 0, false⟩, rfl, [⟨1, 0, false⟩], by simp, ?_⟩
    rw [hr, List.length_append, List.length_singleton, List.replicate_succ']
  anti := by
    intro w r hr r' hr' hne
    rw [mem_singleton_iff] at hr hr'
    exact absurd (hr.trans hr'.symm) hne

theorem coreTube_append_subset (s : Bool) (q r : List Step) : coreTube s (q ++ r) ⊆ coreTube s q := by
  unfold coreTube
  exact image_mono (image_mono (image_mono (pathMap_image_append q r)))

/-! ### The three inline clauses of the hatch pieces -/

theorem hatchDisk_disjoint_angles (s h : Bool) (r : List Step) {β β' : ℝ}
    (hβ : β ∈ anglesFrom r.length (hatchGood h)) (hβ' : β' ∈ anglesFrom r.length (hatchGood h)) (hne : β ≠ β') :
    Disjoint (hatchDisk s h r β) (hatchDisk s h r β') :=
  (idealHatchPieces_holds s h).2.2.2.2.2.1 r β hβ β' hβ' hne

theorem hatchDisk_disjoint_siblings (s h : Bool) (q : List Step) (st st' : Step) (r r' : List Step) (γ γ' : ℝ)
    (hn : st.n = st'.n) (hk : (st.k : ℕ) ≠ (st'.k : ℕ)) :
    Disjoint (hatchDisk s h (q ++ st :: r) γ) (hatchDisk s h (q ++ st' :: r') γ') :=
  (idealHatchPieces_holds s h).2.2.2.2.2.2.1 q st st' r r' γ γ' hn hk

theorem hatchDisk_nest (s h : Bool) (q : List Step) {r : List Step} (hr : r ≠ []) {β : ℝ}
    (hβ : β ∈ anglesFrom q.length (hatchGood h)) {γ : ℝ} (hγ : γ ∈ anglesFrom r.length β) :
    hatchDisk s h (q ++ r) γ ⊆ hatchOpenDisk s h q β :=
  (idealHatchPieces_holds s h).2.2.2.2.2.2.2.1 q r hr β hβ γ hγ

/-- A hatch coordinate in a disk of `q ++ r'` lies in a disk of `q`, and the angle splits. -/
theorem hatchDisk_split (s h : Bool) (q : List Step) {r' : List Step} (hr' : r' ≠ []) {z : ℂ} {γ : ℝ}
    (hγ : γ ∈ anglesFrom (q ++ r').length (hatchGood h)) (hz : z ∈ hatchDisk s h (q ++ r') γ) :
    ∃ β ∈ anglesFrom q.length (hatchGood h), γ ∈ anglesFrom r'.length β ∧ z ∈ hatchDisk s h q β := by
  rw [List.length_append, anglesFrom_add] at hγ
  obtain ⟨β, hβ, hγβ⟩ := mem_iUnion₂.1 hγ
  refine ⟨β, hβ, hγβ, ?_⟩
  obtain ⟨c, hc, hco⟩ := hatchDisk_round s h q hβ
  have hin := hatchDisk_nest s h q hr' hβ hγβ hz
  rw [hco] at hin
  rw [hc]
  exact ball_subset_closedBall hin

/-! ### Labels -/

/-- One link of a label: the digit, the full relative path and the angle of a piece. -/
abbrev Entry : Type := Bool × List Step × ℝ

/-- A label: the hatch and the chain of links, the newest first. -/
structure Lab where
  hatch : Bool
  chain : List Entry

instance : DecidableEq Lab := Classical.decEq _

/-- The digits of a chain, the oldest first. -/
def cDigits (c : List Entry) : List Bool := (c.map fun x => x.1).reverse

/-- The path of a chain: that of its newest link. -/
def cPath (c : List Entry) : List Step := (c.head?.map fun x => x.2.1).getD []

/-- The angle of a chain on the hatch `h`: that of its newest link, or the hatch angle. -/
def cAngle (h : Bool) (c : List Entry) : ℝ := (c.head?.map fun x => x.2.2).getD (hatchGood h)

theorem cDigits_cons (x : Entry) (c : List Entry) : cDigits (x :: c) = cDigits c ++ [x.1] := by
  simp [cDigits]

/-- A label is valid when its angle is reached from the hatch angle along its path. -/
def Valid (ℓ : Lab) : Prop := cAngle ℓ.hatch ℓ.chain ∈ anglesFrom (cPath ℓ.chain).length (hatchGood ℓ.hatch)

theorem valid_root (h : Bool) : Valid ⟨h, []⟩ := by
  show hatchGood h ∈ anglesFrom 0 (hatchGood h)
  rw [anglesFrom_zero]
  exact mem_singleton _

/-! ### Pieces -/

/-- The piece of a label on its hatch, in the capsule plane (empty when the label is not valid). -/
def pieceK (s : Bool) (ℓ : Lab) : Set (ℝ × ℝ) :=
  {x | Valid ℓ ∧ x ∈ hatchHomeo ℓ.hatch '' hatchDisk s ℓ.hatch (cPath ℓ.chain) (cAngle ℓ.hatch ℓ.chain)}

theorem pieceK_of_valid (s : Bool) {ℓ : Lab} (hv : Valid ℓ) :
    pieceK s ℓ = hatchHomeo ℓ.hatch '' hatchDisk s ℓ.hatch (cPath ℓ.chain) (cAngle ℓ.hatch ℓ.chain) := by
  ext x
  exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩

theorem pieceK_of_not_valid (s : Bool) {ℓ : Lab} (hv : ¬ Valid ℓ) : pieceK s ℓ = ∅ := by
  ext x
  exact ⟨fun h => hv h.1, fun h => h.elim⟩

/-- A valid piece is the image of a round closed disk; its interior is the image of the open disk. -/
theorem pieceK_round (s : Bool) {ℓ : Lab} (hv : Valid ℓ) : ∃ c : ℂ,
    pieceK s ℓ = hatchHomeo ℓ.hatch '' closedBall c (2 * pathScale (cPath ℓ.chain)) ∧
    interior (pieceK s ℓ) = hatchHomeo ℓ.hatch '' ball c (2 * pathScale (cPath ℓ.chain)) ∧
    hatchOpenDisk s ℓ.hatch (cPath ℓ.chain) (cAngle ℓ.hatch ℓ.chain) =
      ball c (2 * pathScale (cPath ℓ.chain)) := by
  obtain ⟨c, hc, hco⟩ := hatchDisk_round s ℓ.hatch (cPath ℓ.chain) hv
  refine ⟨c, ?_, ?_, hco⟩
  · rw [pieceK_of_valid s hv, hc]
  · rw [pieceK_of_valid s hv, hc, ← (hatchHomeo ℓ.hatch).image_interior,
      interior_closedBall _ (ne_of_gt (mul_pos two_pos (pathScale_bounds (cPath ℓ.chain)).1))]

theorem isCompact_pieceK (s : Bool) (ℓ : Lab) : IsCompact (pieceK s ℓ) := by
  by_cases hv : Valid ℓ
  · obtain ⟨c, hc, -, -⟩ := pieceK_round s hv
    rw [hc]
    exact (isCompact_closedBall c _).image (hatchHomeo ℓ.hatch).continuous
  · rw [pieceK_of_not_valid s hv]
    exact isCompact_empty

theorem pieceK_root (s h : Bool) : pieceK s ⟨h, []⟩ = hatchHomeo h '' closedBall (0 : ℂ) 2 := by
  rw [pieceK_of_valid s (valid_root h)]
  show hatchHomeo h '' hatchDisk s h [] (hatchGood h) = _
  rw [hatchDisk_nil]

/-- Two points of one valid piece are close. -/
theorem dist_le_of_mem_pieceK (s : Bool) {ℓ : Lab} (hv : Valid ℓ) {x x' : ℝ × ℝ} (hx : x ∈ pieceK s ℓ)
    (hx' : x' ∈ pieceK s ℓ) : dist x x' ≤ pathScale (cPath ℓ.chain) / 16 := by
  obtain ⟨c, hc, -, -⟩ := pieceK_round s hv
  rw [hc] at hx hx'
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨z', hz', rfl⟩ := hx'
  have h1 := dist_hatchHomeo_le ℓ.hatch z z'
  have h2 : dist z z' ≤ 2 * pathScale (cPath ℓ.chain) + 2 * pathScale (cPath ℓ.chain) :=
    (dist_triangle_right z z' c).trans (add_le_add (mem_closedBall.1 hz) (mem_closedBall.1 hz'))
  linarith

/-! ### Children -/

/-- The children of a label for the digit `d`. -/
def subSet (R : List Bool → Set (List Step)) (ℓ : Lab) (d : Bool) : Set Lab :=
  {ℓ' | Valid ℓ ∧ ∃ (r' : List Step) (γ : ℝ), cPath ℓ.chain ++ r' ∈ R (cDigits ℓ.chain ++ [d]) ∧ r' ≠ [] ∧
    γ ∈ anglesFrom r'.length (cAngle ℓ.hatch ℓ.chain) ∧
    ℓ' = ⟨ℓ.hatch, (d, cPath ℓ.chain ++ r', γ) :: ℓ.chain⟩}

theorem subSet_finite {R : List Bool → Set (List Step)} (hR : IsRelDesign R) (ℓ : Lab) (d : Bool) :
    (subSet R ℓ d).Finite := by
  have hA : {r' : List Step | cPath ℓ.chain ++ r' ∈ R (cDigits ℓ.chain ++ [d])}.Finite :=
    (hR.finite (cDigits ℓ.chain ++ [d])).preimage (List.append_right_injective (cPath ℓ.chain)).injOn
  refine (hA.biUnion fun r' _ => (anglesFrom_finite r'.length (cAngle ℓ.hatch ℓ.chain)).image
    (fun γ => (⟨ℓ.hatch, (d, cPath ℓ.chain ++ r', γ) :: ℓ.chain⟩ : Lab))).subset ?_
  rintro ℓ' ⟨-, r', γ, hr, -, hγ, rfl⟩
  exact mem_biUnion hr ⟨γ, hγ, rfl⟩

theorem valid_of_sub {R : List Bool → Set (List Step)} {ℓ ℓ' : Lab} {d : Bool} (h : ℓ' ∈ subSet R ℓ d) :
    Valid ℓ' := by
  obtain ⟨hv, r', γ, -, -, hγ, rfl⟩ := h
  show γ ∈ anglesFrom (cPath ℓ.chain ++ r').length (hatchGood ℓ.hatch)
  rw [List.length_append, anglesFrom_add]
  exact mem_biUnion hv hγ

theorem pieceK_sub_nest (s : Bool) {R : List Bool → Set (List Step)} {ℓ ℓ' : Lab} {d : Bool}
    (h : ℓ' ∈ subSet R ℓ d) : pieceK s ℓ' ⊆ interior (pieceK s ℓ) := by
  have hv' := valid_of_sub h
  obtain ⟨hv, r', γ, -, hr', hγ, rfl⟩ := h
  obtain ⟨c, -, hint, hopen⟩ := pieceK_round s hv
  rw [hint, pieceK_of_valid s hv', ← hopen]
  exact image_mono (hatchDisk_nest s ℓ.hatch (cPath ℓ.chain) hr' hv hγ)

theorem pieceK_sub_disjoint (s : Bool) {R : List Bool → Set (List Step)} (hR : IsRelDesign R) {ℓ ℓ' ℓ'' : Lab}
    {d : Bool} (h' : ℓ' ∈ subSet R ℓ d) (h'' : ℓ'' ∈ subSet R ℓ d) (hne : ℓ' ≠ ℓ'') :
    Disjoint (pieceK s ℓ') (pieceK s ℓ'') := by
  have hv' := valid_of_sub h'
  have hv'' := valid_of_sub h''
  obtain ⟨hv, r', γ', hR', -, hγ', rfl⟩ := h'
  obtain ⟨-, r'', γ'', hR'', -, hγ'', rfl⟩ := h''
  rw [pieceK_of_valid s hv', pieceK_of_valid s hv'']
  refine (Set.disjoint_image_iff (hatchHomeo ℓ.hatch).injective).2 ?_
  show Disjoint (hatchDisk s ℓ.hatch (cPath ℓ.chain ++ r') γ') (hatchDisk s ℓ.hatch (cPath ℓ.chain ++ r'') γ'')
  by_cases hr : r' = r''
  · subst hr
    have hγne : γ' ≠ γ'' := fun e => hne (by rw [e])
    exact hatchDisk_disjoint_angles s ℓ.hatch _ hv' hv'' hγne
  · have hne' : cPath ℓ.chain ++ r' ≠ cPath ℓ.chain ++ r'' := fun e => hr (List.append_cancel_left e)
    obtain ⟨q, st, st', t, t', e1, e2, hn, hk⟩ := hR.anti _ _ hR' _ hR'' hne'
    rw [e1, e2]
    exact hatchDisk_disjoint_siblings s ℓ.hatch q st st' t t' γ' γ'' hn hk

/-- **The piece system of the hatches of one disk.** -/
def diskSystem (e : List Bool) (s : Bool) {R : List Bool → Set (List Step)} (hR : IsRelDesign R) :
    DigitPieceSystem (ℝ × ℝ) Lab where
  K := pieceK s
  word ℓ := e ++ cDigits ℓ.chain
  sub ℓ d := (subSet_finite hR ℓ d).toFinset
  par ℓ := ⟨ℓ.hatch, ℓ.chain.tail⟩
  isCompact := isCompact_pieceK s
  sub_par := by
    intro ℓ d ℓ' h
    obtain ⟨-, r', γ, -, -, -, rfl⟩ := (Set.Finite.mem_toFinset _).1 h
    rfl
  sub_word := by
    intro ℓ d ℓ' h
    obtain ⟨-, r', γ, -, -, -, rfl⟩ := (Set.Finite.mem_toFinset _).1 h
    show e ++ cDigits ((d, cPath ℓ.chain ++ r', γ) :: ℓ.chain) = e ++ cDigits ℓ.chain ++ [d]
    rw [cDigits_cons, List.append_assoc]
  sub_nest := fun ℓ d ℓ' h => pieceK_sub_nest s ((Set.Finite.mem_toFinset _).1 h)
  sub_disjoint := fun ℓ d ℓ' h' ℓ'' h'' hne =>
    pieceK_sub_disjoint s hR ((Set.Finite.mem_toFinset _).1 h') ((Set.Finite.mem_toFinset _).1 h'') hne

/-! ### The exact trace -/

/-- **The exact trace.** A hatch point in the tube of `r ∈ R w` whose height is on the word `w` lies in a realized
piece with path `r` and digits `w`. -/
theorem exact_trace {e : List Bool} {s : Bool} {R : List Bool → Set (List Step)} (hR : IsRelDesign R)
    {sq : ℕ → Finset Lab} {θ : ℝ × ℝ → ℝ} (h0 : ∀ h : Bool, (⟨h, []⟩ : Lab) ∈ sq 0)
    (hexact : ∀ j, ∀ ℓ ∈ sq j, ∀ (d : Bool), ∀ ℓ' ∈ (diskSystem e s hR).sub ℓ d,
      ∀ p ∈ (diskSystem e s hR).K ℓ', OnSide ((diskSystem e s hR).word ℓ) d (θ p) → ℓ' ∈ sq (j + 1)) :
    ∀ (w : List Bool), ∀ r ∈ R w, ∀ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 → spanMap (hatchHomeo h z) ∈ coreTube s r →
      OnWord e w (θ (hatchHomeo h z)) →
      ∃ c : List Entry, (⟨h, c⟩ : Lab) ∈ sq w.length ∧ cPath c = r ∧ cDigits c = w ∧ Valid ⟨h, c⟩ ∧
        z ∈ hatchDisk s h r (cAngle h c) ∧ hatchHomeo h z ∈ pieceK s ⟨h, c⟩ := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro r hr h z hz _ _
    rw [hR.nil, mem_singleton_iff] at hr
    subst hr
    have hz0 : z ∈ hatchDisk s h [] (hatchGood h) := by
      rw [hatchDisk_nil]
      exact mem_closedBall_zero_iff.2 hz
    exact ⟨[], h0 h, rfl, rfl, valid_root h, hz0, valid_root h, z, hz0, rfl⟩
  | append_singleton w d ih =>
    intro r hr h z hz hcore hon
    obtain ⟨q, hq, r', hr', rfl⟩ := hR.ext w d r hr
    have hcore' : spanMap (hatchHomeo h z) ∈ coreTube s q := coreTube_append_subset s q r' hcore
    obtain ⟨c, hc, rfl, rfl, hcv, hzc, -⟩ := ih q hq h z hz hcore' hon.init
    obtain ⟨γ, hγ, hzγ⟩ := (hatch_trace s h (cPath c ++ r') hz).1 hcore
    obtain ⟨β, hβ, hγβ, hzβ⟩ := hatchDisk_split s h (cPath c) hr' hγ hzγ
    have hβc : β = cAngle h c := by
      by_contra hne
      exact Set.disjoint_left.1 (hatchDisk_disjoint_angles s h (cPath c) hβ hcv hne) hzβ hzc
    subst hβc
    have hsub : (⟨h, (d, cPath c ++ r', γ) :: c⟩ : Lab) ∈ subSet R ⟨h, c⟩ d :=
      ⟨hcv, r', γ, hr, hr', hγβ, rfl⟩
    have hv' : Valid ⟨h, (d, cPath c ++ r', γ) :: c⟩ := valid_of_sub hsub
    have hK : hatchHomeo h z ∈ pieceK s ⟨h, (d, cPath c ++ r', γ) :: c⟩ := ⟨hv', z, hzγ, rfl⟩
    have hmem : (⟨h, (d, cPath c ++ r', γ) :: c⟩ : Lab) ∈ sq ((cDigits c).length + 1) :=
      hexact _ ⟨h, c⟩ hc d _ ((Set.Finite.mem_toFinset _).2 hsub) _ hK hon.last
    refine ⟨(d, cPath c ++ r', γ) :: c, ?_, rfl, cDigits_cons _ _, hv', hzγ, hK⟩
    rw [List.length_append, List.length_singleton]
    exact hmem

/-! ### The base stage -/

theorem disjoint_hatches : Disjoint (spanHatchLow 2) (spanHatchHigh 2) := by
  have h := paramPiece_disjoint (i := (false, [])) (j := (true, [])) rfl (by simp)
  have e1 : ∀ a : ℝ, pieceSet a [] = closedBall (0 : ℂ) 2 := fun a => by simp [pieceSet, pieceCenter]
  have hA : paramPiece (false, []) = spanHatchLow 2 := by
    show hatchHomeoA '' pieceSet (hatchAngle false) [] = _
    rw [e1]; rfl
  have hB : paramPiece (true, []) = spanHatchHigh 2 := by
    show hatchHomeoB '' pieceSet (hatchAngle true) [] = _
    rw [e1]; rfl
  rwa [hA, hB] at h

theorem pieceK_root_low (s : Bool) : pieceK s ⟨false, []⟩ = spanHatchLow 2 := pieceK_root s false

theorem pieceK_root_high (s : Bool) : pieceK s ⟨true, []⟩ = spanHatchHigh 2 := pieceK_root s true

/-- **The heights of one disk of a path design** (frozen `idealDiskHeightsTarget`). -/
theorem idealDiskHeights_holds : idealDiskHeightsTarget := by
  intro e s R hR ε κ hε hκ
  have hπ := pi_gt'
  -- the exits
  obtain ⟨η, hη, hηε, -, hexL, hexR⟩ := exists_symmetric_cantor_exits e ε hε
  set L := gapCentre e with hLdef
  set w := gapHalfWidth e with hwdef
  set W := w + η with hWdef
  have hw0 : 0 < w := gapHalfWidth_pos e
  have hW0 : 0 < W := by linarith
  have hlr := leftEndpoint_lt_rightEndpoint e
  have hLlo : L - W = leftEndpoint e - η := by rw [hLdef, hWdef, ← gapCentre_sub]; ring
  have hLhi : L + W = rightEndpoint e + η := by rw [hLdef, hWdef, ← gapCentre_add]; ring
  rw [← hLlo] at hexL
  rw [← hLhi] at hexR
  -- gap-free radii of the two exits, one level below the word
  obtain ⟨δA, hδA, hδAf⟩ := exists_ball_avoiding_gaps hexL (e.length + 2)
  obtain ⟨δB, hδB, hδBf⟩ := exists_ball_avoiding_gaps hexR (e.length + 2)
  -- the clasp margin of the base height
  set f : ℝ → ℝ := fun r => boxHeight W (r + 2 * π, 0) - boxHeight W (r, 0) with hfdef
  have hfc : Continuous f := ((continuous_boxHeight W).comp ((continuous_id.add continuous_const).prodMk
    continuous_const)).sub ((continuous_boxHeight W).comp (continuous_id.prodMk continuous_const))
  obtain ⟨r₀, hr₀, hmin⟩ := (isCompact_Icc (a := (-(1 / 8) : ℝ)) (b := 1 / 8)).exists_isMinOn
    ⟨0, by norm_num, by norm_num⟩ hfc.continuousOn
  set g := f r₀ with hgdef
  have hg : 0 < g := by
    have := boxHeight_clasp_lt hW0 hr₀
    simp only [hgdef, hfdef]; linarith
  -- the initial step size
  set ε₀ := min (W / 4) (min (δA / 4) (min (δB / 4) (min (g / 8) (min (η / 4) (κ / 2))))) with hε₀def
  have hε₀ : 0 < ε₀ := by
    simp only [hε₀def]
    refine lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith)
      (lt_min (by linarith) (by linarith)))))
  have hε₀W : ε₀ ≤ W / 4 := min_le_left _ _
  have hε₀A : ε₀ ≤ δA / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀B : ε₀ ≤ δB / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀g : ε₀ ≤ g / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε₀η : ε₀ ≤ η / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hε₀κ : ε₀ ≤ κ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  -- the base stage
  set θ₀ : ℝ × ℝ → ℝ := fun p => L + boxHeight W p with hθ₀def
  set S := diskSystem e s hR with hSdef
  set s₀ : Finset Lab := {⟨false, []⟩, ⟨true, []⟩} with hs₀def
  set b₀ : Lab → ℝ := fun ℓ => if ℓ.hatch then L + W else L - W with hb₀def
  have hs₀ : ∀ ℓ : Lab, ℓ ∈ s₀ ↔ ℓ = ⟨false, []⟩ ∨ ℓ = ⟨true, []⟩ := fun ℓ => by
    rw [hs₀def, Finset.mem_insert, Finset.mem_singleton]
  have hKlow : S.K ⟨false, []⟩ = spanHatchLow 2 := pieceK_root_low s
  have hKhigh : S.K ⟨true, []⟩ = spanHatchHigh 2 := pieceK_root_high s
  have hb₀low : b₀ ⟨false, []⟩ = L - W := rfl
  have hb₀high : b₀ ⟨true, []⟩ = L + W := rfl
  have hwordroot : ∀ h : Bool, (S.word ⟨h, []⟩).length = e.length := fun h => by
    show (e ++ cDigits []).length = e.length
    simp [cDigits]
  have h₀ : StageInvM 1 S s₀ θ₀ b₀ ε₀ := by
    refine ⟨continuous_const.add (continuous_boxHeight W), ?_, ?_, hε₀, ?_, ?_, ?_⟩
    · intro ℓ hℓ p hp
      rcases (hs₀ ℓ).1 hℓ with rfl | rfl
      · rw [hKlow] at hp
        rw [hb₀low]
        show L + boxHeight W p = L - W
        rw [boxHeight_of_hatchLow W le_rfl hp]; ring
      · rw [hKhigh] at hp
        rw [hb₀high]
        show L + boxHeight W p = L + W
        rw [boxHeight_of_hatchHigh W le_rfl hp]
    · intro ℓ hℓ
      rcases (hs₀ ℓ).1 hℓ with rfl | rfl
      · rw [hb₀low]; exact hexL
      · rw [hb₀high]; exact hexR
    · intro ℓ hℓ ℓ' hℓ' hne
      rcases (hs₀ ℓ).1 hℓ with rfl | rfl <;> rcases (hs₀ ℓ').1 hℓ' with rfl | rfl
      · exact absurd rfl hne
      · rw [hb₀low, hb₀high, show L - W - (L + W) = -(2 * W) by ring, abs_neg, abs_of_pos (by linarith)]
        linarith
      · rw [hb₀low, hb₀high, show L + W - (L - W) = 2 * W by ring, abs_of_pos (by linarith)]
        linarith
      · exact absurd rfl hne
    · intro ℓ hℓ y hy v hv
      rcases (hs₀ ℓ).1 hℓ with rfl | rfl
      · rw [hb₀low] at hy
        rw [hwordroot] at hv
        exact hδAf y (lt_of_lt_of_le hy (by linarith)) v (by omega)
      · rw [hb₀high] at hy
        rw [hwordroot] at hv
        exact hδBf y (lt_of_lt_of_le hy (by linarith)) v (by omega)
    · intro ℓ hℓ ℓ' hℓ' hne
      rcases (hs₀ ℓ).1 hℓ with rfl | rfl <;> rcases (hs₀ ℓ').1 hℓ' with rfl | rfl
      · exact absurd rfl hne
      · rw [hKlow, hKhigh]; exact disjoint_hatches
      · rw [hKlow, hKhigh]; exact disjoint_hatches.symm
      · exact absurd rfl hne
  -- the stages and the limit
  obtain ⟨sq, θq, bq, εq, θl, hs0, hθ0, hb0, hε0, -, -, -, -, -, -, hθlc, -, hθlb, hθloff, hpiece, -, hexact,
    hinj⟩ := digitPieceMargin_holds 1 S s₀ θ₀ b₀ ε₀ h₀
  have hθlθ₀ : ∀ p, |θl p - θ₀ p| ≤ 2 * ε₀ := fun p => by
    have := hθlb 0 p
    rwa [hθ0, hε0] at this
  have hroot : ∀ h : Bool, (⟨h, []⟩ : Lab) ∈ sq 0 := fun h => by
    rw [hs0]
    cases h
    · exact (hs₀ _).2 (Or.inl rfl)
    · exact (hs₀ _).2 (Or.inr rfl)
  -- off the hatch interiors nothing changes
  have hlim_off : ∀ p, p ∉ interior (spanHatchLow 2) → p ∉ interior (spanHatchHigh 2) → θl p = θ₀ p := by
    intro p hpA hpB
    have h1 : θl p = θq 0 p := hθloff 0 p (fun ℓ hℓ => by
      rw [hs0] at hℓ
      rcases (hs₀ ℓ).1 hℓ with rfl | rfl
      · rw [hKlow]; exact hpA
      · rw [hKhigh]; exact hpB)
    rwa [hθ0] at h1
  -- clasp separation
  have hsep : ∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), θl (r, 0) ≠ θl (r + 2 * π, 0) := by
    intro r hr heq
    have hfr : g ≤ f r := hmin hr
    have e1 := abs_le.1 (hθlθ₀ (r, 0))
    have e2 := abs_le.1 (hθlθ₀ (r + 2 * π, 0))
    simp only [hθ₀def, hfdef] at e1 e2 hfr
    linarith
  -- the exact trace
  have htrace := exact_trace (θ := θl) hR hroot hexact
  refine ⟨W, θl, by linarith, by linarith, hexL, hexR, hθlc, fun p => (hθlθ₀ p).trans (by linarith), hlim_off,
    ?_, hsep, (injOn_heightLift_iff θl).2 hsep, isFlatTwoCell_heightLift_truncDisk (by norm_num) le_rfl hθlc hsep,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- the boundary longitude keeps level `L`
    intro p hp
    have hnot : ∀ (S' : Set (ℝ × ℝ)), S' ⊆ truncInner 2 → p ∉ interior S' := fun S' hS' hpi =>
      Set.disjoint_left.1 (disjoint_truncInner_truncEdge 2) (hS' (interior_subset hpi)) hp
    rw [hlim_off p (hnot _ (spanHatchLow_subset_truncInner le_rfl)) (hnot _ (spanHatchHigh_subset_truncInner le_rfl))]
    show L + boxHeight W p = L
    rw [boxHeight_of_truncEdge W (by norm_num) le_rfl hp, add_zero]
  · -- the open box
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨hpt, hlev⟩
    have hpT : spanMap p ∈ spanClosedTube 2 := by
      obtain ⟨y, ⟨-, hy⟩, hyx⟩ := hpt
      exact ⟨y, ⟨mem_univ _, ball_subset_closedBall hy⟩, hyx⟩
    have hmem : p ∈ truncDisk 2 ∩ spanMap ⁻¹' spanClosedTube 2 := ⟨hp, hpT⟩
    rw [truncDisk_inter_preimage (by norm_num) le_rfl] at hmem
    have hlev' : θl p ∈ Ioo (L - w) (L + w) := hlev
    rcases hmem with (hE | hA) | hB
    · exact spanMap_truncEdge_not_mem_openTube hE hpt
    · have e1 := abs_le.1 (hθlθ₀ p)
      have hb := boxHeight_of_hatchLow W le_rfl hA
      simp only [hθ₀def, hb] at e1
      have := hlev'.1
      linarith
    · have e1 := abs_le.1 (hθlθ₀ p)
      have hb := boxHeight_of_hatchHigh W le_rfl hB
      simp only [hθ₀def, hb] at e1
      have := hlev'.2
      linarith
  · -- hatch sides
    intro h z hz
    have hx : hatchHomeo h z ∈ S.K ⟨h, []⟩ := by
      show hatchHomeo h z ∈ pieceK s ⟨h, []⟩
      rw [pieceK_root]
      exact ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩
    have h1 := ((hpiece 0 ⟨h, []⟩ (hroot h) _ hx).2 e (by rw [hwordroot]; omega)).2
    rw [hb0] at h1
    cases h
    · have hs : side e (b₀ ⟨false, []⟩) = false := by
        rw [hb₀low]
        show decide (rightEndpoint e < L - W) = false
        rw [decide_eq_false_iff_not, hLlo]
        exact not_lt.2 (by linarith)
      rwa [hs] at h1
    · have hs : side e (b₀ ⟨true, []⟩) = true := by
        rw [hb₀high]
        show decide (rightEndpoint e < L + W) = true
        rw [decide_eq_true_iff, hLhi]
        linarith
      rwa [hs] at h1
  · -- gap avoidance
    intro h z hz u r hr hcore hon v hv
    obtain ⟨c, hc, -, hcd, -, -, hK⟩ := htrace u r hr h z hz hcore hon
    refine ((hpiece u.length ⟨h, c⟩ hc _ hK).2 v ?_).1
    show v.length ≤ (e ++ cDigits c).length + 1
    rw [hcd, List.length_append]
    exact hv
  · -- clearance
    intro u v hv
    set F : Set Lab := {ℓ | ℓ ∈ sq u.length ∧ cDigits ℓ.chain = u} with hFdef
    have hFfin : F.Finite := (sq u.length).finite_toSet.subset fun ℓ hℓ => Finset.mem_coe.2 hℓ.1
    set A : Set (ℝ × ℝ) := ⋃ ℓ ∈ F, S.K ℓ with hAdef
    have hAc : IsCompact A := hFfin.isCompact_biUnion fun ℓ _ => S.isCompact ℓ
    have hAavoid : ∀ x ∈ A, θl x ∉ closedGap v := by
      intro x hx
      obtain ⟨ℓ, ⟨hℓ, hℓd⟩, hxℓ⟩ := mem_iUnion₂.1 hx
      refine ((hpiece u.length ℓ hℓ x hxℓ).2 v ?_).1
      show v.length ≤ (e ++ cDigits ℓ.chain).length + 1
      rw [hℓd, List.length_append]
      exact hv
    have hAmem : ∀ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 → ∀ r ∈ R u, spanMap (hatchHomeo h z) ∈ coreTube s r →
        OnWord e u (θl (hatchHomeo h z)) → hatchHomeo h z ∈ A := by
      intro h z hz r hr hcore hon
      obtain ⟨c, hc, -, hcd, -, -, hK⟩ := htrace u r hr h z hz hcore hon
      exact mem_iUnion₂.2 ⟨⟨h, c⟩, ⟨hc, hcd⟩, hK⟩
    set G : ℝ × ℝ → ℝ := fun x => max (leftEndpoint v - θl x) (θl x - rightEndpoint v) with hGdef
    have hGc : Continuous G := (continuous_const.sub hθlc).max (hθlc.sub continuous_const)
    have hGle : ∀ x : ℝ × ℝ, ∀ y ∈ closedGap v, G x ≤ |θl x - y| := by
      intro x y hy
      have hy1 : leftEndpoint v ≤ y := hy.1
      have hy2 : y ≤ rightEndpoint v := hy.2
      refine max_le ?_ ?_
      · exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _)
    by_cases hne : A.Nonempty
    · obtain ⟨x₀, hx₀, hminG⟩ := hAc.exists_isMinOn hne hGc.continuousOn
      have hpos : 0 < G x₀ := by
        have hx := hAavoid x₀ hx₀
        by_contra hcon
        have hle : G x₀ ≤ 0 := not_lt.1 hcon
        have h1 : leftEndpoint v - θl x₀ ≤ 0 := (le_max_left _ _).trans hle
        have h2 : θl x₀ - rightEndpoint v ≤ 0 := (le_max_right _ _).trans hle
        exact hx ⟨by linarith, by linarith⟩
      refine ⟨G x₀, hpos, fun h z hz r hr hcore hon y hy => ?_⟩
      exact (hminG (hAmem h z hz r hr hcore hon)).trans (hGle _ y hy)
    · refine ⟨1, one_pos, fun h z hz r hr hcore hon y hy => ?_⟩
      exact absurd ⟨_, hAmem h z hz r hr hcore hon⟩ hne
  · -- injectivity on the limit set
    refine hinj _ ?_
    rintro p ⟨h, z, hz, rfl, hall⟩ p' ⟨h', z', hz', rfl, hall'⟩ hne
    have hd : 0 < dist (hatchHomeo h z) (hatchHomeo h' z') := dist_pos.2 hne
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one
      (by positivity : 0 < 16 * dist (hatchHomeo h z) (hatchHomeo h' z')) (by norm_num : (7 / 8192 : ℝ) < 1)
    obtain ⟨u, r, hu, hr, hcore, hon⟩ := hall j
    obtain ⟨u', r', hu', hr', hcore', hon'⟩ := hall' j
    obtain ⟨c, hc, hcp, -, hcv, -, hK⟩ := htrace u r hr h z hz hcore hon
    obtain ⟨c', hc', -, -, -, -, hK'⟩ := htrace u' r' hr' h' z' hz' hcore' hon'
    rw [hu] at hc
    rw [hu'] at hc'
    refine ⟨j, ⟨h, c⟩, hc, ⟨h', c'⟩, hc', ?_, hK, hK'⟩
    intro heq
    rw [← heq] at hK'
    have hdiam := dist_le_of_mem_pieceK s hcv hK hK'
    have hlen : j ≤ (cPath c).length := by
      rw [hcp, ← hu]
      exact hR.length_le u r hr
    have hsc : pathScale (cPath c) ≤ (7 / 8192) ^ j :=
      (pathScale_bounds _).2.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hlen)
    have hsc' : pathScale (cPath (⟨h, c⟩ : Lab).chain) ≤ (7 / 8192) ^ j := hsc
    linarith

end Poincare4D.IdealDesign
