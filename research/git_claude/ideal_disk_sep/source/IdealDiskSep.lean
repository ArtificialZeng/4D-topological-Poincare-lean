import IdealDiskSepTarget
import IdealDiskHeights
import IdealDiskFamily

/-!
# Ideal design: the separation of the hatch pieces of a disk (proof)

Proof of the frozen `idealDiskSepTarget`.

* `exists_isDiskHeight_sep` is the proof of `idealDiskHeights_holds` (same text, generated from that source) with two
  more facts kept from the height engine `digitPieceMargin_holds`: the stage invariant (for `0 < ε_j`) and the
  separation `4 ε_j ≤ |θ p - θ p'|` of two different realized pieces of one depth. With the exact trace
  (`exact_trace`) two hatch points in the tube of `r ∈ R w` with heights on `w` lie in realized pieces of depth
  `|w|`; if the heights are less than `4 ε_{|w|}` apart the pieces are equal: same hatch, same angle.
* `exists_isDiskFamily_sep` is the recursion of `idealDiskFamily_holds` (same text with the definitions renamed
  `…S`), choosing the heights from the stronger one-disk statement.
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
  paramPiece paramPiece_disjoint pieceSet pieceCenter hatchAngle dist_hatchHomeo_le pi_gt' abs_boxHeight_le)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth gapHalfWidth_pos
  gapCentre_sub gapCentre_add exists_symmetric_cantor_exits exists_ball_avoiding_gaps)
open DS045CantorGapIntervals (closedGap leftEndpoint rightEndpoint leftEndpoint_lt_rightEndpoint)
open Poincare4D.DigitPieceHeights (OnSide side DigitPieceSystem StageInvM digitPieceMargin_holds)

/-! ### One disk -/

/-- **One disk with separation.** The proof of `idealDiskHeights_holds`, keeping the separation of the realized
pieces that the height engine provides. -/
theorem exists_isDiskHeight_sep (e : List Bool) (s : Bool) {R : List Bool → Set (List Step)} (hR : IsRelDesign R)
    {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ (W : ℝ) (θ : ℝ × ℝ → ℝ), IsDiskHeight e s R ε κ W θ ∧ IsDiskSep e s R θ := by
  unfold IsDiskHeight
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
  obtain ⟨sq, θq, bq, εq, θl, hs0, hθ0, hb0, hε0, -, hinv, -, -, -, -, hθlc, -, hθlb, hθloff, hpiece, hsep4, hexact,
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
  refine ⟨W, θl, ⟨by linarith, by linarith, hexL, hexR, hθlc, fun p => (hθlθ₀ p).trans (by linarith), hlim_off,
    ?_, hsep, (injOn_heightLift_iff θl).2 hsep, isFlatTwoCell_heightLift_truncDisk (by norm_num) le_rfl hθlc hsep,
    ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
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
  · -- the separation of the realized pieces
    intro u
    refine ⟨4 * εq u.length, by have := (hinv u.length).2.2.2.1; linarith, ?_⟩
    intro r hr h h' z z' hz hz' hcore hcore' hon hon' hlt
    obtain ⟨c, hc, hcp, -, hcv, hzc, hK⟩ := htrace u r hr h z hz hcore hon
    obtain ⟨c', hc', -, -, -, hzc', hK'⟩ := htrace u r hr h' z' hz' hcore' hon'
    have heq : (⟨h, c⟩ : Lab) = ⟨h', c'⟩ := by
      by_contra hne
      have h4 := hsep4 u.length _ hc _ hc' hne _ hK _ hK'
      linarith
    obtain ⟨h1, h2⟩ := Lab.mk.inj heq
    subst h1
    subst h2
    have hcv' : cAngle h c ∈ anglesFrom (cPath c).length (hatchGood h) := hcv
    rw [hcp] at hcv'
    exact ⟨rfl, cAngle h c, hcv', hzc, hzc'⟩

/-! ### All disks -/

theorem exists_diskS (P : List Bool → Set (List Step)) (ρ : List Bool → ℝ) (e : List Bool)
    (prev : List Bool → HData) (p : List Step) (h : IsRelDesign (relBelow P e p)) :
    ∃ (W : ℝ) (θ : ℝ × ℝ → ℝ), IsDiskHeight e (lastSign p) (relBelow P e p) (tolv P ρ e prev / 4)
      (tolv P ρ e prev / 4) W θ ∧ IsDiskSep e (lastSign p) (relBelow P e p) θ :=
  exists_isDiskHeight_sep e (lastSign p) h (div_pos (tolv_pos P ρ e prev) (by norm_num))
    (div_pos (tolv_pos P ρ e prev) (by norm_num))

open Classical in
/-- The heights over the word `e`, given the heights over the shorter words. -/
def stepDataS (P : List Bool → Set (List Step)) (ρ : List Bool → ℝ) (e : List Bool) (prev : List Bool → HData) :
    HData := fun p =>
  if h : IsRelDesign (relBelow P e p) then
    (Classical.choose (exists_diskS P ρ e prev p h),
      Classical.choose (Classical.choose_spec (exists_diskS P ρ e prev p h)))
  else (0, fun _ => 0)

theorem stepDataS_spec {P : List Bool → Set (List Step)} {ρ : List Bool → ℝ} {e : List Bool}
    {prev : List Bool → HData} {p : List Step} (h : IsRelDesign (relBelow P e p)) :
    IsDiskHeight e (lastSign p) (relBelow P e p) (tolv P ρ e prev / 4) (tolv P ρ e prev / 4)
      (stepDataS P ρ e prev p).1 (stepDataS P ρ e prev p).2 ∧
      IsDiskSep e (lastSign p) (relBelow P e p) (stepDataS P ρ e prev p).2 := by
  have e1 : stepDataS P ρ e prev p = (Classical.choose (exists_diskS P ρ e prev p h),
      Classical.choose (Classical.choose_spec (exists_diskS P ρ e prev p h))) := by
    unfold stepDataS
    split_ifs
    rfl
  rw [e1]
  exact Classical.choose_spec (Classical.choose_spec (exists_diskS P ρ e prev p h))

/-- The heights of all disks, by recursion on the length of the word. -/
def diskDataS (P : List Bool → Set (List Step)) (ρ : List Bool → ℝ) : List Bool → HData :=
  WellFounded.fix (measure (List.length : List Bool → ℕ)).wf
    (fun e rec => stepDataS P ρ e
      (fun e₀ => if h : e₀.length < e.length then rec e₀ h else fun _ => (0, fun _ => 0)))

/-- The earlier heights seen from the word `e`. -/
def prevOfS (P : List Bool → Set (List Step)) (ρ : List Bool → ℝ) (e : List Bool) : List Bool → HData :=
  fun e₀ => if _h : e₀.length < e.length then diskDataS P ρ e₀ else fun _ => (0, fun _ => 0)

theorem diskDataS_eq (P : List Bool → Set (List Step)) (ρ : List Bool → ℝ) (e : List Bool) :
    diskDataS P ρ e = stepDataS P ρ e (prevOfS P ρ e) := by
  unfold diskDataS
  rw [WellFounded.fix_eq]
  rfl

theorem prevOfS_of_lt (P : List Bool → Set (List Step)) (ρ : List Bool → ℝ) {e e₀ : List Bool}
    (h : e₀.length < e.length) : prevOfS P ρ e e₀ = diskDataS P ρ e₀ := by
  unfold prevOfS
  split_ifs
  rfl

/-- The tolerance at a word. -/
def tolOfS (P : List Bool → Set (List Step)) (ρ : List Bool → ℝ) (e : List Bool) : ℝ :=
  tolv P ρ e (prevOfS P ρ e)

section

variable {P : List Bool → Set (List Step)} {ρ : List Bool → ℝ}

theorem tolOfS_pos (e : List Bool) : 0 < tolOfS P ρ e := tolv_pos _ _ _ _

theorem tolOfS_spec (hP : IsPathDesign P) (hρ : ∀ e, 0 < ρ e) (e : List Bool) :
    TolProp P ρ e (prevOfS P ρ e) (tolOfS P ρ e) :=
  tolv_spec (exists_tol hP (hρ e) _)

theorem diskDataS_spec (hP : IsPathDesign P) {e : List Bool} {p : List Step} (hp : p ∈ P e) :
    IsDiskHeight e (lastSign p) (relBelow P e p) (tolOfS P ρ e / 4) (tolOfS P ρ e / 4)
      (diskDataS P ρ e p).1 (diskDataS P ρ e p).2 := by
  rw [diskDataS_eq]
  exact (stepDataS_spec (hP.isRelDesign_relBelow hp)).1

theorem diskDataS_sep (hP : IsPathDesign P) {e : List Bool} {p : List Step} (hp : p ∈ P e) :
    IsDiskSep e (lastSign p) (relBelow P e p) (diskDataS P ρ e p).2 := by
  rw [diskDataS_eq]
  exact (stepDataS_spec (hP.isRelDesign_relBelow hp)).2

/-- The tolerance at `e ++ w ++ [d]` is at most the clearance of the disk of `(e, p)` over `w`. -/
theorem tolOfS_le_clr (hP : IsPathDesign P) (hρ : ∀ e, 0 < ρ e) (e w : List Bool) (d : Bool) {p : List Step}
    (hp : p ∈ P e) :
    tolOfS P ρ (e ++ w ++ [d]) ≤
      clr e (lastSign p) (relBelow P e p) (diskDataS P ρ e p).2 w (e ++ w ++ [d]) := by
  have htake : (e ++ w ++ [d]).take e.length = e := by simp
  have hdrop : ((e ++ w ++ [d]).drop e.length).dropLast = w := by simp
  have hlt : e.length < (e ++ w ++ [d]).length := by
    rw [List.length_append, List.length_append, List.length_singleton]
    omega
  have hp' : p ∈ P ((e ++ w ++ [d]).take e.length) := by
    rw [htake]
    exact hp
  have hspec := (tolOfS_spec hP hρ (e ++ w ++ [d])).2 e.length hlt p hp'
  rw [htake, hdrop, prevOfS_of_lt P ρ hlt] at hspec
  exact hspec

end

/-- **A disk family with separation.** The recursion of `idealDiskFamily_holds` with the stronger one-disk
statement. -/
theorem exists_isDiskFamily_sep {P : List Bool → Set (List Step)} (hP : IsPathDesign P) {ρ : List Bool → ℝ}
    (hρ : ∀ e, 0 < ρ e) :
    ∃ (ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
      IsDiskFamily P ρ ε κ W θ ∧ ∀ e, ∀ p ∈ P e, IsDiskSep e (lastSign p) (relBelow P e p) (θ e p) := by
  have hsep : ∀ (e w : List Bool) (d : Bool), ∀ p ∈ P e, ∀ r ∈ relBelow P e p w, ∀ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 →
      spanMap (hatchHomeo h z) ∈ coreTube (lastSign p) r →
      OnWord e w ((diskDataS P ρ e p).2 (hatchHomeo h z)) →
      ∀ y ∈ closedGap (e ++ w ++ [d]), tolOfS P ρ (e ++ w ++ [d]) / 4 + tolOfS P ρ (e ++ w ++ [d]) / 4 <
        |(diskDataS P ρ e p).2 (hatchHomeo h z) - y| := by
    intro e w d p hp r hr h z hz hcore hon y hy
    have hd := diskDataS_spec (ρ := ρ) hP hp
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, -⟩ := hd
    have hex : ∃ δ : ℝ, 0 < δ ∧ ClrProp e (lastSign p) (relBelow P e p) (diskDataS P ρ e p).2 w
        (e ++ w ++ [d]) δ :=
      h15 w (e ++ w ++ [d]) (by
        rw [List.length_append, List.length_append, List.length_singleton])
    have h1 := clr_spec hex h z hz r hr hcore hon y hy
    have h2 := tolOfS_le_clr hP hρ e w d hp
    have h3 := tolOfS_pos (P := P) (ρ := ρ) (e ++ w ++ [d])
    linarith
  refine ⟨fun e => tolOfS P ρ e / 4, fun e => tolOfS P ρ e / 4, fun e p => (diskDataS P ρ e p).1,
    fun e p => (diskDataS P ρ e p).2, ?_, fun e p hp => diskDataS_sep hP hp⟩
  unfold IsDiskFamily
  refine ⟨fun e => ?_, fun e p hp => diskDataS_spec hP hp, ?_, ?_⟩
  · have h1 := tolOfS_pos (P := P) (ρ := ρ) e
    have h2 := (tolOfS_spec hP hρ e).1
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro e w d p hp r hr h z hz hcore hon
    refine ⟨hsep e w d p hp r hr h z hz hcore hon, fun p' hp' x' heq => ?_⟩
    obtain ⟨y, hy, hyd⟩ := height_near_gap (diskDataS_spec (ρ := ρ) hP hp') x'
    have h1 := hsep e w d p hp r hr h z hz hcore hon y hy
    have heq' : (diskDataS P ρ e p).2 (hatchHomeo h z) = (diskDataS P ρ (e ++ w ++ [d]) p').2 x' := heq
    rw [heq'] at h1
    linarith
  · intro e p hp x
    exact height_near_gap (diskDataS_spec hP hp) x

/-- **The separation of the hatch pieces.** -/
theorem idealDiskSep_holds : idealDiskSepTarget :=
  ⟨fun e s _ hR _ _ hε hκ => exists_isDiskHeight_sep e s hR hε hκ,
    fun _ hP _ hρ => exists_isDiskFamily_sep hP hρ⟩

end Poincare4D.IdealDesign
