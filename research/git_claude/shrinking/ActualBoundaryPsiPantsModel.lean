import ActualBoundaryPsiSlabMap
import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorWholeCompressionDisk

/-!
# E1.3c, model part: the library capped compression at radius `ρ`, read in the plane

Same task. `Φ := compressionBallFour` is the library homeomorphism of the capped compression at radius
`ρ = smallRadius(tubeRadius)` onto `closedBall 0 4`. This file records its exact values on the two caps:
* `Φ_capPt_mem_filledBand`: each cap goes into the filled ribbon disk `N`;
* `Φ_capPt_lowerCap`: on the lower semicircle (the outside part of the band edge) the cap is the LITERAL ribbon edge
  `γ(t, ±ρ)`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.ActualCofaceSmallRadiusTransport
open Poincare4D.CoreFramedTubeBridge

variable (s : Bool)

section PantsModel

open GeneratorCompression GeneratorCentralCompression GeneratorCentralEmbedding GeneratorCentralFilledDisk
  GeneratorCompressionOutside GeneratorOutsideCutSource GeneratorOutsideCutQuad GeneratorOutsideFilledBand
  GeneratorCompressionDiskRecognition GeneratorWholeCompressionDisk GeneratorCentralBoundaryCurve

theorem rho_lt_pi : rho s < Real.pi := (rho_lt_eighth s).trans (by linarith [Real.two_le_pi])

theorem rho_le_ribbon : rho s ≤ GeneratorOutsideRibbon.radius := (rho_lt_ribbon s).le

/-- The library capped compression at radius `ρ`. -/
abbrev Cmp := Compression s (rho_protected s) (rho_pos s) (rho_le_ribbon s)

/-- **The planar model**: the library homeomorphism of the capped compression onto `closedBall 0 4`. -/
def Φ : Cmp s ≃ₜ closedBall (0 : ℂ) 4 :=
  compressionBallFour s (rho_pos s) (rho_lt_pi s) (rho_protected s) (rho_le_ribbon s)

theorem Φ_val (p : Cmp s) :
    (Φ s p : ℂ) = diskPlane s (rho_pos s) (rho_lt_pi s) (rho_protected s) (rho_le_ribbon s) p := rfl

/-- The cap point over `d` on side `b` (`false`: left edge `x = -ρ`; `true`: right edge `x = +ρ`). -/
def capPt (b : Bool) (d : GeneratorRadiusChange.HandleDisk) : Cmp s :=
  adjunctionCell GeneratorCompression.capAttach
    (GeneratorCompression.keptAttach s (rho_protected s) (rho_pos s) (rho_le_ribbon s)) (b, d)

/-- The same cap point in the central disk. -/
def capCentral (b : Bool) (d : GeneratorRadiusChange.HandleDisk) : Central s (rho_pos s) (rho_protected s) :=
  adjunctionLower (i := localAttach s (rho_pos s) (rho_protected s)) GeneratorCentralCompression.capAttach (b, d)

theorem capPt_eq_central (b : Bool) (d : GeneratorRadiusChange.HandleDisk) :
    capPt s b d = centralInclusion s (rho_pos s) (rho_protected s) (rho_le_ribbon s) (capCentral s b d) := rfl

theorem Φ_capPt (b : Bool) (d : GeneratorRadiusChange.HandleDisk) :
    (Φ s (capPt s b d) : ℂ) =
      (centralToFilledDisk s (rho_pos s) (rho_lt_pi s) (rho_protected s) (rho_le_ribbon s) (capCentral s b d) : ℂ) := by
  rw [Φ_val, capPt_eq_central]
  exact diskPlane_originalPieces s (rho_pos s) (rho_lt_pi s) (rho_protected s) (rho_le_ribbon s)
    (Sum.inl (capCentral s b d))

/-- **Each cap lies in the filled ribbon disk `N`.** -/
theorem Φ_capPt_mem_filledBand (b : Bool) (d : GeneratorRadiusChange.HandleDisk) :
    (Φ s (capPt s b d) : ℂ) ∈ filledBand (rho_le_ribbon s) := by
  rw [Φ_capPt]
  exact (centralToFilledDisk s (rho_pos s) (rho_lt_pi s) (rho_protected s) (rho_le_ribbon s) (capCentral s b d)).2

/-- The outside kept points are read literally. -/
theorem Φ_outsideMap (q : outsideKeptSet s (rho_protected s)) :
    (Φ s (outsideMap s (rho_pos s) (rho_protected s) (rho_le_ribbon s) q) : ℂ) = ((q : GlobalSelfPlumbing.outsideBase) : ℂ) := by
  rw [Φ_val]
  exact diskPlane_originalPieces s (rho_pos s) (rho_lt_pi s) (rho_protected s) (rho_le_ribbon s) (Sum.inr (Sum.inl q))

/-- **On the lower semicircle the cap is the literal ribbon edge.** -/
theorem Φ_capPt_lowerCap (b : Bool) (t : unitInterval) :
    (Φ s (capPt s b (lowerCap t)) : ℂ) =
      BoundaryPeriodicOutside.gamma t (if b then rho s else -rho s) := by
  have h := cap_lower_outsideMap s (rho_pos s) (rho_protected s) (rho_le_ribbon s) b t
  change capPt s b (lowerCap t) = _ at h
  rw [h, Φ_outsideMap]
  cases b <;> rfl

/-! ### The two caps are distinct, and the upper semicircle is glued to the local piece -/

theorem injective_restrictedTube_rho :
    Function.Injective (GeneratorRadiusChange.restrictedTube s (rho_protected s)) := by
  intro p q h
  have hh := (ExplicitProtectedTube.isClosedEmbedding_tube s).injective (Subtype.ext h)
  exact Prod.ext (congrArg (fun p : ExplicitProtectedTube.SolidTorus s => p.1) hh)
    (Subtype.ext (congrArg (fun p : ExplicitProtectedTube.SolidTorus s => (p.2 : ℂ)) hh))

theorem compressionMap_capPt (b : Bool) (d : GeneratorRadiusChange.HandleDisk) :
    compressionMap s (rho_protected s) (rho_pos s) (rho_le_ribbon s) (capPt s b d) =
      capMap s (rho_protected s) (rho_pos s) (b, d) := rfl

/-- **The two caps are disjoint** in the capped compression. -/
theorem capPt_ne (b : Bool) (d d' : GeneratorRadiusChange.HandleDisk) : capPt s (!b) d ≠ capPt s b d' := by
  intro h
  have h1 := congrArg (compressionMap s (rho_protected s) (rho_pos s) (rho_le_ribbon s)) h
  rw [compressionMap_capPt, compressionMap_capPt] at h1
  have h2 := Manifold.Attachment.adjunctionCell_injective (GeneratorRadiusChange.handleAttach (rho s))
    (GeneratorRadiusChange.restrictedTube s (rho_protected s)) (injective_restrictedTube_rho s) h1
  have h3 := congrArg (fun p : GeneratorRadiusChange.HandleDisk × closedBall (0 : ℂ) (rho s) => ((p.2 : ℂ)).re) h2
  have hρ := rho_pos s
  cases b <;> simp [GeneratorCompression.endNormal] at h3 <;> linarith

theorem capUpper_injective : Function.Injective GeneratorCapSquare.capUpper := by
  intro a b h
  have h1 := congrArg (fun d : GeneratorRadiusChange.HandleDisk => ((d : ℂ)).re) h
  simp only [GeneratorCapSquare.capUpper, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h1
  have ha : Real.pi * (a : ℝ) ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le a.2.1, by nlinarith [a.2.2, Real.pi_pos]⟩
  have hb : Real.pi * (b : ℝ) ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le b.2.1, by nlinarith [b.2.2, Real.pi_pos]⟩
  have := Real.injOn_cos ha hb h1
  exact Subtype.ext (mul_left_cancel₀ Real.pi_pos.ne' this)

theorem injective_centralCapAttach : Function.Injective GeneratorCentralCompression.capAttach := by
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := capUpper_injective (congrArg Prod.snd h)
  exact Prod.ext h1 h2

/-- A point of the unit circle is on the upper or the lower semicircle. -/
theorem circle_cases (d : GeneratorRadiusChange.HandleDisk) (hd : ‖(d : ℂ)‖ = 1) :
    ∃ t : unitInterval, d = GeneratorCapSquare.capUpper t ∨ d = lowerCap t := by
  have hexp : (d : ℂ) = Complex.exp ((Complex.arg (d : ℂ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (d : ℂ), hd]
    simp
  have hneg := Complex.neg_pi_lt_arg (d : ℂ)
  have hle := Complex.arg_le_pi (d : ℂ)
  have hπ := Real.pi_pos
  by_cases h0 : 0 ≤ Complex.arg (d : ℂ)
  · refine ⟨⟨Complex.arg (d : ℂ) / Real.pi, div_nonneg h0 hπ.le, (div_le_one hπ).2 hle⟩, Or.inl ?_⟩
    apply Subtype.ext
    simp only [GeneratorCapSquare.capUpper, Circle.coe_exp]
    rw [show Real.pi * (Complex.arg (d : ℂ) / Real.pi) = Complex.arg (d : ℂ) by field_simp]
    exact hexp
  · rw [not_le] at h0
    refine ⟨⟨-Complex.arg (d : ℂ) / Real.pi, div_nonneg (by linarith) hπ.le,
      (div_le_one hπ).2 (by linarith)⟩, Or.inr ?_⟩
    apply Subtype.ext
    simp only [lowerCap, Circle.coe_exp]
    rw [show -Real.pi * (-Complex.arg (d : ℂ) / Real.pi) = Complex.arg (d : ℂ) by field_simp]
    exact hexp

/-! ### Near the arch top, the strip just inside an edge is the interior of that cap -/

/-- The edge transverse value `u = ±ρ` of side `b`. -/
def edgeU (b : Bool) : ℝ := if b then rho s else -rho s

theorem abs_edgeU (b : Bool) : |edgeU s b| = rho s := by
  unfold edgeU; cases b <;> simp [abs_of_pos (rho_pos s)]

/-- The arch top point of the edge of side `b`, as a strip point. -/
def edgeStrip (b : Bool) : SmallStrip (rho s) :=
  (⟨1 / 2, by norm_num, by norm_num⟩, ⟨edgeU s b, by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_edgeU]⟩)

/-- The central disk, read through the ribbon strip. -/
def stripCentral (q : SmallStrip (rho s)) : Central s (rho_pos s) (rho_protected s) :=
  (centralToFilledDisk s (rho_pos s) (rho_lt_pi s) (rho_protected s) (rho_le_ribbon s)).symm
    ⟨strip (rho_le_ribbon s) q, Or.inl ⟨q, rfl⟩⟩

theorem continuous_stripCentral : Continuous (stripCentral s) := by
  unfold stripCentral
  exact (centralToFilledDisk s (rho_pos s) (rho_lt_pi s) (rho_protected s) (rho_le_ribbon s)).symm.continuous.comp
    ((strip (rho_le_ribbon s)).continuous.subtype_mk _)

/-- The half time point. -/
def halfT : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

theorem strip_edge_eq (b : Bool) (t : unitInterval) :
    (Φ s (capPt s b (lowerCap t)) : ℂ) = strip (rho_le_ribbon s) (t, ⟨edgeU s b, by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_edgeU]⟩) := by
  rw [Φ_capPt_lowerCap]; rfl

theorem stripCentral_edge (b : Bool) : stripCentral s (edgeStrip s b) = capCentral s b (lowerCap halfT) := by
  apply (centralToFilledDisk s (rho_pos s) (rho_lt_pi s) (rho_protected s) (rho_le_ribbon s)).injective
  unfold stripCentral
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  rw [← Φ_capPt, strip_edge_eq]
  rfl

theorem lowerCap_half_not_upper (t : unitInterval) : GeneratorCapSquare.capUpper t ≠ lowerCap halfT := by
  intro h
  have h1 := congrArg (fun d : GeneratorRadiusChange.HandleDisk => ((d : ℂ)).im) h
  simp only [GeneratorCapSquare.capUpper, lowerCap, halfT, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h1
  have h2 : Real.sin (-Real.pi * (1 / 2)) = -1 := by
    rw [show -Real.pi * (1 / 2) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
  rw [h2] at h1
  have h3 : 0 ≤ Real.sin (Real.pi * (t : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1) (by nlinarith [t.2.2, Real.pi_pos])
  linarith

/-- **Near the arch top, the strip just inside the edge of side `b` is the interior of cap `b`.** -/
theorem exists_cap_near_edge (b : Bool) : ∃ ε > 0, ∀ q : SmallStrip (rho s),
    |(q.1 : ℝ) - 1 / 2| < ε → |(q.2 : ℝ) - edgeU s b| < ε → (q.2 : ℝ) ≠ edgeU s b →
    ∃ d : GeneratorRadiusChange.HandleDisk, ‖(d : ℂ)‖ < 1 ∧
      (Φ s (capPt s b d) : ℂ) = strip (rho_le_ribbon s) q := by
  let ctf := centralToFilledDisk s (rho_pos s) (rho_lt_pi s) (rho_protected s) (rho_le_ribbon s)
  have : T2Space (Central s (rho_pos s) (rho_protected s)) := ctf.isEmbedding.t2Space
  have hdisk : CompactSpace GeneratorRadiusChange.HandleDisk :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let cellMap : GeneratorAnnulusCut.LocalKept s (rho_protected s) → Central s (rho_pos s) (rho_protected s) :=
    adjunctionCell (localAttach s (rho_pos s) (rho_protected s)) GeneratorCentralCompression.capAttach
  have hcell : IsClosed (range cellMap) := (isCompact_range (continuous_adjunctionCell _ _)).isClosed
  have hcapc : Continuous (capCentral s (!b)) :=
    (continuous_adjunctionLower _ _).comp (continuous_const.prodMk continuous_id)
  have hcap : IsClosed (range (capCentral s (!b))) := (isCompact_range hcapc).isClosed
  let V := (range cellMap ∪ range (capCentral s (!b)))ᶜ
  have hV : IsOpen V := (hcell.union hcap).isOpen_compl
  have hcb : capCentral s b (lowerCap halfT) ∈ V := by
    rintro (⟨m, hm⟩ | ⟨d, hd⟩)
    · obtain ⟨a, -, ha⟩ := (adjunction_cell_eq_lower_iff (localAttach s (rho_pos s) (rho_protected s))
        GeneratorCentralCompression.capAttach injective_centralCapAttach m (b, lowerCap halfT)).1 hm
      exact lowerCap_half_not_upper a.2 (congrArg Prod.snd ha)
    · have h1 : capPt s (!b) d = capPt s b (lowerCap halfT) := by
        rw [capPt_eq_central, capPt_eq_central, hd]
      exact capPt_ne s b d _ h1
  have hnhds : stripCentral s ⁻¹' V ∈ 𝓝 (edgeStrip s b) := by
    apply (continuous_stripCentral s).continuousAt.preimage_mem_nhds
    rw [stripCentral_edge]
    exact hV.mem_nhds hcb
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  refine ⟨ε, hε, fun q h1 h2 hne => ?_⟩
  have hq : stripCentral s q ∈ V := by
    apply hball
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    exact ⟨h1, h2⟩
  -- the central point is a lower point of cap `b`
  have hlow : ∃ d, stripCentral s q = capCentral s b d := by
    revert hq
    induction stripCentral s q using Quot.ind with
    | mk p =>
      intro hq
      cases p with
      | inl m => exact absurd (Or.inl ⟨m, rfl⟩) hq
      | inr x =>
        rcases x with ⟨b', d⟩
        by_cases hb : b' = b
        · subst hb; exact ⟨d, rfl⟩
        · have : b' = !b := by cases b <;> cases b' <;> simp_all
          subst this
          exact absurd (Or.inr ⟨d, rfl⟩) hq
  obtain ⟨d, hd⟩ := hlow
  have hval : (ctf (capCentral s b d) : ℂ) = strip (rho_le_ribbon s) q := by
    rw [← hd]
    change (ctf (ctf.symm _) : ℂ) = _
    rw [Homeomorph.apply_symm_apply]
  refine ⟨d, ?_, by rw [Φ_capPt]; exact hval⟩
  by_contra hd1
  have hd1' : ‖(d : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 d.2) (not_lt.1 hd1)
  obtain ⟨t, ht | ht⟩ := circle_cases d hd1'
  · apply hq
    left
    refine ⟨localAttach s (rho_pos s) (rho_protected s) (b, t), ?_⟩
    rw [hd, ht]
    exact adjunction_coherence (localAttach s (rho_pos s) (rho_protected s))
      GeneratorCentralCompression.capAttach (b, t)
  · apply hne
    have h3 : strip (rho_le_ribbon s) (t, ⟨edgeU s b, by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_edgeU]⟩) = strip (rho_le_ribbon s) q := by
      rw [← strip_edge_eq, Φ_capPt, ← ht]
      exact hval
    have h4 := injective_strip (rho_le_ribbon s) h3
    exact (congrArg (fun p : SmallStrip (rho s) => (p.2 : ℝ)) h4).symm

/-! ### The ribbon is high above the real axis; the round targets avoid `N` -/

theorem ribbon_im_gt (t : unitInterval) {u : ℝ} (hu : |u| ≤ rho s) :
    1 / 5 < (BoundaryPeriodicOutside.gamma t u).im := by
  rw [BoundaryPeriodicOutside.gamma_im]
  unfold BoundaryPeriodicOutside.gammaY BoundaryPeriodicOutside.hump
  have hρ := rho_lt_eighth s
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hh0 : 0 ≤ (t : ℝ) * (1 - t) := mul_nonneg ht0 (by linarith)
  have hh1 : (t : ℝ) * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]
  have hu' : |u| < 1 / 8 := lt_of_le_of_lt hu hρ
  have hcos : 1 - (u / 2) ^ 2 / 2 ≤ Real.cos (u / 2) := Real.one_sub_sq_div_two_le_cos
  have hu2 : u ^ 2 < 1 / 64 := by
    have := sq_abs u
    nlinarith [abs_nonneg u]
  have hcos' : 1 - 1 / 512 < Real.cos (u / 2) := by nlinarith
  have hsq : ((t : ℝ) * (1 - t)) ^ 2 ≤ 1 / 16 := by nlinarith
  have hlin : -(4 * u * ((t : ℝ) * (1 - t)) ^ 2) ≥ -(|u| / 4) := by
    have h1 : u * ((t : ℝ) * (1 - t)) ^ 2 ≤ |u| * ((t : ℝ) * (1 - t)) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self u) (sq_nonneg _)
    have h2 : |u| * ((t : ℝ) * (1 - t)) ^ 2 ≤ |u| * (1 / 16) := mul_le_mul_of_nonneg_left hsq (abs_nonneg u)
    linarith
  have hmain : (GlobalSelfPlumbing.portRadius + 3 * GlobalSelfPlumbing.portRadius * ((t : ℝ) * (1 - t))) *
      Real.cos (u / 2) ≥ GlobalSelfPlumbing.portRadius * Real.cos (u / 2) := by
    have : 0 ≤ 3 * GlobalSelfPlumbing.portRadius * ((t : ℝ) * (1 - t)) * Real.cos (u / 2) := by
      apply mul_nonneg (mul_nonneg (by norm_num [GlobalSelfPlumbing.portRadius]) hh0); linarith
    nlinarith
  norm_num [GlobalSelfPlumbing.portRadius] at hmain ⊢
  nlinarith

/-- **The doubled round targets avoid `N`.** -/
theorem dist_filledBand_round {z : ℂ} (hz : z ∈ filledBand (rho_le_ribbon s)) {c : ℝ} (hc : |c| = 3 / 8) :
    6 / 256 < ‖z - c‖ := by
  rcases hz with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have him := ribbon_im_gt s q.1 (u := (q.2 : ℝ)) (by
      have := mem_closedBall_zero_iff.1 q.2.2; rwa [Real.norm_eq_abs] at this)
    have h1 : |(strip (rho_le_ribbon s) q - (c : ℂ)).im| ≤ ‖strip (rho_le_ribbon s) q - (c : ℂ)‖ :=
      Complex.abs_im_le_norm _
    have h2 : (strip (rho_le_ribbon s) q - (c : ℂ)).im = (BoundaryPeriodicOutside.gamma q.1 q.2).im := by
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; rfl
    rw [h2, abs_of_pos (by linarith)] at h1
    linarith
  · change 6 / 256 < ‖(GlobalSelfPlumbing.center q.1 + GlobalSelfPlumbing.portRadius • (q.2 : ℂ)) - c‖
    have hd := mem_closedBall_zero_iff.1 q.2.2
    have hcen : ‖GlobalSelfPlumbing.center q.1 - (c : ℂ)‖ ≥ 5 / 8 := by
      have h1 : |(GlobalSelfPlumbing.center q.1 - (c : ℂ)).re| ≤ ‖GlobalSelfPlumbing.center q.1 - (c : ℂ)‖ :=
        Complex.abs_re_le_norm _
      have h2 : |(GlobalSelfPlumbing.center q.1 - (c : ℂ)).re| ≥ 5 / 8 := by
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 8) |>.1 hc with hc' | hc' <;>
          cases q.1 <;> simp [GlobalSelfPlumbing.center, hc'] <;> norm_num [abs_of_pos, abs_of_neg]
      linarith
    have hsmall : ‖GlobalSelfPlumbing.portRadius • (q.2 : ℂ)‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num [GlobalSelfPlumbing.portRadius])]
      norm_num [GlobalSelfPlumbing.portRadius]
      linarith
    have := norm_sub_norm_le (GlobalSelfPlumbing.center q.1 - (c : ℂ))
      (-(GlobalSelfPlumbing.portRadius • (q.2 : ℂ)))
    rw [norm_neg, sub_neg_eq_add, show GlobalSelfPlumbing.center q.1 - (c : ℂ) + GlobalSelfPlumbing.portRadius • (q.2 : ℂ)
      = GlobalSelfPlumbing.center q.1 + GlobalSelfPlumbing.portRadius • (q.2 : ℂ) - c by ring] at this
    linarith

/-! ### Just beyond an edge, near the arch top, we are outside `N` -/

theorem gamma_half_re (u : ℝ) : (BoundaryPeriodicOutside.gamma (1 / 2) u).re = 0 := by
  rw [BoundaryPeriodicOutside.gamma_re]; unfold BoundaryPeriodicOutside.gammaX; ring

/-- **Just beyond the edge of side `b`, near the arch top, the ribbon chart is outside `N`.** -/
theorem exists_not_mem_beyond_edge (b : Bool) : ∃ ε > 0, ∀ (t : unitInterval) (u : ℝ),
    |(t : ℝ) - 1 / 2| < ε → |u - edgeU s b| < ε → rho s < |u| →
    BoundaryPeriodicOutside.gamma t u ∉ filledBand (rho_le_ribbon s) := by
  have hcont : Continuous (fun p : ℝ × ℝ => BoundaryPeriodicOutside.gamma p.1 p.2) :=
    BoundaryPeriodicOutside.continuous_gamma
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := ((1 / 2 : ℝ), edgeU s b)))
    (1 / 2) (by norm_num)
  have hw := rho_lt_ribbon s
  refine ⟨min δ (GeneratorOutsideRibbon.radius - rho s), lt_min hδ (by linarith), fun t u ht hu hbeyond => ?_⟩
  have htδ : |(t : ℝ) - 1 / 2| < δ := lt_of_lt_of_le ht (min_le_left _ _)
  have huδ : |u - edgeU s b| < δ := lt_of_lt_of_le hu (min_le_left _ _)
  have huw : |u| ≤ GeneratorOutsideRibbon.radius := by
    have h1 : |u - edgeU s b| < GeneratorOutsideRibbon.radius - rho s := lt_of_lt_of_le hu (min_le_right _ _)
    have h2 := abs_sub_abs_le_abs_sub u (edgeU s b)
    rw [abs_edgeU] at h2
    linarith
  rintro (⟨q, hq⟩ | ⟨q, hq⟩)
  · -- in the strip: impossible by injectivity of the ribbon
    have hsrc : (t, (⟨u, by rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact huw⟩ :
        closedBall (0 : ℝ) GeneratorOutsideRibbon.radius)) =
        (q.1, Set.inclusion (closedBall_subset_closedBall (rho_le_ribbon s)) q.2) :=
      GeneratorOutsideRibbon.isClosedEmbedding_ribbon.injective hq.symm
    have hu' : u = (q.2 : ℝ) := congrArg (fun p : GeneratorOutsideRibbon.Source => (p.2 : ℝ)) hsrc
    have hq2 := mem_closedBall_zero_iff.1 q.2.2
    rw [Real.norm_eq_abs, ← hu'] at hq2
    linarith
  · -- in a port disk: impossible, the arch top is far from both ports
    have hnear : dist (BoundaryPeriodicOutside.gamma t u) (BoundaryPeriodicOutside.gamma (1 / 2) (edgeU s b)) < 1 / 2 := by
      refine hδc (x := ((t : ℝ), u)) ?_
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨htδ, huδ⟩
    have hfar : 1 ≤ ‖BoundaryPeriodicOutside.gamma (1 / 2) (edgeU s b) - GlobalSelfPlumbing.center q.1‖ := by
      have h1 := Complex.abs_re_le_norm (BoundaryPeriodicOutside.gamma (1 / 2) (edgeU s b) - GlobalSelfPlumbing.center q.1)
      rw [Complex.sub_re, gamma_half_re, zero_sub, abs_neg] at h1
      have h2 : |(GlobalSelfPlumbing.center q.1).re| = 1 := by
        cases q.1 <;> simp [GlobalSelfPlumbing.center]
      linarith
    have hport : ‖holeMap q - GlobalSelfPlumbing.center q.1‖ ≤ 1 / 4 := by
      change ‖GlobalSelfPlumbing.center q.1 + GlobalSelfPlumbing.portRadius • (q.2 : ℂ) - GlobalSelfPlumbing.center q.1‖ ≤ _
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num [GlobalSelfPlumbing.portRadius])]
      have := mem_closedBall_zero_iff.1 q.2.2
      norm_num [GlobalSelfPlumbing.portRadius]
      linarith
    rw [hq] at hport
    rw [dist_eq_norm] at hnear
    have := norm_sub_le_norm_sub_add_norm_sub (BoundaryPeriodicOutside.gamma (1 / 2) (edgeU s b))
      (BoundaryPeriodicOutside.gamma t u) (GlobalSelfPlumbing.center q.1)
    rw [norm_sub_rev (BoundaryPeriodicOutside.gamma (1 / 2) (edgeU s b)) (BoundaryPeriodicOutside.gamma t u)] at this
    linarith

end PantsModel

end Poincare4D.ActualBoundaryPsi
