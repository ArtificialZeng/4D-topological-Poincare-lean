import DerivedChartNormBridge
import DifferentialGeometry.Topology.ClosedBall.RadialCompression
import DifferentialGeometry.Topology.Homeomorph.CompactSupportExtension
import Mathlib.Analysis.Normed.Module.Basic

noncomputable section
open Set Metric Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyDerivedHandlePair LashofNormChartBridge

namespace DSTopCellShell

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem key2 {c d η δ R r : ℝ} (hcne : c ≠ 0) (hcR : c * (R - δ) = η - δ) :
    d / c * (δ + c * (r - δ) - η) = d * (r - R) := by
  have hsub : δ + c * (r - δ) - η = c * (r - R) := by
    have h : c * (r - R) = c * (r - δ) - c * (R - δ) := by ring
    rw [h, hcR]; ring
  rw [hsub]; field_simp
theorem key3 {d η S R r : ℝ} (hdne : d ≠ 0) (hdS : d * (S - R) = S - η)
    (hr : S ≤ r) :
    d⁻¹ * (η + d * (r - R) - S) = r - S := by
  have hsub : η + d * (r - R) - S = d * (r - R) - d * (S - R) := by
    rw [hdS]; ring
  rw [hsub]
  have h : d * (r - R) - d * (S - R) = d * ((r - R) - (S - R)) := by ring
  rw [h]
  have h2 : (r - R) - (S - R) = r - S := by ring
  rw [h2]; field_simp
theorem radialStretch_eq_smul (δ c : ℝ) (x : E) :
    radialStretch δ c x = ((δ + c * (max δ ‖x‖ - δ)) / max δ ‖x‖) • x := rfl
theorem radialStretch_scalar_pos {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) (x : E) :
    0 < (δ + c * (max δ ‖x‖ - δ)) / max δ ‖x‖ := by
  apply div_pos
  · have : 0 ≤ c * (max δ ‖x‖ - δ) :=
      mul_nonneg hc.le (sub_nonneg.mpr (le_max_left δ ‖x‖))
    linarith
  · exact lt_of_lt_of_le hδ (le_max_left δ ‖x‖)
theorem compression_outer_eq_smul {δ ε R S η c d : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hS : 0 < S) (hc : 0 < c) (hd : 0 < d)
    {x : E} (hx : S ≤ ‖x‖) :
    ∃ T : ℝ, 0 < T ∧
      radialStretch S d⁻¹ (radialStretch η (d / c) (radialStretch δ c x)) = T • x := by
  refine ⟨((S + d⁻¹ * (max S ‖radialStretch η (d / c) (radialStretch δ c x)‖ - S)) /
      max S ‖radialStretch η (d / c) (radialStretch δ c x)‖) *
    (((η + d / c * (max η ‖radialStretch δ c x‖ - η)) / max η ‖radialStretch δ c x‖) *
      ((δ + c * (max δ ‖x‖ - δ)) / max δ ‖x‖)), ?_, ?_⟩
  · have h1 : 0 < (δ + c * (max δ ‖x‖ - δ)) / max δ ‖x‖ :=
      radialStretch_scalar_pos hδ hc x
    have h2 : 0 < (η + d / c * (max η ‖radialStretch δ c x‖ - η)) / max η ‖radialStretch δ c x‖ :=
      radialStretch_scalar_pos hη (div_pos hd hc) _
    have h3 : 0 < (S + d⁻¹ * (max S ‖radialStretch η (d / c) (radialStretch δ c x)‖ - S)) /
        max S ‖radialStretch η (d / c) (radialStretch δ c x)‖ :=
      radialStretch_scalar_pos hS (inv_pos.mpr hd) _
    positivity
  · rw [radialStretch_eq_smul, radialStretch_eq_smul, radialStretch_eq_smul]
    rw [smul_smul, smul_smul]
    congr 1
    ring
theorem compression_outer_norm {δ ε R S η c d : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hS : 0 < S) (hc : 0 < c) (hd : 0 < d)
    (hcR : c * (R - δ) = η - δ) (hdS : d * (S - R) = S - η)
    (hηdef : η = (δ + ε) / 2) (hδε : δ < ε) (hηε : η < ε) (hεR : ε < R) (hRS : R < S)
    {x : E} (hx : S ≤ ‖x‖) :
    ‖radialStretch S d⁻¹ (radialStretch η (d / c) (radialStretch δ c x))‖ = ‖x‖ := by
  have hδη : δ < η := by rw [hηdef]; linarith
  have hδR : δ < R := lt_trans (lt_trans hδη hηε) hεR
  have hxδ : δ ≤ ‖x‖ := le_trans hδR.le (le_trans hRS.le hx)
  have h1 : ‖radialStretch δ c x‖ = δ + c * (‖x‖ - δ) :=
    norm_radialStretch_of_le_norm hδ hc hxδ
  have hy1R : δ + c * (‖x‖ - δ) = η + c * (‖x‖ - R) := by
    have hsplit : c * (‖x‖ - δ) = c * (R - δ) + c * (‖x‖ - R) := by ring
    rw [hsplit, hcR]; ring
  have hy1ge : η ≤ δ + c * (‖x‖ - δ) := by
    rw [hy1R]
    have hpos : 0 ≤ c * (‖x‖ - R) := mul_nonneg hc.le (by linarith)
    linarith
  have h2 : ‖radialStretch η (d / c) (radialStretch δ c x)‖ = η + d * (‖x‖ - R) := by
    rw [norm_radialStretch_of_le_norm hη (div_pos hd hc) (by rw [h1]; exact hy1ge), h1]
    have hkey : d / c * (δ + c * (‖x‖ - δ) - η) = d * (‖x‖ - R) :=
      key2 (ne_of_gt hc) hcR
    rw [hkey]
  have hy2S : S ≤ η + d * (‖x‖ - R) := by
    have hmono : d * (S - R) ≤ d * (‖x‖ - R) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    rw [hdS] at hmono
    linarith
  rw [norm_radialStretch_of_le_norm hS (inv_pos.mpr hd) (by rw [h2]; exact hy2S), h2]
  have hkey : d⁻¹ * (η + d * (‖x‖ - R) - S) = ‖x‖ - S :=
    key3 (ne_of_gt hd) hdS hx
  rw [hkey]
  ring
theorem compression_outer_fixed {δ ε R S η c d : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hS : 0 < S) (hc : 0 < c) (hd : 0 < d)
    (hcR : c * (R - δ) = η - δ) (hdS : d * (S - R) = S - η)
    (hηdef : η = (δ + ε) / 2) (hδε : δ < ε) (hηε : η < ε) (hεR : ε < R) (hRS : R < S)
    {x : E} (hx : S ≤ ‖x‖) :
    radialStretch S d⁻¹ (radialStretch η (d / c) (radialStretch δ c x)) = x := by
  obtain ⟨T, hT, hTx⟩ := compression_outer_eq_smul (ε := ε) (R := R) hδ hη hS hc hd hx
  have hnorm : ‖radialStretch S d⁻¹ (radialStretch η (d / c) (radialStretch δ c x))‖ = ‖x‖ :=
    compression_outer_norm hδ hη hS hc hd hcR hdS hηdef hδε hηε hεR hRS hx
  rw [hTx, norm_smul, Real.norm_of_nonneg hT.le] at hnorm
  have hx0 : ‖x‖ ≠ 0 := ne_of_gt (lt_of_lt_of_le hS hx)
  have hT1 : T = 1 := by
    field_simp at hnorm
    linarith
  rw [hTx, hT1, one_smul]

theorem compression_ball {δ ε R S η c d : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hS : 0 < S) (hc : 0 < c) (hd : 0 < d)
    (hηdef : η = (δ + ε) / 2) (hcR : c * (R - δ) = η - δ) (hdS : d * (S - R) = S - η)
    (hδε : δ < ε) (hεR : ε < R) (hRS : R < S) (hS1 : S < 1) :
    ∀ x : E, ‖x‖ ≤ 1 →
      ‖radialStretch S d⁻¹ (radialStretch η (d / c) (radialStretch δ c x))‖ ≤ 1 := by
  intro x hx
  have hηε : η < ε := by rw [hηdef]; linarith
  have hδη : δ < η := by rw [hηdef]; linarith
  have hηR : η < R := lt_trans hηε hεR
  have hc1 : c ≤ 1 := by
    have hRδ : 0 < R - δ := by linarith
    nlinarith [hcR, hηR]
  have hd1 : 1 ≤ d := by
    have hSR : 0 < S - R := by linarith
    nlinarith [hdS, hηR]
  by_cases h1 : ‖x‖ ≤ δ
  · rw [radialStretch_of_norm_le hδ h1]
    have hxη : ‖x‖ ≤ η := le_trans h1 hδη.le
    rw [radialStretch_of_norm_le hη hxη]
    rw [radialStretch_of_norm_le hS (le_trans hxη (by linarith))]
    exact hx
  · have h1' : δ ≤ ‖x‖ := le_of_lt (lt_of_not_ge h1)
    rw [radialStretch_of_le_norm h1']
    set v : E := ((δ + c * (‖x‖ - δ)) / ‖x‖) • x with hvdef
    have hvn : ‖v‖ = δ + c * (‖x‖ - δ) := by
      rw [hvdef, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact div_mul_cancel₀ _ (ne_of_gt (lt_of_lt_of_le hδ h1'))
    have hvpos : 0 < ‖v‖ := by
      rw [hvn]
      have : 0 ≤ c * (‖x‖ - δ) := mul_nonneg hc.le (by linarith)
      linarith
    have hpos : 0 < δ + c * (‖x‖ - δ) := by rw [← hvn]; exact hvpos
    by_cases h2 : ‖v‖ ≤ η
    · rw [radialStretch_of_norm_le hη h2]
      rw [radialStretch_of_norm_le hS (le_trans h2 (by linarith))]
      rw [hvn]
      have hcb : c * (‖x‖ - δ) ≤ 1 * (‖x‖ - δ) :=
        mul_le_mul_of_nonneg_right hc1 (by linarith)
      linarith
    · have h2' : η ≤ ‖v‖ := le_of_lt (lt_of_not_ge h2)
      rw [radialStretch_of_le_norm h2']
      set w : E := ((η + d / c * (‖v‖ - η)) / ‖v‖) • v with hwdef
      have hwn : ‖w‖ = η + d * (‖x‖ - R) := by
        rw [hwdef, norm_smul, Real.norm_of_nonneg (by positivity), hvn]
        have hkey := key2 (d := d) (η := η) (δ := δ) (R := R) (r := ‖x‖)
          (ne_of_gt hc) hcR
        rw [hkey]
        field_simp
      by_cases h3 : ‖x‖ ≤ S
      · -- regime C: the third stretch fixes the second value, which is at most `S < 1`
        have hwS : ‖w‖ ≤ S := by
          rw [hwn]
          have : d * (‖x‖ - R) ≤ d * (S - R) :=
            mul_le_mul_of_nonneg_left (by linarith) hd.le
          rw [hdS] at this
          linarith
        rw [radialStretch_of_norm_le hS hwS]
        linarith
      · -- regime D: the third stretch returns `‖x‖`
        have h3' : S ≤ ‖x‖ := le_of_lt (lt_of_not_ge h3)
        have hwS : S ≤ ‖w‖ := by
          rw [hwn]
          have : d * (S - R) ≤ d * (‖x‖ - R) :=
            mul_le_mul_of_nonneg_left (by linarith) hd.le
          rw [hdS] at this
          linarith
        rw [norm_radialStretch_of_le_norm hS (inv_pos.mpr hd) hwS, hwn]
        have hkey := key3 (d := d) (η := η) (S := S) (R := R) (r := ‖x‖) (ne_of_gt hd) hdS h3'
        rw [hkey]
        linarith

theorem compression_mapsTo {δ ε R S η c d ρ a : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hS : 0 < S) (hc : 0 < c)
    (hηdef : η = (δ + ε) / 2) (hcR : c * (R - δ) = η - δ)
    (hδε : δ < ε) (hεR : ε < R) (hηε : η < ε) (hερ : ε = ρ) (hηS : η < S)
    (hR : R = a) :
    MapsTo (fun x : E => radialStretch S d⁻¹ (radialStretch η (d / c) (radialStretch δ c x)))
      (closedBall (0 : E) a) (ball (0 : E) ρ) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rw [Metric.mem_ball, dist_zero_right]
  change ‖radialStretch S d⁻¹ (radialStretch η (d / c) (radialStretch δ c x))‖ < ρ
  by_cases h1 : ‖x‖ ≤ δ
  · rw [radialStretch_of_norm_le hδ h1]
    have hxη : ‖x‖ ≤ η := le_trans h1 (by rw [hηdef]; linarith)
    rw [radialStretch_of_norm_le hη hxη]
    rw [radialStretch_of_norm_le hS (le_trans hxη (le_of_lt hηS))]
    linarith [hxη, hηε, hερ]
  · have h1' : δ ≤ ‖x‖ := le_of_lt (lt_of_not_ge h1)
    rw [radialStretch_of_le_norm h1']
    set v : E := ((δ + c * (‖x‖ - δ)) / ‖x‖) • x with hvdef
    have hvn : ‖v‖ = δ + c * (‖x‖ - δ) := by
      rw [hvdef, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact div_mul_cancel₀ _ (ne_of_gt (lt_of_lt_of_le hδ h1'))
    have hy1η : ‖v‖ ≤ η := by
      rw [hvn]
      have hle : c * (‖x‖ - δ) ≤ c * (R - δ) :=
        mul_le_mul_of_nonneg_left (by rw [hR]; linarith) hc.le
      rw [hcR] at hle
      linarith
    rw [radialStretch_of_norm_le hη hy1η]
    rw [radialStretch_of_norm_le hS (le_trans hy1η (le_of_lt hηS))]
    rw [hvn]
    have hle : c * (‖x‖ - δ) ≤ c * (R - δ) :=
      mul_le_mul_of_nonneg_left (by rw [hR]; linarith) hc.le
    rw [hcR] at hle
    linarith [hηε, hερ]

theorem symm_preserves_ball {e : E ≃ₜ E} {b : ℝ} (hb : b < 1)
    (hfix : ∀ x : E, b ≤ ‖x‖ → e x = x) :
    ∀ x : E, ‖x‖ < 1 → ‖e.symm x‖ < 1 := by
  intro x hx
  by_contra h
  push_neg at h
  have hb' : b ≤ ‖e.symm x‖ := le_trans hb.le h
  have hfix' := hfix (e.symm x) hb'
  rw [e.apply_symm_apply] at hfix'
  rw [← hfix'] at h
  linarith

abbrev E4 := EuclideanSpace ℝ (Fin 4)
theorem subsingleton_roundSecond : Subsingleton (EuclideanSpace ℝ (Fin (4 - 4))) := by
  have h : (4 - 4 : ℕ) = 0 := rfl
  rw [h]
  infer_instance
theorem mem_interior_roundCore {x : RoundFactors 4}
    (h1 : ‖x.1‖ < 1) (h2 : ‖x.2‖ < 1) : x ∈ interior (roundCore 4) := by
  have hcont : Continuous (fun y : RoundFactors 4 => ‖y.1‖) :=
    continuous_norm.comp continuous_fst
  have hcont2 : Continuous (fun y : RoundFactors 4 => ‖y.2‖) :=
    continuous_norm.comp continuous_snd
  have hopen : IsOpen {y : RoundFactors 4 | ‖y.1‖ < 1 ∧ ‖y.2‖ < 1} :=
    (isOpen_lt hcont continuous_const).inter (isOpen_lt hcont2 continuous_const)
  exact interior_maximal (by intro y hy; exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩) hopen ⟨h1, h2⟩

attribute [local instance] subsingleton_roundSecond

def roundE4Equiv : RoundFactors 4 ≃ₜ E4 :=
  Homeomorph.prodUnique E4 (EuclideanSpace ℝ (Fin 0))
theorem roundE4Equiv_apply (p : RoundFactors 4) : roundE4Equiv p = p.1 := rfl
theorem roundE4Equiv_symm_apply (y : E4) : roundE4Equiv.symm y = (y, 0) := by
  refine Prod.ext ?_ ?_
  · rfl
  · show ((Homeomorph.prodUnique E4 (EuclideanSpace ℝ (Fin 0))).symm y).2 =
      (0 : EuclideanSpace ℝ (Fin 0))
    rw [Homeomorph.prodUnique_symm_apply_snd]
    exact Subsingleton.elim _ _
theorem roundE4Equiv_symm_image_ball :
    roundE4Equiv.symm '' closedBall (0 : E4) 1 = roundCore 4 := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [roundE4Equiv_symm_apply] using hy
    · rw [roundE4Equiv_symm_apply]
      simp
  · rintro ⟨h1, h2⟩
    refine ⟨p.1, ?_, ?_⟩
    · simpa using h1
    · rw [roundE4Equiv_symm_apply]
      refine Prod.ext rfl ?_
      exact Subsingleton.elim _ _
theorem roundE4Equiv_symm_image_sphere :
    roundE4Equiv.symm '' sphere (0 : E4) 1 = roundAttaching 4 := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [roundE4Equiv_symm_apply] using hy
    · rw [roundE4Equiv_symm_apply]
      simp
  · rintro ⟨h1, h2⟩
    refine ⟨p.1, ?_, ?_⟩
    · simpa using h1
    · rw [roundE4Equiv_symm_apply]
      refine Prod.ext rfl ?_
      exact Subsingleton.elim _ _
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem exists_top_cell_chart
    (h4 : Module.finrank ℝ E = 4) (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 4 R) {s : Finset E} (hs : s ∈ R.faces)
    (hsB : s ∉ (boundaryComplex 4 R).faces) (hcard : s.card = 5)
    (V : TopologicalSpace.Opens E) (htrace : lowerTrace R s ⊆ V)
    (ρ : ℝ) (hρ : 0 < ρ) (hρhalf : ρ < 1 / 2) :
    ∃ c : OpenPartialHomeomorph E4 E,
      c.source = univ ∧
      c '' closedBall (0 : E4) 1 = (derivedNeighborhoodCell R s).space ∧
      c '' sphere (0 : E4) 1 = lowerTrace R s ∧
      c '' closedBall (0 : E4) (2 * ρ) ⊆ interior (derivedNeighborhoodCell R s).space := by
  obtain ⟨c₀, hsrc, _hstar, _hUV, _hVside, _hcell, _htrace, hcore, hattach, _hprev, _hsame⟩ :=
    exists_round_protected_expanded_chart (k := 4) (K := R) hs h4 hR hsB (by omega) (by norm_num)
      univ (V : Set E) ∅ isOpen_univ V.isOpen isClosed_empty
      (by intro x _; trivial) (by simp) htrace
  let e := roundE4Equiv
  have hc₀ : Topology.IsOpenEmbedding (c₀ : RoundFactors 4 → E) :=
    c₀.isOpenEmbedding hsrc
  have hsymm : Topology.IsOpenEmbedding (e.symm : E4 → RoundFactors 4) :=
    e.symm.isOpenEmbedding
  have hcomp : Topology.IsOpenEmbedding (fun x : E4 => c₀ (e.symm x)) :=
    hc₀.comp hsymm
  let c : OpenPartialHomeomorph E4 E := hcomp.toOpenPartialHomeomorph (fun x => c₀ (e.symm x))
  have hcapply (x : E4) : c x = c₀ (e.symm x) :=
    congrFun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply (fun x => c₀ (e.symm x)) hcomp) x
  have hcsrc : c.source = univ :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  have hcimg (S : Set E4) : c '' S = c₀ '' (e.symm '' S) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e.symm x, ⟨x, hx, rfl⟩, (hcapply x).symm⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, hcapply x⟩
  refine ⟨c, hcsrc, ?_, ?_, ?_⟩
  · rw [hcimg, roundE4Equiv_symm_image_ball, hcore]
  · rw [hcimg, roundE4Equiv_symm_image_sphere, hattach]
  · -- the doubled hole
    intro y hy
    rw [hcimg] at hy
    obtain ⟨z, hzS, hzy⟩ := hy
    obtain ⟨w, hwS, hwz⟩ := hzS
    rw [← hzy, ← hwz]
    rw [Metric.mem_closedBall, dist_zero_right] at hwS
    have hlt : ‖w‖ < 1 := by linarith
    have hsymmw : e.symm w = (w, 0) := roundE4Equiv_symm_apply w
    have hy_int : e.symm w ∈ interior (roundCore 4) := by
      refine mem_interior_roundCore ?_ ?_
      · rw [hsymmw]; simpa using hlt
      · rw [hsymmw]; simp
    refine interior_maximal ?_ ?_
      (show c₀ (e.symm w) ∈ c₀ '' interior (roundCore 4) from ⟨e.symm w, hy_int, rfl⟩)
    · intro u hu
      obtain ⟨v, hv, rfl⟩ := hu
      rw [← hcore]
      exact ⟨v, interior_subset hv, rfl⟩
    · exact hc₀.isOpenMap _ isOpen_interior

end DSTopCellShell
