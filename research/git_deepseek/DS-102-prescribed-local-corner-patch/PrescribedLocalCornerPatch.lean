import ActualTransverseCornerChart

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts
open Poincare4D.NormalTubeParallelTransversality
open Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualTransverseSphereCornerChart

namespace Poincare4D.PrescribedLocalCornerPatch

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X)
  (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- The closed square `[-ε,ε] × [-ε,ε]` in the ordinary real product. -/
def closedSquare (ε : ℝ) : Set (ℝ×ℝ) :=
  Icc (-ε) ε ×ˢ Icc (-ε) ε

/-- The larger open square `(-2ε,2ε) × (-2ε,2ε)` in the ordinary real product. -/
def openSquare (ε : ℝ) : Set (ℝ×ℝ) :=
  Ioo (-2*ε) (2*ε) ×ˢ Ioo (-2*ε) (2*ε)

/-- The mixed corner coordinates coming from the EXACT chart formula: the
first coordinate of the `B` curve point and the second coordinate of the `A`
curve point. -/
def mixedCornerCoordinates {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    (z : ℝ×ℝ) : E2×E2 :=
  ((C.chart (B z.2)).1,(C.chart (A z.1)).2)

/-- The complete local prescribed corner patch data. All geometric assertions
are on the true open square; the closed data is exactly the subtype-restricted
closed square. -/
structure PrescribedPatchData {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    (ε : ℝ) (H : (ℝ×ℝ)→X) : Prop where
  formula : ∀z : ℝ×ℝ,
    H z=C.chart.symm ((C.chart (B z.2)).1,(C.chart (A z.1)).2)
  curves_source : ∀τ∈Ioo (-2*ε) (2*ε),
    A τ∈C.chart.source ∧ B τ∈C.chart.source
  coordinates_target : ∀z∈openSquare ε,
    mixedCornerCoordinates O T Q S a b C A B z∈C.chart.target
  smooth_open : ContMDiffOn 𝓘(ℝ,ℝ×ℝ) (𝓡∂ 4) ∞ H (openSquare ε)
  continuous_closed : ContinuousOn H (closedSquare ε)
  closed_embedding : IsClosedEmbedding
    (fun z : {z : ℝ×ℝ // z∈closedSquare ε} => H z.val)
  image_source : ∀z∈openSquare ε,H z∈C.chart.source
  image_tubes : ∀z∈openSquare ε,H z∈(O:Set X)∩Q
  first_edge : ∀τ : ℝ, |τ|≤ε → H (τ,0)=A τ
  second_edge : ∀τ : ℝ, |τ|≤ε → H (0,τ)=B τ
  first_sphere_iff : ∀z∈openSquare ε,
    H z∈range (normalSlice O T a) ↔ z.2=0
  second_sphere_iff : ∀z∈openSquare ε,
    H z∈range (normalSlice Q S b) ↔ z.1=0
  positive_avoids : ∀z∈openSquare ε,0<z.1 → 0<z.2 →
    H z∉range (normalSlice O T a) ∧ H z∉range (normalSlice Q S b)

/-- For every actual simultaneous corner chart and every two globally smooth
injective prescribed curves through its center, one in each original slice,
there is a genuine positive radius and a local corner patch with the exact
mixed inverse-chart formula, smooth parametrization on the larger open square,
closed embedding of the closed square, exact prescribed edges and exact
original sphere-locus equivalences. -/
theorem exists_prescribed_local_corner_patch {p : X}
    (C : ActualCornerChart O T Q S a b p)
    (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hAinj : Injective A) (hBinj : Injective B)
    (hA0 : A 0=p) (hB0 : B 0=p)
    (hAfirst : ∀τ : ℝ,A τ∈range (normalSlice O T a))
    (hBsecond : ∀τ : ℝ,B τ∈range (normalSlice Q S b)) :
    ∃ε : ℝ,0<ε ∧ ∃H : (ℝ×ℝ)→X,
      PrescribedPatchData O T Q S a b C A B ε H := by
  have hAc : Continuous A := hA.continuous
  have hBc : Continuous B := hB.continuous
  -- Actual open source neighborhoods of the two prescribed curves at zero.
  have hAopen : IsOpen (A ⁻¹' C.chart.source) := C.chart.open_source.preimage hAc
  have hA0src : (0:ℝ) ∈ A ⁻¹' C.chart.source := by
    change A 0 ∈ C.chart.source
    rw [hA0]
    exact C.mem_source
  obtain ⟨δA, hδApos, hδA⟩ := Metric.mem_nhds_iff.mp (hAopen.mem_nhds hA0src)
  have hBopen : IsOpen (B ⁻¹' C.chart.source) := C.chart.open_source.preimage hBc
  have hB0src : (0:ℝ) ∈ B ⁻¹' C.chart.source := by
    change B 0 ∈ C.chart.source
    rw [hB0]
    exact C.mem_source
  obtain ⟨δB, hδBpos, hδB⟩ := Metric.mem_nhds_iff.mp (hBopen.mem_nhds hB0src)
  -- The mixed coordinate map is continuous at the origin.
  have hB2c : ContinuousAt (fun z : ℝ×ℝ => B z.2) (0,0) :=
    hBc.continuousAt.comp continuous_snd.continuousAt
  have hA1c : ContinuousAt (fun z : ℝ×ℝ => A z.1) (0,0) :=
    hAc.continuousAt.comp continuous_fst.continuousAt
  have hchartB : ContinuousAt (fun z : ℝ×ℝ => C.chart (B z.2)) (0,0) := by
    have hg : ContinuousAt (fun x : X => C.chart x) (B 0) := by
      rw [hB0]
      exact C.chart.continuousAt C.mem_source
    simpa only [Function.comp_def] using
      hg.comp (f := fun z : ℝ×ℝ => B z.2) (x := (0,0)) hB2c
  have hchartA : ContinuousAt (fun z : ℝ×ℝ => C.chart (A z.1)) (0,0) := by
    have hg : ContinuousAt (fun x : X => C.chart x) (A 0) := by
      rw [hA0]
      exact C.chart.continuousAt C.mem_source
    simpa only [Function.comp_def] using
      hg.comp (f := fun z : ℝ×ℝ => A z.1) (x := (0,0)) hA1c
  have hmix_cont : ContinuousAt (mixedCornerCoordinates O T Q S a b C A B) (0,0) :=
    hchartB.fst.prodMk hchartA.snd
  have hmix0 : mixedCornerCoordinates O T Q S a b C A B (0,0) = 0 := by
    simp [mixedCornerCoordinates, hA0, hB0, C.center_eq]
  have htarget0 : mixedCornerCoordinates O T Q S a b C A B (0,0) ∈ C.chart.target := by
    rw [hmix0]
    simpa only [C.center_eq] using C.chart.map_source C.mem_source
  obtain ⟨ρ, hρpos, hρ⟩ := Metric.mem_nhds_iff.mp
    (hmix_cont.preimage_mem_nhds (C.chart.open_target.mem_nhds htarget0))
  -- Genuine positive radius for both source and target containments.
  let ε : ℝ := min δA (min δB ρ) / 4
  have hεpos : 0 < ε := by
    dsimp only [ε]
    exact div_pos (lt_min hδApos (lt_min hδBpos hρpos)) (by norm_num)
  have hε2A : 2*ε < δA := by
    have hmin : 0 < min δA (min δB ρ) := lt_min hδApos (lt_min hδBpos hρpos)
    have h1 : 2*ε = min δA (min δB ρ) / 2 := by
      dsimp only [ε]; ring
    rw [h1]
    have h2 : min δA (min δB ρ) / 2 < min δA (min δB ρ) := by nlinarith
    exact lt_of_lt_of_le h2 (min_le_left _ _)
  have hε2B : 2*ε < δB := by
    have hmin : 0 < min δA (min δB ρ) := lt_min hδApos (lt_min hδBpos hρpos)
    have h1 : 2*ε = min δA (min δB ρ) / 2 := by
      dsimp only [ε]; ring
    rw [h1]
    have h2 : min δA (min δB ρ) / 2 < min δA (min δB ρ) := by nlinarith
    exact lt_of_lt_of_le h2 (le_trans (min_le_right δA (min δB ρ)) (min_le_left δB ρ))
  have hε2ρ : 2*ε < ρ := by
    have hmin : 0 < min δA (min δB ρ) := lt_min hδApos (lt_min hδBpos hρpos)
    have h1 : 2*ε = min δA (min δB ρ) / 2 := by
      dsimp only [ε]; ring
    rw [h1]
    have h2 : min δA (min δB ρ) / 2 < min δA (min δB ρ) := by nlinarith
    exact lt_of_lt_of_le h2 (le_trans (min_le_right δA (min δB ρ)) (min_le_right δB ρ))
  have hsrc_abs : ∀τ : ℝ, |τ| < 2*ε →
      A τ ∈ C.chart.source ∧ B τ ∈ C.chart.source := by
    intro τ hτ
    have hτA : τ ∈ Metric.ball (0:ℝ) δA := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact lt_trans hτ hε2A
    have hτB : τ ∈ Metric.ball (0:ℝ) δB := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact lt_trans hτ hε2B
    exact ⟨hδA hτA, hδB hτB⟩
  have hsrc_open : ∀τ∈Ioo (-2*ε) (2*ε),
      A τ ∈ C.chart.source ∧ B τ ∈ C.chart.source := by
    intro τ hτ
    apply hsrc_abs τ
    rw [abs_lt]
    exact ⟨by linarith [hτ.1], hτ.2⟩
  have hmem_open_abs : ∀ {z : ℝ×ℝ}, z ∈ openSquare ε →
      |z.1| < 2*ε ∧ |z.2| < 2*ε := by
    intro z hz
    constructor
    · rw [abs_lt]
      exact ⟨by linarith [hz.1.1], hz.1.2⟩
    · rw [abs_lt]
      exact ⟨by linarith [hz.2.1], hz.2.2⟩
  -- Actual target containment on the larger open square.
  have htgt : ∀z ∈ openSquare ε,
      mixedCornerCoordinates O T Q S a b C A B z ∈ C.chart.target := by
    intro z hz
    apply hρ
    rw [Metric.mem_ball, Prod.dist_eq]
    have hz1 : dist z.1 0 < ρ := by
      rw [Real.dist_eq, sub_zero]
      exact lt_trans (hmem_open_abs hz).1 hε2ρ
    have hz2 : dist z.2 0 < ρ := by
      rw [Real.dist_eq, sub_zero]
      exact lt_trans (hmem_open_abs hz).2 hε2ρ
    exact max_lt hz1 hz2
  -- The exact global inverse-chart formula.
  let H : (ℝ×ℝ)→X := fun z =>
    C.chart.symm ((C.chart (B z.2)).1,(C.chart (A z.1)).2)
  have hHsrc : ∀z ∈ openSquare ε, H z ∈ C.chart.source := by
    intro z hz
    exact C.chart.map_target (htgt z hz)
  have hHchart : ∀z ∈ openSquare ε,
      C.chart (H z) = mixedCornerCoordinates O T Q S a b C A B z := by
    intro z hz
    exact C.chart.right_inv (htgt z hz)
  -- Chart injectivity on its genuine source.
  have hchart_inj : ∀ {x y : X}, x ∈ C.chart.source → y ∈ C.chart.source →
      C.chart x = C.chart y → x = y := by
    intro x y hx hy hxy
    calc x = C.chart.symm (C.chart x) := (C.chart.left_inv hx).symm
      _ = C.chart.symm (C.chart y) := by rw [hxy]
      _ = y := C.chart.left_inv hy
  -- Smoothness on the larger open square.
  have hsnd : ContMDiff 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,ℝ) ∞ (fun z : ℝ×ℝ => z.2) :=
    ContinuousLinearMap.contMDiff (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hfst : ContMDiff 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,ℝ) ∞ (fun z : ℝ×ℝ => z.1) :=
    ContinuousLinearMap.contMDiff (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hB_snd : ContMDiffOn 𝓘(ℝ,ℝ×ℝ) (𝓡∂ 4) ∞
      (fun z : ℝ×ℝ => B z.2) (openSquare ε) :=
    (hB.comp hsnd).contMDiffOn
  have hA_fst : ContMDiffOn 𝓘(ℝ,ℝ×ℝ) (𝓡∂ 4) ∞
      (fun z : ℝ×ℝ => A z.1) (openSquare ε) :=
    (hA.comp hfst).contMDiffOn
  have hchartB_sm : ContMDiffOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2×E2) ∞
      (fun z : ℝ×ℝ => C.chart (B z.2)) (openSquare ε) :=
    C.smooth.comp hB_snd (fun z hz =>
      (hsrc_abs z.2 (hmem_open_abs hz).2).2)
  have hchartA_sm : ContMDiffOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2×E2) ∞
      (fun z : ℝ×ℝ => C.chart (A z.1)) (openSquare ε) :=
    C.smooth.comp hA_fst (fun z hz =>
      (hsrc_abs z.1 (hmem_open_abs hz).1).1)
  have hm1 : ContMDiffOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) ∞
      (fun z : ℝ×ℝ => (C.chart (B z.2)).1) (openSquare ε) :=
    (ContinuousLinearMap.contMDiff (ContinuousLinearMap.fst ℝ E2 E2)).comp_contMDiffOn
      hchartB_sm
  have hm2 : ContMDiffOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) ∞
      (fun z : ℝ×ℝ => (C.chart (A z.1)).2) (openSquare ε) :=
    (ContinuousLinearMap.contMDiff (ContinuousLinearMap.snd ℝ E2 E2)).comp_contMDiffOn
      hchartA_sm
  have hmix_sm : ContMDiffOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2×E2) ∞
      (mixedCornerCoordinates O T Q S a b C A B) (openSquare ε) :=
    hm1.prodMk_space hm2
  have hHsm : ContMDiffOn 𝓘(ℝ,ℝ×ℝ) (𝓡∂ 4) ∞ H (openSquare ε) := by
    have hcomp := C.inverse_smooth.comp hmix_sm (fun z hz => htgt z hz)
    change ContMDiffOn 𝓘(ℝ,ℝ×ℝ) (𝓡∂ 4) ∞
      (fun z : ℝ×ℝ => C.chart.symm
        ((C.chart (B z.2)).1,(C.chart (A z.1)).2)) (openSquare ε)
    simpa only [mixedCornerCoordinates, Function.comp_def] using hcomp
  have hKW : closedSquare ε ⊆ openSquare ε := by
    intro z hz
    change z.1 ∈ Ioo (-2*ε) (2*ε) ∧ z.2 ∈ Ioo (-2*ε) (2*ε)
    rw [closedSquare, mem_prod] at hz
    exact ⟨⟨by linarith [hz.1.1, hεpos], by linarith [hz.1.2, hεpos]⟩,
      ⟨by linarith [hz.2.1, hεpos], by linarith [hz.2.2, hεpos]⟩⟩
  -- Injectivity of the subtype-restricted closed square map.
  have hinj : Injective (fun z : {z : ℝ×ℝ // z∈closedSquare ε} => H z.val) := by
    intro z z' heq
    apply Subtype.ext
    have hzW : z.val ∈ openSquare ε := hKW z.property
    have hzW' : z'.val ∈ openSquare ε := hKW z'.property
    have heq' : H z.val = H z'.val := heq
    have hmixeq : mixedCornerCoordinates O T Q S a b C A B z.val =
        mixedCornerCoordinates O T Q S a b C A B z'.val := by
      calc mixedCornerCoordinates O T Q S a b C A B z.val
          = C.chart (H z.val) := (hHchart z.val hzW).symm
        _ = C.chart (H z'.val) := by rw [heq']
        _ = mixedCornerCoordinates O T Q S a b C A B z'.val := hHchart z'.val hzW' 
    have hs : z.val.1 = z'.val.1 := by
      have h2 : (C.chart (A z.val.1)).2 = (C.chart (A z'.val.1)).2 := by
        have h := congrArg Prod.snd hmixeq
        simpa only [mixedCornerCoordinates] using h
      have hsa : A z.val.1 ∈ C.chart.source :=
        (hsrc_abs z.val.1 (hmem_open_abs hzW).1).1
      have hsa' : A z'.val.1 ∈ C.chart.source :=
        (hsrc_abs z'.val.1 (hmem_open_abs hzW').1).1
      have h1 : (C.chart (A z.val.1)).1 = 0 :=
        (C.first_zero_iff _ hsa).mpr (hAfirst _)
      have h1' : (C.chart (A z'.val.1)).1 = 0 :=
        (C.first_zero_iff _ hsa').mpr (hAfirst _)
      have hchart_eq : C.chart (A z.val.1) = C.chart (A z'.val.1) :=
        Prod.ext (h1.trans h1'.symm) h2
      exact hAinj (hchart_inj hsa hsa' hchart_eq)
    have ht : z.val.2 = z'.val.2 := by
      have h1 : (C.chart (B z.val.2)).1 = (C.chart (B z'.val.2)).1 := by
        have h := congrArg Prod.fst hmixeq
        simpa only [mixedCornerCoordinates] using h
      have htb : B z.val.2 ∈ C.chart.source :=
        (hsrc_abs z.val.2 (hmem_open_abs hzW).2).2
      have htb' : B z'.val.2 ∈ C.chart.source :=
        (hsrc_abs z'.val.2 (hmem_open_abs hzW').2).2
      have h2 : (C.chart (B z.val.2)).2 = 0 :=
        (C.second_zero_iff _ htb).mpr (hBsecond _)
      have h2' : (C.chart (B z'.val.2)).2 = 0 :=
        (C.second_zero_iff _ htb').mpr (hBsecond _)
      have hchart_eq : C.chart (B z.val.2) = C.chart (B z'.val.2) :=
        Prod.ext h1 (h2.trans h2'.symm)
      exact hBinj (hchart_inj htb htb' hchart_eq)
    exact Prod.ext hs ht
  have hclosed_cont : Continuous (fun z : {z : ℝ×ℝ // z∈closedSquare ε} => H z.val) := by
    have hcontOn : ContinuousOn H (closedSquare ε) := hHsm.continuousOn.mono hKW
    exact hcontOn.comp_continuous continuous_subtype_val (fun z => z.property)
  have hKcompact : IsCompact (closedSquare ε) := isCompact_Icc.prod isCompact_Icc
  haveI : CompactSpace {z : ℝ×ℝ // z∈closedSquare ε} :=
    isCompact_iff_compactSpace.mp hKcompact
  -- Exact sphere-locus equivalences on the true open square.
  have hfirst_iff : ∀z∈openSquare ε,
      H z ∈ range (normalSlice O T a) ↔ z.2 = 0 := by
    intro z hz
    constructor
    · intro hzrange
      have hHz : H z ∈ C.chart.source := hHsrc z hz
      have hcoord : (C.chart (H z)).1 = 0 :=
        (C.first_zero_iff _ hHz).mpr hzrange
      have hfirst : (C.chart (B z.2)).1 = 0 := by
        have h := congrArg Prod.fst (hHchart z hz)
        rw [hcoord] at h
        simpa only [mixedCornerCoordinates] using h.symm
      have hBsrc : B z.2 ∈ C.chart.source :=
        (hsrc_abs z.2 (hmem_open_abs hz).2).2
      have hsecond : (C.chart (B z.2)).2 = 0 :=
        (C.second_zero_iff _ hBsrc).mpr (hBsecond z.2)
      have hchart_eq : C.chart (B z.2) = C.chart p := by
        rw [C.center_eq]
        exact Prod.ext hfirst hsecond
      have hBeq : B z.2 = p := hchart_inj hBsrc C.mem_source hchart_eq
      exact hBinj (by rw [hBeq, hB0])
    · intro hz2
      have hHz : H z ∈ C.chart.source := hHsrc z hz
      refine (C.first_zero_iff _ hHz).mp ?_
      rw [hHchart z hz]
      simp only [mixedCornerCoordinates, hz2, hB0, C.center_eq]
      rfl
  have hsecond_iff : ∀z∈openSquare ε,
      H z ∈ range (normalSlice Q S b) ↔ z.1 = 0 := by
    intro z hz
    constructor
    · intro hzrange
      have hHz : H z ∈ C.chart.source := hHsrc z hz
      have hcoord : (C.chart (H z)).2 = 0 :=
        (C.second_zero_iff _ hHz).mpr hzrange
      have hsecond : (C.chart (A z.1)).2 = 0 := by
        have h := congrArg Prod.snd (hHchart z hz)
        rw [hcoord] at h
        simpa only [mixedCornerCoordinates] using h.symm
      have hAsrc : A z.1 ∈ C.chart.source :=
        (hsrc_abs z.1 (hmem_open_abs hz).1).1
      have hfirst : (C.chart (A z.1)).1 = 0 :=
        (C.first_zero_iff _ hAsrc).mpr (hAfirst z.1)
      have hchart_eq : C.chart (A z.1) = C.chart p := by
        rw [C.center_eq]
        exact Prod.ext hfirst hsecond
      have hAeq : A z.1 = p := hchart_inj hAsrc C.mem_source hchart_eq
      exact hAinj (by rw [hAeq, hA0])
    · intro hz1
      have hHz : H z ∈ C.chart.source := hHsrc z hz
      refine (C.second_zero_iff _ hHz).mp ?_
      rw [hHchart z hz]
      simp only [mixedCornerCoordinates, hz1, hA0, C.center_eq]
      rfl
  have hpositive : ∀z∈openSquare ε,0<z.1 → 0<z.2 →
      H z∉range (normalSlice O T a) ∧ H z∉range (normalSlice Q S b) := by
    intro z hz h1 h2
    constructor
    · intro hzrange
      have hz0 := (hfirst_iff z hz).mp hzrange
      linarith
    · intro hzrange
      have hz0 := (hsecond_iff z hz).mp hzrange
      linarith
  refine ⟨ε, hεpos, H, ?_⟩
  refine
    { formula := ?_
      curves_source := hsrc_open
      coordinates_target := htgt
      smooth_open := hHsm
      continuous_closed := ?_
      closed_embedding := ?_
      image_source := hHsrc
      image_tubes := ?_
      first_edge := ?_
      second_edge := ?_
      first_sphere_iff := hfirst_iff
      second_sphere_iff := hsecond_iff
      positive_avoids := hpositive }
  · intro z
    rfl
  · exact hHsm.continuousOn.mono hKW
  · exact (IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap).mpr
      ⟨hclosed_cont, hinj, hclosed_cont.isClosedMap⟩
  · intro z hz
    exact C.source_subset (hHsrc z hz)
  · intro τ hτ
    have hτ2 : |τ| < 2*ε := lt_of_le_of_lt hτ (by linarith)
    have hsrcA : A τ ∈ C.chart.source := (hsrc_abs τ hτ2).1
    have hzero : (C.chart (A τ)).1 = 0 :=
      (C.first_zero_iff _ hsrcA).mpr (hAfirst τ)
    have hB0c : (C.chart (B 0)).1 = 0 := by
      rw [hB0, C.center_eq]
      rfl
    show C.chart.symm ((C.chart (B 0)).1,(C.chart (A τ)).2) = A τ
    have hp : ((C.chart (B 0)).1,(C.chart (A τ)).2) = C.chart (A τ) :=
      Prod.ext (by rw [hB0c, hzero]) rfl
    rw [hp, C.chart.left_inv hsrcA]
  · intro τ hτ
    have hτ2 : |τ| < 2*ε := lt_of_le_of_lt hτ (by linarith)
    have hsrcB : B τ ∈ C.chart.source := (hsrc_abs τ hτ2).2
    have hzero : (C.chart (B τ)).2 = 0 :=
      (C.second_zero_iff _ hsrcB).mpr (hBsecond τ)
    have hA0c : (C.chart (A 0)).2 = 0 := by
      rw [hA0, C.center_eq]
      rfl
    show C.chart.symm ((C.chart (B τ)).1,(C.chart (A 0)).2) = B τ
    have hp : ((C.chart (B τ)).1,(C.chart (A 0)).2) = C.chart (B τ) :=
      Prod.ext rfl (by rw [hA0c, hzero])
    rw [hp, C.chart.left_inv hsrcB]

end Poincare4D.PrescribedLocalCornerPatch
