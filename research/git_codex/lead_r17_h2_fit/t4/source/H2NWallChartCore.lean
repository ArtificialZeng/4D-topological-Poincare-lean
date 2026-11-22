import H2NWallReadR2
import E1AActiveChart

/-! T4(a), core: horizontal projections and unified wall/rim chart builder
(physical boundary rim, wall interior, inward cap rim) over either end. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance widthTwo_lt'' : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩

private theorem surj_of_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {L : E →L[ℝ] ℝ} (h : L ≠ 0) : Surjective L := by
  obtain ⟨v,hv⟩ : ∃ v, L v ≠ 0 := by by_contra hc; push Not at hc; exact h (ContinuousLinearMap.ext hc)
  exact fun r => ⟨(r / L v) • v,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ r hv]⟩

private theorem surj_pair_of_split {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {L : E →L[ℝ] ℝ × ℝ} {w₁ w₂ : E}
    (h₁ : (L w₁).1 ≠ 0) (h₁' : (L w₁).2 = 0)
    (h₂ : (L w₂).1 = 0) (h₂' : (L w₂).2 ≠ 0) : Surjective L := by
  intro p
  refine ⟨(p.1 / (L w₁).1) • w₁ + (p.2 / (L w₂).2) • w₂,?_⟩
  rw [map_add,map_smul,map_smul]
  exact Prod.ext (by change (p.1 / (L w₁).1) * (L w₁).1 + (p.2 / (L w₂).2) * (L w₂).1 = p.1; rw [div_mul_cancel₀ _ h₁,h₂,mul_zero,add_zero])
    (by change (p.1 / (L w₁).1) * (L w₁).2 + (p.2 / (L w₂).2) * (L w₂).2 = p.2; rw [h₁',mul_zero,zero_add,div_mul_cancel₀ _ h₂'])

/-- Horizontal projection of `W U` into `P`. -/
def basePt (y : W U) : P := y.val.1

theorem basePt_smooth : ContMDiff nativeModel 𝓘(ℝ,Euclidean4) ∞ (basePt (U := U)) :=
  contMDiff_fst.comp (contMDiff_subtype_val (U := CappedBoundary.cappedOpen U))

/-- Local horizontal projection into `U`, smooth on the open set `backedByCap U`. -/
def capPt (u₀ : U) (y : W U) : U := by classical exact if h : y.val.1 ∈ U then ⟨y.val.1,h⟩ else u₀

@[simp] theorem capPt_val (u₀ : U) {y : W U} (hy : y ∈ backedByCap U) :
    (capPt u₀ y).val = y.val.1 := by have hy' : y.val.1 ∈ U := hy; simp [capPt,dite_eq_left hy']

theorem capPt_smoothAt (u₀ : U) {y : W U} (hy : y ∈ backedByCap U) :
    ContMDiffAt nativeModel 𝓘(ℝ,Euclidean4) ∞ (capPt u₀) y := by
  have hcont : ContinuousAt (capPt u₀) y := by
    rw [IsInducing.subtypeVal.continuousAt_iff]
    apply (basePt_smooth (U := U)).continuous.continuousAt.congr
    filter_upwards [(backedByCap_open U).mem_nhds hy] with z hz
    exact (capPt_val u₀ hz).symm
  rw [contMDiffAt_iff]
  refine ⟨hcont,?_⟩
  have hbase := (contMDiffAt_iff.mp (basePt_smooth (U := U) y)).2
  have hmem : ∀ᶠ z in 𝓝 (extChartAt nativeModel y y),
      (extChartAt nativeModel y).symm z ∈ backedByCap U := by
    apply (continuousAt_extChartAt_symm (I := nativeModel) y).eventually
    rw [(extChartAt nativeModel y).left_inv (mem_extChartAt_source y)]
    exact (backedByCap_open U).mem_nhds hy
  have hcv : (capPt u₀ y).val = y.val.1 := capPt_val u₀ hy
  have heq : (extChartAt 𝓘(ℝ,Euclidean4) (capPt u₀ y) ∘ capPt u₀ ∘
      (extChartAt nativeModel y).symm) =ᶠ[𝓝 (extChartAt nativeModel y y)]
      (extChartAt 𝓘(ℝ,Euclidean4) (basePt (U := U) y) ∘ basePt (U := U) ∘
        (extChartAt nativeModel y).symm) := by
    filter_upwards [hmem] with z hz
    change chartAt Euclidean4 (capPt u₀ y).val (capPt u₀ ((extChartAt nativeModel y).symm z)).val =
      chartAt Euclidean4 y.val.1 ((extChartAt nativeModel y).symm z).val.1
    rw [hcv,capPt_val u₀ hz]
  exact hbase.congr_of_eventuallyEq (nhdsWithin_le_nhds heq) heq.self_of_nhds

/-- Smoothness of `t ↦ projIcc 0 2 (a + t)` into `WidthTwo` at `t = 0` when `0 < a < 2`. -/
private theorem widthTwo_shift_smoothAt {a : WidthTwo} (ha0 : 0 < (a:ℝ)) (ha2 : (a:ℝ) < 2) :
    ContMDiffAt 𝓘(ℝ) (𝓡∂ 1) ∞
      (fun t : ℝ => (projIcc (0:ℝ) 2 (by norm_num) ((a:ℝ) + t) : WidthTwo)) 0 := by
  let g : ℝ → WidthTwo := fun t => projIcc (0:ℝ) 2 (by norm_num) ((a:ℝ) + t)
  have hga : g 0 = a := Subtype.ext (by simp [g,projIcc_of_mem (by norm_num : (0:ℝ) ≤ 2) a.property])
  have hgc : ContinuousAt g 0 :=
    (continuous_projIcc.comp (continuous_const.add continuous_id)).continuousAt
  rw [contMDiffAt_iff]
  refine ⟨hgc,?_⟩
  have hopen : IsOpen {t : ℝ | (a:ℝ) + t ∈ Ioo (0:ℝ) 2} :=
    isOpen_Ioo.preimage (continuous_const.add continuous_id)
  have h0 : (0:ℝ) ∈ {t : ℝ | (a:ℝ) + t ∈ Ioo (0:ℝ) 2} := by simpa using And.intro ha0 ha2
  have heq : (extChartAt (𝓡∂ 1) (g 0) ∘ g ∘ (extChartAt 𝓘(ℝ) (0:ℝ)).symm) =ᶠ[𝓝 (0:ℝ)]
      (fun t : ℝ => shellOne ((a:ℝ) + t)) := by
    filter_upwards [hopen.mem_nhds h0] with t ht
    have hgt : (g t : ℝ) = (a:ℝ) + t :=
      congrArg Subtype.val (projIcc_of_mem (by norm_num : (0:ℝ) ≤ 2) ⟨ht.1.le,ht.2.le⟩)
    change extChartAt (𝓡∂ 1) (g 0) (g t) = shellOne ((a:ℝ) + t)
    rw [hga,extChartAt,Icc_chartedSpaceChartAt_of_le_top ha2]
    apply PiLp.ext
    intro i
    fin_cases i
    change (g t : ℝ) - 0 = (a:ℝ) + t
    rw [sub_zero,hgt]
  exact ((shellOne.contDiff.comp (contDiff_const.add contDiff_id)).contDiffAt.contDiffWithinAt).congr_of_eventuallyEq
    (nhdsWithin_le_nhds heq) heq.self_of_nhds

theorem slab_indoor_not_boundary {p : P ⊕ U} {a : WidthTwo}
    (ha0 : 0 < (a:ℝ)) (ha2 : (a:ℝ) < 2) :
    (boundaryCollar U).map (p,a) ∉ cylinderBoundary U := by
  intro h
  have hz := (physicalDepth_zero_iff ((boundaryCollar U).map (p,a))).2 h
  cases p
  · change ((a:ℝ)/8) * (1-(a:ℝ)/8) = 0 at hz
    exact (mul_pos (by linarith : 0 < (a:ℝ)/8) (by linarith : 0 < 1-(a:ℝ)/8)).ne' hz
  · change (1-(a:ℝ)/8) * (1-(1-(a:ℝ)/8)) = 0 at hz
    exact (mul_pos (by linarith : 0 < 1-(a:ℝ)/8) (by linarith : 0 < 1-(1-(a:ℝ)/8))).ne' hz

/-- Smooth physical-boundary chart from a local smooth horizontal inequality
transverse to the physical boundary (both bottom and top ends). -/
private theorem physical_rim_chart {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
    {T : Set (W U)} (j : M → W U)
    (hj : ContMDiff 𝓘(ℝ,Euclidean4) nativeModel ∞ j)
    (hside : ∀ q, j q ∈ cylinderBoundary U) (p : M) (hpT : j p ∈ T)
    (g : W U → ℝ) (hg0 : g (j p) = 0)
    (hgsm : ∀ᶠ y in 𝓝 (j p), ContMDiffAt nativeModel 𝓘(ℝ) ∞ g y)
    (hreg : mvfderiv 𝓘(ℝ,Euclidean4) (g ∘ j) p ≠ 0)
    (hread : ∀ᶠ y in 𝓝 (j p), y ∈ T ↔ 0 ≤ g y) :
    HasMarkChart (⟨j p,hpT⟩ : T) := by
  let x : T := ⟨j p,hpT⟩
  let e := extChartAt nativeModel (j p)
  let z : ShellE := e (j p)
  let f : ShellE → ℝ := g ∘ e.symm
  obtain ⟨V,hzV,hV⟩ := e1a_open_before_extChart (inter_mem hgsm hread)
  have ht : (V : Set ShellE) ∩ range nativeModel ⊆ e.target := fun u hu => (hV u hu).1
  have hzE : z ∈ range nativeModel :=
    extChartAt_target_subset_range (j p) (e.map_source (mem_extChartAt_source (j p)))
  have hz₀ : z.2 0 = 0 := (e1a_mem_boundary_iff_normal_zero (j p)).1 (hside p)
  have hcont : ContDiffOn ℝ ∞ f ((V : Set ShellE) ∩ range nativeModel) := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (show ContMDiffOn nativeModel 𝓘(ℝ) ∞ g {y | ContMDiffAt nativeModel 𝓘(ℝ) ∞ g y}
      from fun _ hy => ContMDiffAt.contMDiffWithinAt hy).comp
      ((contMDiffOn_extChartAt_symm (j p)).mono ht) (fun u hu => (hV u hu).2.1)
  obtain ⟨A,hA,hzA,hAV,G,hG,hGf⟩ := e1a_extend_native V.isOpen hzV hz₀ hcont
  have hr : Surjective (fderiv ℝ (fun u => (G u,shellNormal u)) z) :=
    e1a_boundary_derivative (c := (0:ℝ)) j hj hside p hreg hA hzA hG
      (fun u hu => (hGf hu).trans (sub_zero _).symm)
  obtain ⟨Φ,hzΦ,hΦA,hΦ⟩ := e1a_pair_coordinates hA hzA hG hr (ContinuousLinearEquiv.refl ℝ ℝ)
  refine ⟨{j p},⟨shellLocalChartOfNative x Φ hzΦ (fun u hu => ht ⟨hAV (hΦA hu.1),hu.2⟩) ?_ ?_ ?_⟩⟩
  · intro u hu
    rw [(hΦ u hu).2,mem_native_range]
  · intro u hu
    rw [(hΦ u hu.1).1,hGf ⟨hΦA hu.1,hu.2⟩]
    exact (hV u ⟨hAV (hΦA hu.1),hu.2⟩).2.2
  · change ((Φ z).1 0 = 0 ∧ (Φ z).2 0 = 0) ↔ j p ∈ ({j p} : Set (W U))
    have hfz : f z = 0 := by
      change g (e.symm (e (j p))) = 0
      rw [e.left_inv (mem_extChartAt_source (j p)),hg0]
    rw [(hΦ z hzΦ).1,(hΦ z hzΦ).2,hz₀,hGf ⟨hzA,hzE⟩,hfz]
    exact iff_of_true ⟨rfl,rfl⟩ rfl

/-- Unified wall-and-rim chart constructor for a short slab over either end:
handles the physical boundary rim (`a = 0`), wall interior (`0 < a < d`),
and inward cap rim (`a = d`). -/
theorem slab_wall_rim_chart_general (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole)
    {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
    {T : Set (W U)} (x : T) (p : M) (a : WidthTwo) (ha : a ≤ shortDepth O i)
    (strip : M × WidthTwo → W U)
    (hstrip_sm : ContMDiff (𝓘(ℝ,Euclidean4).prod (𝓡∂ 1)) nativeModel ∞ strip)
    (hx : x.val = strip (p,a))
    (hstrip_bdry : ∀ q, strip (q,collarZero) ∈ cylinderBoundary U)
    (hstrip_ht : ∀ q (b : WidthTwo), slabHeight O i j (strip (q,b)) = (b:ℝ)/(shortDepth O i:ℝ))
    (hnotb : 0 < (a:ℝ) → strip (p,a) ∉ cylinderBoundary U)
    (g : W U → ℝ) (hg0 : g (strip (p,a)) = 0)
    (hgsm : ∀ᶠ y in 𝓝 (strip (p,a)), ContMDiffAt nativeModel 𝓘(ℝ) ∞ g y)
    (hgs : ∀ q (b : WidthTwo), g (strip (q,b)) = g (strip (q,a)))
    (hreg : mvfderiv 𝓘(ℝ,Euclidean4) (fun q => g (strip (q,a))) p ≠ 0)
    (hread : ∀ᶠ y in 𝓝 (strip (p,a)), y ∈ T ↔ 0 ≤ g y ∧ 0 ≤ 1 - slabHeight O i j y) :
    HasMarkChart x := by
  rcases x with ⟨xv,hxT⟩
  dsimp only at hx
  subst hx
  let d := shortDepth O i
  have hd0 : 0 < (d:ℝ) := shortDepth_pos O i
  have hd2 : (d:ℝ) < 2 := mark_slab_depth_lt_two O i
  have ha2 : (a:ℝ) < 2 := lt_of_le_of_lt (show (a:ℝ) ≤ (d:ℝ) from ha) hd2
  have hht_x : slabHeight O i j (strip (p,a)) = (a:ℝ)/(d:ℝ) := hstrip_ht p a
  by_cases ha0 : (a:ℝ) = 0
  · have hzero : a = collarZero := Subtype.ext ha0
    subst hzero
    have hlt1 : 0 < 1 - slabHeight O i j (strip (p,collarZero)) := by
      rw [hht_x,ha0,zero_div]; norm_num
    have hread1 : ∀ᶠ y in 𝓝 (strip (p,collarZero)), y ∈ T ↔ 0 ≤ g y := by
      have hpos : ∀ᶠ y in 𝓝 (strip (p,collarZero)), 0 < 1 - slabHeight O i j y :=
        ((contMDiff_const.sub (slabHeight_smooth O i j)).continuous.continuousAt).eventually
          (lt_mem_nhds hlt1)
      filter_upwards [hread,hpos] with y hy hp
      exact hy.trans (and_iff_left hp.le)
    let j₀ : M → W U := fun q => strip (q,collarZero)
    have hj₀ : ContMDiff 𝓘(ℝ,Euclidean4) nativeModel ∞ j₀ :=
      hstrip_sm.comp (contMDiff_id.prodMk contMDiff_const)
    exact physical_rim_chart j₀ hj₀ hstrip_bdry p hxT g hg0 hgsm hreg hread1
  have hapos : 0 < (a:ℝ) := lt_of_le_of_ne a.property.1 (Ne.symm ha0)
  have hnb : strip (p,a) ∉ cylinderBoundary U := hnotb hapos
  let s : M → W U := fun q => strip (q,a)
  have hs : ContMDiff 𝓘(ℝ,Euclidean4) nativeModel ∞ s :=
    hstrip_sm.comp (contMDiff_id.prodMk contMDiff_const)
  have hgx : MDifferentiableAt nativeModel 𝓘(ℝ) g (s p) :=
    hgsm.self_of_nhds.mdifferentiableAt (by simp)
  by_cases had : a < d
  · have hlt1 : 0 < 1 - slabHeight O i j (s p) := by
      rw [hht_x,sub_pos,div_lt_one hd0]; exact had
    have hread1 : ∀ᶠ y in 𝓝 (s p), y ∈ T ↔ 0 ≤ g y := by
      have hpos : ∀ᶠ y in 𝓝 (s p), 0 < 1 - slabHeight O i j y :=
        ((contMDiff_const.sub (slabHeight_smooth O i j)).continuous.continuousAt).eventually
          (lt_mem_nhds hlt1)
      filter_upwards [hread,hpos] with y hy hp
      exact hy.trans (and_iff_left hp.le)
    have hdg : mfderiv nativeModel 𝓘(ℝ) g (s p) ≠ 0 := by
      intro h0
      have h1 := mvfderiv_comp p hgx ((hs p).mdifferentiableAt (by simp))
      change mvfderiv 𝓘(ℝ,Euclidean4) (g ∘ s) p = (mfderiv nativeModel 𝓘(ℝ) g (s p)).comp _ at h1
      rw [h0,ContinuousLinearMap.zero_comp] at h1
      exact hreg h1
    exact ⟨∅,mark_indoor_scalar_chart ⟨s p,hxT⟩ hnb g hgsm (surj_of_ne_zero hdg) hread1⟩
  · let H : W U → ℝ := fun y => 1 - slabHeight O i j y
    let F : W U → ℝ × ℝ := fun y => (g y,H y)
    have hHsm : ContMDiff nativeModel 𝓘(ℝ) ∞ H := contMDiff_const.sub (slabHeight_smooth O i j)
    have hHx : MDifferentiableAt nativeModel 𝓘(ℝ) H (s p) := (hHsm (s p)).mdifferentiableAt (by simp)
    have hFsm : ∀ᶠ y in 𝓝 (s p), ContMDiffAt nativeModel 𝓘(ℝ,ℝ × ℝ) ∞ F y := by
      filter_upwards [hgsm] with y hy
      rw [modelWithCornersSelf_prod,← chartedSpaceSelf_prod]
      exact hy.prodMk (hHsm y)
    have hFp : mfderiv nativeModel (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) F (s p) =
        (mfderiv nativeModel 𝓘(ℝ) g (s p)).prod (mfderiv nativeModel 𝓘(ℝ) H (s p)) :=
      (hgx.hasMFDerivAt.prodMk hHx.hasMFDerivAt).mfderiv
    obtain ⟨v₁,hv₁⟩ : ∃ v : Euclidean4, mvfderiv 𝓘(ℝ,Euclidean4) (g ∘ s) p v ≠ 0 := by
      by_contra hc; push Not at hc; exact hreg (ContinuousLinearMap.ext hc)
    let w₁ : ShellE := mfderiv 𝓘(ℝ,Euclidean4) nativeModel s p v₁
    have hw₁g : mfderiv nativeModel 𝓘(ℝ) g (s p) w₁ ≠ 0 := by
      have h1 := mvfderiv_comp p hgx ((hs p).mdifferentiableAt (by simp))
      have hv := congrArg (fun L : Euclidean4 →L[ℝ] ℝ => L v₁) h1
      exact hv ▸ hv₁
    have hw₁H : mfderiv nativeModel 𝓘(ℝ) H (s p) w₁ = 0 := by
      have hHs : H ∘ s = fun _ => 1 - (a:ℝ)/(d:ℝ) := funext (fun q => by
        change 1 - slabHeight O i j (strip (q,a)) = 1 - (a:ℝ)/(shortDepth O i : ℝ)
        rw [hstrip_ht])
      have h1 := mvfderiv_comp p hHx ((hs p).mdifferentiableAt (by simp))
      rw [hHs,mvfderiv_const] at h1
      exact (congrArg (fun L : Euclidean4 →L[ℝ] ℝ => L v₁) h1).symm
    let γ : ℝ → W U := fun t => strip (p,projIcc (0:ℝ) 2 (by norm_num) ((a:ℝ) + t))
    have hγ0 : γ 0 = s p := by
      change strip (p,projIcc (0:ℝ) 2 (by norm_num) ((a:ℝ) + 0)) = strip (p,a)
      congr 2
      exact Subtype.ext (by
        rw [add_zero]
        exact congrArg Subtype.val (projIcc_of_mem (by norm_num : (0:ℝ) ≤ 2) a.property))
    have hγsm : ContMDiffAt 𝓘(ℝ) nativeModel ∞ γ 0 :=
      (hstrip_sm _).comp 0 ((contMDiffAt_const (c := p)).prodMk (widthTwo_shift_smoothAt hapos ha2))
    let w₂ : ShellE := mfderiv 𝓘(ℝ) nativeModel γ 0 (1:ℝ)
    have hw₂g : mfderiv nativeModel 𝓘(ℝ) g (s p) w₂ = 0 := by
      have hgγ : g ∘ γ = fun _ => g (s p) := funext (fun t => hgs p _)
      have h1 := mvfderiv_comp (0:ℝ) (hγ0.symm ▸ hgx) (hγsm.mdifferentiableAt (by simp))
      rw [hgγ,mvfderiv_const,hγ0] at h1
      exact (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h1).symm
    have hw₂H : mfderiv nativeModel 𝓘(ℝ) H (s p) w₂ ≠ 0 := by
      have hopen : IsOpen {t : ℝ | (a:ℝ) + t ∈ Ioo (0:ℝ) 2} :=
        isOpen_Ioo.preimage (continuous_const.add continuous_id)
      have h0 : (0:ℝ) ∈ {t : ℝ | (a:ℝ) + t ∈ Ioo (0:ℝ) 2} := by simpa using And.intro hapos ha2
      have hHγ : H ∘ γ =ᶠ[𝓝 (0:ℝ)] fun t : ℝ => 1 - ((a:ℝ) + t) / (d:ℝ) := by
        filter_upwards [hopen.mem_nhds h0] with t ht
        change 1 - slabHeight O i j (strip (p,projIcc 0 2 (by norm_num) ((a:ℝ) + t))) = _
        rw [hstrip_ht]
        have hpt : ((projIcc (0:ℝ) 2 (by norm_num) ((a:ℝ) + t) : WidthTwo) : ℝ) = (a:ℝ) + t :=
          congrArg Subtype.val (projIcc_of_mem (by norm_num : (0:ℝ) ≤ 2) ⟨ht.1.le,ht.2.le⟩)
        rw [hpt]
      have hderiv : HasDerivAt (fun t : ℝ => 1 - ((a:ℝ) + t) / (d:ℝ)) (-(1 / (d:ℝ))) 0 := by
        simpa using ((((hasDerivAt_id (0:ℝ)).const_add (a:ℝ)).div_const (d:ℝ)).const_sub (1:ℝ))
      have h1 := mvfderiv_comp (0:ℝ) (hγ0.symm ▸ hHx) (hγsm.mdifferentiableAt (by simp))
      have h2 : mvfderiv 𝓘(ℝ) (H ∘ γ) 0 = mvfderiv 𝓘(ℝ) (fun t : ℝ => 1 - ((a:ℝ) + t) / (d:ℝ)) 0 := by
        apply ContinuousLinearMap.ext; intro t
        exact congrArg (fun L : ℝ →L[ℝ] ℝ => L t) (hHγ.mfderiv_eq (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)))
      rw [h2,mvfderiv_eq_fderiv,hderiv.hasFDerivAt.fderiv,hγ0] at h1
      have hv := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h1
      have hne : -(1 / (d:ℝ)) ≠ 0 := neg_ne_zero.2 (one_div_ne_zero hd0.ne')
      change (1:ℝ) * (-(1 / (d:ℝ))) = mfderiv nativeModel 𝓘(ℝ) H (s p) w₂ at hv
      rw [one_mul] at hv
      exact hv ▸ hne
    have hsurj : Surjective (mfderiv nativeModel 𝓘(ℝ,ℝ × ℝ) F (s p)) := by
      rw [modelWithCornersSelf_prod,← chartedSpaceSelf_prod,hFp]
      exact surj_pair_of_split (w₁ := w₁) (w₂ := w₂) hw₁g hw₁H hw₂g hw₂H
    refine ⟨{y | (F y).1 = 0 ∧ (F y).2 = 0},
      mark_indoor_pair_chart ⟨s p,hxT⟩ hnb F hFsm hsurj hread Iff.rfl⟩

end Poincare4D.H2N
