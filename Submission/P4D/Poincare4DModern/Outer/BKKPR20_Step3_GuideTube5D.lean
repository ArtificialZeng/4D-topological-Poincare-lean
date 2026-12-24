import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_OpenRegionSphereStrips5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_ExactLensCapture5D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3LocalMoves4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A regular sheet-adapted ambient chart along a compact guide arc on an
embedded annularly framed sphere. The chart can be made to lie in any
prescribed open clearance containing the guide; the entire original sheet
in the chart is flattened, not just the guide interval. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

def step3GuideAxisParam (s : ℝ) : Euc4 := WithLp.toLp 2 ![0,0,0,s]

def step3GuideAxis : Set Euc4 := step3GuideAxisParam '' Set.Icc (-1:ℝ) 1

lemma step3GuideAxis_compact : IsCompact step3GuideAxis :=
  isCompact_Icc.image ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> first | exact continuous_const | exact continuous_id))

private def guideReorderCLE : Euc4 ≃L[ℝ] Euc4 :=
  ({toFun:=fun z => WithLp.toLp 2 ![z 3,z 2,z 0,z 1],
    invFun:=fun z => WithLp.toLp 2 ![z 2,z 3,z 1,z 0],
    left_inv:=fun z => by ext i;fin_cases i <;> rfl,
    right_inv:=fun z => by ext i;fin_cases i <;> rfl,
    map_add':=fun _ _ => by ext i;fin_cases i <;> rfl,
    map_smul':=fun _ _ => by ext i;fin_cases i <;> rfl} : Euc4 ≃ₗ[ℝ] Euc4).toContinuousLinearEquiv

private def guideSheetSection (u : Euc 2) : Euc4 := WithLp.toLp 2 ![0,0,u 1,u 0]

private lemma guideSheetSection_continuous : Continuous guideSheetSection :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> first | exact continuous_const | exact (EuclideanSpace.proj (𝕜:=ℝ) _).continuous)

private lemma guideReorder_section (u : Euc 2) :
    guideReorderCLE (guideSheetSection u) = euc2ProdToEuc4 (u,0) := by
  ext i;fin_cases i <;> rfl

private lemma guideReorder_axis (s : ℝ) :
    guideReorderCLE (step3GuideAxisParam s) = euc2ProdToEuc4 (WithLp.toLp 2 ![s,(0:ℝ)],0) := by
  ext i;fin_cases i <;> rfl

private lemma guideSection_axis (s : ℝ) :
    guideSheetSection (WithLp.toLp 2 ![s,(0:ℝ)]) = step3GuideAxisParam s := by
  ext i;fin_cases i <;> rfl

/-- Build the ambient tubular chart around a guide strip for the neck blend.
The last coordinate runs from -1 to 1 along the guide; the first two
coordinates are exactly the normal coordinates vanishing on its sheet. -/
theorem exists_step3GuideTube_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (g : AnnularCInfFramedSphere M ∅) (hg_inj : Function.Injective g.core)
    (hg_bij : ∀ (q : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (q,v)) ∘ annularSphereLocalFramedMap4D g q)
      (euc2ProdToEuc4 (sphereLocalCoord4D q,v.1))))
    (n : SphereS2) (φ : Euc 2 ≃ₜ Euc 2) (hφ : ContDiff ℝ ∞ φ) (hφ' : ContDiff ℝ ∞ φ.symm)
    {V : Set M} (hV : IsOpen V)
    (hguide : ∀ s ∈ Set.Icc (-1:ℝ) 1,
      g.extMap (sphereReflectTo n (sphereS2HemispherePlus (φ (WithLp.toLp 2 ![s,(0:ℝ)]))),0) ∈ V) :
    ∃ (ρ : ℝ) (E : Euc4 → M) (inv : M → Euc4),
      0<ρ ∧ ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E ∧
      Set.InjOn E (Metric.thickening ρ step3GuideAxis) ∧
      (∀ z ∈ Metric.thickening ρ step3GuideAxis,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z)) ∧
      E '' Metric.thickening ρ step3GuideAxis ⊆ V ∧
      IsOpen (E '' Metric.thickening ρ step3GuideAxis) ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ inv (E '' Metric.thickening ρ step3GuideAxis) ∧
      (∀ z ∈ Metric.thickening ρ step3GuideAxis, inv (E z)=z) ∧
      (∀ y ∈ E '' Metric.thickening ρ step3GuideAxis, E (inv y)=y) ∧
      (∀ y ∈ E '' Metric.thickening ρ step3GuideAxis, inv y ∈ Metric.thickening ρ step3GuideAxis) ∧
      (∀ s : ℝ, E (step3GuideAxisParam s) =
        g.extMap (sphereReflectTo n (sphereS2HemispherePlus (φ (WithLp.toLp 2 ![s,(0:ℝ)]))),0)) ∧
      (∀ z ∈ Metric.thickening ρ step3GuideAxis,
        E z ∈ Set.range g.core ↔ z 0=0 ∧ z 1=0) := by
  classical
  let ψ : Euc4 → M := fun z => g.extMap
    (sphereReflectTo n (sphereS2HemispherePlus (flipEuc2 false (φ (euc4ToEuc2Prod z).1))),
      (euc4ToEuc2Prod z).2)
  obtain ⟨hψsm,hψbij⟩ := annular_sphere_stereo_framing_regular_S3 g hg_bij n false φ hφ
    (stage3_strip_base_diffeo_regular φ hφ hφ')
  let E : Euc4 → M := ψ ∘ guideReorderCLE
  have hE : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E :=
    hψsm.comp guideReorderCLE.contDiff.contMDiff
  let a : Euc 2 → M := fun u => g.extMap (sphereReflectTo n
    (sphereS2HemispherePlus (φ (flipEuc2 false u))),0)
  have hflip (u : Euc 2) : flipEuc2 false u = u := by ext i;fin_cases i <;> simp [flipEuc2]
  obtain ⟨ha,haopen⟩ := annularSphere_strip_openEmbedding_S3 g hg_inj n φ false
  have ha_sub : Set.range a ⊆ Set.range g.core := by rintro _ ⟨u,rfl⟩; exact ha u
  have ha_match (u : Euc 2) : E (guideSheetSection u) = a u := by
    simp [E,ψ,guideReorder_section,euc4ToEuc2Prod_euc2ProdToEuc4,hflip,a]
  have haxis (s : ℝ) : E (step3GuideAxisParam s) =
      g.extMap (sphereReflectTo n (sphereS2HemispherePlus (φ (WithLp.toLp 2 ![s,(0:ℝ)]))),0) := by
    simp [E,ψ,guideReorder_axis,euc4ToEuc2Prod_euc2ProdToEuc4,hflip]
  let U := {z : Euc4 | ‖(euc4ToEuc2Prod (guideReorderCLE z)).2‖<1} ∩ E ⁻¹' V
  have hU : IsOpen U := (isOpen_lt (continuous_norm.comp
    (continuous_snd.comp (continuous_euc4ToEuc2Prod.comp guideReorderCLE.continuous))) continuous_const).inter
    (hV.preimage hE.continuous)
  have haxis_sub : step3GuideAxis ⊆ U := by
    rintro _ ⟨s,hs,rfl⟩
    refine ⟨?_,?_⟩
    · change ‖(euc4ToEuc2Prod (guideReorderCLE (step3GuideAxisParam s))).2‖ < 1
      rw [guideReorder_axis,euc4ToEuc2Prod_euc2ProdToEuc4,norm_zero]; norm_num
    · change E (step3GuideAxisParam s) ∈ V; rw [haxis]; exact hguide s hs
  have hEbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z) := by
    intro z hz
    have hR : ‖(euc4ToEuc2Prod (guideReorderCLE z)).2‖ ≤ 1 := hz.1.le
    have hp := hψbij (euc4ToEuc2Prod (guideReorderCLE z)).1 (euc4ToEuc2Prod (guideReorderCLE z)).2 hR
    rw [← show guideReorderCLE z = euc2ProdToEuc4 (euc4ToEuc2Prod (guideReorderCLE z)) from
      (euc2ProdToEuc4_euc4ToEuc2Prod _).symm] at hp
    have hc : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞
      (chartAt Euc4 (ψ (guideReorderCLE z))) (ψ (guideReorderCLE z)) :=
      (contMDiffOn_chart (I:=𝓘(ℝ,Euc4)) (x:=ψ (guideReorderCLE z))).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))
    have hd : DifferentiableAt ℝ (chartAt Euc4 (ψ (guideReorderCLE z)) ∘ ψ) (guideReorderCLE z) :=
      (contMDiffAt_iff_contDiffAt.mp (hc.comp _ hψsm.contMDiffAt)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (ψ (guideReorderCLE z)) ∘ ψ) ∘ guideReorderCLE) z)
    rw [(hd.hasFDerivAt.comp z guideReorderCLE.hasFDerivAt).fderiv]
    exact hp.comp guideReorderCLE.bijective
  have haxis_inj : Set.InjOn E step3GuideAxis := by
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ he
    rw [← guideSection_axis s,← guideSection_axis t,ha_match,ha_match] at he
    have hq := haopen.injective (Subtype.ext he)
    simpa only [guideSection_axis] using congrArg guideSheetSection hq
  obtain ⟨η,hη,hηU,hηinj⟩ := exists_thickening_injOn_of_compact_injOn_immersion
    hU step3GuideAxis_compact haxis_sub hE.contMDiffOn hEbij haxis_inj
  let W := Metric.thickening η step3GuideAxis
  let P := guideSheetSection ⁻¹' W
  have hPo : IsOpen P := Metric.isOpen_thickening.preimage guideSheetSection_continuous
  let Bad := Set.range g.core \ a '' P
  haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hBad : IsClosed Bad := step3_isClosed_sheet_diff_open_patch
    (isCompact_range g.core.continuous).isClosed a ha_sub haopen P hPo
  let O := W ∩ E ⁻¹' Badᶜ
  have hO : IsOpen O := Metric.isOpen_thickening.inter (hBad.isOpen_compl.preimage hE.continuous)
  have hAO : step3GuideAxis ⊆ O := by
    rintro _ ⟨s,hs,rfl⟩
    have hmem : step3GuideAxisParam s ∈ W := Metric.self_subset_thickening hη _ ⟨s,hs,rfl⟩
    refine ⟨hmem,?_⟩
    intro hbad
    apply hbad.2
    refine ⟨WithLp.toLp 2 ![s,(0:ℝ)],?_,?_⟩
    · change guideSheetSection _ ∈ W; rw [guideSection_axis]; exact hmem
    · rw [← ha_match,guideSection_axis]
  obtain ⟨ρ,hρ,hρO⟩ := step3GuideAxis_compact.exists_thickening_subset_open hO hAO
  have hρW : Metric.thickening ρ step3GuideAxis ⊆ W := fun z hz => (hρO hz).1
  have hinj : Set.InjOn E (Metric.thickening ρ step3GuideAxis) := hηinj.mono hρW
  have hbij : ∀ z ∈ Metric.thickening ρ step3GuideAxis,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z) := fun z hz => hEbij z (hηU (hρW hz))
  obtain ⟨inv,hopen,hinv,hleft,hright,hinvmem⟩ := exists_smooth_inverse_of_injOn_immersion
    Metric.isOpen_thickening hE.contMDiffOn hbij hinj
  refine ⟨ρ,E,inv,hρ,hE,hinj,hbij,?_,hopen,hinv,hleft,hright,hinvmem,haxis,?_⟩
  · rintro _ ⟨z,hz,rfl⟩; exact (hηU (hρW hz)).2
  · intro z hz
    constructor
    · intro hzcore
      have hn : E z ∉ Bad := (hρO hz).2
      have hm : E z ∈ a '' P := by by_contra hnot; exact hn ⟨hzcore,hnot⟩
      obtain ⟨u,hu,he⟩ := hm
      have hze : guideSheetSection u = z := hηinj hu (hρW hz) ((ha_match u).trans he)
      rw [← hze]; exact ⟨rfl,rfl⟩
    · rintro ⟨h0,h1⟩
      have he : guideSheetSection (WithLp.toLp 2 ![z 3,z 2])=z := by
        ext i; fin_cases i <;> simp [guideSheetSection,h0,h1]
      rw [← he,ha_match]
      exact ha _

#print axioms exists_step3GuideTube_4d
end Poincare4DModern.Outer
