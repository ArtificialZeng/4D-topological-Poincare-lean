import H2KAxisFlow
import H2KFlowBox
import H2JProfilePatch

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem in_time {a b t : ℝ} (ht : t ∈ Ioo (-a) a) (hab : a ≤ b) :
    t ∈ Icc (-b) b := ⟨by linarith [ht.1],ht.2.le.trans hab⟩

private theorem neg_in_time {a b t : ℝ} (ht : t ∈ Ioo (-a) a) (hab : a ≤ b) :
    -t ∈ Icc (-b) b := ⟨by linarith [ht.2],by linarith [ht.1]⟩

/-- Compactness and the two axis calibrations give one actual product
box along the entire compact ridge. The order of the two flows is fixed. -/
theorem productFlowData_of_axes {f g : W U → ℝ}
    (hf : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    {K R : Set (W U)} (hK : IsCompact K) (hnK : K.Nonempty) (hR : IsOpen R) (hKR : K ⊆ R)
    (hzero : ∀ x ∈ R, (f x,g x) = (0,0) ↔ x ∈ K)
    {V W' : NativeField U} (F : NativeFlowFamily V) (H : NativeFlowFamily W')
    (hF : ∀ x ∈ R, V x ∈ axisRead f g (1,0) x)
    (hH : ∀ x ∈ R, W' x ∈ axisRead f g (0,1) x) :
    ∃ a > (0:ℝ), ∃ C : Set (W U), IsCompact C ∧ C ⊆ R ∧
      Nonempty (ProductFlowData (fun x => (f x,g x)) K C a) := by
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) := nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  let d : W U → ℝ × ℝ := fun x => (f x,g x)
  have hd : Continuous d := hf.continuous.prodMk hg.continuous
  obtain ⟨C,hC,hKC,hCR⟩ := exists_compact_between hK hR hKR
  obtain ⟨C₁,hC₁,hKC₁,h₁C⟩ := exists_compact_between hK isOpen_interior hKC
  obtain ⟨C₂,hC₂,hKC₂,h₂C₁⟩ := exists_compact_between hK isOpen_interior hKC₁
  obtain ⟨aF,haF,GF,hGF,hC₁F,hcF,hsF⟩ := F.uniformConfinement hC₁ isOpen_interior h₁C
  obtain ⟨aH,haH,GH,hGH,hC₁H,hcH,hsH⟩ := H.uniformConfinement hC₁ isOpen_interior h₁C
  obtain ⟨bF,hbF,BF,hBF,hC₂F,hcBF,hsBF⟩ := F.uniformConfinement hC₂ isOpen_interior h₂C₁
  obtain ⟨bH,hbH,BH,hBH,hC₂H,hcBH,hsBH⟩ := H.uniformConfinement hC₂ isOpen_interior h₂C₁
  let δ := min (min aF aH) (min bF bH)
  have hδ : 0 < δ := lt_min (lt_min haF haH) (lt_min hbF hbH)
  obtain ⟨a,ha,haδ,hs⟩ := small_profile_box hd hC
    (fun x hx he => hKC₂ ((hzero x (hCR hx)).1 he)) hδ
  have ha₁ : a ≤ aF := haδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ha₂ : a ≤ aH := haδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hb₁ : a ≤ bF := haδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hb₂ : a ≤ bH := haδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  let Ω := interior C ∩ d ⁻¹' depthBox a
  have hΩ : IsOpen Ω := isOpen_interior.inter ((depthBox_open a).preimage hd)
  have hΩ₂ : Ω ⊆ C₂ := by
    intro x hx
    have hp : d x ∈ depthBox a := hx.2
    exact interior_subset (hs x (interior_subset hx.1)
      ⟨(abs_lt.2 hp.1).trans (by linarith),(abs_lt.2 hp.2).trans (by linarith)⟩)
  have hreadF (x : W U) (hx : x ∈ C₁) (t : ℝ) (ht : t ∈ Icc (-aF) aF) :
      d (F.flow (t,x)) = (f x+t,g x) := by
    have he := translateAxis F (1,0) hf hg hF haF
      (fun s hs => hCR (interior_subset (hsF ⟨hs,hC₁F hx⟩))) t ht
    simpa only [mul_one,mul_zero,add_zero] using he
  have hreadH (x : W U) (hx : x ∈ C₁) (t : ℝ) (ht : t ∈ Icc (-aH) aH) :
      d (H.flow (t,x)) = (f x,g x+t) := by
    have he := translateAxis H (0,1) hf hg hH haH
      (fun s hs => hCR (interior_subset (hsH ⟨hs,hC₁H hx⟩))) t ht
    simpa only [mul_one,mul_zero,add_zero] using he
  have h₂₁ : C₂ ⊆ C₁ := h₂C₁.trans interior_subset
  have hK₂ : K ⊆ C₂ := hKC₂.trans interior_subset
  have hFword (x : W U) (hx : x ∈ K) (z : ℝ × ℝ) (hz : z ∈ depthBox a) :
      F.flow (z.1,x) ∈ C₁ :=
    interior_subset (hsBF ⟨in_time hz.1 hb₁,hC₂F (hK₂ hx)⟩)
  have hHword (x : W U) (hx : x ∈ Ω) :
      H.flow (-(d x).2,x) ∈ C₁ :=
    interior_subset (hsBH ⟨neg_in_time hx.2.2 hb₂,hC₂H (hΩ₂ hx)⟩)
  refine ⟨a,ha,C,hC,hCR,⟨{
    F := F.flow
    H := H.flow
    F_zero := F.zero
    H_zero := H.zero
    F_add := F.add
    H_add := H.add
    K_nonempty := hnK
    region := Ω
    region_open := hΩ
    K_in := ?_
    region_eq := rfl
    reads_continuous := hd.continuousOn
    toCore := ?_
    fromCore := ?_
    toCore_continuous := ?_
    fromCore_continuous := ?_ }⟩⟩
  · intro x hx
    have h := (hzero x (hKR hx)).2 hx
    refine ⟨hKC hx,?_⟩
    change (f x,g x) ∈ depthBox a
    rw [h]
    exact ⟨⟨by linarith,ha⟩,⟨by linarith,ha⟩⟩
  · intro x hx
    have hx₁ := h₂₁ (hΩ₂ hx)
    have hz : d x ∈ depthBox a := hx.2
    let y := H.flow (-(d x).2,x)
    have hy := hHword x hx
    have hr := hsF (show (-(d x).1,y) ∈ Icc (-aF) aF ×ˢ GF from
      ⟨neg_in_time hz.1 ha₁,hC₁F hy⟩)
    apply (hzero _ (hCR (interior_subset hr))).1
    have he := hreadH x hx₁ _ (neg_in_time hz.2 ha₂)
    have hh := hreadF y hy _ (neg_in_time hz.1 ha₁)
    change d y = (f x,g x + -g x) at he
    change d (reverseWord F.flow H.flow (x,d x)) = (f y + -f x,g y) at hh
    change d (reverseWord F.flow H.flow (x,d x)) = (0,0)
    rw [hh,show f y = f x from congrArg Prod.fst he,
      show g y = g x + -g x from congrArg Prod.snd he,add_neg_cancel,add_neg_cancel]
  · intro x hx z hz
    let y := F.flow (z.1,x)
    have hy := hFword x hx z hz
    have hr := hsH (show (z.2,y) ∈ Icc (-aH) aH ×ˢ GH from
      ⟨in_time hz.2 ha₂,hC₁H hy⟩)
    have he := hreadF x (h₂₁ (hK₂ hx)) z.1 (in_time hz.1 ha₁)
    have hh := hreadH y hy z.2 (in_time hz.2 ha₂)
    have hz0 : d x = (0,0) := (hzero x (hKR hx)).2 hx
    have hxy : d (flowWord F.flow H.flow (x,z)) = z := by
      rw [show d (flowWord F.flow H.flow (x,z)) = (f y,g y+z.2) from hh]
      apply Prod.ext
      · change f y = z.1
        have h₀ : f x = 0 := congrArg Prod.fst hz0
        exact (congrArg Prod.fst he).trans (by rw [h₀,zero_add])
      · change g y+z.2 = z.2
        have h₀ : g x = 0 := congrArg Prod.snd hz0
        rw [show g y = g x from congrArg Prod.snd he,h₀,zero_add]
    refine ⟨⟨hr,?_⟩,hxy⟩
    change d (flowWord F.flow H.flow (x,z)) ∈ depthBox a
    rw [hxy]
    exact hz
  · have hc₁ : ContinuousOn (fun x => H.flow (-(d x).2,x)) Ω :=
      hcBH.comp (((continuous_snd.comp hd).neg.prodMk continuous_id).continuousOn)
        (fun x hx => ⟨neg_in_time hx.2.2 hb₂,hC₂H (hΩ₂ hx)⟩)
    exact hcF.comp (((continuous_fst.comp hd).neg.continuousOn).prodMk hc₁)
      (fun x hx => ⟨neg_in_time hx.2.1 ha₁,hC₁F (hHword x hx)⟩)
  · have hc₁ : ContinuousOn (fun q : W U × (ℝ × ℝ) => F.flow (q.2.1,q.1)) (K ×ˢ depthBox a) :=
      hcBF.comp (((continuous_fst.comp continuous_snd).prodMk continuous_fst).continuousOn)
        (fun q hq => ⟨in_time hq.2.1 hb₁,hC₂F (hK₂ hq.1)⟩)
    exact hcH.comp ((continuous_snd.comp continuous_snd).continuousOn.prodMk hc₁)
      (fun q hq => ⟨in_time hq.2.2 ha₂,hC₁H (hFword q.1 hq.1 q.2 hq.2)⟩)

end Poincare4D.H2K
