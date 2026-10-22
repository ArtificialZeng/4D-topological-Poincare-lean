import PlumbingPastingAxis
import NativeChartPastingConsumer
import GlobalPlumbingConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalPlumbingPasting
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

open ActualGlobalPlumbingCompatibility
/-- Finite disjoint assembly of independently PROVED smooth native pieces.
The empty family gives the old map by definition. -/
def finiteDisjointPaste {X ι : Type} (f : Ambient → X) (pieces : ι → Ambient → X)
    (U : ι → Set Ambient) (p : Ambient) : X :=
  if h : ∃ i, p∈U i then pieces (Classical.choose h) p else f p

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {ι : Type} [Finite ι]

/-- The actual generic native chart supplier is consumed without reimplementing
its local smoothness proof. Its original product atlas/halfspace target remain. -/
theorem actual_native_piece_smooth
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (f : Ambient → X) (g : Ambient → Ambient) (V U K : Set Ambient)
    (hV : IsOpen V) (hU : IsOpen U) (hUV : U⊆V) (hK : IsClosed K) (hKU : K⊆U)
    (hf : ContMDiffOn (IPlane.prod IPlane) JFour ∞ f V)
    (hg : ContMDiffOn (IPlane.prod IPlane) ICoord ∞ g U)
    (hs : MapsTo f U c.source) (ht : MapsTo g U c.target)
    (hm : EqOn g (c ∘ f) (U \ K)) :
    ContMDiffOn (IPlane.prod IPlane) JFour ∞
      (NativeChartSupportedPasting.chartSupportedPatch c f g U) V :=
  (NativeChartSupportedPasting.actual_product_native_chart_paste c f g V U K
    hV hU hUV hK hKU hf hg hs ht hm).1

variable (f : Ambient → X) (pieces : ι → Ambient → X) (U K : ι → Set Ambient)
    (hdis : Pairwise (fun i j=>Disjoint (U i) (U j)))

include hdis in
theorem finite_paste_on_piece {i : ι} {p : Ambient} (hp : p∈U i) :
    finiteDisjointPaste f pieces U p=pieces i p := by
  have hex : ∃ j, p∈U j := ⟨i,hp⟩
  unfold finiteDisjointPaste
  rw [dite_eq_left hex]
  have hm := Classical.choose_spec hex
  have heq : Classical.choose hex=i := by
    by_contra hne
    exact Set.disjoint_left.mp (hdis hne) hm hp
  rw [heq]

theorem finite_paste_eqOff (hpieces : ∀ i, EqOn (pieces i) f (K i)ᶜ) :
    EqOn (finiteDisjointPaste f pieces U) f (⋃ i, K i)ᶜ := by
  intro p hp
  unfold finiteDisjointPaste
  split_ifs with hex
  · exact hpieces (Classical.choose hex) (fun hi=>hp (mem_iUnion.mpr ⟨_,hi⟩))
  · rfl

include hdis in
theorem finite_paste_inside_germ (hU : ∀ i, IsOpen (U i))
    {i : ι} {p : Ambient} (hp : p∈U i) :
    finiteDisjointPaste f pieces U =ᶠ[𝓝 p] pieces i := by
  filter_upwards [(hU i).mem_nhds hp] with q hq
  exact finite_paste_on_piece f pieces U hdis hq

theorem finite_paste_outside_germ (hK : ∀ i, IsClosed (K i))
    (hpieces : ∀ i, EqOn (pieces i) f (K i)ᶜ) {p : Ambient} (hp : p∉⋃ i,K i) :
    finiteDisjointPaste f pieces U =ᶠ[𝓝 p] f := by
  have hclosed : IsClosed (⋃ i,K i) := isClosed_iUnion_of_finite hK
  filter_upwards [hclosed.isOpen_compl.mem_nhds hp] with q hq
  exact finite_paste_eqOff f pieces U K hpieces hq

include hdis in
theorem finite_paste_smooth (V : Set Ambient) (hV : IsOpen V)
    (hU : ∀ i, IsOpen (U i)) (hK : ∀ i, IsClosed (K i)) (hKU : ∀ i,K i⊆U i)
    (hpieces : ∀ i, EqOn (pieces i) f (K i)ᶜ)
    (hf : ContMDiffOn (IPlane.prod IPlane) JFour ∞ f V)
    (hsm : ∀ i, ContMDiffOn (IPlane.prod IPlane) JFour ∞ (pieces i) V) :
    ContMDiffOn (IPlane.prod IPlane) JFour ∞ (finiteDisjointPaste f pieces U) V := by
  intro p hp
  by_cases hex : ∃ i,p∈U i
  · obtain ⟨i,hi⟩ := hex
    exact (((hsm i).contMDiffAt (hV.mem_nhds hp)).congr_of_eventuallyEq
      (finite_paste_inside_germ f pieces U hdis hU hi)).contMDiffWithinAt
  · have hpK : p∉⋃ i,K i := by
      intro hpUnion
      obtain ⟨i,hi⟩ := mem_iUnion.mp hpUnion
      exact hex ⟨i,hKU i hi⟩
    exact ((hf.contMDiffAt (hV.mem_nhds hp)).congr_of_eventuallyEq
      (finite_paste_outside_germ f pieces U K hK hpieces hpK)).contMDiffWithinAt

/-- Equality on a real neighborhood transports native full rank, retaining
actual target-basepoint transport. -/
theorem native_rank_of_germ {g h : Ambient → X} {p : Ambient}
    (heq : g =ᶠ[𝓝 p] h)
    (hr : Injective (mfderiv (IPlane.prod IPlane) JFour h p)) :
    Injective (mfderiv (IPlane.prod IPlane) JFour g p) := by
  let C := tangentSpaceCast JFour (h p) (g p)
  have hd := heq.mfderiv_eq (I:=IPlane.prod IPlane) (I':=JFour)
  intro a b hab
  apply hr
  apply C.injective
  exact (congrArg (fun L : Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) => L a) hd).symm.trans
    (hab.trans (congrArg (fun L : Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) => L b) hd))

include hdis in
theorem finite_paste_rank_on_zero (S : Set ℂ)
    (hU : ∀ i, IsOpen (U i)) (hK : ∀ i, IsClosed (K i)) (hKU : ∀ i,K i⊆U i)
    (hpieces : ∀ i, EqOn (pieces i) f (K i)ᶜ)
    (hf : ∀ z∈S, Injective (mfderiv (IPlane.prod IPlane) JFour f (z,0)))
    (hr : ∀ i z, z∈S → (z,0)∈U i →
      Injective (mfderiv (IPlane.prod IPlane) JFour (pieces i) (z,0))) :
    ∀ z∈S, Injective (mfderiv (IPlane.prod IPlane) JFour
      (finiteDisjointPaste f pieces U) (z,0)) := by
  intro z hz
  by_cases hex : ∃ i,(z,0)∈U i
  · obtain ⟨i,hi⟩ := hex
    exact native_rank_of_germ (finite_paste_inside_germ f pieces U hdis hU hi) (hr i z hz hi)
  · have hpK : (z,0)∉⋃ i,K i := by
      intro hpUnion
      obtain ⟨i,hi⟩ := mem_iUnion.mp hpUnion
      exact hex ⟨i,hKU i hi⟩
    exact native_rank_of_germ (finite_paste_outside_germ f pieces U K hK hpieces hpK) (hf z hz)

end Poincare4D.ActualGlobalPlumbingPasting
