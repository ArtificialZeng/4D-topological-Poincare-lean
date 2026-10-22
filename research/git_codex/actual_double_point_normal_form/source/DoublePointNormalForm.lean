import DoublePointDerivative
import SmoothInverse

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualDoublePointNormalForm
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionSelfPairs ManifoldRelativeCompletion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Embedding of an original branch follows from its exact chart formula on its actual domain. -/
theorem embedding_from_chart {r : ℝ}
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (b : ball (0 : ℂ) r → X) (hb : Continuous b) (hm : ∀ z, b z ∈ c.source)
    (a : ball (0 : ℂ) r → Ambient) (ha : IsEmbedding a) (heq : ∀ z, c (b z) = a z) :
    IsEmbedding b := by
  let B : ball (0 : ℂ) r → c.source := fun z => ⟨b z,hm z⟩
  have hB : Continuous B := hb.subtype_mk hm
  have hc : Continuous (fun z : c.source => c z) := c.contMDiffOn.continuousOn.domRestrict
  have hcomp : IsEmbedding ((fun z : c.source => c z) ∘ B) := by
    convert ha using 1
    funext z
    exact heq z
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp hB hc hcomp)

/-- Actual native transverse double point straightening, with literal source translations. -/
theorem doublePointTarget_holds : doublePointTarget := by
  intro X _ _ _ _ f g hf hg x y q hx hy hint ht
  let e := nativeInteriorChart q
  let F := branchSum f g x y q
  let V := branchDomain f g x y q
  have he : q ∈ e.source := mem_nativeInteriorChart_source q hint
  have hF0 : F 0 = e q := by simp [F,branchSum,hx,hy,e]
  obtain ⟨hVo,hFs⟩ := branch_sum_smooth f g hf hg x y q
  have hV0 : (0 : Ambient) ∈ V := by
    change f (x+(0 : Ambient).1) ∈ e.source ∧ g (y+(0 : Ambient).2) ∈ e.source
    simpa [hx,hy] using And.intro he he
  obtain ⟨P,hP0,hPF⟩ := smooth_inverse_on_open F V hVo hV0 hFs
    (branch_sum_invertible f g hf hg x y q hx hy hint ht)
  let c := e.trans P.symm
  have hPq : e q ∈ P.target := hF0 ▸ (hPF 0 ▸ P.map_source hP0)
  have hPinv : P.symm (e q) = 0 := by
    rw [← hF0,← hPF 0]
    exact P.left_inv hP0
  have hcq : q ∈ c.source := ⟨he,hPq⟩
  have hcz : c q=0 := hPinv
  have hleft0 : Continuous (fun u : ℂ => (u,(0 : ℂ))) := continuous_id.prodMk continuous_const
  have hright0 : Continuous (fun v : ℂ => ((0 : ℂ),v)) := continuous_const.prodMk continuous_id
  have hfl : Continuous (fun u : ℂ => f (x+u)) := hf.continuous.comp (continuous_const.add continuous_id)
  have hgr : Continuous (fun v : ℂ => g (y+v)) := hg.continuous.comp (continuous_const.add continuous_id)
  let U : Set ℂ := {u | (u,(0 : ℂ)) ∈ P.source ∧ ((0 : ℂ),u) ∈ P.source ∧
      f (x+u) ∈ e.source ∧ g (y+u) ∈ e.source}
  have hU : IsOpen U :=
    (P.open_source.preimage hleft0).inter ((P.open_source.preimage hright0).inter
      ((e.open_source.preimage hfl).inter (e.open_source.preimage hgr)))
  have hU0 : (0 : ℂ) ∈ U := by
    exact ⟨hP0,hP0,by simpa [hx] using he,by simpa [hy] using he⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hU0)
  have hFl (u : ℂ) : P (u,0) = e (f (x+u)) := by
    rw [hPF]
    simp [F,branchSum,hy,e]
  have hFr (v : ℂ) : P (0,v) = e (g (y+v)) := by
    rw [hPF]
    simp [F,branchSum,hx,e]
  have hlmem : ∀ u ∈ ball (0 : ℂ) r, f (x+u) ∈ c.source := by
    intro u hu
    refine ⟨(hball hu).2.2.1,?_⟩
    change e (f (x+u)) ∈ P.target
    rw [← hFl]
    exact P.map_source (hball hu).1
  have hrmem : ∀ v ∈ ball (0 : ℂ) r, g (y+v) ∈ c.source := by
    intro v hv
    refine ⟨(hball hv).2.2.2,?_⟩
    change e (g (y+v)) ∈ P.target
    rw [← hFr]
    exact P.map_source (hball hv).2.1
  have hla : ∀ u ∈ ball (0 : ℂ) r, c (f (x+u)) = (u,0) := by
    intro u hu
    change P.symm (e (f (x+u))) = (u,0)
    rw [← hFl]
    exact P.left_inv (hball hu).1
  have hra : ∀ v ∈ ball (0 : ℂ) r, c (g (y+v)) = (0,v) := by
    intro v hv
    change P.symm (e (g (y+v))) = (0,v)
    rw [← hFr]
    exact P.left_inv (hball hv).2.1
  have hlemb : IsEmbedding (fun u : ball (0 : ℂ) r => f (x+u.val)) := by
    apply embedding_from_chart c _ (hfl.comp continuous_subtype_val) (fun u => hlmem u u.2)
      (fun u => (u.val,0)) ?_ (fun u => hla u u.2)
    exact (isEmbedding_graph (continuous_const : Continuous (fun _ : ℂ => (0 : ℂ)))).comp
      IsEmbedding.subtypeVal
  have hremb : IsEmbedding (fun v : ball (0 : ℂ) r => g (y+v.val)) := by
    apply embedding_from_chart c _ (hgr.comp continuous_subtype_val) (fun v => hrmem v v.2)
      (fun v => (0,v.val)) ?_ (fun v => hra v v.2)
    exact (Homeomorph.prodComm ℂ ℂ).isEmbedding.comp
      ((isEmbedding_graph (continuous_const : Continuous (fun _ : ℂ => (0 : ℂ)))).comp
        IsEmbedding.subtypeVal)
  have hi : (fun u => f (x+u)) '' ball (0 : ℂ) r ∩
      (fun v => g (y+v)) '' ball (0 : ℂ) r = {q} := by
    apply Set.ext
    intro w
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,v,hv,heq⟩
      have hc := congrArg (fun z => c z) heq
      rw [hra v hv,hla u hu] at hc
      have huz : u=0 := (congrArg Prod.fst hc).symm
      simpa [huz,hx]
    · intro hw
      have hwq : w=q := mem_singleton_iff.mp hw
      subst w
      exact ⟨⟨0,mem_ball_self hr,by simpa using hx⟩,
        ⟨0,mem_ball_self hr,by simpa using hy⟩⟩
  refine ⟨{
    chart := c
    center_mem := hcq
    center_eq := hcz
    radius := r
    radius_pos := hr
    left_mem := hlmem
    right_mem := hrmem
    left_axis := hla
    right_axis := hra
    left_target := ?_
    right_target := ?_
    left_inverse := ?_
    right_inverse := ?_
    left_embedding := hlemb
    right_embedding := hremb
    intersection := hi }⟩
  · intro u hu
    exact hla u hu ▸ c.map_source (hlmem u hu)
  · intro v hv
    exact hra v hv ▸ c.map_source (hrmem v hv)
  · intro u hu
    rw [← hla u hu]
    exact c.left_inv (hlmem u hu)
  · intro v hv
    rw [← hra v hv]
    exact c.left_inv (hrmem v hv)

end Poincare4D.ActualDoublePointNormalForm
