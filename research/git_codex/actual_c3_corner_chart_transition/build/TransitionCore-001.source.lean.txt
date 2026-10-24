import TransitionTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3CornerChartTransition
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly ActualC3CornerRadiusHomeomorph
open ActualC3CornerFormula (cornerRadii)
open ActualTruncatedThirdCoreIncidence (truncC3Map)
open ThreeStageSmoothAtlas.Incoming (ieSet)

variable {T : LevelTree} {hT : CoreCassonTarget.NoTerminalVertices T} {w : Vertex T 2}
variable {fnew fold : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1}
variable {ψnew ψold : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w)}

theorem maps_eq_of_original_gluing
    (hn : ∀ z, fnew (originalDiskGluing T w z)=truncC3Map T w z)
    (ho : ∀ z, fold (originalDiskGluing T w z)=truncC3Map T w z) : fnew=fold := by
  funext z
  obtain ⟨a,rfl⟩ := diskGluing_surjective T w z
  exact (hn a).trans (ho a).symm

theorem old_source_form (hs : T.sign 1 (T.children 1 w).1 (T.children 1 w).2=false)
    (ho : OldChartData T hT w fold ψold) {x : ℝ × ℝ} (hx : x∈ψold.source) :
    x∈radiusSource ∧ 1/8<x.2 ∧
      (ψold x:ℂ)=originalSourceCollar (T.kinkCount 2 w) false x := by
  obtain ⟨ht0,ht1,hr0,hr1,hform⟩ := ho.2.2.2.2.1 x hx
  rw [hs] at hform
  exact ⟨⟨ht0,ht1,by linarith,hr1⟩,hr0,hform⟩

theorem actual_forward_transition
    (hs : T.sign 1 (T.children 1 w).1 (T.children 1 w).2=false)
    (hn : NewChartData T w fnew ψnew) (ho : OldChartData T hT w fold ψold)
    {x : ℝ × ℝ} (hx : x∈ψold.source) :
    x∈radiusSource ∧ 1/8<x.2 ∧ cornerRadii x∈ψnew.source ∧
    ψnew (cornerRadii x)=ψold x ∧ ψnew.symm (ψold x)=cornerRadii x := by
  obtain ⟨hr,hr',hform⟩ := old_source_form hs ho hx
  have hy : cornerRadii x∈ψnew.source := hn.2.2.1.symm ▸ cornerRadii_mem hr
  have he : ψnew (cornerRadii x)=ψold x := by
    apply Subtype.ext
    rw [hn.2.2.2.2.1 _ hy,radiusInverse_cornerRadii hr]
    exact hform.symm
  exact ⟨hr,hr',hy,he,by rw [← he,ψnew.left_inv hy]⟩

theorem actual_reverse_transition
    (hs : T.sign 1 (T.children 1 w).1 (T.children 1 w).2=false)
    (hn : NewChartData T w fnew ψnew) (ho : OldChartData T hT w fold ψold)
    {y : ℝ × ℝ} (hy : y∈reverseOverlap ψnew ψold) :
    ψold.symm (ψnew y)=radiusInverse y ∧ min y.1 y.2=y.1 ∧
    2-8*y.1≠0 ∧ y.1<y.2 := by
  let x := ψold.symm (ψnew y)
  have hx : x∈ψold.source := ψold.map_target hy.2
  obtain ⟨hxR,hr,hmap,he,_⟩ := actual_forward_transition hs hn ho hx
  have hf : cornerRadii x=y := by
    apply ψnew.injOn hmap hy.1
    exact he.trans (ψold.right_inv hy.2)
  have hmin : min y.1 y.2=y.1 := by
    rw [← hf,min_cornerRadii x.1 x.2 (by have h := hxR.1; linarith),
      cornerRadii_of_ge x.1 x.2 hr.le]
  have hyR : y∈radiusTarget := hn.2.2.1 ▸ hy.1
  have hden : 2-8*y.1≠0 := by
    have hd := inverse_den_pos hyR
    rw [hmin] at hd
    exact ne_of_gt hd
  refine ⟨?_,hmin,hden,?_⟩
  · change x=radiusInverse y
    rw [← hf,radiusInverse_cornerRadii hxR]
  · have hd := sub_cornerRadii x.1 x.2
    rw [hf] at hd
    have ht : 0<1+x.1 := by have h := hxR.1; linarith
    have hh := mul_pos ht (sub_pos.mpr hr)
    linarith

theorem actual_forward_contDiffOn
    (hs : T.sign 1 (T.children 1 w).1 (T.children 1 w).2=false)
    (hn : NewChartData T w fnew ψnew) (ho : OldChartData T hT w fold ψold) :
    ContDiffOn ℝ ∞ (ψnew.symm ∘ ψold) ψold.source := by
  have hp : ContDiff ℝ ∞ (fun x : ℝ × ℝ =>
      ((1-x.1)/8,(1+x.1)*x.2-x.1/4)) := by fun_prop
  apply hp.contDiffOn.congr
  intro x hx
  obtain ⟨_,hr,_,_,he⟩ := actual_forward_transition hs hn ho hx
  exact he.trans (cornerRadii_of_ge x.1 x.2 hr.le)

theorem actual_reverse_contDiffOn
    (hs : T.sign 1 (T.children 1 w).1 (T.children 1 w).2=false)
    (hn : NewChartData T w fnew ψnew) (ho : OldChartData T hT w fold ψold) :
    ContDiffOn ℝ ∞ (ψold.symm ∘ ψnew) (reverseOverlap ψnew ψold) := by
  have hp : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ =>
      (1-8*y.1,1/8+(y.2-y.1)/(2-8*y.1))) (reverseOverlap ψnew ψold) := by
    apply ContDiffOn.prodMk
    · fun_prop
    · apply ContDiffOn.add contDiffOn_const
      apply ContDiffOn.div
      · fun_prop
      · fun_prop
      · intro y hy
        exact (actual_reverse_transition hs hn ho hy).2.2.1
  apply hp.congr
  intro y hy
  obtain ⟨he,hmin,_,_⟩ := actual_reverse_transition hs hn ho hy
  change ψold.symm (ψnew y)=_
  rw [he]
  simp only [radiusInverse,hmin]

theorem actual_chartTransitionData
    (hs : T.sign 1 (T.children 1 w).1 (T.children 1 w).2=false)
    (hn : NewChartData T w fnew ψnew) (ho : OldChartData T hT w fold ψold) :
    ChartTransitionData ψnew ψold :=
  ⟨fun _ hx => actual_forward_transition hs hn ho hx,
    actual_forward_contDiffOn hs hn ho,
    fun _ hy => actual_reverse_transition hs hn ho hy,
    actual_reverse_contDiffOn hs hn ho⟩

/-- Nonempty actual overlap follows from the retained old chart point. -/
theorem actual_reverseOverlap_nonempty
    (hs : T.sign 1 (T.children 1 w).1 (T.children 1 w).2=false)
    (hn : NewChartData T w fnew ψnew) (ho : OldChartData T hT w fold ψold) :
    (reverseOverlap ψnew ψold).Nonempty := by
  have hx := ho.2.2.1
  obtain ⟨_,_,hy,he,_⟩ := actual_forward_transition hs hn ho hx
  exact ⟨cornerRadii (1/8,7/36),hy,by
    change ψnew (cornerRadii (1/8,7/36))∈ψold.target
    rw [he]
    exact ψold.map_source hx⟩

end Poincare4D.ActualC3CornerChartTransition
