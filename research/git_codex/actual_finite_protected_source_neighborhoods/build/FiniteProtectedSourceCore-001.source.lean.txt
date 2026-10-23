import FiniteProtectedSourceTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
namespace Poincare4D.ActualFiniteProtectedSourceNeighborhoods
open WhitneyBoundaryRealization WhitneyBoundaryConsumer CleanArcRealization
open CoreReembedding CoreReembedding.BoundaryWhitneyMove
open CoreReembedding.FiniteWhitneyCancellation ActualNativeBoundarySourceControl

/-- Genuine compact source arcs are separated by the existing finite theorem.
The controlled BoundaryData producer and finite move then share exactly S/g. -/
theorem finiteProtectedSourceTarget_holds : finiteProtectedSourceTarget := by
  classical
  intro ι X M _ _ _ _ S g b hbtarget Um Us hUm hUs hKm hKs F d hzero hpre hclean
    Jb hJb hIJb hmoving A hA hdisjoint havoid
  have hK (i : ι) : IsCompact (sourceArc (b i)) := by
    apply (isCompact_Icc.image Complex.continuous_ofReal).image_of_continuousOn
    apply (b i).symm.continuousOn.mono
    rintro z ⟨t,ht,rfl⟩
    exact hbtarget i t ht
  have hKA (i : ι) : sourceArc (b i) ⊆ Aᶜ := by
    intro x hx ha
    exact Set.disjoint_left.mp (havoid i) hx ha
  obtain ⟨P,hP,hPP⟩ := FiniteCompactNeighborhoods.exists_pairwise_disjoint_open_neighborhoods
    (fun i => sourceArc (b i)) hA.isOpen_compl hK hKA hdisjoint
  have hdata (i : ι) : ∃ D : BoundaryData S g,
      (∀ z : Base D.η, D.disk z = d i z.val) ∧
      (∀ y, D.patch y = (b i).symm (⟨y.val 0,y.val 2⟩ : Plane)) ∧
      range D.patch ⊆ (b i).source ∧ range D.patch ⊆ P i := by
    have haxis (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : (b i).symm (t : Plane) ∈ P i :=
      (hP i).2.1 ⟨(t : Plane),⟨t,ht,rfl⟩,rfl⟩
    obtain ⟨D,hd,hpatch,hsource,hcontrol,_hmove⟩ := nativeBoundarySourceControlTarget_holds
      S g (b i) (hbtarget i) (Um i) (Us i) (hUm i) (hUs i) (hKm i) (hKs i)
      (F i) (d i) (hzero i) (hpre i) (hclean i) (Jb i) (hJb i) (hIJb i)
      (hmoving i) (P i) (hP i).1 haxis
    exact ⟨D,hd,hpatch,hsource,hcontrol⟩
  choose D hD using hdata
  have hDD : Pairwise (fun i j => Disjoint (range (D i).patch) (range (D j).patch)) := by
    intro i j hij
    exact (hPP hij).mono (hD i).2.2.2 (hD j).2.2.2
  have hprotected (x : X) (hx : x ∈ A) (i : ι) : x ∉ range (D i).patch := by
    intro hp
    exact (hP i).2.2 ((hD i).2.2.2 hp) hx
  obtain ⟨C,hC,hCD,G,hGzero,hGfix,hGone,hGpre⟩ := exists_finite_moves S g D hDD
  refine ⟨hK,P,hP,hPP,D,hD,hDD,hprotected,C,hC,hCD,G,hGzero,hGfix,hGone,hGpre,?_⟩
  intro t x hx
  apply hGfix t x
  intro hc
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hCD hc)
  exact hprotected x hx i hi

end Poincare4D.ActualFiniteProtectedSourceNeighborhoods

#print axioms Poincare4D.ActualFiniteProtectedSourceNeighborhoods.finiteProtectedSourceTarget_holds
