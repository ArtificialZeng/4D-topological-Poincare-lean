import FiniteProtectedSourceMain
import NativeBoundaryDataResident

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.ActualFiniteProtectedSourceNeighborhoods
open WhitneyBoundaryRealization WhitneyBoundaryConsumer CleanArcRealization
open CoreReembedding CoreReembedding.BoundaryWhitneyMove
open CoreReembedding.FiniteWhitneyCancellation ActualNativeBoundaryDataAssembly

/-- An actual nonempty family in the two-dimensional source Plane, with a
nonempty protected set. The source arc is [-1,1] and the protected point is 3. -/
theorem standard_protected_family_resident :
    ∃ D : Unit → BoundaryData stationaryModel standardMoving,
      (∀ i, (∀ z : Base (D i).η, (D i).disk z = (z.val,0)) ∧
        (∀ y, (D i).patch y = (⟨y.val 0,y.val 2⟩ : Plane))) ∧
      Pairwise (fun i j => Disjoint (range (D i).patch) (range (D j).patch)) ∧
      (∀ i, (3 : Plane) ∉ range (D i).patch) ∧
    ∃ G : C(ℝ × Plane,FourSpace),
      (∀ t, G (t,3) = standardMoving 3) ∧
      ∀ x, G (1,x) ∈ stationaryModel ↔
        (∀ i, x ∉ range (D i).patch) ∧ standardMoving x ∈ stationaryModel := by
  have hclean (_i : Unit) (z : Plane) (hz : ‖z‖ < 1) (_hi : 0 < z.im) :
      standardDisk z ∉ stationaryModel := by
    intro h
    have hs : Complex.normSq z = 1 := h.1
    have hn := norm_nonneg z
    have he := Complex.sq_norm z
    nlinarith
  have hdisj : Pairwise (fun i j : Unit =>
      Disjoint (sourceArc (OpenPartialHomeomorph.refl Plane))
        (sourceArc (OpenPartialHomeomorph.refl Plane))) := by
    intro i j hij
    exact (hij (Subsingleton.elim _ _)).elim
  have havoid (_i : Unit) : Disjoint (sourceArc (OpenPartialHomeomorph.refl Plane))
      ({3} : Set Plane) := by
    apply disjoint_left.mpr
    rintro z ⟨w,⟨t,ht,rfl⟩,rfl⟩ hz
    have he : (t : Plane) = 3 := mem_singleton_iff.mp hz
    have ht3 : t = 3 := by simpa using congrArg Complex.re he
    linarith [ht.2]
  obtain ⟨_hK,P,_hP,_hPP,D,hD,hDD,hA,C,_hC,_hCD,G,_hGzero,_hGfix,_hGone,hGpre,hGprotected⟩ :=
    finiteProtectedSourceTarget_holds stationaryModel standardMoving
      (fun _ : Unit => OpenPartialHomeomorph.refl Plane)
      (by intro i t ht; trivial) (fun _ => univ) (fun _ => univ)
      (fun _ => isOpen_univ) (fun _ => isOpen_univ)
      (fun _ => subset_univ _) (fun _ => subset_univ _)
      (fun _ => standardBand) (fun _ => standardDisk)
      (by intro i z hz; rfl) (by intro i p; rfl) hclean
      (fun _ => univ) (fun _ => isOpen_univ) (fun _ => subset_univ _)
      (by intro i t u ht hp hc; rfl) ({3} : Set Plane) isClosed_singleton hdisj havoid
  exact ⟨D,fun i => ⟨(hD i).1,(hD i).2.1⟩,hDD,
    hA 3 (by simp),G,fun t => hGprotected t 3 (by simp),hGpre⟩

end Poincare4D.ActualFiniteProtectedSourceNeighborhoods

#print axioms Poincare4D.ActualFiniteProtectedSourceNeighborhoods.standard_protected_family_resident
