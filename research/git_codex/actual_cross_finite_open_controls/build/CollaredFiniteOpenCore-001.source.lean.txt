import CollaredFiniteOpenTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCrossFiniteOpenControls
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover ActualLocalTripleExclusion
open ActualFiniteTripleExclusion ActualFixedSheetProtectedPreparation
open ActualCollaredFiniteHits (replacement_eq_outside)
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology

/-- The original compact image has finite hits on the WHOLE closed disk.
The annular overlap is protected by the actual open-control supplier before
its Sard parameter is chosen. No auxiliary extension needs collar avoidance. -/
theorem collaredFiniteHitsFiniteOpenControlsTarget_holds : collaredFiniteHitsFiniteOpenControlsTarget := by
  classical
  intro X _ _ _ _ Y _ _ F hF κ _ e K he hK hcover d hd hr hi ht hn ε hε havoid ι _ Bs Os hBs hOs hdBsOs
  let a := min (ε/4) (1/4 : ℝ)
  have ha : 0<a := lt_min (by linarith) (by norm_num)
  have haε : a<ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ha1 : a<1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let S := closedBall (0 : ℂ) 1
  let C := closedBall (0 : ℂ) (1-a)
  let U := ball (0 : ℂ) (1-a/2)
  let B := {z : ℂ | 1-a≤‖z‖ ∧ ‖z‖≤1}
  let O := (range F)ᶜ
  have hS : IsCompact S := isCompact_closedBall _ _
  have hC : IsCompact C := isCompact_closedBall _ _
  have hCS : C⊆S := by
    intro z hz
    change dist z 0 ≤ 1-a at hz
    change dist z 0 ≤ 1
    linarith
  have hCU : C⊆U := by
    intro z hz
    change dist z 0 ≤ 1-a at hz
    change dist z 0 < 1-a/2
    linarith
  have hU : IsOpen U := isOpen_ball
  have hB : IsCompact B := by
    apply hS.of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro z hz
      simpa only [S,mem_closedBall,dist_zero_right] using hz.2
  have hO : IsOpen O := (isCompact_range hF).isClosed.isOpen_compl
  have hdBO : MapsTo d B O := by
    intro z hz
    change d z∉range F
    rintro ⟨y,hy⟩
    have hzcollar : |‖z‖-1|<ε := by
      rw [abs_of_nonpos (by linarith [hz.2])]
      linarith [hz.1]
    exact havoid z hzcollar y hy.symm
  let B' : Option ι → Set ℂ := fun j => j.elim B Bs
  let O' : Option ι → Set X := fun j => j.elim O Os
  have hB' : ∀ j, IsCompact (B' j) := by
    intro j
    cases j with
    | none => exact hB
    | some j => exact hBs j
  have hO' : ∀ j, IsOpen (O' j) := by
    intro j
    cases j with
    | none => exact hO
    | some j => exact hOs j
  have hdB'O' : ∀ j, MapsTo d (B' j) (O' j) := by
    intro j
    cases j with
    | none => exact hdBO
    | some j => exact hdBsOs j
  obtain ⟨β,hβ,hβr,hβi,hβt,hβn,_hclean,hrel,hfinite,hβBO⟩ :=
    compactCrossDiskFiniteOpenControlsTarget_holds X κ (Option ι) e K d he hK hd
      S C U ∅ B' O' hS hC hCS hCU hU isCompact_empty (empty_subset _) hr hi ht hn
      (by simp) hB' hO' hdB'O'
  have hβavoid : ∀ z : ℂ, 1-a≤‖z‖ → ‖z‖≤1 → ∀ y, β z≠F y := by
    intro z hzlo hzhi y heq
    exact hβBO none ⟨hzlo,hzhi⟩ ⟨y,heq.symm⟩
  refine ⟨a,ha,haε,ha1,β,hβ,hβr,hβi,hβt,hβn,hrel,?_,hβavoid,?_,fun j => hβBO (some j)⟩
  · intro z hz
    apply replacement_eq_outside hrel
    have hzlo := (abs_lt.mp hz).1
    change ¬dist z 0 < 1-a/2
    rw [dist_zero_right]
    linarith
  · apply (Set.finite_iUnion hfinite).subset
    intro z hz
    have hzhi : ‖z‖≤1 := by simpa only [mem_closedBall,dist_zero_right] using hz.1
    by_cases hzC : z∈C
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hz.2)
      exact mem_iUnion.mpr ⟨i,hzC,hi⟩
    · have hzlo : 1-a≤‖z‖ := by
        change ¬dist z 0 ≤ 1-a at hzC
        rw [dist_zero_right] at hzC
        exact le_of_lt (lt_of_not_ge hzC)
      obtain ⟨y,hy⟩ := hz.2
      exact (hβavoid z hzlo hzhi y hy.symm).elim

end Poincare4D.ActualCrossFiniteOpenControls
#print axioms Poincare4D.ActualCrossFiniteOpenControls.collaredFiniteHitsFiniteOpenControlsTarget_holds
