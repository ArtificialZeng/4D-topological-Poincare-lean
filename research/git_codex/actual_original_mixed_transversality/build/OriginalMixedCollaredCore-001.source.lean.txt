import OriginalMixedCollaredTarget
import OriginalMixedPreparationCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalMixedTransversality
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover ActualLocalTripleExclusion
open ActualFiniteTripleExclusion ActualFixedSheetProtectedPreparation
open ActualCollaredFiniteHits (replacement_eq_outside)
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology

/-- Retain original-plane transversality on the compact residual and exclude
all outer-band coincidences. Hence the SAME final disk is transverse on the
WHOLE closed source, while its collar and finite compact-open controls survive. -/
theorem collaredOriginalPlaneTransverseTarget_holds : collaredOriginalPlaneTransverseTarget := by
  intro X _ _ _ _ g d hg hd K hK hr hi ht hn ε hε havoid ι _ Bs Os hBs hOs hdBsOs
  let a := min (ε/4) (1/4 : ℝ)
  have ha : 0<a := lt_min (by linarith) (by norm_num)
  have haε : a<ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ha1 : a<1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let S := closedBall (0:ℂ) 1
  let C := closedBall (0:ℂ) (1-a)
  let U := ball (0:ℂ) (1-a/2)
  let B := {z : ℂ | 1-a≤‖z‖ ∧ ‖z‖≤1}
  let O := (g '' K)ᶜ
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
  have hB : IsCompact B := by
    apply hS.of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro z hz
      simpa only [S,mem_closedBall,dist_zero_right] using hz.2
  have hO : IsOpen O := (hK.image hg.continuous).isClosed.isOpen_compl
  have hdBO : MapsTo d B O := by
    intro z hz
    rintro ⟨y,hy,hyz⟩
    have hzcollar : |‖z‖-1|<ε := by
      rw [abs_of_nonpos (by linarith [hz.2])]
      linarith [hz.1]
    exact havoid z hzcollar y hy hyz.symm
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
  obtain ⟨β,hβ,hβr,hβi,hβt,hβn,_hclean,hrel,hplane,hcompl,hpair,_hhits,hβBO⟩ :=
    compactOriginalPlanesTransverseTarget_holds X Unit (Option ι)
      (fun _ => g) (fun _ => K) d (fun _ => hg) (fun _ => hK) hd
      S C U ∅ B' O' hS hC hCS hCU isOpen_ball isCompact_empty (empty_subset _)
      hr hi ht hn (by simp) hB' hO' hdB'O'
  have hβavoid : ∀ z : ℂ, 1-a≤‖z‖ → ‖z‖≤1 → ∀ y∈K, β z≠g y := by
    intro z hzlo hzhi y hy heq
    exact hβBO none ⟨hzlo,hzhi⟩ ⟨y,hy,heq.symm⟩
  have hinside (z : ℂ) (hz : z∈S) (y : ℂ) (hy : y∈K) (heq : β z=g y) : z∈C := by
    by_contra hzC
    have hzlo : 1-a≤‖z‖ := by
      change ¬dist z 0 ≤ 1-a at hzC
      rw [dist_zero_right] at hzC
      exact le_of_lt (lt_of_not_ge hzC)
    exact hβavoid z hzlo (mem_closedBall_zero_iff.mp hz) y hy heq
  have hwhole : PlaneMixedSurjectiveOn β g (S ×ˢ K) := by
    intro p hp heq
    exact hplane () p ⟨hinside p.1 hp.1 p.2 hp.2 heq,hp.2⟩ heq
  have hwholeCompl : ∀ x∈S, ∀ y∈K, ∀ h : g y=β x,
      IsCompl (mfderiv IPlane JFour β x).range
        (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range) := by
    intro x hx y hy h
    exact hcompl () x (hinside x hx y hy h.symm) y hy h
  have hfullPair : {p : ℂ × ℂ | p.1∈S ∧ p.2∈K ∧ β p.1=g p.2}.Finite := by
    apply (hpair ()).subset
    rintro p ⟨hx,hy,heq⟩
    exact ⟨hinside p.1 hx p.2 hy heq,hy,heq⟩
  have hfullHits : {z : ℂ | z∈S ∧ β z∈g '' K}.Finite := by
    apply (hfullPair.image Prod.fst).subset
    rintro z ⟨hz,y,hy,heq⟩
    exact ⟨(z,y),⟨hz,hy,heq.symm⟩,rfl⟩
  refine ⟨a,ha,haε,ha1,β,hβ,hβr,hβi,hβt,hβn,hrel,?_,hβavoid,hwhole,hwholeCompl,
    hfullPair,hfullHits,fun j => hβBO (some j)⟩
  intro z hz
  apply replacement_eq_outside hrel
  have hzlo := (abs_lt.mp hz).1
  change ¬dist z 0 < 1-a/2
  rw [dist_zero_right]
  linarith

end Poincare4D.ActualOriginalMixedTransversality
#print axioms Poincare4D.ActualOriginalMixedTransversality.collaredOriginalPlaneTransverseTarget_holds
