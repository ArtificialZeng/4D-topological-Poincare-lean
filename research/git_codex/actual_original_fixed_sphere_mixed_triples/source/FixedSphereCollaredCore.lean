import FixedSphereCollaredTarget
import ControlledMixedTripleCore
import ExactRadiusSphereCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalFixedSphereMixedTriples
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFixedSheetTransverseStep ActualFiniteTripleExclusion ActualMixedTripleExclusion
open ActualOriginalMixedTransversality
open DifferentialGeometry.Topology
open ActualCollaredFiniteHits (replacement_eq_outside)

/-- Same explicit q_R is used before, during and after mixed-triple removal.
Its entire range is K, so no auxiliary sphere points escape the actual collar
hypothesis. Both perturbations preserve the original finite open controls. -/
theorem fixedSphereCollaredMixedTripleTarget_holds : fixedSphereCollaredMixedTripleTarget := by
  intro X _ _ _ _ g d hg hd R hR
  dsimp only
  let K : Set ℂ := closedBall 0 R
  let q : CellBoundary 3 → ℂ := fun p => R • CompressionSphere.sxy p
  obtain ⟨hq,hqrange⟩ := exactRadiusSphereTarget_holds R hR
  have hqK (p : CellBoundary 3) : q p∈K := by
    change q p∈closedBall (0:ℂ) R
    rw [←hqrange]
    exact ⟨p,rfl⟩
  have hcover : K⊆range q := hqrange.ge
  intro hr hi ht hn ε hε havoid ι _ Bs Os hBs hOs hdBsOs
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
  have hK : IsCompact K := isCompact_closedBall _ _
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
    have hc : |‖z‖-1|<ε := by
      rw [abs_of_nonpos (by linarith [hz.2])]
      linarith [hz.1]
    exact havoid z hc y hy hyz.symm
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
  obtain ⟨δ,hδ,hδr,hδi,hδt,hδn,_hδclean,hrelδ,hδreg,hδBO⟩ :=
    ActualCrossFiniteOpenControls.finiteFixedSheetsFiniteOpenControlsTarget_holds X Unit (Option ι)
      (fun _ => g ∘ q) d (fun _ => hg.comp hq) hd S C U ∅ B' O'
      hS hC hCS hCU isOpen_ball isCompact_empty (empty_subset _)
      hr hi ht hn (by simp) hB' hO' hdB'O'
  have hδavoid : ∀ z : ℂ, 1-a≤‖z‖ → ‖z‖≤1 → ∀ y∈K, δ z≠g y := by
    intro z hlo hhi y hy heq
    exact hδBO none ⟨hlo,hhi⟩ ⟨y,hy,heq.symm⟩
  have hδinside (z : ℂ) (hz : z∈S) (y : ℂ) (hy : y∈K) (heq : δ z=g y) : z∈C := by
    by_contra hzC
    have hlo : 1-a≤‖z‖ := by
      change ¬dist z 0 ≤ 1-a at hzC
      rw [dist_zero_right] at hzC
      exact le_of_lt (lt_of_not_ge hzC)
    exact hδavoid z hlo (mem_closedBall_zero_iff.mp hz) y hy heq
  have hδwhole : NativeMixedSurjectiveOn δ (g ∘ q) (S ×ˢ univ) := by
    intro p hp heq
    exact hδreg () p ⟨hδinside p.1 hp.1 (q p.2) (hqK p.2) heq,mem_univ _⟩ heq
  have hmove : ∀ t∈mixedTriples δ (g ∘ q) S, t.1∈U ∧ t.2.1∈U := by
    rintro t ⟨hx,hx',_hne,heq,heg⟩
    exact ⟨hCU (hδinside t.1 hx (q t.2.2) (hqK _) heg),
      hCU (hδinside t.2.1 hx' (q t.2.2) (hqK _) (heq.symm.trans heg))⟩
  obtain ⟨β,hβ,hβr,hβi,hβt,hβn,_hβclean,hrelβ,hβreg,hno,hfiniteSphere,_hcomp,_hunique,hβBO⟩ :=
    protectedMixedTripleFiniteOpenTarget_holds X δ (g ∘ q) hδ (hg.comp hq)
      S S ∅ U hS hS isCompact_empty (Subset.refl _) (empty_subset _) isOpen_ball
      hδr hδi hδt hδn (by simp) hδwhole hmove
      (Option ι) B' O' hB' hO' hδBO
  have hrel : RelativeReplacement d β U := by
    simpa only [union_self] using relativeReplacement_trans hd.continuous hrelδ hrelβ
  obtain ⟨hplane,hcompl⟩ := originalMixedTransportTarget_holds X β g q hβ hg hq S K hcover hβreg
  have hpairs : {p : ℂ × ℂ | p.1∈S ∧ p.2∈K ∧ β p.1=g p.2}.Finite := by
    apply (hfiniteSphere.image (fun p : MixedSpace => (p.1,q p.2))).subset
    rintro ⟨x,y⟩ ⟨hx,hy,heq⟩
    obtain ⟨s,hqs⟩ := hcover hy
    refine ⟨(x,s),⟨hx,?_⟩,?_⟩
    · simpa only [comp_apply,hqs] using heq
    · simp only [hqs]
  have hhits : {z : ℂ | z∈S ∧ β z∈g '' K}.Finite := by
    apply (hpairs.image Prod.fst).subset
    rintro z ⟨hz,y,hy,heq⟩
    exact ⟨(z,y),⟨hz,hy,heq.symm⟩,rfl⟩
  have hnoOriginal : ∀ x∈S, ∀ x'∈S, ∀ y∈K, x≠x' → β x=β x' → β x=g y → False := by
    intro x hx x' hx' y hy hne heq heg
    obtain ⟨s,hqs⟩ := hcover hy
    have hm : (x,x',s)∈mixedTriples β (g ∘ q) S :=
      ⟨hx,hx',hne,heq,by simpa only [comp_apply,hqs] using heg⟩
    simp only [hno,mem_empty_iff_false] at hm
  refine ⟨a,ha,haε,ha1,β,hβ,hβr,hβi,hβt,hβn,hrel,?_,?_,hplane,hcompl,
    hpairs,hhits,(fun j => hβBO (some j)),hβreg,hnoOriginal⟩
  · intro z hz
    apply replacement_eq_outside hrel
    have hlo := (abs_lt.mp hz).1
    change ¬dist z 0 < 1-a/2
    rw [dist_zero_right]
    linarith
  · intro z hlo hhi y hy heq
    exact hβBO none ⟨hlo,hhi⟩ ⟨y,hy,heq.symm⟩

end Poincare4D.ActualOriginalFixedSphereMixedTriples
#print axioms Poincare4D.ActualOriginalFixedSphereMixedTriples.fixedSphereCollaredMixedTripleTarget_holds
