import CurvedCompactContinuity

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCurvedPhaseCompactControl
open Set Function Filter Metric Topology
open ActualCurvedTorusPhaseReduction

/-- Uniform small-parameter exclusion on any compact set. Empty compact sets
are allowed. Only exclusion at parameter zero is input to this generic lemma. -/
theorem compact_small_parameter_exclusion
    {A : Type*} [TopologicalSpace A] {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    (F : ℝ × A → Y) (hF : Continuous F) (K : Set A) (hK : IsCompact K)
    (y0 : Y) (hzero : ∀ x∈K,F (0,x)≠y0) :
    ∃ delta : ℝ,0<delta ∧
      ∀ epsilon : ℝ,|epsilon|<delta → ∀ x∈K,F (epsilon,x)≠y0 := by
  let O : Set (ℝ × A) := F ⁻¹' ({y0}ᶜ)
  have hO : IsOpen O := isClosed_singleton.isOpen_compl.preimage hF
  have hbase : ({0} : Set ℝ) ×ˢ K ⊆ O := by
    rintro ⟨epsilon,x⟩ ⟨hepsilon,hx⟩
    have he : epsilon=0 := hepsilon
    subst epsilon
    exact hzero x hx
  obtain ⟨u,w,hu,_hw,h0,hKw,huw⟩ :=
    generalized_tube_lemma (isCompact_singleton : IsCompact ({0} : Set ℝ)) hK hO hbase
  obtain ⟨delta,hdelta,hdu⟩ := Metric.isOpen_iff.mp hu 0 (h0 (by simp))
  refine ⟨delta,hdelta,?_⟩
  intro epsilon hepsilon x hx
  apply huw
  refine ⟨hdu ?_,hKw hx⟩
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hepsilon

/-- The true compact phase domain has no unperturbed roots outside N, by
the actual epsilon-zero unique-root producer. Tube control supplies delta. -/
theorem curvedPhaseCompactControlTarget_holds : curvedPhaseCompactControlTarget := by
  intro beta hbeta hre N hN hroot
  let K : Set (Circle × ℝ) := (Set.univ ×ˢ Set.Icc (0 : ℝ) 2) ∩ Nᶜ
  have hK : IsCompact K :=
    (isCompact_univ.prod isCompact_Icc).inter_right hN.isClosed_compl
  let F : ℝ × (Circle × ℝ) → Plane :=
    fun p=>phaseReduced beta p.1 p.2.1 p.2.2
  have hF : Continuous F := curvedPhaseJointContinuityTarget_holds beta
  have hzero : ∀ x∈K,F (0,x)≠(0,0) := by
    intro x hx hz
    have hv : x.2∈Set.Icc (0 : ℝ) 2 := hx.1.2
    have h := (actual_curved_phase_unique_zero beta hbeta hre x.1 x.2 hv).mp hz
    have heq : x=(Circle.exp (Real.pi/2),(1/2 : ℝ)) := Prod.ext h.1 h.2
    exact hx.2 (heq.symm ▸ hroot)
  obtain ⟨delta,hdelta,hsmall⟩ := compact_small_parameter_exclusion F hF K hK (0,0) hzero
  refine ⟨delta,hdelta,?_⟩
  intro epsilon hepsilon z v hv hz
  by_contra hn
  exact hsmall epsilon hepsilon (z,v) ⟨⟨Set.mem_univ _,hv⟩,hn⟩ hz
end Poincare4D.ActualCurvedPhaseCompactControl
#print axioms Poincare4D.ActualCurvedPhaseCompactControl.compact_small_parameter_exclusion
#print axioms Poincare4D.ActualCurvedPhaseCompactControl.curvedPhaseCompactControlTarget_holds
