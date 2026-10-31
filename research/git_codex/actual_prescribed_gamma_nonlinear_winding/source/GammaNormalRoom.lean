import GammaNonlinearTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPrescribedGammaNonlinearWinding
open Set Function Filter Metric Topology
open scoped ContDiff
open ActualUniformZeroFamilyRoom

/-- Genuine uniform normal-axis separation. A second shrinking retains the
OUTPUT base in the SAME injection room, so a nonzero normal cannot map to
its zero axis. Distinct centres or an unproved fibre-preserving law are not used. -/
theorem uniform_normal_nonzero
    {Psi : ℝ × (ℂ × ℂ) → ℂ × ℂ} {O : Set ℂ} {rho : ℝ}
    {S : Set ℂ} {V : Set (ℂ × ℂ)}
    (D : UniformZeroFamilyRoom Psi O rho S V) (hS : IsCompact S) :
    ∃ e : ℝ,0<e ∧ e<D.radius ∧
      ∀ (t : ℝ),t∈Icc (0:ℝ) 1 → ∀ z∈S,∀ w∈ball (0:ℂ) e,
        w≠0 → (Psi (t,(z,w))).2≠0 := by
  let T := D.time ×ˢ (D.base ×ˢ ball (0:ℂ) D.radius)
  have hT : IsOpen T := D.time_open.prod (D.base_open.prod isOpen_ball)
  let Q := T ∩ (fun q => (Psi q).1) ⁻¹' D.base
  have hQ : IsOpen Q := D.joint_smooth.continuousOn.fst.isOpen_inter_preimage hT D.base_open
  let assoc : (ℝ × ℂ) × ℂ → ℝ × (ℂ × ℂ) := fun p => (p.1.1,(p.1.2,p.2))
  have ha : Continuous assoc := by fun_prop
  have hRect : (Icc (0:ℝ) 1 ×ˢ S) ×ˢ ({0} : Set ℂ)⊆assoc ⁻¹' Q := by
    rintro ⟨⟨t,z⟩,w⟩ ⟨⟨ht,hz⟩,hw⟩
    have hw0 : w=0 := mem_singleton_iff.mp hw
    subst w
    have htb := D.time_contains ht
    have hzb := D.source_contains hz
    refine ⟨⟨htb,hzb,mem_ball_self D.radius_pos⟩,?_⟩
    change (Psi (t,(z,0))).1∈D.base
    rw [D.zero t htb z hzb]
    exact hzb
  obtain ⟨A,Z,hA,hZ,hKA,h0Z,hAZ⟩ := generalized_tube_lemma
    (isCompact_Icc.prod hS) isCompact_singleton (hQ.preimage ha) hRect
  obtain ⟨eps,heps,hball⟩ := Metric.mem_nhds_iff.mp (hZ.mem_nhds (h0Z (mem_singleton 0)))
  let e := min eps (D.radius/2)
  have he : 0<e := lt_min heps (half_pos D.radius_pos)
  have heD : e<D.radius := (min_le_right _ _).trans_lt (half_lt_self D.radius_pos)
  refine ⟨e,he,heD,?_⟩
  intro t ht z hz w hw hn hzero
  have hqa : ((t,z),w)∈assoc ⁻¹' Q := hAZ
    ⟨hKA ⟨ht,hz⟩,hball (ball_subset_ball (min_le_left eps (D.radius/2)) hw)⟩
  have hq : (t,(z,w))∈Q := hqa
  have hout : (Psi (t,(z,w))).1∈D.base := hq.2
  have hother : (t,((Psi (t,(z,w))).1,0))∈T :=
    ⟨D.time_contains ht,hout,mem_ball_self D.radius_pos⟩
  have houtzero : Psi (t,((Psi (t,(z,w))).1,0))=Psi (t,(z,w)) := by
    rw [D.zero t (D.time_contains ht) _ hout]
    exact Prod.ext rfl hzero.symm
  have hh := D.augmented_injective hq.1 hother
    (show augmentedZeroFamily Psi (t,(z,w))=
      augmentedZeroFamily Psi (t,((Psi (t,(z,w))).1,0)) from
      Prod.ext rfl houtzero.symm)
  exact hn (congrArg (fun q : ℝ × (ℂ × ℂ) => q.2.2) hh)

end Poincare4D.ActualPrescribedGammaNonlinearWinding
