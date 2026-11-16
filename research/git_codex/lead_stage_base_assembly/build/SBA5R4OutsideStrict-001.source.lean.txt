import SBA5R4OutsideRecord
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open SmoothStageLead ThreeStageSmoothAtlas ParentCollarLead
open GlobalSelfPlumbing (Ambient)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem outside_strict_record (P : ParentCollarR2 sign k N) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε)
    (hl : (1/2 : ℝ) < q.1.re) (hr : q.1.re < 1) :
    ∃ U : Set (SBase.Block sign), ∃ hU : IsOpen U, P.G q ∈ U ∧
      Nonempty (SBase.OutsideCoordinates sign ((rawParentChart P q.1.re).restr U)) := by
  obtain ⟨W,hW,hqW,hs,_,ho,Q,hQ,hleft⟩ := pcollA3OutsideTarget_holds (sign k) q ⟨hl.le,hr.le⟩
    (hq.1.2.1.trans_le P.ε_small)
  let θ := (outsideModel (sign k) q).2.2
  have hsAt : ContDiffAt ℝ ∞ (outsideModel (sign k)) q := hs.contDiffAt (hW.mem_nhds hqW)
  have hangle : ∀ᶠ r : Ambient in 𝓝 q, |(outsideModel (sign k) r).2.2-θ| < Real.pi :=
    (hsAt.continuousAt.snd.snd.sub continuousAt_const).abs.eventually
      (isOpen_Iio.mem_nhds (by change |(outsideModel (sign k) q).2.2-θ| < Real.pi; simpa [θ] using Real.pi_pos))
  have hphase : ∀ᶠ r : Ambient in 𝓝 q, (1/2 : ℝ) < r.1.re ∧ r.1.re < 1 :=
    (Complex.continuous_re.comp continuous_fst).continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨hl,hr⟩)
  have hn : ∀ᶠ r : Ambient in 𝓝 q,
      r ∈ W ∧ (1/2 : ℝ) < r.1.re ∧ r.1.re < 1 ∧ |(outsideModel (sign k) r).2.2-θ| < Real.pi := by
    filter_upwards [hW.mem_nhds hqW,hangle,hphase] with r hw ha hp
    exact ⟨hw,hp.1,hp.2,ha⟩
  obtain ⟨V,hsub,hV,hqV⟩ := mem_nhds_iff.mp hn
  obtain ⟨U,hU,hcover,hrecord⟩ := outside_record_of_local_data P q.1.re θ V hV Q (by
    intro r hv _
    obtain ⟨hw,hleftPhase,hrightPhase,ha⟩ := hsub hv
    exact ⟨hleftPhase,hrightPhase,ha,hs.contDiffAt (hW.mem_nhds hw),
      hQ.contDiffAt (ho.mem_nhds ⟨r,hw,rfl⟩),hleft r hw⟩)
  refine ⟨U,hU,hcover q ⟨hq,?_⟩ hqV,hrecord⟩
  simp [phaseWindow]

theorem boundaryOutsideCaseTargetR4_of_cone
    (hCone : BoundaryConeCaseTargetR4) : BoundaryOutsideCaseTargetR4 := by
  apply boundaryOutsideCaseTargetR4_of_records hCone
  intro n sign k N P _ q hq _ hl hr
  exact outside_strict_record P q hq hl hr
end Poincare4D.SBA5.R4
