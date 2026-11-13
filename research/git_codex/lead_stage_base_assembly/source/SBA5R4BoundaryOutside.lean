import SBA5R4PhaseNormal
import SBA5R4ModelCoordinates
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open ParentCollarLead ThreeStageSmoothAtlas SmoothStageLead
open GlobalSelfPlumbing (Ambient)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem outside_neighborhood_formula (P : ParentCollarR2 sign k N) {q : Ambient}
    (hphase : (1/2 : ℝ) < q.1.re ∧ q.1.re < 1) :
    ∀ᶠ r : Ambient in 𝓝 q, r ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε →
      ∃ o : FiniteKinkPorts.Outside n, ((o.1 : ℂ),(o.2 : ℂ)) = parentCoord sign k r ∧
        P.G r = FiniteKinkPlumbing.outsideInclusion sign o := by
  have hn : ∀ᶠ r : Ambient in 𝓝 q, (1/2 : ℝ) < r.1.re ∧ r.1.re < 1 :=
    (Complex.continuous_re.comp continuous_fst).continuousAt.eventually (isOpen_Ioo.mem_nhds hphase)
  filter_upwards [hn] with r hr hmem
  exact P.outside_formula r ⟨hmem.1,RevPC.parentPiece_im hmem⟩ (parent_regular P hmem) hr.1.le hr.2.le

theorem outside_neighborhood_inverse (P : ParentCollarR2 sign k N) {q : Ambient}
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε)
    (hphase : q.1.re ∈ Icc (1/2 : ℝ) 1) :
    ∃ U : Set Ambient, IsOpen U ∧ q ∈ U ∧ ∃ Q : ℝ × ℂ × ℝ → Ambient,
      (∀ r ∈ U, ContDiffAt ℝ ∞ (outsideModel (sign k)) r ∧
        ContDiffAt ℝ ∞ Q (outsideModel (sign k) r) ∧ Q (outsideModel (sign k) r) = r) := by
  obtain ⟨U,hU,hqU,hs,_,ho,Q,hQ,hleft⟩ := pcollA3OutsideTarget_holds (sign k) q hphase
    (hq.1.2.1.trans_le P.ε_small)
  exact ⟨U,hU,hqU,Q,fun r hr => ⟨hs.contDiffAt (hU.mem_nhds hr),
    hQ.contDiffAt (ho.mem_nhds ⟨r,hr,rfl⟩),hleft r hr⟩⟩
end Poincare4D.SBA5.R4
