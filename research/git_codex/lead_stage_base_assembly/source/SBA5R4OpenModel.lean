import SBA5R4Close2
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open ThreeStageSmoothAtlas SmoothStageLead ParentCollarLead
open GlobalSelfPlumbing (Ambient)

theorem fullPort_record_of_open_smooth_model
    {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}
    (P : ParentCollarR2 sign k N) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε)
    (a : FiniteKinkPorts.Label n) (F : Ambient → Ambient)
    (V : Set Ambient) (hV : IsOpen V) (hqV : q ∈ V)
    (hF : ContDiffOn ℝ ∞ F V)
    (hi : (fderiv ℝ F q).IsInvertible)
    (hrep : ∀ r ∈ V,
      r ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε →
      SBase.FullPortRep sign a (F r) (P.G r)) :
    ∃ U : Set (SBase.Block sign), ∃ hU : IsOpen U, P.G q ∈ U ∧
      Nonempty (SBase.FullPortCoordinates sign a ((rawParentChart P q.1.re).restr U)) := by
  have hc := (hF.continuousOn_fderiv_of_isOpen hV (by simp)).continuousAt (hV.mem_nhds hqV)
  have hn := hc.eventually hi.eventually_nhds
  apply fullPort_record_of_local_diffeomorphism P q hq a F
  filter_upwards [hV.mem_nhds hqV,hn] with r hr hi hmem
  exact ⟨hrep r hr hmem,hF.contDiffAt (hV.mem_nhds hr),hi⟩
end Poincare4D.SBA5.R4
