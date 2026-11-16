import SBA5R4ConeRadii
import SBA5R4PhysicalInverse
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open ThreeStageSmoothAtlas SmoothStageLead ParentCollarLead
open GlobalSelfPlumbing (Ambient)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem cone_fullPort_record (P : ParentCollarR2 sign k N) (hP : ParentJunctionCertified P)
    (q : Ambient) (j : Bool)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) (hz : q.1.im = 0)
    (hl : 0 ≤ jSide j*(q.1.re-jTau j)) (hu : jSide j*(q.1.re-jTau j) < P.η₀) :
    ∃ U : Set (SBase.Block sign), ∃ hU : IsOpen U, P.G q ∈ U ∧
      Nonempty (SBase.FullPortCoordinates sign (k,j) ((rawParentChart P q.1.re).restr U)) := by
  have habs : |q.1.re-jTau j| < P.η₀ := by
    cases j <;> simp [jSide,jTau] at hl hu ⊢ <;> rw [abs_lt] <;> constructor <;> linarith
  obtain ⟨ρ,hρ,hρs,hc⟩ := hP
  have hbox := parent_in_junctionBox P hρ hq j habs
  have hs := (hc j).1.contDiffAt ((junctionBox_isOpen j _ _ _).mem_nhds hbox)
  have hpos := cone_boundary_radii P j q hq hz hl hu
  let V : Set Ambient := {y | 0 < y.1.re ∧ 0 < y.1.im}
  have hV : IsOpen V :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
      (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst))
  have hnpos := hs.continuousAt.eventually (hV.mem_nhds hpos)
  apply fullPort_record_of_local_diffeomorphism P q hq (k,j)
    (jDisk (sign k) (FiniteKinkPorts.center (k,j)) ∘ jPolarR2 (sign k) j P.lam P.η₀)
  filter_upwards [cone_neighborhood_fullPort P ⟨ρ,hρ,hρs,hc⟩ j q hq hl hu,
    (junctionBox_isOpen j _ _ _).mem_nhds hbox,hnpos] with r hr hb hp hmem
  have hsP := (hc j).1.contDiffAt ((junctionBox_isOpen j _ _ _).mem_nhds hb)
  have hiP := (hc j).2.2.1 r ⟨hb,RevPC.parentPiece_im hmem⟩
  have hsD : ContDiffAt ℝ ∞ (jDisk (sign k) (FiniteKinkPorts.center (k,j)))
      (jPolarR2 (sign k) j P.lam P.η₀ r) :=
    (contDiff_jDisk (sign k) (FiniteKinkPorts.center (k,j))).contDiffAt
  have hiD := disk_derivative_invertible (sign k) (FiniteKinkPorts.center (k,j)) _ hp.1 hp.2
  exact ⟨hr hmem,hsD.comp r hsP,derivative_invertible_comp _ _ r hsP hsD hiP hiD⟩

theorem boundaryConeCaseTargetR4_holds : BoundaryConeCaseTargetR4 := by
  apply boundaryConeCaseTargetR4_of_records
  intro n sign k N P hP q j hq hz hl hu
  exact cone_fullPort_record P hP q j hq hz hl hu

theorem boundaryOutsideCaseTargetR4_holds : BoundaryOutsideCaseTargetR4 :=
  boundaryOutsideCaseTargetR4_of_cone boundaryConeCaseTargetR4_holds
end Poincare4D.SBA5.R4
