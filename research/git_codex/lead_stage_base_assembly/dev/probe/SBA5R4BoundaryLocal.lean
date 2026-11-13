import SBA5R4PhaseNormal
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open ParentCollarLead ThreeStageSmoothAtlas SmoothStageLead
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem local_neighborhood_formula (P : ParentCollarR2 sign k N) {q : Ambient}
    (hphase : P.η₀ < q.1.re ∧ q.1.re < 1/2-P.η₀) :
    ∀ᶠ r : Ambient in 𝓝 q, r ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε →
      ∃ h : collarRealR (sign k) P.lam (toCollar r) ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius,
        P.G r = FiniteKinkPlumbing.localInclusion sign k
          ((KinkyPlumbing.closedPlumbingHomeomorph (sign k) (by norm_num : normalRadius ≤ portRadius)).symm ⟨_,h⟩) := by
  have hn : ∀ᶠ r : Ambient in 𝓝 q, P.η₀ < r.1.re ∧ r.1.re < 1/2-P.η₀ :=
    (Complex.continuous_re.comp continuous_fst).continuousAt.eventually (isOpen_Ioo.mem_nhds hphase)
  filter_upwards [hn] with r hr hmem
  exact P.local_formula r ⟨hmem.1,RevPC.parentPiece_im hmem⟩ (parent_regular P hmem) hr.1.le hr.2.le

theorem local_neighborhood_inverse (P : ParentCollarR2 sign k N) {q : Ambient}
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) :
    ∃ Q : ℝ × ℝ × ℝ × ℝ → (ℝ × ℂ) × ℝ,
      ∀ᶠ r : Ambient in 𝓝 q,
        ContDiffAt ℝ ∞ (collarCoordR (sign k) P.lam) (toCollar r) ∧
        ContDiffAt ℝ ∞ Q (collarCoordR (sign k) P.lam (toCollar r)) ∧
        Q (collarCoordR (sign k) P.lam (toCollar r)) = toCollar r := by
  obtain ⟨hs,ho,Q,hQ,hleft⟩ := pcollCornerSmoothTarget_holds (sign k) P.lam
    (ExplicitFiniteGeneratorTubes.radius sign k) (1/4) P.κ
    (ExplicitFiniteGeneratorTubes.radius_pos sign k) P.lam_profile (by norm_num) (by norm_num)
  have hp := parent_in_regRegion P hq
  have hcont : Continuous toCollar := by unfold toCollar; fun_prop
  have hn : ∀ᶠ r : Ambient in 𝓝 q, toCollar r ∈ regRegion (ExplicitFiniteGeneratorTubes.radius sign k) (1/16) :=
    hcont.continuousAt.eventually ((isOpen_regRegion _ _).mem_nhds hp)
  refine ⟨Q,hn.mono ?_⟩
  intro r hr
  exact ⟨hs.contDiffAt ((isOpen_regRegion _ _).mem_nhds hr),
    hQ.contDiffAt (ho.mem_nhds ⟨toCollar r,hr,rfl⟩),hleft _ hr⟩
end Poincare4D.SBA5.R4
