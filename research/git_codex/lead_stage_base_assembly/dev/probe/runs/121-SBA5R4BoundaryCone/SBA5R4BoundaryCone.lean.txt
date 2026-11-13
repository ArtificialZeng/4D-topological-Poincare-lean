import SBA5R4PhaseNormal
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open ParentCollarLead ThreeStageSmoothAtlas SmoothStageLead
open GlobalSelfPlumbing (Ambient)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem cone_neighborhood_inverse (P : ParentCollarR2 sign k N) (hP : ParentJunctionCertified P)
    (j : Bool) {q : Ambient} (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε)
    (hphase : 0 < jSide j * (q.1.re-jTau j) ∧ jSide j * (q.1.re-jTau j) < P.η₀) :
    ∃ (U : Set Ambient) (e : OpenPartialHomeomorph Ambient Ambient),
      IsOpen U ∧ q ∈ U ∧ (e : Ambient → Ambient) = jPolarR2 (sign k) j P.lam P.η₀ ∧
      ContDiffAt ℝ ∞ (e.symm : Ambient → Ambient) (jPolarR2 (sign k) j P.lam P.η₀ q) ∧
      ∀ r ∈ U, e.symm (jPolarR2 (sign k) j P.lam P.η₀ r) = r ∧
        (r ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε →
          ∃ h : jDisk (sign k) (FiniteKinkPorts.center (k,j)) (jPolarR2 (sign k) j P.lam P.η₀ r) ∈ cReg (k,j),
            P.G r = cdisk sign (k,j) ⟨_,h⟩) := by
  have habs : |q.1.re-jTau j| < P.η₀ := by
    cases j <;> simp [jSide,jTau] at hphase ⊢ <;>
      rw [abs_lt] <;> constructor <;> linarith
  obtain ⟨e,he,hqe,hi⟩ := parent_cone_inverse P hP j q hq habs
  let V : Set Ambient := {r | 0 < jSide j * (r.1.re-jTau j) ∧ jSide j * (r.1.re-jTau j) < P.η₀}
  have hc : Continuous (fun r : Ambient => jSide j * (r.1.re-jTau j)) := by fun_prop
  have hV : IsOpen V := (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  refine ⟨e.source ∩ V,e,e.open_source.inter hV,⟨hqe,hphase⟩,he,hi,?_⟩
  intro r hr
  refine ⟨?_,?_⟩
  · rw [← he]
    exact e.left_inv hr.1
  · intro hmem
    exact P.cone_formula j r ⟨hmem.1,RevPC.parentPiece_im hmem⟩ (parent_regular P hmem) hr.2.1.le hr.2.2

theorem polar_outside_agreement (negative j : Bool) (lam : ℝ → ℝ) (η : ℝ) (q : Ambient)
    (hphase : jSide j * (q.1.re-jTau j) ≤ 0) :
    jPolarR2 negative j lam η q = jOut negative j q := by
  have hw : jWeightR j lam q = 1 := by
    unfold jWeightR
    split_ifs with hd
    · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)]
      norm_num
    · simp
  simp [jPolarR2,hw]
end Poincare4D.SBA5.R4
