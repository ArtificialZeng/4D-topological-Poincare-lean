import SBA5R4DiskInverse
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open ThreeStageSmoothAtlas SmoothStageLead ParentCollarLead
open GlobalSelfPlumbing (Ambient)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem inverse_smooth_of_derivative (e : OpenPartialHomeomorph Ambient Ambient) (r : Ambient)
    (hr : r ∈ e.source) (hs : ContDiffAt ℝ ∞ (e : Ambient → Ambient) r)
    (hi : (fderiv ℝ (e : Ambient → Ambient) r).IsInvertible) :
    ContDiffAt ℝ ∞ (e.symm : Ambient → Ambient) (e r) := by
  obtain ⟨A,hA⟩ := hi
  apply e.contDiffAt_symm (e.map_source hr) (f₀' := A)
  · rw [e.left_inv hr,hA]
    exact (hs.differentiableAt (by simp)).hasFDerivAt
  · rw [e.left_inv hr]
    exact hs

theorem derivative_invertible_comp (F G : Ambient → Ambient) (r : Ambient)
    (hF : ContDiffAt ℝ ∞ F r) (hG : ContDiffAt ℝ ∞ G (F r))
    (hiF : (fderiv ℝ F r).IsInvertible) (hiG : (fderiv ℝ G (F r)).IsInvertible) :
    (fderiv ℝ (G ∘ F) r).IsInvertible := by
  obtain ⟨A,hA⟩ := hiF
  obtain ⟨B,hB⟩ := hiG
  refine ⟨A.trans B,?_⟩
  rw [fderiv_comp r (hG.differentiableAt (by simp)) (hF.differentiableAt (by simp)),← hA,← hB]
  rfl

theorem fullPort_record_of_local_diffeomorphism (P : ParentCollarR2 sign k N) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε)
    (a : FiniteKinkPorts.Label n) (F : Ambient → Ambient)
    (hlocal : ∀ᶠ r : Ambient in 𝓝 q,
      r ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε →
        SBase.FullPortRep sign a (F r) (P.G r) ∧ ContDiffAt ℝ ∞ F r ∧
        (fderiv ℝ F r).IsInvertible) :
    ∃ U : Set (SBase.Block sign), ∃ hU : IsOpen U, P.G q ∈ U ∧
      Nonempty (SBase.FullPortCoordinates sign a ((rawParentChart P q.1.re).restr U)) := by
  obtain ⟨V,hsub,hV,hqV⟩ := mem_nhds_iff.mp hlocal
  have hd := hsub hqV hq
  obtain ⟨e,he,hqe,_⟩ := smooth_local_inverse hd.2.1 hd.2.2
  obtain ⟨U,hU,hcover,hrecord⟩ := fullPort_record_of_local_data P q.1.re a
    (V ∩ e.source) (hV.inter e.open_source) F e.symm (by
      intro r hr hmem
      have hd := hsub hr.1 hmem
      refine ⟨hd.1,hd.2.1,?_,?_⟩
      · rw [← he] at hd ⊢
        exact inverse_smooth_of_derivative e r hr.2 hd.2.1 hd.2.2
      · rw [← he]
        exact e.left_inv hr.2)
  refine ⟨U,hU,hcover q ⟨hq,?_⟩ ⟨hqV,hqe⟩,hrecord⟩
  simp [phaseWindow]
end Poincare4D.SBA5.R4
