import PCA2UniformData
import PCA2Transition
import PCSInverse

/-! Analytic open embeddings of the actual common-scale cone on negative-depth boxes.
These maps take values in the polar model, not yet in the block quotient. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCA2

/-- Open polar-coordinate domain at strictly negative depth. -/
def junctionNeg (j : Bool) (δ ρ η : ℝ) : Set (ℂ × ℂ) :=
  jBoxR2 j δ ρ η ∩ {q | q.1.im < 0}

theorem isOpen_junctionNeg (j : Bool) (δ ρ η : ℝ) : IsOpen (junctionNeg j δ ρ η) :=
  (isOpen_jBoxR2 j δ ρ η).inter
    (isOpen_lt (Complex.continuous_im.comp continuous_fst) continuous_const)

/-- The uniform analytic hypothesis supplies a genuine open embedding on each negative box,
with a single smooth inverse on its image. -/
theorem uniform_neg_chart {negative : Bool} {δ ρ ε₀ : ℝ}
    (P : UniformPreparation negative δ ρ ε₀) (j : Bool) :
    IsOpenEmbedding (fun q : junctionNeg j δ ρ P.η => jPolarR2 negative j P.lam P.η q) ∧
    ∃ Q : ℂ × ℂ → ℂ × ℂ,
      ContDiffOn ℝ ∞ Q (jPolarR2 negative j P.lam P.η '' junctionNeg j δ ρ P.η) ∧
      ∀ q ∈ junctionNeg j δ ρ P.η, Q (jPolarR2 negative j P.lam P.η q) = q := by
  let U := junctionNeg j δ ρ P.η
  let f := jPolarR2 negative j P.lam P.η
  have hU : IsOpen U := isOpen_junctionNeg j δ ρ P.η
  have hf : ContDiffOn ℝ ∞ f U := (P.good j).1.mono inter_subset_left
  have hinv : ∀ q ∈ U, (fderiv ℝ f q).IsInvertible := by
    intro q hq
    exact (P.good j).2.2.1 q ⟨hq.1, (le_of_lt (show q.1.im < 0 from hq.2))⟩
  have hinj : InjOn f U := by
    intro q hq q' hq' heq
    exact (P.good j).2.1 ⟨hq.1, (le_of_lt (show q.1.im < 0 from hq.2))⟩ ⟨hq'.1, (le_of_lt (show q'.1.im < 0 from hq'.2))⟩ heq
  have hi := pcs_ift_on hU hf hinv
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_, hi.2 hinj⟩
  · exact continuousOn_iff_continuous_restrict.mp hf.continuousOn
  · intro q q' heq
    exact Subtype.ext (hinj q.2 q'.2 heq)
  · intro V hV
    have hsub : Subtype.val '' V ⊆ U := by rintro _ ⟨q, hq, rfl⟩; exact q.2
    simpa only [image_image, Function.comp_def] using
      hi.1 (Subtype.val '' V) hsub (hU.isOpenMap_subtype_val V hV)

/-- Even at depth zero, the analytic cone has an ambient local inverse near every admissible
parent-side point. Passing this to a relative block chart remains a separate obligation. -/
theorem uniform_junction_ambient_local {negative : Bool} {δ ρ ε₀ : ℝ}
    (P : UniformPreparation negative δ ρ ε₀) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ jBoxR2 j δ ρ P.η) (hparent : q.1.im ≤ 0) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ),
      q ∈ e.source ∧ ∀ x, e x = jPolarR2 negative j P.lam P.η x := by
  have hf := (P.good j).1.contDiffAt ((isOpen_jBoxR2 j δ ρ P.η).mem_nhds hq)
  obtain ⟨a, ha⟩ := (P.good j).2.2.1 q ⟨hq, hparent⟩
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt
  rw [← ha] at hd
  exact ⟨hf.toOpenPartialHomeomorph _ hd (by simp),
    hf.mem_toOpenPartialHomeomorph_source hd (by simp), fun _ => rfl⟩

end PCA2
end Poincare4D.ParentCollarLead
