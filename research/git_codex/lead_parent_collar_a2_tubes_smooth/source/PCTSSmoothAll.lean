import PCTSPiecePackages
import PCTSInteger
import PCTSOutsideEdge

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas PCA2 PCTS
open GlobalSelfPlumbing (Ambient)

/-- BOTH canonical transition directions on every full negative window of the actual
produced map. Only the original small-junction and actual fundamental-injectivity
hypotheses remain; no smoothness, embedding, angular or endpoint premise is added. -/
theorem smoothNegProduced_of_inj (hJ : junctionSmallTarget)
    (hI : PCA2.FundamentalInjectivityProduced hJ) : PCA2.SmoothNegProduced hJ := by
  intro n sign k N ε₀ hε₀ τ₀ i
  let T := chosenTube hJ sign k ε₀ hε₀
  let S := negWindow (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε τ₀
  let U : ℤ × PhaseKind → Set Ambient := fun a => S ∩
    phaseShift (a.1:ℝ) ⁻¹' phaseSrc T (τ₀+(a.1:ℝ)) a.2
  have hOpen : ∀ a, IsOpen (U a) := by
    intro a
    exact (isOpen_negWindow _ _ _).inter
      (((phase_package hJ hI sign k N ε₀ hε₀ (τ₀+(a.1:ℝ)) a.2).1).preimage
        (contDiff_phaseShift (a.1:ℝ)).continuous)
  have hsub : ∀ a, U a ⊆ S := fun _ => inter_subset_left
  have hcover : ∀ q ∈ S, ∃ a, q ∈ U a := by
    intro q hq
    let z : ℤ := -⌊q.1.re⌋
    have hre : (phaseShift (z:ℝ) q).1.re = Int.fract q.1.re := by
      simp only [phaseShift,Complex.add_re,Complex.ofReal_re,z,Int.cast_neg,Int.fract]
      ring
    have hwin : phaseShift (z:ℝ) q ∈ negWindow (ExplicitFiniteGeneratorTubes.radius sign k)
        T.coordinates.ε (τ₀+(z:ℝ)) := (phaseShift_window _ _ _ _ _).mpr hq
    have hfund : 0 ≤ (phaseShift (z:ℝ) q).1.re ∧ (phaseShift (z:ℝ) q).1.re < 1 := by
      rw [hre]
      exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
    obtain ⟨a,ha⟩ := fundamental_phase_cover T N (τ₀+(z:ℝ)) (phaseShift (z:ℝ) q) hwin hfund
    exact ⟨(z,a),hq,ha⟩
  have hEmb : ∀ a, IsOpenEmbedding (fun q : U a => producedMap hJ sign k N ε₀ hε₀ q) := by
    intro a
    have hp := phase_package hJ hI sign k N ε₀ hε₀ (τ₀+(a.1:ℝ)) a.2
    apply openEmbedding_phaseShift (a.1:ℝ) (hOpen a) hp.1
      (fun q : U a => producedMap hJ sign k N ε₀ hε₀ q)
      (fun q : phaseSrc T (τ₀+(a.1:ℝ)) a.2 => producedMap hJ sign k N ε₀ hε₀ q)
      (fun q hq => hq.2) ?_ hp.2.2.1
    intro q
    exact (pieceMap_int_shift T.coordinates N a.1 q).symm
  have hcomp : ∀ a, compatOn (fun q : U a => producedMap hJ sign k N ε₀ hε₀ q)
      (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign)) ∧
      compatOn (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign))
        (fun q : U a => producedMap hJ sign k N ε₀ hε₀ q) := by
    intro a
    apply compatOn_phaseShift (a.1:ℝ)
      (fun q : U a => producedMap hJ sign k N ε₀ hε₀ q)
      (fun q : phaseSrc T (τ₀+(a.1:ℝ)) a.2 => producedMap hJ sign k N ε₀ hε₀ q) _
      (fun q hq => hq.2) ?_ ((phase_package hJ hI sign k N ε₀ hε₀ (τ₀+(a.1:ℝ)) a.2).2.2.2 i)
    intro q
    exact (pieceMap_int_shift T.coordinates N a.1 q).symm
  exact compatOn_open_cover _ (negWindow_injective hJ hI sign k N ε₀ hε₀ τ₀) _
    ((blockFamily sign).isOpen_src i)
    ((isOpen_blockInterior sign).isOpenEmbedding_subtypeVal.comp ((blockFamily sign).emb i))
    U hOpen hsub hcover hEmb hcomp

end Poincare4D.ParentCollarLead
