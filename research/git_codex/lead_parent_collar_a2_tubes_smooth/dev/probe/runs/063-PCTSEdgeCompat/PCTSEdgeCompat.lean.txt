import PCTSEdgeInvertible

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open GlobalSelfPlumbing (Ambient)

theorem isOpen_localEdge (j : Bool) (δ ε η τ₀ : ℝ) : IsOpen (localEdge j δ ε η τ₀) := by
  have hX : Continuous (fun q : Ambient => jSide j*(q.1.re-jTau j)) := by fun_prop
  exact (isOpen_negWindow δ ε τ₀).inter ((isOpen_lt continuous_const hX).inter (isOpen_lt hX continuous_const))

theorem isOpen_outsideEdge (j : Bool) (δ ε η τ₀ : ℝ) : IsOpen (outsideEdge j δ ε η τ₀) := by
  have hX : Continuous (fun q : Ambient => jSide j*(q.1.re-jTau j)) := by fun_prop
  exact (isOpen_negWindow δ ε τ₀).inter ((isOpen_lt continuous_const hX).inter (isOpen_lt hX continuous_const))

/-- Both canonical directions on the complete positive-edge interval, including its
box boundary. Exactly hJ and actual fundamental injection are the geometric hypotheses. -/
theorem local_edge_chart (hJ : junctionSmallTarget)
    (hI : FundamentalInjectivityProduced hJ) {n : ℕ} (sign : Fin n → Bool)
    (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) (τ₀ : ℝ) (j : Bool) :
    let T := chosenTube hJ sign k ε₀ hε₀
    let S := localEdge j (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε T.coordinates.η τ₀
    let f := fun q : S => producedMap hJ sign k N ε₀ hε₀ q
    IsOpenEmbedding f ∧ ∀ i : Option (FiniteKinkPorts.Label n),
      compatOn f (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign)) ∧
      compatOn (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign)) f := by
  let T := chosenTube hJ sign k ε₀ hε₀
  let S := localEdge j (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε T.coordinates.η τ₀
  have hF : ContDiffOn ℝ ∞ (edgeDiskF sign k j T.coordinates.lam T.coordinates.η) S := by
    intro q hq
    have hη := T.coordinates.η_pos
    have hlo := hq.2.1
    have hx : q.1.re-jTau j ≠ 0 := by intro he; rw [he,mul_zero] at hlo; linarith
    exact ((contDiff_jDisk _ _).contDiffAt.comp q (edge_jLocalR2_smooth (sign k) j T.coordinates.lam
      (ExplicitFiniteGeneratorTubes.radius_pos sign k) T.coordinates.profile T.coordinates.η q hq.1.2 hx)).contDiffWithinAt
  have hd : ∀ q ∈ S, edgeDiskF sign k j T.coordinates.lam T.coordinates.η q ∈ diskSource (k,j) :=
    fun q hq => (local_edge_formula T N j τ₀ q hq).choose
  have hinj : Function.Injective (fun q : S => producedMap hJ sign k N ε₀ hε₀ q) := by
    intro q q' he
    have hh := negWindow_injective hJ hI sign k N ε₀ hε₀ τ₀
      (a₁ := ⟨q,q.2.1⟩) (a₂ := ⟨q',q'.2.1⟩) he
    exact Subtype.ext (congrArg (fun x : negWindow (ExplicitFiniteGeneratorTubes.radius sign k)
      T.coordinates.ε τ₀ => (x : Ambient)) hh)
  have hform : ∀ q : S, producedMap hJ sign k N ε₀ hε₀ q = diskChart sign (k,j) ⟨_,hd q q.2⟩ :=
    fun q => (local_edge_formula T N j τ₀ q q.2).choose_spec
  have hder := fun q hq => edgeDiskF_invertible T j τ₀ q hq
  refine ⟨openEmbedding_of_chart sign S (isOpen_localEdge _ _ _ _ _) _ hinj (some (k,j))
    (edgeDiskF sign k j T.coordinates.lam T.coordinates.η) hF hder hd hform,?_⟩
  intro i
  exact canonical_compat_of_chart sign S (isOpen_localEdge _ _ _ _ _) _ hinj (some (k,j))
    (edgeDiskF sign k j T.coordinates.lam T.coordinates.η) hF hder hd hform i


end PCTS
end Poincare4D.ParentCollarLead
