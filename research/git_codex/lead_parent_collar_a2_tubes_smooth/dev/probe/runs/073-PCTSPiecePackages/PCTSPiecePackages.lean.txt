import PCTSEdgeCompat
import PCTSConeBoth

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open GlobalSelfPlumbing (Ambient)

inductive PhaseKind where
  | localPatch (j : Bool)
  | outside
  | edge (j : Bool)
  | cone (j : Bool)

def phaseSrc {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (τ₀ : ℝ) : PhaseKind → Set Ambient
  | .localPatch j => localNeg sign k j T.coordinates τ₀
  | .outside => outsideNeg (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε τ₀
  | .edge j => localEdge j (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε T.coordinates.η τ₀
  | .cone j => coneBoth j (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε T.coordinates.η τ₀

theorem window_subset_injective (hJ : junctionSmallTarget) (hI : FundamentalInjectivityProduced hJ)
    {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) (τ₀ : ℝ)
    (S : Set Ambient) (hsub : S ⊆ negWindow (ExplicitFiniteGeneratorTubes.radius sign k)
      (chosenTube hJ sign k ε₀ hε₀).coordinates.ε τ₀) :
    Function.Injective (fun q : S => producedMap hJ sign k N ε₀ hε₀ q) := by
  intro q q' he
  have hh := negWindow_injective hJ hI sign k N ε₀ hε₀ τ₀
    (a₁ := ⟨q,hsub q.2⟩) (a₂ := ⟨q',hsub q'.2⟩) he
  exact Subtype.ext (congrArg (fun x : negWindow (ExplicitFiniteGeneratorTubes.radius sign k)
    (chosenTube hJ sign k ε₀ hε₀).coordinates.ε τ₀ => (x : Ambient)) hh)

/-- Every source in the fundamental phase cover is genuinely open, an actual open
chart, and canonically compatible in both directions. -/
theorem phase_package (hJ : junctionSmallTarget) (hI : FundamentalInjectivityProduced hJ)
    {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) (τ₀ : ℝ) (a : PhaseKind) :
    let T := chosenTube hJ sign k ε₀ hε₀
    let S := phaseSrc T τ₀ a
    let f := fun q : S => producedMap hJ sign k N ε₀ hε₀ q
    IsOpen S ∧ S ⊆ negWindow (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε τ₀ ∧
    IsOpenEmbedding f ∧ ∀ i : Option (FiniteKinkPorts.Label n),
      compatOn f (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign)) ∧
      compatOn (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign)) f := by
  let T := chosenTube hJ sign k ε₀ hε₀
  cases a with
  | edge j => exact ⟨isOpen_localEdge _ _ _ _ _,inter_subset_left,local_edge_chart hJ hI sign k N ε₀ hε₀ τ₀ j⟩
  | cone j => exact ⟨isOpen_coneBoth _ _ _ _ _,inter_subset_left,coneBoth_chart hJ hI sign k N ε₀ hε₀ τ₀ j⟩
  | localPatch j =>
    let S := localNeg sign k j T.coordinates τ₀
    have hS : IsOpen S := (localDiskF_smooth T j τ₀).continuousOn.isOpen_inter_preimage
      (isOpen_localPhaseNeg _ _ _ _) (isOpen_diskSource _)
    have hsub : S ⊆ negWindow (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε τ₀ :=
      fun _ hq => hq.1.1
    have hf := window_subset_injective hJ hI sign k N ε₀ hε₀ τ₀ S hsub
    have hd : ∀ q ∈ S, localDiskF sign k j T.coordinates.lam q ∈ diskSource (k,j) := fun q hq => hq.2
    have hform : ∀ q : S, producedMap hJ sign k N ε₀ hε₀ q = diskChart sign (k,j) ⟨_,hd q q.2⟩ :=
      fun q => local_disk_formula T N j q τ₀ q.2
    have hder : ∀ q ∈ S, (fderiv ℝ (localDiskF sign k j T.coordinates.lam) q).IsInvertible :=
      fun q hq => localDiskF_invertible T j q hq.1.1.1.1 hq.1.1.2
    refine ⟨hS,hsub,openEmbedding_of_chart sign S hS _ hf (some (k,j)) _
      ((localDiskF_smooth T j τ₀).mono inter_subset_left) hder hd hform,?_⟩
    intro i
    exact local_canonical_compat hJ hI sign k N ε₀ hε₀ τ₀ j i
  | outside =>
    let S := outsideNeg (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε τ₀
    have hS : IsOpen S := isOpen_outsideNeg _ _ _
    have hsub : S ⊆ negWindow (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε τ₀ := inter_subset_left
    have hf := window_subset_injective hJ hI sign k N ε₀ hε₀ τ₀ S hsub
    have hd : ∀ q ∈ S, parentCoord sign k q ∈ FiniteNormalGerms.outsideSource n :=
      fun q hq => (outside_disk_formula T N q hq.1.1.1 hq.1.2 hq.2).choose
    have hform : ∀ q : S, producedMap hJ sign k N ε₀ hε₀ q =
        FiniteNormalGerms.outsideChart sign ⟨_,hd q q.2⟩ :=
      fun q => (outside_disk_formula T N q q.2.1.1.1 q.2.1.2 q.2.2).choose_spec
    have hder : ∀ q ∈ S, (fderiv ℝ (parentCoord sign k) q).IsInvertible := by
      intro q hq
      exact fderiv_parentCoord_isInvertible sign k ⟨hq.2.1.le,hq.2.2.le⟩
        ((Complex.abs_re_le_norm _).trans_lt (hq.1.1.1.1.2.1.trans_le T.coordinates.small))
        (prepared_depth_pos T q hq.1.1.1)
    refine ⟨hS,hsub,openEmbedding_of_chart sign S hS _ hf none _ (contDiff_parentCoord sign k).contDiffOn hder hd hform,?_⟩
    intro i
    exact outside_canonical_compat hJ hI sign k N ε₀ hε₀ τ₀ i

/-- The completed OPEN phase sources cover the full fundamental interval, including
both eta interfaces and both original junction slices. -/
theorem fundamental_phase_cover {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (τ₀ : ℝ) (q : Ambient)
    (hq : q ∈ negWindow (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε τ₀)
    (ht : 0 ≤ q.1.re ∧ q.1.re < 1) : ∃ a : PhaseKind, q ∈ phaseSrc T τ₀ a := by
  have hη := T.coordinates.η_pos
  by_cases h0 : q.1.re < T.coordinates.η
  · refine ⟨.cone false,hq,?_⟩
    simp only [mem_ofPred_eq,jTau,Bool.false_eq_true,↓reduceIte,sub_zero,abs_of_nonneg ht.1]
    exact h0
  by_cases he0 : q.1.re = T.coordinates.η
  · refine ⟨.edge false,hq,?_,?_⟩ <;>
      simp only [jSide,jTau,Bool.false_eq_true,↓reduceIte,one_mul,sub_zero] <;> linarith
  have hgt0 : T.coordinates.η < q.1.re := lt_of_le_of_ne (le_of_not_gt h0) (Ne.symm he0)
  by_cases hL : q.1.re < 1/2-T.coordinates.η
  · have hp : q ∈ localPhaseNeg (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε T.coordinates.η τ₀ :=
      ⟨hq,by constructor <;> linarith⟩
    rcases local_patches_cover T N τ₀ q hp with hf|ht'
    · exact ⟨.localPatch false,hf⟩
    · exact ⟨.localPatch true,ht'⟩
  by_cases he1 : q.1.re = 1/2-T.coordinates.η
  · refine ⟨.edge true,hq,?_,?_⟩ <;>
      simp only [jSide,jTau,↓reduceIte,neg_one_mul] <;> linarith
  have hgt1 : 1/2-T.coordinates.η < q.1.re := lt_of_le_of_ne (le_of_not_gt hL) (Ne.symm he1)
  by_cases hc : q.1.re < 1/2+T.coordinates.η
  · refine ⟨.cone true,hq,?_⟩
    simp only [mem_ofPred_eq,jTau,↓reduceIte]
    rw [abs_lt]
    constructor <;> linarith
  · exact ⟨.outside,hq,by linarith,ht.2⟩

end PCTS
end Poincare4D.ParentCollarLead
