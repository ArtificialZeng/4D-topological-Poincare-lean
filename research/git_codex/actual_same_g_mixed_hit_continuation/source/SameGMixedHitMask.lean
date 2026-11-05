import SameGMixedHitTarget
import ProtectedBoundarySeedCutoff

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGMixedHitContinuation
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualOriginalFiniteMixedPlumbing

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- An actual smooth compactly supported mask, equal to one on a neighborhood
of EVERY old mixed source foot and zero on a neighborhood of the entire
protected compact source. The empty mixed-pair family is included. -/
theorem protected_mixed_hit_mask {cap g : ℂ → X} {C : Set ℂ}
    {P : IsolatedDoublePointPacket cap sourceDisk}
    (G : CompatiblePlumbingData cap sourceDisk P)
    (Q : FiniteMixedPlumbingFamily cap g sourceDisk C)
    (hinside : ∀ p : MixedPairs cap g sourceDisk C, p.val.1 ∈ interior sourceDisk)
    (K : Set ℂ) (hK : IsCompact K)
    (hclear : Disjoint K {z | z ∈ sourceDisk ∧ cap z ∈ g '' C}) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
      IsCompact (tsupport χ) ∧ tsupport χ ⊆ (interior sourceDisk ∩ G.Omega) \ K ∧
      (∀ p : MixedPairs cap g sourceDisk C, χ =ᶠ[𝓝 p.val.1] fun _ => 1) ∧
      ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ EqOn χ (fun _ => 0) V := by
  classical
  let A : Set (ℂ × ℂ) := {p | p.1 ∈ sourceDisk ∧ p.2 ∈ C ∧ cap p.1 = g p.2}
  let M : Set ℂ := Prod.fst '' A
  let O : Set ℂ := (interior sourceDisk ∩ G.Omega) \ K
  have hMf : M.Finite := Q.finite_pairs.image Prod.fst
  have hO : IsOpen O := (isOpen_interior.inter G.open_Omega).sdiff hK.isClosed
  have hMO : M ⊆ O := by
    rintro z ⟨p,hp,rfl⟩
    refine ⟨⟨hinside ⟨p,hp⟩,G.source_sub hp.1⟩,?_⟩
    intro hk
    exact disjoint_left.mp hclear hk ⟨hp.1,⟨p.2,hp.2.1,hp.2.2.symm⟩⟩
  obtain ⟨b,hb0,hb1,hbRange⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ,ℂ)) hO.isClosed_compl hMf.isClosed
      (disjoint_left.mpr (fun z hz hm => hz (hMO hm))) (n := (⊤ : ℕ∞))
  have hsupp : tsupport (b : ℂ → ℝ) ⊆ O := by
    intro z hz
    by_contra hn
    have he : (b : ℂ → ℝ) =ᶠ[𝓝 z] 0 := hb0.filter_mono (nhds_le_nhdsSet hn)
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hz
  have hCompact : IsCompact (tsupport (b : ℂ → ℝ)) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_tsupport _)
      (fun z hz => interior_subset (hsupp hz).1.1)
  refine ⟨b,b.contMDiff.contDiff,hbRange,hCompact,hsupp,?_,
    (tsupport (b : ℂ → ℝ))ᶜ,(isClosed_tsupport _).isOpen_compl,?_,?_⟩
  · intro p
    exact hb1.filter_mono (nhds_le_nhdsSet (show p.val.1 ∈ M from ⟨p.val,p.property,rfl⟩))
  · intro z hz hs
    exact (hsupp hs).2 hz
  · intro z hz
    exact image_eq_zero_of_notMem_tsupport hz

end Poincare4D.ActualSameGMixedHitContinuation
#print axioms Poincare4D.ActualSameGMixedHitContinuation.protected_mixed_hit_mask
