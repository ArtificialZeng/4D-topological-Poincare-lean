import MixedTripleCoverLocal

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMixedTripleFiniteCover
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualMixedTripleExclusion ActualFixedSheetTransverseStep
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology

/-- Only reassociation of the original two disk points and fixed sphere point. -/
def mixedTripleAssoc : ((ℂ × ℂ) × CellBoundary 3) ≃ₜ MixedTriple where
  toFun := fun p => (p.1.1,p.1.2,p.2)
  invFun := fun q => ((q.1,q.2.1),q.2.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Mixed triples may have entire fixed-sphere fibres. Their compactness
comes from finite original self-pairs times the compact sphere and a closed
coincidence condition; finiteness of mixed triples is never assumed. -/
theorem originalMixedTriples_compact
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (d : ℂ → X) (g : CellBoundary 3 → X)
    (hd : Continuous d) (hg : Continuous g) (S : Set ℂ)
    (hfin : (selfPairs d S).Finite) : IsCompact (mixedTriples d g S) := by
  have hK : IsCompact ((selfPairs d S) ×ˢ (univ : Set (CellBoundary 3))) :=
    hfin.isCompact.prod isCompact_univ
  have heq : mixedTriples d g S =
      (mixedTripleAssoc '' ((selfPairs d S) ×ˢ (univ : Set (CellBoundary 3)))) ∩
        {q : MixedTriple | d q.1 = g q.2.2} := by
    ext q
    constructor
    · rintro ⟨hx,hy,hne,hexy,heqs⟩
      exact ⟨⟨((q.1,q.2.1),q.2.2),⟨⟨hx,hy,hne,hexy⟩,mem_univ _⟩,rfl⟩,heqs⟩
    · rintro ⟨⟨p,hp,rfl⟩,heqs⟩
      exact ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,hp.1.2.2.2,heqs⟩
  rw [heq]
  exact (hK.image mixedTripleAssoc.continuous).inter_right
    (isClosed_eq (hd.comp continuous_fst)
      (hg.comp (continuous_snd.comp continuous_snd)))

/-- The scale is chosen after the cover: every positive separated product is
compact, including the whole original fixed sphere factor. -/
theorem mixedTripleResidual_compact {n : ℕ} (S : Set ℂ) (hS : IsCompact S)
    (ε : ℝ) (K : Fin n → Set MixedTriple) :
    IsCompact (mixedTripleResidual S ε K) := by
  have hprod : IsCompact (S ×ˢ (S ×ˢ (univ : Set (CellBoundary 3)))) :=
    hS.prod (hS.prod isCompact_univ)
  have hclosed : IsClosed {q : MixedTriple | ε ≤ dist q.1 q.2.1} :=
    isClosed_le continuous_const
      (continuous_fst.dist (continuous_fst.comp continuous_snd))
  have hsep : IsCompact {q : MixedTriple | q.1∈S ∧ q.2.1∈S ∧ ε≤dist q.1 q.2.1} := by
    convert hprod.inter_right hclosed using 1
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true]
    tauto
  exact hsep.diff (isOpen_iUnion (fun _ => isOpen_interior))

/-- Covered old coincidences leave an old-zero-free residual for every
positive disk-pair separation. No avoidance of a perturbed map is assumed. -/
theorem mixedTripleResidual_no_original_triples
    {X : Type} (d : ℂ → X) (g : CellBoundary 3 → X) {n : ℕ}
    (S : Set ℂ) (K : Fin n → Set MixedTriple)
    (hcover : mixedTriples d g S ⊆ ⋃ i, interior (K i))
    (ε : ℝ) (hε : 0 < ε) : NoMixedTriplesOn d g (mixedTripleResidual S ε K) := by
  intro q hq heq
  have hne : q.1 ≠ q.2.1 := by
    intro h
    have hh := hq.1.2.2
    rw [h, dist_self] at hh
    exact (not_le_of_gt hε) hh
  exact hq.2 (hcover ⟨hq.1.1,hq.1.2.1,hne,heq.1,heq.2⟩)

end Poincare4D.ActualMixedTripleFiniteCover
