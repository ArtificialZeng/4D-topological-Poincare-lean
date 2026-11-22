import H2JTopRidge
import H2JBottomRidge

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L A2X NativeComparisonTransport

/-- Distinct compact strata admit disjoint closed support candidates.
The open input regions can already encode each verified clearance. -/
theorem finite_disjoint_clearances {α ι : Type} [TopologicalSpace α] [T2Space α]
    [LocallyCompactSpace α] [Finite ι] {K G : ι → Set α}
    (hK : ∀ i, IsCompact (K i)) (hG : ∀ i, IsOpen (G i)) (hsub : ∀ i, K i ⊆ G i)
    (hdis : Pairwise (fun i j => Disjoint (K i) (K j))) :
    ∃ C : ι → Set α, (∀ i, IsCompact (C i) ∧ K i ⊆ interior (C i) ∧ C i ⊆ G i) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) := by
  have hpair : ∀ i j : ι, i ≠ j → ∃ U V : Set α, IsOpen U ∧ IsOpen V ∧ K i ⊆ U ∧ K j ⊆ V ∧ Disjoint U V := by
    intro i j hij
    have hnom : K i ×ˢ K j ⊆ (diagonal α)ᶜ := by
      rintro ⟨x,y⟩ ⟨hx,hy⟩ he
      have heq : x = y := he
      exact disjoint_left.1 (hdis hij) hx (heq.symm ▸ hy)
    obtain ⟨U,V,hU,hV,hUi,hVj,hUV⟩ := generalized_tube_lemma (hK i) (hK j)
      isClosed_diagonal.isOpen_compl hnom
    exact ⟨U,V,hU,hV,hUi,hVj,disjoint_left.2 (fun x hx hy => hUV (show (x,x) ∈ U ×ˢ V from ⟨hx,hy⟩) rfl)⟩
  choose U V hU hV hUi hVj hUV using hpair
  let N := fun i => G i ∩ ⋂ j : {j : ι // j ≠ i}, U i j j.property.symm ∩ V j i j.property
  have hN : ∀ i, IsOpen (N i) := fun i => (hG i).inter
    (isOpen_iInter_of_finite fun j => (hU i j j.property.symm).inter (hV j i j.property))
  have hKN : ∀ i, K i ⊆ N i := by
    intro i x hx
    exact ⟨hsub i hx,mem_iInter.2 fun j => ⟨hUi i j j.property.symm hx,hVj j i j.property hx⟩⟩
  have hNdis : Pairwise (fun i j => Disjoint (N i) (N j)) := by
    intro i j hij
    apply (hUV i j hij).mono
    · intro x hx
      exact (mem_iInter.1 hx.2 ⟨j,hij.symm⟩).1
    · intro x hx
      exact (mem_iInter.1 hx.2 ⟨i,hij⟩).2
  choose C hs using (fun i => exists_compact_between (hK i) (hN i) (hKN i))
  exact ⟨C,fun i => ⟨(hs i).1,(hs i).2.1,(hs i).2.2.trans inter_subset_left⟩,
    fun i j hij => (hNdis hij).mono (hs i).2.2 (hs j).2.2⟩

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem bottom_ridges_disjoint (O : AnchoredOutput seed) (i : ℕ) {n m : ℕ} (hnm : n < m) :
    Disjoint (pushedBottomRidge O i n) (pushedBottomRidge O i m) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  have hpq : q = p := congrArg (fun x : W U => x.val.1) he
  exact disjoint_left.1 (tail_shell_frontiers_disjoint O hnm) hp (hpq ▸ hq)

theorem top_ridges_disjoint (O : AnchoredOutput seed) (i : ℕ) {n m : ℕ} (hnm : n < m) :
    Disjoint (pushedTopRidge O i n) (pushedTopRidge O i m) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  have hpq : q = p := Subtype.ext (congrArg (fun x : W U => x.val.1) he)
  exact disjoint_left.1 (tail_shell_frontiers_disjoint O hnm) hp (hpq ▸ hq)

theorem opposite_ridges_disjoint (O : AnchoredOutput seed) (i n m : ℕ) :
    Disjoint (pushedBottomRidge O i n) (pushedTopRidge O i m) := by
  let D := canonicalFit O i
  refine disjoint_left.2 ?_
  rintro _ ⟨p,_,rfl⟩ ⟨q,_,he⟩
  have hed := congrArg (level U) he
  rw [topSlice_level,bottomSlice_level] at hed
  linarith [D.b_le]

end Poincare4D.H2J
