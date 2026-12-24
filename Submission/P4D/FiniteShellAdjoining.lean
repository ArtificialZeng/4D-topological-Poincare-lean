import Submission.P4D.Port436
import Submission.P4D.WholeAgreementGerms

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Finite adjoining of the actual chosen closed shells. Charts already
chosen at earlier steps remain unchanged; all of the original base path is
retained through actual restriction equations. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open scoped Simplicial ContinuousMap
open DifferentialGeometry.Topology.PiecewiseLinear EdwardsKirbyDerivedHandlePair
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofRegularGermSSet (Parameter)
namespace LashofFiniteOriginalShellAssembly

variable {M Q : Type} [TopologicalSpace M] [TopologicalSpace Q] [T2Space M]
  [TopologicalSpace.MetrizableSpace M]
  [ChartedSpace Euclidean4 M] [ChartedSpace Euclidean4 Q]
  {ι : Type} [DecidableEq ι]

/-- Original closed shell; its radius is fixed at one quarter. -/
def actualShell (e : OpenPartialHomeomorph Euclidean4 M)
    (R : Geometry.SimplicialComplex ℝ Euclidean4) (s : Finset Euclidean4)
    (c : OpenPartialHomeomorph Euclidean4 Euclidean4) : Set M :=
  e '' ((derivedNeighborhoodCell R s).space \ c '' ball 0 (1/4 : ℝ))

def finiteShellCarrier (e : OpenPartialHomeomorph Euclidean4 M)
    (R : Geometry.SimplicialComplex ℝ Euclidean4) (s : ι → Finset Euclidean4)
    (A : Set M) (t : Finset ι)
    (c : ι → OpenPartialHomeomorph Euclidean4 Euclidean4) : Set M :=
  A ∪ ⋃ i ∈ t, actualShell e R (s i) (c i)

def TopChartData (R : Geometry.SimplicialComplex ℝ Euclidean4)
    (s : Finset Euclidean4) (c : OpenPartialHomeomorph Euclidean4 Euclidean4) : Prop :=
  c.source = univ ∧ c '' closedBall 0 1 = (derivedNeighborhoodCell R s).space ∧
    c '' sphere 0 1 = lowerTrace R s ∧
    c '' closedBall 0 (1/2 : ℝ) ⊆ interior (derivedNeighborhoodCell R s).space

/-- This is finite composition of the proved actual single-shell theorem.
Its geometric input is the original base/whole-cell trace equality, not a
comparison or an equality between purported output representatives. -/
theorem exists_finite_shell_adjoining
    (e : OpenPartialHomeomorph Euclidean4 M)
    (R : Geometry.SimplicialComplex ℝ Euclidean4) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 4 R)
    (s : ι → Finset Euclidean4) (hsinj : Function.Injective s)
    (hs : ∀ i, s i ∈ R.faces)
    (hsB : ∀ i, s i ∉ (@boundaryComplex Euclidean4 _ _
      (Classical.decEq Euclidean4) 4 R).faces)
    (hcard : ∀ i, (s i).card = 5)
    (A K : Set M) (hA : IsClosed A) (hAK : A ⊆ K)
    (hSource : ∀ i, (derivedNeighborhoodCell R (s i)).space ⊆ e.source)
    (hInter : ∀ i, A ∩ e '' (derivedNeighborhoodCell R (s i)).space =
      e '' lowerTrace R (s i))
    (hCellK : ∀ i, e '' (derivedNeighborhoodCell R (s i)).space ⊆ K)
    (fBase : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q A)
    (φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Q K)
    (hBase : FormalRepresentative (E := Euclidean4) unitInterval M Q A)
    (h₀ : germ (hBase.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
      germ (regularDifferentialRepresentative (E := Euclidean4) fBase))
    (h₁ : germ (hBase.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
      germ (restrictRepresentative hAK φ)) (t : Finset ι) :
    ∃ c : ι → OpenPartialHomeomorph Euclidean4 Euclidean4,
      (∀ i ∈ t, TopChartData R (s i) (c i)) ∧
      IsClosed (finiteShellCarrier e R s A t c) ∧
      ∃ hBK : finiteShellCarrier e R s A t c ⊆ K,
        IntervalRepresentativeComparison fBase (restrictRepresentative hBK φ) hBase := by
  have hPair : Pairwise (fun i j => Disjoint
      (e '' (derivedNeighborhoodCell R (s i)).space)
      (e '' (derivedNeighborhoodCell R (s j)).space)) := by
    intro i j hij
    have hne : s i ≠ s j := fun h => hij (hsinj h)
    have hd := disjoint_derivedNeighborhoodCell_space R (hs i) (hs j)
      (fun h => hne (Finset.eq_of_subset_of_card_le h (by rw [hcard i,hcard j])))
      (fun h => hne (Finset.eq_of_subset_of_card_le h (by rw [hcard i,hcard j])).symm)
    apply disjoint_left.mpr
    rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
    have hxy := e.injOn (hSource i hx) (hSource j hy) (hxz.trans hyz.symm)
    exact disjoint_left.mp hd hx (hxy ▸ hy)
  have main : ∀ t : Finset ι,
      ∃ c : ι → OpenPartialHomeomorph Euclidean4 Euclidean4,
        (∀ i ∈ t, TopChartData R (s i) (c i)) ∧
        IsClosed (finiteShellCarrier e R s A t c) ∧
        ∃ (hAB : A ⊆ finiteShellCarrier e R s A t c)
          (hBK : finiteShellCarrier e R s A t c ⊆ K),
          ∃ (f : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q
              (finiteShellCarrier e R s A t c))
            (H : FormalRepresentative (E := Euclidean4) unitInterval M Q
              (finiteShellCarrier e R s A t c)),
            UniformlyAgree (H.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval)))
              (regularDifferentialRepresentative (E := Euclidean4) f) ∧
            UniformlyAgree (H.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval)))
              (restrictRepresentative hBK φ) ∧
            LashofLocalGermRestriction.restrict hAB (LashofRegularGerms.germ f) = LashofRegularGerms.germ fBase ∧
            restrict hAB
              (germ H) = germ hBase := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      let c : ι → OpenPartialHomeomorph Euclidean4 Euclidean4 :=
        fun _ => OpenPartialHomeomorph.refl Euclidean4
      have hb : finiteShellCarrier e R s A ∅ c = A := by simp [finiteShellCarrier]
      refine ⟨c,by simp,?_,?_⟩
      · simpa only [hb] using hA
      · rw [hb]
        exact ⟨Subset.rfl,hAK,fBase,hBase,(germ_eq_iff _ _).mp h₀,
          (germ_eq_iff _ _).mp h₁,rfl,rfl⟩
    | @insert i t hit ih =>
      obtain ⟨c,hc,hBclosed,hAB,hBK,f,H,hH₀,hH₁,hfBase,hHBase⟩ := ih
      let B := finiteShellCarrier e R s A t c
      have hI : B ∩ e '' (derivedNeighborhoodCell R (s i)).space =
          e '' lowerTrace R (s i) := by
        apply Subset.antisymm
        · rintro x ⟨hx,hxi⟩
          rcases hx with hxA | hxB
          · exact (hInter i).subset ⟨hxA,hxi⟩
          · obtain ⟨j,hjt,hxj⟩ := mem_iUnion₂.mp hxB
            have hji : j ≠ i := fun h => hit (h ▸ hjt)
            exact (disjoint_left.mp (hPair hji)
              ((image_mono sdiff_subset) hxj) hxi).elim
        · intro x hx
          exact ⟨Or.inl ((hInter i).symm ▸ hx).1,((hInter i).symm ▸ hx).2⟩
      obtain ⟨ci,hci,hciCell,hciTrace,hciSmall,hShellClosed,_hIS,hNewK,
          fNew,HNew,hN₀,hN₁,hOld⟩ :=
        LashofOriginalShellAdjoining.exists_original_chart_shell_adjoining
          e R hR (s i) (hs i) (hsB i) (hcard i) B K hBclosed (hSource i)
          hI hBK (hCellK i) (1/4) (by norm_num) (by norm_num) f φ H
          ((germ_eq_iff _ _).mpr hH₀) ((germ_eq_iff _ _).mpr hH₁)
      have hciData : TopChartData R (s i) ci :=
        ⟨hci,hciCell,hciTrace,by norm_num at hciSmall ⊢; exact hciSmall⟩
      obtain ⟨hfNew,hHNew⟩ := restriction_germs_of_wholeOldRepresentativeAgreement
        (show B ⊆ B ∪ actualShell e R (s i) ci from subset_union_left) f H fNew HNew hOld
      let c' := Function.update c i ci
      have hOldUnion : (⋃ j ∈ t, actualShell e R (s j) (c' j)) =
          ⋃ j ∈ t, actualShell e R (s j) (c j) := by
        apply iUnion_congr
        intro j
        apply iUnion_congr
        intro hj
        have hji : j ≠ i := fun h => hit (h ▸ hj)
        simp only [c',Function.update_of_ne hji]
      have hB' : finiteShellCarrier e R s A (insert i t) c' =
          B ∪ actualShell e R (s i) ci := by
        simp only [finiteShellCarrier,Finset.mem_insert, iUnion_iUnion_eq_or_left,
          Function.update_self, c', hOldUnion]
        change A ∪ (actualShell e R (s i) ci ∪ ⋃ j ∈ t, actualShell e R (s j) (c j)) = _
        dsimp only [B,finiteShellCarrier]
        ac_rfl
      refine ⟨c',?_,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjt
        · simpa only [c',Function.update_self] using hciData
        · have hji : j ≠ i := fun h => hit (h ▸ hjt)
          simpa only [c',Function.update_of_ne hji] using hc j hjt
      · rw [hB']
        exact hBclosed.union hShellClosed
      · rw [hB']
        refine ⟨hAB.trans subset_union_left,hNewK,fNew,HNew,hN₀,hN₁,?_,?_⟩
        · have hh := congrArg (LashofLocalGermRestriction.restrict
            (show A ⊆ B from hAB)) hfNew
          exact hh.trans hfBase
        · have hh := congrArg (LashofFormalSpatialGerms.restrict
            (show A ⊆ B from hAB)) hHNew
          exact hh.trans hHBase
  obtain ⟨c,hc,hclosed,hAB,hBK,f,H,hH₀,hH₁,hf,hH⟩ := main t
  refine ⟨c,hc,hclosed,hBK,f,H,hH₀,hH₁,?_⟩
  exact wholeOldRepresentativeAgreement_of_germ_eq hAB
    fBase hBase f H hf hH

#print axioms exists_finite_shell_adjoining
end LashofFiniteOriginalShellAssembly
