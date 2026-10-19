import Poincare4D.GraphRegionPush
import Mathlib.Topology.UrysohnsLemma

/-! The compact case of Connelly's proof of Brown collaring.  The local
collars are genuine geometric maps; the finite graph induction and the
global collar are constructed, never stored as a target property. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ConnellyCollaring
open Set Topology unitInterval
variable {X : Type*} [TopologicalSpace X]

/-- Exact local geometric data, with the whole closed base patch. -/
def HasLocalCollar (B:Set X) (U:Set B) : Prop :=
  ∃h:C(closure U×unitInterval,X),
    (∀x:closure U,h (x,0)=x.val.val) ∧ Function.Injective h ∧
      (∀p:closure U×unitInterval,h p∈B↔p.2=0) ∧ IsOpen (localInitial B U h)

/-- One finite induction over actual compact patches. The new graph is
explicitly lowered by a Urysohn cutoff at each step. -/
theorem exists_goodPair_on_finite {ι:Type*} (B:Set X)
    [CompactSpace X] [T2Space X] [CompactSpace B]
    (U C:ι→Set B) (hU:∀i,IsOpen (U i)) (hC:∀i,IsClosed (C i))
    (hCU:∀i,C i⊆U i) (hloc:∀i,HasLocalCollar B (U i)) (s:Finset ι) :
    ∃f:C(B,ℝ),∃g:C(X,ExtensionSpace B),GoodPair B f g ∧
      ∀b:B,(∃i∈s,b∈C i)→f b = -1 := by
  classical
  induction s using Finset.induction_on with
  | empty=>
    refine ⟨ContinuousMap.const B 0,old B,initialGoodPair B,?_⟩
    intro b hb
    simp at hb
  | @insert i s hi ih=>
    obtain ⟨f,g,hfg,hfone⟩:=ih
    obtain ⟨χ,hχ0,hχ1,hχ⟩:=exists_continuous_zero_one_of_isClosed
      (hU i).isClosed_compl (hC i)
      (disjoint_left.mpr (fun b hb hc=>hb (hCU i hc)))
    have hχ0':∀b∉U i,χ b=0:=fun b hb=>hχ0 hb
    obtain ⟨h,hz,hinj,hB,ho⟩:=hloc i
    obtain ⟨g',hg'⟩:=goodPair_push B (U i) (hU i) h hz hinj hB ho f χ hχ hχ0' g hfg
    refine ⟨loweredGraph f χ,g',hg',?_⟩
    rintro b ⟨j,hj,hb⟩
    rcases Finset.mem_insert.mp hj with he|hj
    · subst j
      exact loweredGraph_eq_neg_one f χ b (hχ1 hb)
    · change lowered (f b) (χ b) = -1
      rw [hfone b ⟨j,hj,hb⟩,lowered_neg_one]

/-- A compact locally collared boundary has a complete good pair. The
finite refinement is obtained from actual local maps by normality and
compactness, not assumed as an oracle. -/
theorem exists_complete_goodPair (B:Set X)
    [CompactSpace X] [T2Space X] [CompactSpace B]
    (hloc:∀b:B,∃U:Set B,IsOpen U ∧ b∈U ∧ HasLocalCollar B U) :
    ∃f:C(B,ℝ),∃g:C(X,ExtensionSpace B),GoodPair B f g ∧ ∀b:B,f b = -1 := by
  classical
  choose U hU hbU hcoll using hloc
  have hrefine (b:B):∃V:Set B,IsOpen V ∧ b∈V ∧ closure V⊆U b := by
    obtain ⟨V,hV,hbV,hVU⟩:=normal_exists_closure_subset
      (isClosed_singleton: IsClosed ({b}:Set B)) (hU b)
      (singleton_subset_iff.mpr (hbU b))
    exact ⟨V,hV,hbV (mem_singleton b),hVU⟩
  choose V hV hbV hVU using hrefine
  obtain ⟨s,hs⟩:=isCompact_univ.elim_finite_subcover V hV
    (fun b _=>mem_iUnion.mpr ⟨b,hbV b⟩)
  obtain ⟨f,g,hfg,hfone⟩:=exists_goodPair_on_finite B U (fun b=>closure (V b)) hU
    (fun _=>isClosed_closure) hVU hcoll s
  refine ⟨f,g,hfg,?_⟩
  intro b
  apply hfone b
  obtain ⟨i,hi⟩:=mem_iUnion.mp (hs (mem_univ b))
  obtain ⟨his,hbi⟩:=mem_iUnion.mp hi
  exact ⟨i,his,subset_closure hbi⟩

/-- Connelly's compact collaring theorem, retaining an actual full
closed-product embedding and all original boundary points. -/
theorem exists_compact_collar (B:Set X)
    [CompactSpace X] [T2Space X] [CompactSpace B]
    (hloc:∀b:B,∃U:Set B,IsOpen U ∧ b∈U ∧ HasLocalCollar B U) :
    ∃c:C(B×unitInterval,X),IsClosedEmbedding c ∧
      (∀b:B,c (b,0)=b.val) ∧
      (∀p:B×unitInterval,c p∈B↔p.2=0) ∧
      IsOpen (c '' {p:B×unitInterval | (p.2:ℝ)<1}) := by
  obtain ⟨f,g,hg,hf⟩:=exists_complete_goodPair B hloc
  exact ⟨completedCollar B f g hg hf,isClosedEmbedding_completedCollar B f g hg hf,
    completedCollar_zero B f g hg hf,completedCollar_boundary_iff B f g hg hf,
    isOpen_completedCollar_initial B f g hg hf⟩

end Poincare4D.ConnellyCollaring
