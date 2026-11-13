import OneChunkTarget
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.Section10H6.Sanity
open Section10Skeleton ProperCobordism
open CompactTriadInterface (Handle Foot FreeFace sphereDisk zeroDisk)

variable (P : Type) [TopologicalSpace P]

/-- Point of the full cylinder `W ⊤ = P × [0,1]`. -/
def pt (p : P) (t : unitInterval) : W (⊤ : Opens P) := ⟨(p,t), Or.inr trivial⟩

theorem continuous_pt : Continuous (fun q : P × unitInterval => pt P q.1 q.2) :=
  Continuous.subtype_mk continuous_id _

theorem pt_eta (w : W (⊤ : Opens P)) : pt P w.val.1 w.val.2 = w := Subtype.ext rfl

def lowerSet : Set (W (⊤ : Opens P)) := {w | w.val.2 = 0}
def upperSet : Set (W (⊤ : Opens P)) := {w | w.val.2 = 1}

theorem isClosed_lowerSet : IsClosed (lowerSet P) :=
  isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
theorem isClosed_upperSet : IsClosed (upperSet P) :=
  isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const

/-- Continuous map out of an empty space. -/
def emptyMap (A B : Type) [TopologicalSpace A] [TopologicalSpace B] [IsEmpty A] : C(A,B) :=
  ⟨fun a => isEmptyElim a, continuous_iff_continuousAt.mpr fun a => isEmptyElim a⟩

def emptyHomeo (A B : Type) [TopologicalSpace A] [TopologicalSpace B] [IsEmpty A] [IsEmpty B] :
    A ≃ₜ B where
  toEquiv := Equiv.equivOfIsEmpty A B
  continuous_toFun := continuous_iff_continuousAt.mpr fun a => isEmptyElim a
  continuous_invFun := continuous_iff_continuousAt.mpr fun a => isEmptyElim a

variable [CompactSpace P]

instance : CompactSpace (W (⊤ : Opens P)) := by
  refine ⟨?_⟩
  have h := isCompact_range (continuous_pt P)
  have hr : range (fun q : P × unitInterval => pt P q.1 q.2) = univ :=
    eq_univ_of_forall fun w => ⟨w.val, pt_eta P w⟩
  rwa [hr] at h

/-- The honest product chunk: the whole cylinder over a compact `P`, with empty side. -/
def triad : RelTriad (⊤ : Opens P) where
  carrier := univ
  lower := lowerSet P
  upper := upperSet P
  side := ∅
  edge := ∅
  boundary := lowerSet P ∪ ∅ ∪ upperSet P
  compact := isCompact_univ
  lower_compact := (isClosed_lowerSet P).isCompact
  upper_compact := (isClosed_upperSet P).isCompact
  side_compact := isCompact_empty
  lower_in := subset_univ _
  upper_in := subset_univ _
  side_in := subset_univ _
  boundary_eq := rfl
  edge_eq := (empty_inter _).symm
  side_chart := emptyHomeo _ _
  side_lower := fun x => x.property.elim
  side_upper := fun x => x.property.elim

/-- Its product coordinates: literally the identity of `P × [0,1]`. -/
def product : TriadProduct (triad P) where
  e :=
    { toFun := fun x => (⟨pt P x.val.val.1 0, rfl⟩, x.val.val.2)
      invFun := fun q => ⟨pt P q.1.val.val.1 q.2, trivial⟩
      left_inv := fun x => Subtype.ext (pt_eta P x.val)
      right_inv := fun q => Prod.ext
        (Subtype.ext (Subtype.ext (Prod.ext rfl q.1.property.symm))) rfl
      continuous_toFun := by
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
        · exact (continuous_pt P).comp
            ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
              continuous_const)
        · exact continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_pt P).comp
          ((continuous_fst.comp (continuous_subtype_val.comp
            (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd) }
  lower := fun x => Prod.ext
    (Subtype.ext (Subtype.ext (Prod.ext rfl x.property.symm))) x.property
  upper := fun _ => Iff.rfl
  side := fun x => x.property.elim

end Poincare4D.Section10H6.Sanity
