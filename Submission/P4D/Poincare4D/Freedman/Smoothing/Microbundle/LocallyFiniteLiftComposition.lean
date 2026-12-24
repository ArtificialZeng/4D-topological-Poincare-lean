import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.BundleMapRepresentatives

noncomputable section

/-! Actual ordered composition and gluing of map representatives. Inactive
factors are removed only at points where their representatives are defined.
No global composite or common open section neighbourhood is assumed. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle
open Set Topology
open scoped ContinuousMap

variable {E A B T ι κ : Type*} [TopologicalSpace E] [Zero E]
  [TopologicalSpace B] [TopologicalSpace T]

def composeBase (r : ι → C(B, B)) : List ι → C(B, B)
  | [] => ContinuousMap.id B
  | i :: l => (r i).comp (composeBase r l)

def composeRepresentatives (ξ : Microbundle E B T) (r : ι → C(B, B))
    (R : ∀ i, BundleMapRepresentative ξ ξ (r i)) :
    (l : List ι) → BundleMapRepresentative ξ ξ (composeBase r l)
  | [] => BundleMapRepresentative.identity ξ
  | i :: l => (R i).comp (composeRepresentatives ξ r R l)

theorem composeBase_preserves (r : ι → C(B, B)) (q : B → A)
    (hq : ∀ i b, q (r i b) = q b) (l : List ι) (b : B) :
    q (composeBase r l b) = q b := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (hq i (composeBase r l b)).trans ih

/-- Deleting inactive factors preserves the actual value and retains a valid
source for the reduced word; no identity away from the original sources is used. -/
theorem composeRepresentatives_filter (ξ : Microbundle E B T)
    (r : ι → C(B, B)) (R : ∀ i, BundleMapRepresentative ξ ξ (r i))
    (q : B → A) (hq : ∀ i b, q (r i b) = q b)
    (active : ι → A → Bool)
    (hfix : ∀ i z, z ∈ (R i).source → active i (q (ξ.projection z)) = false →
      (R i).toFun z = z)
    (l : List ι) (z : T) (hz : z ∈ (composeRepresentatives ξ r R l).source) :
    z ∈ (composeRepresentatives ξ r R (l.filter (fun i ↦ active i (q (ξ.projection z))))).source ∧
    (composeRepresentatives ξ r R l).toFun z =
      (composeRepresentatives ξ r R (l.filter (fun i ↦ active i (q (ξ.projection z))))).toFun z := by
  induction l with
  | nil => exact ⟨hz, rfl⟩
  | cons i l ih =>
    change z ∈ (composeRepresentatives ξ r R l).source ∩
      (composeRepresentatives ξ r R l).toFun ⁻¹' (R i).source at hz
    obtain ⟨hs, he⟩ := ih hz.1
    have hparam : q (ξ.projection ((composeRepresentatives ξ r R l).toFun z)) =
        q (ξ.projection z) := by
      rw [(composeRepresentatives ξ r R l).projection_eq z hz.1]
      exact composeBase_preserves r q hq l (ξ.projection z)
    cases ha : active i (q (ξ.projection z)) with
    | false =>
      have hf : (i :: l).filter (fun j ↦ active j (q (ξ.projection z))) =
          l.filter (fun j ↦ active j (q (ξ.projection z))) :=
        List.filter_cons_of_neg (by simp only [ha, Bool.false_eq_true, not_false_eq_true])
      rw [hf]
      refine ⟨hs, ?_⟩
      change (R i).toFun ((composeRepresentatives ξ r R l).toFun z) = _
      exact (hfix i _ hz.2 (hparam.symm ▸ ha)).trans he
    | true =>
      have hf : (i :: l).filter (fun j ↦ active j (q (ξ.projection z))) =
          i :: l.filter (fun j ↦ active j (q (ξ.projection z))) :=
        List.filter_cons_of_pos ha
      rw [hf]
      refine ⟨⟨hs, ?_⟩, ?_⟩
      · change (composeRepresentatives ξ r R (l.filter _)).toFun z ∈ (R i).source
        rw [← he]
        exact hz.2
      · change (R i).toFun ((composeRepresentatives ξ r R l).toFun z) =
          (R i).toFun ((composeRepresentatives ξ r R (l.filter _)).toFun z)
        rw [he]

/-- Locally finite ordered composition is produced by closed-cover pasting.
The finite word and base compatibility data are exactly the remaining
combinatorial inputs supplied by a locally finite control cover. -/
theorem exists_pasting_of_filtered_words (ξ : Microbundle E B T)
    (r : ι → C(B, B)) (R : ∀ i, BundleMapRepresentative ξ ξ (r i))
    (q : B → A) (hq : ∀ i b, q (r i b) = q b)
    (active : ι → A → Bool)
    (hfix : ∀ i z, z ∈ (R i).source → active i (q (ξ.projection z)) = false →
      (R i).toFun z = z)
    (C : κ → Set B) (hC : ∀ j, IsClosed (C j)) (hfin : LocallyFinite C)
    (hcover : ⋃ j, C j = univ) (word : κ → List ι) (f : C(B, B))
    (hbase : ∀ j b, b ∈ C j → composeBase r (word j) b = f b)
    (hword : ∀ j k b, b ∈ C j → b ∈ C k →
      (word j).filter (fun i ↦ active i (q b)) =
      (word k).filter (fun i ↦ active i (q b))) :
    ∃ G : BundleMapRepresentative ξ ξ f,
      ∀ j z, z ∈ G.source → ξ.projection z ∈ C j →
        G.toFun z = (composeRepresentatives ξ r R (word j)).toFun z := by
  let W := fun j ↦ composeRepresentatives ξ r R (word j)
  apply BundleMapRepresentative.exists_pasting ξ ξ f C hC hfin hcover
    (fun j ↦ (W j).source) (fun j ↦ (W j).open_source)
    (fun j b _ ↦ (W j).section_mem_source b)
    (fun _ _ ↦ univ) (fun _ _ ↦ isOpen_univ) (fun _ _ _ _ _ ↦ mem_univ _)
    (fun j ↦ (W j).toFun)
  · exact fun j ↦ (W j).continuousOn_toFun.mono inter_subset_right
  · intro j b hb
    exact ((W j).map_section b).trans (congrArg ξ.sectionMap (hbase j b hb))
  · intro j z hz hs
    exact ((W j).projection_eq z hs).trans (hbase j (ξ.projection z) hz)
  · exact fun j b _ ↦ (W j).fibre_injective b
  · intro j k z hj hk hsj hsk _
    have ej := (composeRepresentatives_filter ξ r R q hq active hfix (word j) z hsj).2
    have ek := (composeRepresentatives_filter ξ r R q hq active hfix (word k) z hsk).2
    rw [hword j k (ξ.projection z) hj hk] at ej
    exact ej.trans ek.symm

end PunctureSmoothing.Microbundle
