import Poincare4D.Freedman.Casson.TreeRealization.ShrinkingEnds
import Mathlib.Logic.Equiv.Set

/-! Extend a given complement homeomorphism over the entire shrinking end
compactification. The proof controls approach from the complement as well as
from the end set. Compatibility with the actual nested regions is explicit. -/
noncomputable section
set_option autoImplicit false
namespace ShrinkingEnds.Scheme
open Set Metric Topology Filter Function
universe u v
variable {width : ℕ → ℕ}
variable {parent : ∀ n, Fin (width (n+1)) → Fin (width n)}
variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
variable (S : Scheme X parent) (T : Scheme Y parent)

def endHomeomorph : S.limitSet ≃ₜ T.limitSet := S.homeomorph.symm.trans T.homeomorph

theorem endHomeomorph_region (x : S.limitSet) (n : ℕ) (i : Fin (width n)) :
    (S.endHomeomorph T x : Y) ∈ T.region n i ↔ (x : X) ∈ S.region n i := by
  let b := S.homeomorph.symm x
  have hb : S.point b = x.val := congrArg Subtype.val (S.homeomorph.apply_symm_apply x)
  change T.point b ∈ T.region n i ↔ x.val ∈ S.region n i
  rw [←hb,S.point_mem_iff,T.point_mem_iff]

/-- The set-theoretic extension is already bijective, before continuity is proved. -/
def extensionEquiv (d : (S.limitSetᶜ : Set X) ≃ₜ (T.limitSetᶜ : Set Y)) : X ≃ Y := by
  classical
  exact (Equiv.Set.sumCompl S.limitSet).symm.trans
    (((S.endHomeomorph T).toEquiv.sumCongr d.toEquiv).trans
      (Equiv.Set.sumCompl T.limitSet))

theorem extensionEquiv_on_end (d : (S.limitSetᶜ : Set X) ≃ₜ (T.limitSetᶜ : Set Y))
    (x : S.limitSet) : S.extensionEquiv T d x = S.endHomeomorph T x := by
  classical
  simp [extensionEquiv]

theorem extensionEquiv_on_complement (d : (S.limitSetᶜ : Set X) ≃ₜ (T.limitSetᶜ : Set Y))
    (x : (S.limitSetᶜ : Set X)) : S.extensionEquiv T d x = d x := by
  classical
  simp [extensionEquiv]

theorem extensionEquiv_region (d : (S.limitSetᶜ : Set X) ≃ₜ (T.limitSetᶜ : Set Y))
    (hmatch : ∀ (x : (S.limitSetᶜ : Set X)) n i,
      (d x : Y) ∈ T.region n i ↔ (x : X) ∈ S.region n i)
    (x : X) (n : ℕ) (i : Fin (width n)) :
    S.extensionEquiv T d x ∈ T.region n i ↔ x ∈ S.region n i := by
  by_cases hx : x ∈ S.limitSet
  · rw [show x = (⟨x,hx⟩ : S.limitSet).val from rfl,
      S.extensionEquiv_on_end T d]
    exact S.endHomeomorph_region T ⟨x,hx⟩ n i
  · rw [show x = (⟨x,hx⟩ : (S.limitSetᶜ : Set X)).val from rfl,
      S.extensionEquiv_on_complement T d]
    exact hmatch ⟨x,hx⟩ n i

/-- Whole-space continuity, including sequences approaching an end through
the original complement. This is the missing ambient check in a mere
identification of the two limit sets. -/
theorem continuous_extensionEquiv
    (hstrict : ∀ n i, S.region (n+1) i ⊆ interior (S.region n (parent n i)))
    (d : (S.limitSetᶜ : Set X) ≃ₜ (T.limitSetᶜ : Set Y))
    (hmatch : ∀ (x : (S.limitSetᶜ : Set X)) n i,
      (d x : Y) ∈ T.region n i ↔ (x : X) ∈ S.region n i) :
    Continuous (S.extensionEquiv T d) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ S.limitSet
  · apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := T.shrinking ε hε
    let b := S.homeomorph.symm ⟨x,hx⟩
    have hb : S.point b = x := congrArg Subtype.val (S.homeomorph.apply_symm_apply ⟨x,hx⟩)
    have hi : x ∈ interior (S.region n (b.val n)) := hb ▸ S.point_mem_interior hstrict b n
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
      (isOpen_interior.mem_nhds hi)
    refine ⟨δ,hδ,?_⟩
    intro y hy
    have hym : y ∈ S.region n (b.val n) := interior_subset (hball hy)
    have hxm : x ∈ S.region n (b.val n) := interior_subset hi
    exact hn (b.val n) (S.extensionEquiv T d y)
      ((S.extensionEquiv_region T d hmatch y n (b.val n)).mpr hym)
      (S.extensionEquiv T d x)
      ((S.extensionEquiv_region T d hmatch x n (b.val n)).mpr hxm)
  · have hc : ContinuousOn (S.extensionEquiv T d) S.limitSetᶜ := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have he : S.limitSetᶜ.domRestrict (S.extensionEquiv T d) =
          fun z : (S.limitSetᶜ : Set X) => (d z : Y) := by
        funext z
        exact S.extensionEquiv_on_complement T d z
      rw [he]
      exact continuous_subtype_val.comp d.continuous
    exact hc.continuousAt (S.isClosed_limitSet.isOpen_compl.mem_nhds hx)

/-- The actual whole compactification homeomorphism. It extends the supplied
complement map and uses the uniquely forced branch correspondence on ends. -/
def extensionHomeomorph [CompactSpace X]
    (hstrict : ∀ n i, S.region (n+1) i ⊆ interior (S.region n (parent n i)))
    (d : (S.limitSetᶜ : Set X) ≃ₜ (T.limitSetᶜ : Set Y))
    (hmatch : ∀ (x : (S.limitSetᶜ : Set X)) n i,
      (d x : Y) ∈ T.region n i ↔ (x : X) ∈ S.region n i) : X ≃ₜ Y :=
  (S.extensionEquiv T d).toHomeomorphOfContinuousClosed
    (S.continuous_extensionEquiv T hstrict d hmatch)
    (S.continuous_extensionEquiv T hstrict d hmatch).isClosedMap

theorem extensionHomeomorph_complement [CompactSpace X]
    (hstrict : ∀ n i, S.region (n+1) i ⊆ interior (S.region n (parent n i)))
    (d : (S.limitSetᶜ : Set X) ≃ₜ (T.limitSetᶜ : Set Y))
    (hmatch : ∀ (x : (S.limitSetᶜ : Set X)) n i,
      (d x : Y) ∈ T.region n i ↔ (x : X) ∈ S.region n i)
    (x : (S.limitSetᶜ : Set X)) :
    S.extensionHomeomorph T hstrict d hmatch x = d x :=
  S.extensionEquiv_on_complement T d x

theorem extensionHomeomorph_end [CompactSpace X]
    (hstrict : ∀ n i, S.region (n+1) i ⊆ interior (S.region n (parent n i)))
    (d : (S.limitSetᶜ : Set X) ≃ₜ (T.limitSetᶜ : Set Y))
    (hmatch : ∀ (x : (S.limitSetᶜ : Set X)) n i,
      (d x : Y) ∈ T.region n i ↔ (x : X) ∈ S.region n i)
    (b : Branch parent) :
    S.extensionHomeomorph T hstrict d hmatch (S.point b) = T.point b := by
  have he := S.extensionEquiv_on_end T d (S.homeomorph b)
  change S.extensionEquiv T d (S.point b) = T.point b
  change S.extensionEquiv T d (S.point b) =
    (T.homeomorph (S.homeomorph.symm (S.homeomorph b)) : Y) at he
  rw [S.homeomorph.symm_apply_apply] at he
  exact he

end ShrinkingEnds.Scheme
