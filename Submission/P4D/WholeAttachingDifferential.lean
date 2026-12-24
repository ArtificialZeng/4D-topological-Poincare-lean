import Submission.P4D.Port436
import Submission.P4D.FormalSeparatedSSet
import Submission.P4D.OneHandleTraceAssembly
import Submission.P4D.OneHandleDifferential

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The differential on the complete original attaching trace. Both original
thin components are assembled on the literal attaching set, using actual
uniform formal and regular gluing, with both homotopies retained. -/
noncomputable section
open Set CategoryTheory Poincare4D
open LashofHandleContract DS042OneHandleTrace LashofOneHandleTraceAssembly
open LashofOneHandleDifferential

namespace LashofWholeAttachingDifferential

/-- Closedness is derived from the actual original two-disk cover. -/
theorem attaching_closed : IsClosed attaching := by
  rw [← traces_union]
  exact negative_closed.union positive_closed

/-- The original entire attaching-set differential has an actual inverse up
to both homotopies. No whole-trace comparison or gluing premise is supplied. -/
theorem original_attaching_differential_homotopy_equivalence :
    ∃ r : LashofFormalGermSSet.formal (E := Euclidean4) Euclidean4 Euclidean4 attaching ⟶
        LashofRegularGermSSet.regular Euclidean4 Euclidean4 attaching,
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.differential (E := Euclidean4) Euclidean4 Euclidean4 attaching ≫ r)
        (𝟙 _)) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.differential (E := Euclidean4) Euclidean4 Euclidean4 attaching)
        (𝟙 _)) := by
  obtain ⟨rn,⟨Hn⟩,⟨Gn⟩⟩ := negative_trace_differential_homotopy_equivalence
  obtain ⟨rp,⟨Hp⟩,⟨Gp⟩⟩ := positive_trace_differential_homotopy_equivalence
  let an := LashofRegularGermSSet.restriction (Q := Euclidean4) negative_subset_attaching
  let ap := LashofRegularGermSSet.restriction (Q := Euclidean4) positive_subset_attaching
  let bn := LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
    negative_subset_attaching
  let bp := LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
    positive_subset_attaching
  let d := LashofFormalGermSSet.differential (E := Euclidean4) Euclidean4 Euclidean4 attaching
  let dn := LashofFormalGermSSet.differential (E := Euclidean4) Euclidean4 Euclidean4 negativeTrace
  let dp := LashofFormalGermSSet.differential (E := Euclidean4) Euclidean4 Euclidean4 positiveTrace
  have sn : an ≫ dn = d ≫ bn := LashofFormalGermSSet.differential_restriction _
  have sp : ap ≫ dp = d ≫ bp := LashofFormalGermSSet.differential_restriction _
  obtain ⟨r,⟨hrn,hrp⟩,_⟩ := exists_unique_original_attaching_map (bn ≫ rn) (bp ≫ rp)
  change r ≫ an = bn ≫ rn at hrn
  change r ≫ ap = bp ≫ rp at hrp
  have kn : (d ≫ r) ≫ an = an ≫ (dn ≫ rn) := by
    rw [Category.assoc,hrn,← Category.assoc,← sn,Category.assoc]
  have kp : (d ≫ r) ≫ ap = ap ≫ (dp ≫ rp) := by
    rw [Category.assoc,hrp,← Category.assoc,← sp,Category.assoc]
  have hn : SSet.Homotopy ((d ≫ r) ≫ an) ((𝟙 _) ≫ an) := by
    rw [kn]
    simpa only [Category.comp_id,Category.id_comp] using LashofKanHomotopyJoin.whiskerLeft an Hn
  have hp : SSet.Homotopy ((d ≫ r) ≫ ap) ((𝟙 _) ≫ ap) := by
    rw [kp]
    simpa only [Category.comp_id,Category.id_comp] using LashofKanHomotopyJoin.whiskerLeft ap Hp
  obtain ⟨H,_,_⟩ := exists_original_attaching_homotopy (d ≫ r) (𝟙 _) hn hp
  have ln : (r ≫ d) ≫ bn = bn ≫ (rn ≫ dn) := by
    rw [Category.assoc,← sn,← Category.assoc,hrn,Category.assoc]
  have lp : (r ≫ d) ≫ bp = bp ≫ (rp ≫ dp) := by
    rw [Category.assoc,← sp,← Category.assoc,hrp,Category.assoc]
  have gn : SSet.Homotopy ((r ≫ d) ≫ bn) ((𝟙 _) ≫ bn) := by
    rw [ln]
    simpa only [Category.comp_id,Category.id_comp] using LashofKanHomotopyJoin.whiskerLeft bn Gn
  have gp : SSet.Homotopy ((r ≫ d) ≫ bp) ((𝟙 _) ≫ bp) := by
    rw [lp]
    simpa only [Category.comp_id,Category.id_comp] using LashofKanHomotopyJoin.whiskerLeft bp Gp
  obtain ⟨G,_,_⟩ := LashofFormalSeparatedSSet.exists_cover_homotopy
    negative_closed positive_closed traces_disjoint negative_subset_attaching
    positive_subset_attaching traces_union (r ≫ d) (𝟙 _) gn gp
  exact ⟨r,⟨H⟩,⟨G⟩⟩

end LashofWholeAttachingDifferential
#print axioms LashofWholeAttachingDifferential.attaching_closed
#print axioms LashofWholeAttachingDifferential.original_attaching_differential_homotopy_equivalence
