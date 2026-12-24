import Submission.P4D.Port436
import Submission.P4D.FormalSeparatedSSet
import Submission.P4D.SeparatedTraceSSet
import Submission.P4D.RegularDifferential

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set CategoryTheory

namespace LashofDisjointDifferentialComparison
variable {E M Q : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace M] [TopologicalSpace Q]
  [TopologicalSpace.MetrizableSpace M] [NormalSpace M]
  [ChartedSpace E M] [ChartedSpace E Q] {X Y Z : Set M}

/-- Two actual comparison inverses on a disjoint closed cover yield an actual
inverse on the original whole carrier; both homotopies are glued as maps. -/
theorem differential_of_disjoint_closed_cover
    (hX : IsClosed X) (hY : IsClosed Y) (hXY : Disjoint X Y)
    (hXZ : X ⊆ Z) (hYZ : Y ⊆ Z) (hcover : X ∪ Y = Z)
    (hDX : ∃ r : LashofFormalGermSSet.formal (E := E) M Q X ⟶
        LashofRegularGermSSet.regular M Q X,
      Nonempty (SSet.Homotopy (LashofFormalGermSSet.differential (E := E) M Q X ≫ r) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy (r ≫ LashofFormalGermSSet.differential (E := E) M Q X) (𝟙 _)))
    (hDY : ∃ r : LashofFormalGermSSet.formal (E := E) M Q Y ⟶
        LashofRegularGermSSet.regular M Q Y,
      Nonempty (SSet.Homotopy (LashofFormalGermSSet.differential (E := E) M Q Y ≫ r) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy (r ≫ LashofFormalGermSSet.differential (E := E) M Q Y) (𝟙 _))) :
    ∃ r : LashofFormalGermSSet.formal (E := E) M Q Z ⟶
        LashofRegularGermSSet.regular M Q Z,
      Nonempty (SSet.Homotopy (LashofFormalGermSSet.differential (E := E) M Q Z ≫ r) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy (r ≫ LashofFormalGermSSet.differential (E := E) M Q Z) (𝟙 _)) := by
  obtain ⟨rn,⟨Hn⟩,⟨Gn⟩⟩ := hDX
  obtain ⟨rp,⟨Hp⟩,⟨Gp⟩⟩ := hDY
  let an := LashofRegularGermSSet.restriction (Q := Q) hXZ
  let ap := LashofRegularGermSSet.restriction (Q := Q) hYZ
  let bn := LashofFormalGermSSet.restriction (E := E) (Q := Q)
    hXZ
  let bp := LashofFormalGermSSet.restriction (E := E) (Q := Q)
    hYZ
  let d := LashofFormalGermSSet.differential (E := E) M Q Z
  let dn := LashofFormalGermSSet.differential (E := E) M Q X
  let dp := LashofFormalGermSSet.differential (E := E) M Q Y
  have sn : an ≫ dn = d ≫ bn := LashofFormalGermSSet.differential_restriction _
  have sp : ap ≫ dp = d ≫ bp := LashofFormalGermSSet.differential_restriction _
  obtain ⟨r,⟨hrn,hrp⟩,_⟩ := LashofSeparatedTraceSSet.exists_unique_cover_map hX hY hXY hXZ hYZ hcover
    (bn ≫ rn) (bp ≫ rp)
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
  obtain ⟨H,_,_⟩ := LashofSeparatedTraceSSet.exists_cover_homotopy
    hX hY hXY hXZ hYZ hcover (d ≫ r) (𝟙 _) hn hp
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
    hX hY hXY hXZ
    hYZ hcover (r ≫ d) (𝟙 _) gn gp
  exact ⟨r,⟨H⟩,⟨G⟩⟩

end LashofDisjointDifferentialComparison
#print axioms LashofDisjointDifferentialComparison.differential_of_disjoint_closed_cover
