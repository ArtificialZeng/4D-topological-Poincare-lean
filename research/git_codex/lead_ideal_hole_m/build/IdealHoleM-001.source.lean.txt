import HoleConeChartAssembly
import HoleStarSaturated
import HoleStarOpenImage
import HoleStarHoleImage

/-!
The cone chart (M) of the hole and disk in the frozen ideal design.
The compact closed-star map is constructed from a small-level quotient of the
model base. Its restriction to the open star is an open embedding. This proves
only the specified Step 3 leaf; the original theorem is not asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign
open Set Topology
open HoleParam

/-- **(M): the model quotient image of a closed hole has a star-like chart.** -/
theorem idealHoleM_holds : idealHoleMTarget := by
  intro P _hP hne rho eps kap W theta hrho hD e p hp
  obtain ⟨G⟩ := exists_holeMGeometry hne hrho hD hp
  obtain ⟨S⟩ := G.exists_smallLevel
  refine ⟨G.L,G.one_lt_L,?_⟩
  intro lam1 h1 hL Xm _inst qm hqm
  obtain ⟨C⟩ := S.exists_chartRadius qm lam1 h1 hL hqm
  let : CompactSpace (S.QuotBase qm) := S.compactQuotBase hqm.1
  let : Nonempty (S.QuotBase qm) := ⟨S.g qm G.basePoint⟩
  obtain ⟨hq,hb⟩ := S.quotientHeight_spec h1 hL hqm
  apply chart_of_star_embedding hq (fun z => (hb z).1) C.continuous_r C.above C.starMap
    (C.closedEmbedding_starMap h1 hL hqm).isEmbedding
  · change IsOpen (C.starMap '' C.openInClosed)
    rw [C.starMap_open_image h1 hL hqm]
    exact C.open_quotient_modelStar h1 hL hqm
  · exact C.starMap_hole_image h1 hL hqm

end Poincare4D.IdealDesign
