import MatchedWhitneyPathsLiteral
import OriginalZeroWhiskerCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped unitInterval
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualMatchedWhitneyBoundary
open ActualOriginalResidualGroupLabels
open WhiskeredWhitney

/-- Label equality compares the actual source paths on the canonical sphere
and the original closed disk, preserving their physical parameterizations. -/
theorem actual_matched_whitney_paths : matchedWhitneyPathsTarget := by
  intro X ι _ S g R hR hg E qUnit y0 hu f W L hLabel i j hEqual Γ Δ
    hΓ hΔ hΓ0 hΓ1 hΔ0 hΔ1 hDisk
  let : SimplyConnectedSpace (CellBoundary 3) := cellBoundaryThree_simplyConnected
  let : ContractibleSpace (closedBall (0:ℂ) R) :=
    (convex_closedBall (0:ℂ) R).contractibleSpace ⟨0,mem_closedBall_self hR.le⟩
  let p : Path (E i).val.1 (E j).val.1 :=
    { toFun := fun t => Γ t.val
      continuous_toFun := hΓ.comp continuous_subtype_val
      source' := hΓ0
      target' := hΓ1 }
  let q : Path (E i).val.2 (E j).val.2 :=
    { toFun := fun t => ⟨Δ t.val,hDisk t.val t.property⟩
      continuous_toFun := (hΔ.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext hΔ0
      target' := Subtype.ext hΔ1 }
  let pi : Path qUnit (E i).val.1 := PathConnectedSpace.somePath _ _
  let pj : Path qUnit (E j).val.1 := PathConnectedSpace.somePath _ _
  let qi : Path y0 (E i).val.2 := PathConnectedSpace.somePath _ _
  let qj : Path y0 (E j).val.2 := PathConnectedSpace.somePath _ _
  have hWhiskers : whiskeredIntersectionLabel W (E i).property pi qi =
      whiskeredIntersectionLabel W (E j).property pj qj :=
    (hLabel i pi qi).symm.trans (hEqual.trans (hLabel j pj qj))
  let a := p.map S.continuous
  let b := (q.map f.continuous).cast (E i).property (E j).property
  have hPaths : a.Homotopic b :=
    mapped_source_paths_homotopic_of_labels S f W (E i).property (E j).property
      pi pj qi qj p q hWhiskers
  exact ⟨a,b,fun _ => rfl,fun _ => rfl,hPaths,homotopic_paths_loop_null a b hPaths⟩

end Poincare4D.ActualMatchedWhitneyBoundary
#print axioms Poincare4D.ActualMatchedWhitneyBoundary.actual_matched_whitney_paths
