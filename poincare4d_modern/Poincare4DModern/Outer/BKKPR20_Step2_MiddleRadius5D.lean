import Poincare4DModern.Outer.BKKPR20_Step2_ObligationV2_5D
import Poincare4DModern.Outer.BKKPR20_Step2_BatchTubeAssembly5D

/-! Proper seam radii and control of the annular core sets of actual
upper-half tubes. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Filter Function Topology
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff

private theorem step2_proper_zero_slice (X : Type*) [TopologicalSpace X] :
    IsProperMap (fun x : X => (x, (0 : unitInterval))) := by
  refine Topology.IsClosedEmbedding.isProperMap ⟨isEmbedding_prodMkLeft _, ?_⟩
  have h : range (fun x : X => (x, (0 : unitInterval))) = Prod.snd ⁻¹' {0} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · intro hy
      exact ⟨y.1, Prod.ext rfl (mem_singleton_iff.mp hy).symm⟩
  rw [h]
  exact isClosed_singleton.preimage continuous_snd

section Proper
variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius} {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ}
  {M M₁ : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
  {c₂ c₃ : ℕ → ℕ}
  (R : Regular23HandleCobordism5D (CappedCylinder U) P M M₁ (Σ n, Fin (c₂ n)) (Σ n, Fin (c₃ n)))

theorem step2_upperMiddleRadius_continuous :
    Continuous (regular23UpperMiddleRadius (Wctrl := Wctrl) R) :=
  continuous_subtype_val.comp (Wctrl.continuous_r.comp (continuous_subtype_val.comp R.hi.continuous_botEmb))

theorem step2_upperMiddleRadius_compact (a b : ℝ) :
    IsCompact (regular23UpperMiddleRadius (Wctrl := Wctrl) R ⁻¹' Icc a b) := by
  have hW := isProperMap_iff_tendsto_cocompact.2 ⟨Wctrl.continuous_r, Wctrl.proper_r⟩
  have h := R.C.isClosed_upper.isClosedEmbedding_subtypeVal.isProperMap.comp
    (R.U_bot.isClosed_uCol.isClosedEmbedding_subtypeVal.isProperMap.comp
      (R.U_bot.uColHomeo.symm.isProperMap.comp (step2_proper_zero_slice M)))
  have he : (fun x : M => (R.hi.botEmb x).1) =
      fun x => (R.U_bot.uColHomeo.symm (x, 0)).1.1 := funext fun x =>
    congrArg Subtype.val (R.hi_bot_eq x)
  have hh := hW.comp (he.symm ▸ h)
  have hK : IsCompact ((Subtype.val : HalfLine → ℝ) ⁻¹' Icc a b) := by
    exact (Topology.IsClosedEmbedding.subtypeVal isClosed_Ici).isCompact_preimage isCompact_Icc
  exact hh.isCompact_preimage hK

theorem step2_lowerMiddleRadius_continuous :
    Continuous (fun m : M => (Wctrl.r (R.lo.topEmb m).1).1) := by
  have h : (fun m : M => (R.lo.topEmb m).1) =
      fun m => (R.C.collarHomeo.symm (m,0)).1 := funext R.lo_top_eq
  rw [h]
  exact continuous_subtype_val.comp (Wctrl.continuous_r.comp
    (continuous_subtype_val.comp (R.C.collarHomeo.symm.continuous.comp (continuous_id.prodMk continuous_const))))

theorem step2_lowerMiddleRadius_compact (a b : ℝ) :
    IsCompact ((fun m : M => (Wctrl.r (R.lo.topEmb m).1).1) ⁻¹' Icc a b) := by
  have hW := isProperMap_iff_tendsto_cocompact.2 ⟨Wctrl.continuous_r, Wctrl.proper_r⟩
  have h := R.C.isClosed_collar.isClosedEmbedding_subtypeVal.isProperMap.comp
      (R.C.collarHomeo.symm.isProperMap.comp (step2_proper_zero_slice M))
  have he : (fun m : M => (R.lo.topEmb m).1) =
      fun m => (R.C.collarHomeo.symm (m,0)).1 := funext R.lo_top_eq
  have hh := hW.comp (he.symm ▸ h)
  have hK : IsCompact ((Subtype.val : HalfLine → ℝ) ⁻¹' Icc a b) := by
    exact (Topology.IsClosedEmbedding.subtypeVal isClosed_Ici).isCompact_preimage isCompact_Icc
  exact hh.isCompact_preimage hK

end Proper

section Core
variable {W_hi M M₁ ι κ : Type}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

theorem step2_annularColumn_core_eq
    (orient : SmoothOrientation4D M) (belt : ι → AnnularCInfFramedSphere M ∅)
    (H : RegularUpper3Half5D W_hi M M₁ κ) (A : ι → κ → ℤ)
    (col : ∀ j, Step2AnnularColumnData orient belt (H.hiTube j) (fun i => A i j))
    (j : κ) (θ : SphereS2) :
    (col j).att.core θ = H.hiTube j (θ, ⟨0, mem_closedBall_self (by norm_num)⟩) := by
  rw [(col j).tube_eq]
  change (col j).att.framing (θ, _) = (col j).att.framing (θ, _)
  congr 1
  exact Prod.ext rfl (Subtype.ext (by simp))

theorem step2_annularColumn_core_radius
    (orient : SmoothOrientation4D M) (belt : ι → AnnularCInfFramedSphere M ∅)
    (H : RegularUpper3Half5D W_hi M M₁ κ) (A : ι → κ → ℤ)
    (col : ∀ j, Step2AnnularColumnData orient belt (H.hiTube j) (fun i => A i j))
    (rad : W_hi → ℝ) (center : κ → ℝ) (K : ℝ)
    (hH3 : ∀ j (q : ModelH3), |rad ((H.hi.h3Chart j).symm q).1 - center j| ≤ K)
    (j : κ) (x : M) (hx : x ∈ range (col j).att.core) :
    |rad (H.hi.botEmb x) - center j| ≤ K := by
  obtain ⟨θ, rfl⟩ := hx
  rw [step2_annularColumn_core_eq orient belt H A col]
  rw [hiTube_eq_attach3_of_le_one H j (θ, ⟨0, mem_closedBall_self (by norm_num)⟩) (by simp), H.hi.botEmb_attach3]
  exact hH3 j _

end Core

#print axioms step2_upperMiddleRadius_compact
#print axioms step2_lowerMiddleRadius_compact
#print axioms step2_annularColumn_core_eq
#print axioms step2_annularColumn_core_radius

end Poincare4DModern.Outer
