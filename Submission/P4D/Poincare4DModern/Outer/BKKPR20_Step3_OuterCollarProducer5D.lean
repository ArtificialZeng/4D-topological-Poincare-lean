import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_ThinCollarForPhysicalCircle5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_ThickCollarFromLens5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The global thick Whitney collars following actual A7 geometric duals. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

theorem exists_step3_outerCollarAvoidingDuals_5d
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius}
    {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ_in}
    {M : Type} [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {orient : SmoothOrientation4D M}
    (A : BKKPR20Step2Data5D hU Wctrl orient)
    (G : Step3GeometricDualPackage_A7 A.belt A.att)
    (θ_S θ_T : A.ι → SphereS2) (p : A.ι → M)
    (hpS : ∀ i, (A.belt i).core (θ_S i) = p i)
    (hpT : ∀ i, (A.att (A.perm i)).core (θ_T i) = p i)
    (hdiag : ∀ i, manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D (A.belt i) (θ_S i))
      (annularSphereLocalCoreMap4D (A.att (A.perm i)) (θ_T i))
      (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1) :
    Nonempty (Step3OuterCollarAvoidingDuals_A7 A.perm p G) := by
  classical
  obtain ⟨χ,pairX,pairY,x,y,hit,signed,hx_diag,hy_diag,cover,hx_inj,hy_inj,hx_fin,hy_fin⟩ :=
    exists_excess_partition_finite_incidence_4d A θ_S θ_T p hpS hpT hdiag
  obtain ⟨X,Y,_,_,hcross,hK_B,hK_T,hKc,hKne,hKpw,hKsub,hKbad,hKcover⟩ :=
    exists_step3_physicalWhitneyCircles_4d A G θ_S θ_T p hpS hpT hit hx_diag hy_diag
      cover hx_inj hy_inj hx_fin hy_fin
  let K := step3PhysicalCircle A G θ_S θ_T X Y
  refine exists_step3OuterCollarAvoidingDuals_of_local_models G A.perm p
    (fun i => ⟨θ_S i,hpS i⟩) pairX pairY hx_fin hy_fin K hKc hKne hKpw
    hKsub hKbad (fun i j m hm => hKcover i j m ⟨hm.2,hm.1⟩) ?_
  intro k V hV hKV
  letI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨a,b,ha,hb,ρ,Φ,haopen,hbopen,hρ,hsm,hinj,hbij,hsub,hF,hG,hK,hboundaryA,hboundaryB⟩ :=
    thinCollarForPhysicalCircle A G θ_S θ_T X Y k (hit k) (signed k) hV hKV
      (hcross k) (hK_B k) (hK_T k)
  exact exists_step3_thickCollar_of_thin_lens
    (isCompact_range (A.belt (pairX k)).core.continuous).isClosed
    (isCompact_range (A.att (pairY k)).core.continuous).isClosed
    ha hb haopen hbopen hρ hsm hinj hbij hsub hF hG hK.symm.subset hboundaryA hboundaryB

#print axioms exists_step3_outerCollarAvoidingDuals_5d

end Poincare4DModern.Outer
