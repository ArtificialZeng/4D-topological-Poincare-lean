import CanonicalOpenComplements

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCriticalSmoothComplementTransport
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalBeltBarrier ActualCriticalSafeSlab
open ActualRadialExteriorPatch ActualCriticalComplementInverse ActualSmoothMorseNormalProducts
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open ActualRegularMiddleLevelSmooth
open CountableMorseSupplier

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {c ρ : ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ}
  {Dq : MorseChart 5 2 two_le_five c fiveModel g}
  (hρ : 0<ρ) (hρr : ρ<handleRadius Dq)
  {F : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ)}
  (Φ : ActualRadialExteriorFlow F) (D₀ : OriginalMorseData U g f₀ f₁)

/-- The complement inherits its manifold structure from the actual canonical
full-level atlas and the ordinary Opens instance, with no alternative atlas. -/
theorem canonicalOpenComplement_isManifold (d : ℝ)
    (hrI : ∀w : FullLevel U g d,nativeModel.IsInteriorPoint w.val→
      ¬IsCriticalPointAt nativeModel g w.val)
    (hrB : ∀p:P,g (bottom (U:Set P) p)=d→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z:P=>g (bottom (U:Set P) z)) p)
    (hrT : ∀p:U,g (top (U:Set P) p)=d→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z:U=>g (top (U:Set P) z)) p) :
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth d hrI hrB hrT
    IsManifold (𝓡∂ 4) ∞ (levelComplementOpen Dq hρ hρr d) := by
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth d hrI hrB hrT
  let _ := actualFullLevel_isManifold U g D₀.smooth d hrI hrB hrT
  infer_instance

variable
  (loI : ∀w : FullLevel U g (c-handleHeight Dq),nativeModel.IsInteriorPoint w.val→
    ¬IsCriticalPointAt nativeModel g w.val)
  (loB : ∀p:P,g (bottom (U:Set P) p)=c-handleHeight Dq→
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z:P=>g (bottom (U:Set P) z)) p)
  (loT : ∀p:U,g (top (U:Set P) p)=c-handleHeight Dq→
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z:U=>g (top (U:Set P) z)) p)
  (upI : ∀w : FullLevel U g (c+handleHeight Dq/2),nativeModel.IsInteriorPoint w.val→
    ¬IsCriticalPointAt nativeModel g w.val)
  (upB : ∀p:P,g (bottom (U:Set P) p)=c+handleHeight Dq/2→
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z:P=>g (bottom (U:Set P) z)) p)
  (upT : ∀p:U,g (top (U:Set P) p)=c+handleHeight Dq/2→
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z:U=>g (top (U:Set P) z)) p)

/-- The actual +T map factors smoothly through the canonical upper level,
then through its OPEN complement. Only endpoint-level regularity is used. -/
theorem canonicalComplementHomeomorph_smooth :
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c-handleHeight Dq) loI loB loT
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c+handleHeight Dq/2) upI upB upT
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (canonicalComplementHomeomorph hρ hρr Φ D₀) := by
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c-handleHeight Dq) loI loB loT
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c+handleHeight Dq/2) upI upB upT
  apply (ContMDiff.subtypeVal_comp_iff
    (levelComplementOpen Dq hρ hρr (c+handleHeight Dq/2)) _).mp
  apply (actualFullLevel_contMDiff_iff U g D₀.smooth (c+handleHeight Dq/2) upI upB upT le_rfl).mpr
  have hincl : ContMDiff (𝓡∂ 4) nativeModel ∞
      (fun x : levelComplementOpen Dq hρ hρr (c-handleHeight Dq)=>x.val.val) :=
    (actualFullLevel_native_inclusion_smooth U g D₀.smooth (c-handleHeight Dq) loI loB loT).comp
      (contMDiff_subtype_val (U:=levelComplementOpen Dq hρ hρr (c-handleHeight Dq)))
  have hs : ContMDiff (𝓡∂ 4) nativeModel ∞
      (fun x : levelComplementOpen Dq hρ hρr (c-handleHeight Dq) =>
        Φ.flow x.val.val ((c+handleHeight Dq/2)-(c-handleHeight Dq))) :=
    Φ.smooth.comp (contMDiff_const.prodMk hincl)
  simpa only [Function.comp_def,canonicalComplementHomeomorph_apply_val] using hs

/-- The actual -T inverse has the same canonical smooth-factor proof. -/
theorem canonicalComplementHomeomorph_symm_smooth :
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c-handleHeight Dq) loI loB loT
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c+handleHeight Dq/2) upI upB upT
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (canonicalComplementHomeomorph hρ hρr Φ D₀).symm := by
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c-handleHeight Dq) loI loB loT
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c+handleHeight Dq/2) upI upB upT
  apply (ContMDiff.subtypeVal_comp_iff
    (levelComplementOpen Dq hρ hρr (c-handleHeight Dq)) _).mp
  apply (actualFullLevel_contMDiff_iff U g D₀.smooth (c-handleHeight Dq) loI loB loT le_rfl).mpr
  have hincl : ContMDiff (𝓡∂ 4) nativeModel ∞
      (fun x : levelComplementOpen Dq hρ hρr (c+handleHeight Dq/2)=>x.val.val) :=
    (actualFullLevel_native_inclusion_smooth U g D₀.smooth (c+handleHeight Dq/2) upI upB upT).comp
      (contMDiff_subtype_val (U:=levelComplementOpen Dq hρ hρr (c+handleHeight Dq/2)))
  have hs : ContMDiff (𝓡∂ 4) nativeModel ∞
      (fun x : levelComplementOpen Dq hρ hρr (c+handleHeight Dq/2) =>
        Φ.flow x.val.val (-((c+handleHeight Dq/2)-(c-handleHeight Dq)))) :=
    Φ.smooth.comp (contMDiff_const.prodMk hincl)
  simpa only [Function.comp_def,canonicalComplementHomeomorph_symm_apply_val] using hs

/-- Canonical C-infinity transport across the actual critical window on the
OPEN level complements. No regular band through the critical point is input. -/
def canonicalComplementDiffeomorph :
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c-handleHeight Dq) loI loB loT
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c+handleHeight Dq/2) upI upB upT
    (levelComplementOpen Dq hρ hρr (c-handleHeight Dq)) ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯
      (levelComplementOpen Dq hρ hρr (c+handleHeight Dq/2)) := by
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c-handleHeight Dq) loI loB loT
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c+handleHeight Dq/2) upI upB upT
  exact { (canonicalComplementHomeomorph hρ hρr Φ D₀).toEquiv with
    contMDiff_toFun := canonicalComplementHomeomorph_smooth hρ hρr Φ D₀ loI loB loT upI upB upT
    contMDiff_invFun := canonicalComplementHomeomorph_symm_smooth hρ hρr Φ D₀ loI loB loT upI upB upT }

@[simp] theorem canonicalComplementDiffeomorph_apply_val
    (x : levelComplementOpen Dq hρ hρr (c-handleHeight Dq)) :
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c-handleHeight Dq) loI loB loT
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c+handleHeight Dq/2) upI upB upT
    (canonicalComplementDiffeomorph hρ hρr Φ D₀ loI loB loT upI upB upT x).val.val=
      Φ.flow x.val.val ((c+handleHeight Dq/2)-(c-handleHeight Dq)) := rfl

@[simp] theorem canonicalComplementDiffeomorph_symm_apply_val
    (x : levelComplementOpen Dq hρ hρr (c+handleHeight Dq/2)) :
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c-handleHeight Dq) loI loB loT
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c+handleHeight Dq/2) upI upB upT
    ((canonicalComplementDiffeomorph hρ hρr Φ D₀ loI loB loT upI upB upT).symm x).val.val=
      Φ.flow x.val.val (-((c+handleHeight Dq/2)-(c-handleHeight Dq))) := rfl

theorem canonicalComplementDiffeomorph_ends
    (x : levelComplementOpen Dq hρ hρr (c-handleHeight Dq)) :
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c-handleHeight Dq) loI loB loT
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c+handleHeight Dq/2) upI upB upT
    (((canonicalComplementDiffeomorph hρ hρr Φ D₀ loI loB loT upI upB upT x).val.val∈range (bottom (U:Set P)) ↔
      x.val.val∈range (bottom (U:Set P))) ∧
     ((canonicalComplementDiffeomorph hρ hρr Φ D₀ loI loB loT upI upB upT x).val.val∈range (top (U:Set P)) ↔
      x.val.val∈range (top (U:Set P)))) :=
  Φ.ends x.val.val ((c+handleHeight Dq/2)-(c-handleHeight Dq))

theorem canonicalComplementDiffeomorph_symm_ends
    (x : levelComplementOpen Dq hρ hρr (c+handleHeight Dq/2)) :
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c-handleHeight Dq) loI loB loT
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c+handleHeight Dq/2) upI upB upT
    ((((canonicalComplementDiffeomorph hρ hρr Φ D₀ loI loB loT upI upB upT).symm x).val.val∈range (bottom (U:Set P)) ↔
      x.val.val∈range (bottom (U:Set P))) ∧
     (((canonicalComplementDiffeomorph hρ hρr Φ D₀ loI loB loT upI upB upT).symm x).val.val∈range (top (U:Set P)) ↔
      x.val.val∈range (top (U:Set P)))) :=
  Φ.ends x.val.val (-((c+handleHeight Dq/2)-(c-handleHeight Dq)))

end Poincare4D.ActualCriticalSmoothComplementTransport
