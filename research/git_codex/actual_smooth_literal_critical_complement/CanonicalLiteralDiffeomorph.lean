import CanonicalLiteralOpens

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSmoothLiteralCriticalComplement
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalBeltBarrier ActualCriticalSafeSlab
open ActualRadialExteriorPatch ActualSmoothMorseNormalProducts ActualGlobalCriticalSurgeryComplement
open ActualLiteralCriticalTubeComplements ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperJointHandles
open OriginalSmoothSphereTubes

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {c ρ σ : ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} (D₀ : OriginalMorseData U g f₀ f₁)

section LocalCanonical
variable (Dq : MorseChart 5 2 two_le_five c fiveModel g)
  (lo : RegularAt (g:=g) (f₀:=fun x:P=>g (bottom (U:Set P) x))
    (f₁:=fun x:U=>g (top (U:Set P) x)) (c-handleHeight Dq))
  (up : RegularAt (g:=g) (f₀:=fun x:P=>g (bottom (U:Set P) x))
    (f₁:=fun x:U=>g (top (U:Set P) x)) (c+handleHeight Dq/2))

omit [T2Space P] in
/-- The actual SAME-chart local map is C-infinity in the inherited OPEN
subsets of the canonical lower/upper full levels. The upper is c+h/2. -/
theorem canonicalActualLocalHomeomorph_smooth :
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c-handleHeight Dq)
      (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c+handleHeight Dq/2)
      (fun w _=>up.1 w.val w.property) up.2.1 up.2.2
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (canonicalActualLocalHomeomorph Dq (σ:=σ)) := by
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c-handleHeight Dq)
    (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c+handleHeight Dq/2)
    (fun w _=>up.1 w.val w.property) up.2.1 up.2.2
  apply (ContMDiff.subtypeVal_comp_iff (outgoingActualUpperOpen Dq (σ:=σ)) _).mp
  apply (actualFullLevel_contMDiff_iff U g D₀.smooth (c+handleHeight Dq/2)
    (fun w _=>up.1 w.val w.property) up.2.1 up.2.2 le_rfl).mpr
  have hi : ContMDiff (𝓡∂ 4) nativeModel ∞ (fun x : incomingActualOpen Dq σ=>x.val.val) :=
    (actualFullLevel_native_inclusion_smooth U g D₀.smooth (c-handleHeight Dq)
      (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2).comp
        (contMDiff_subtype_val (U:=incomingActualOpen Dq σ))
  exact actualLocalForward_ambient_smooth (Dq:=Dq) (fun x : incomingActualOpen Dq σ=>x) hi

omit [T2Space P] in
/-- The genuine local inverse is separately C-infinity, using the backward
radial/sqrt formula on its true strictly positive outgoing region. -/
theorem canonicalActualLocalHomeomorph_symm_smooth :
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c-handleHeight Dq)
      (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c+handleHeight Dq/2)
      (fun w _=>up.1 w.val w.property) up.2.1 up.2.2
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (canonicalActualLocalHomeomorph Dq (σ:=σ)).symm := by
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c-handleHeight Dq)
    (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (c+handleHeight Dq/2)
    (fun w _=>up.1 w.val w.property) up.2.1 up.2.2
  apply (ContMDiff.subtypeVal_comp_iff (incomingActualOpen Dq σ) _).mp
  apply (actualFullLevel_contMDiff_iff U g D₀.smooth (c-handleHeight Dq)
    (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2 le_rfl).mpr
  have hi : ContMDiff (𝓡∂ 4) nativeModel ∞
      (fun y : outgoingActualUpperOpen Dq (σ:=σ)=>y.val.val) :=
    (actualFullLevel_native_inclusion_smooth U g D₀.smooth (c+handleHeight Dq/2)
      (fun w _=>up.1 w.val w.property) up.2.1 up.2.2).comp
        (contMDiff_subtype_val (U:=outgoingActualUpperOpen Dq (σ:=σ)))
  exact actualLocalBackward_ambient_smooth (Dq:=Dq)
    (fun y : outgoingActualUpperOpen Dq (σ:=σ)=>outgoingActualUpperToLocal Dq y) hi
end LocalCanonical

variable {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}
  (J : JointFamily U g f₀ f₁ a b N)
  (q : {x : CappedCylinder (U:Set P) | g x∈Icc a b ∧ IsCriticalPointAt nativeModel g x})
  (hq : J.interior.k q=2)
  (hρ : 0<ρ) (hρr : ρ<handleRadius (indexTwoChart (J.interior.D q) hq))
  {F : ActualRadialExteriorField (indexTwoChart (J.interior.D q) hq) (safeSlab (indexTwoChart (J.interior.D q) hq) ρ) (matchingAnnulus (indexTwoChart (J.interior.D q) hq) ρ)}
  (Φ : ActualRadialExteriorFlow F)
  (lo : RegularAt (g:=g) (f₀:=fun x:P=>g (bottom (U:Set P) x))
    (f₁:=fun x:U=>g (top (U:Set P) x)) (g q.val-handleHeight (indexTwoChart (J.interior.D q) hq)))
  (up : RegularAt (g:=g) (f₀:=fun x:P=>g (bottom (U:Set P) x))
    (f₁:=fun x:U=>g (top (U:Set P) x)) (g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2))

/-- The incoming literal complement inherits the actual canonical
smooth full-level manifold structure through the ordinary Opens instance. -/
theorem canonicalIncomingLiteralOpen_isManifold :
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (g q.val-handleHeight (indexTwoChart (J.interior.D q) hq))
      (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2
    IsManifold (𝓡∂ 4) ∞ (incomingLiteralOpen hρ hρr) := by
  let Dq := indexTwoChart (J.interior.D q) hq
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (g q.val-handleHeight Dq)
    (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2
  let _ := actualFullLevel_isManifold U g D₀.smooth (g q.val-handleHeight Dq)
    (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2
  infer_instance

/-- The outgoing literal complement inherits the canonical upper
full-level manifold structure, at the actual asymmetric height c+h/2. -/
theorem canonicalOutgoingLiteralOpen_isManifold :
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2)
      (fun w _=>up.1 w.val w.property) up.2.1 up.2.2
    IsManifold (𝓡∂ 4) ∞ (outgoingLiteralOpen hρ hρr) := by
  let Dq := indexTwoChart (J.interior.D q) hq
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (g q.val+handleHeight Dq/2)
    (fun w _=>up.1 w.val w.property) up.2.1 up.2.2
  let _ := actualFullLevel_isManifold U g D₀.smooth (g q.val+handleHeight Dq/2)
    (fun w _=>up.1 w.val w.property) up.2.1 up.2.2
  infer_instance

/-- Actual smoothness into the original ambient manifold, proved locally
on the genuine exterior and local open regions of the literal complement. -/
theorem canonicalLiteralHomeomorph_ambient_smooth :
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (g q.val-handleHeight (indexTwoChart (J.interior.D q) hq))
      (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2
    ContMDiff (𝓡∂ 4) nativeModel ∞ (fun x : incomingLiteralOpen hρ hρr=>
      (canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ x).val.val) := by
  let Dq := (indexTwoChart (J.interior.D q) hq)
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (g q.val-handleHeight Dq)
    (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2
  let T := (g q.val+handleHeight Dq/2)-(g q.val-handleHeight Dq)
  have hi : ContMDiff (𝓡∂ 4) nativeModel ∞ (fun x : incomingLiteralOpen hρ hρr=>x.val.val) :=
    (actualFullLevel_native_inclusion_smooth U g D₀.smooth (g q.val-handleHeight Dq)
      (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2).comp
        (contMDiff_subtype_val (U:=incomingLiteralOpen hρ hρr))
  change ContMDiff (𝓡∂ 4) nativeModel ∞ (fun x : incomingLiteralOpen hρ hρr=>
    (canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ x).val.val)
  intro x
  have hcover : x.val∈incomingUnion (Dq:=Dq) (ρ:=ρ) := by
    rw [incomingUnion_eq_tubeComplement hρ hρr]
    exact x.property
  rcases hcover with hx|hx
  · let A : Opens (incomingLiteralOpen hρ hρr) :=
      ⟨Subtype.val ⁻¹' incomingExterior Dq (ρ:=ρ),
        (isOpen_incomingExterior hρ hρr).preimage continuous_subtype_val⟩
    have hj := hi.comp (contMDiff_subtype_val (U:=A))
    have hs : ContMDiff (𝓡∂ 4) nativeModel ∞ (fun z : A=>Φ.flow z.val.val.val T) :=
      Φ.smooth.comp (contMDiff_const.prodMk hj)
    have heq : (fun z : A=>(canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ z.val).val.val)=
        (fun z : A=>Φ.flow z.val.val.val T) := by
      funext z
      exact canonicalLiteralHomeomorph_apply_exterior D₀ J q hq hρ hρr Φ z.val z.property
    have ha : ContMDiff (𝓡∂ 4) nativeModel ∞
        (fun z : A=>(canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ z.val).val.val) := by
      rw [heq]
      exact hs
    exact (contMDiffAt_subtype_iff (I:=𝓡∂ 4) (I':=nativeModel) (U:=A)
      (f:=fun v : incomingLiteralOpen hρ hρr=>
        (canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ v).val.val) (x:=⟨x,hx⟩)).mp (ha ⟨x,hx⟩)
  · let B : Opens (incomingLiteralOpen hρ hρr) :=
      ⟨Subtype.val ⁻¹' incomingLocal Dq (ρ:=ρ),
        (isOpen_incomingLocal Dq).preimage continuous_subtype_val⟩
    let j : B → incomingActualRegion Dq (ρ/2) := fun z=>⟨z.val.val,z.property.1⟩
    have hj : ContMDiff (𝓡∂ 4) nativeModel ∞ (fun z : B=>(j z).val.val) :=
      hi.comp (contMDiff_subtype_val (U:=B))
    have hs := actualLocalForward_ambient_smooth j hj
    have heq : (fun z : B=>(canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ z.val).val.val)=
        (fun z : B=>(actualMorseComplementHomeomorph Dq (ρ/2) (j z)).val.val) := by
      funext z
      exact canonicalLiteralHomeomorph_apply_local D₀ J q hq hρ hρr Φ z.val z.property
    have hb : ContMDiff (𝓡∂ 4) nativeModel ∞
        (fun z : B=>(canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ z.val).val.val) := by
      rw [heq]
      exact hs
    exact (contMDiffAt_subtype_iff (I:=𝓡∂ 4) (I':=nativeModel) (U:=B)
      (f:=fun v : incomingLiteralOpen hρ hρr=>
        (canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ v).val.val) (x:=⟨x,hx⟩)).mp (hb ⟨x,hx⟩)

/-- Independent inverse smoothness on the actual target open cover. The
upper-level identification changes only its height equality proof. -/
theorem canonicalLiteralHomeomorph_symm_ambient_smooth :
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2)
      (fun w _=>up.1 w.val w.property) up.2.1 up.2.2
    ContMDiff (𝓡∂ 4) nativeModel ∞ (fun y : outgoingLiteralOpen hρ hρr=>
      ((canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ).symm y).val.val) := by
  let Dq := (indexTwoChart (J.interior.D q) hq)
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (g q.val+handleHeight Dq/2)
    (fun w _=>up.1 w.val w.property) up.2.1 up.2.2
  let T := (g q.val+handleHeight Dq/2)-(g q.val-handleHeight Dq)
  have hi : ContMDiff (𝓡∂ 4) nativeModel ∞ (fun y : outgoingLiteralOpen hρ hρr=>y.val.val) :=
    (actualFullLevel_native_inclusion_smooth U g D₀.smooth (g q.val+handleHeight Dq/2)
      (fun w _=>up.1 w.val w.property) up.2.1 up.2.2).comp
        (contMDiff_subtype_val (U:=outgoingLiteralOpen hρ hρr))
  have hlev : Continuous (fun z : outgoingLiteralOpen hρ hρr=>upperLevelToBelt Dq z.val) :=
    (upperLevelToBelt Dq).continuous.comp continuous_subtype_val
  change ContMDiff (𝓡∂ 4) nativeModel ∞ (fun y : outgoingLiteralOpen hρ hρr=>
    ((canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ).symm y).val.val)
  intro y
  have hcover : upperLevelToBelt Dq y.val∈outgoingUnion (Dq:=Dq) (ρ:=ρ) := by
    rw [outgoingUnion_eq_tubeComplement hρ hρr]
    exact y.property
  rcases hcover with hy|hy
  · let A : Opens (outgoingLiteralOpen hρ hρr) :=
      ⟨(fun z : outgoingLiteralOpen hρ hρr=>upperLevelToBelt Dq z.val) ⁻¹'
          outgoingExterior Dq (ρ:=ρ),(isOpen_outgoingExterior hρ hρr).preimage hlev⟩
    have hj := hi.comp (contMDiff_subtype_val (U:=A))
    have hs : ContMDiff (𝓡∂ 4) nativeModel ∞ (fun z : A=>Φ.flow z.val.val.val (-T)) :=
      Φ.smooth.comp (contMDiff_const.prodMk hj)
    have heq : (fun z : A=>((canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ).symm z.val).val.val)=
        (fun z : A=>Φ.flow z.val.val.val (-T)) := by
      funext z
      exact canonicalLiteralHomeomorph_symm_apply_exterior D₀ J q hq hρ hρr Φ z.val z.property
    have ha : ContMDiff (𝓡∂ 4) nativeModel ∞
        (fun z : A=>((canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ).symm z.val).val.val) := by
      rw [heq]
      exact hs
    exact (contMDiffAt_subtype_iff (I:=𝓡∂ 4) (I':=nativeModel) (U:=A)
      (f:=fun v : outgoingLiteralOpen hρ hρr=>
        ((canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ).symm v).val.val) (x:=⟨y,hy⟩)).mp (ha ⟨y,hy⟩)
  · let B : Opens (outgoingLiteralOpen hρ hρr) :=
      ⟨(fun z : outgoingLiteralOpen hρ hρr=>upperLevelToBelt Dq z.val) ⁻¹'
          outgoingLocal Dq (ρ:=ρ),(isOpen_outgoingLocal Dq).preimage hlev⟩
    let j : B → outgoingActualRegion Dq (ρ/2) :=
      fun z=>⟨upperLevelToBelt Dq z.val.val,z.property.1⟩
    have hj : ContMDiff (𝓡∂ 4) nativeModel ∞ (fun z : B=>(j z).val.val) :=
      hi.comp (contMDiff_subtype_val (U:=B))
    have hs := actualLocalBackward_ambient_smooth j hj
    have heq : (fun z : B=>((canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ).symm z.val).val.val)=
        (fun z : B=>((actualMorseComplementHomeomorph Dq (ρ/2)).symm (j z)).val.val) := by
      funext z
      exact canonicalLiteralHomeomorph_symm_apply_local D₀ J q hq hρ hρr Φ z.val z.property
    have hb : ContMDiff (𝓡∂ 4) nativeModel ∞
        (fun z : B=>((canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ).symm z.val).val.val) := by
      rw [heq]
      exact hs
    exact (contMDiffAt_subtype_iff (I:=𝓡∂ 4) (I':=nativeModel) (U:=B)
      (f:=fun v : outgoingLiteralOpen hρ hρr=>
        ((canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ).symm v).val.val) (x:=⟨y,hy⟩)).mp (hb ⟨y,hy⟩)

/-- The actual forward ambient map factors through the canonical upper
full level, then through its inherited OPEN literal complement. -/
theorem canonicalLiteralHomeomorph_smooth :
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (g q.val-handleHeight (indexTwoChart (J.interior.D q) hq))
      (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2)
      (fun w _=>up.1 w.val w.property) up.2.1 up.2.2
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ) := by
  let Dq := (indexTwoChart (J.interior.D q) hq)
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (g q.val-handleHeight Dq)
    (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (g q.val+handleHeight Dq/2)
    (fun w _=>up.1 w.val w.property) up.2.1 up.2.2
  apply (ContMDiff.subtypeVal_comp_iff (outgoingLiteralOpen hρ hρr) _).mp
  apply (actualFullLevel_contMDiff_iff U g D₀.smooth (g q.val+handleHeight Dq/2)
    (fun w _=>up.1 w.val w.property) up.2.1 up.2.2 le_rfl).mpr
  exact canonicalLiteralHomeomorph_ambient_smooth D₀ J q hq hρ hρr Φ lo

theorem canonicalLiteralHomeomorph_symm_smooth :
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (g q.val-handleHeight (indexTwoChart (J.interior.D q) hq))
      (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2)
      (fun w _=>up.1 w.val w.property) up.2.1 up.2.2
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ).symm := by
  let Dq := (indexTwoChart (J.interior.D q) hq)
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (g q.val-handleHeight Dq)
    (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (g q.val+handleHeight Dq/2)
    (fun w _=>up.1 w.val w.property) up.2.1 up.2.2
  apply (ContMDiff.subtypeVal_comp_iff (incomingLiteralOpen hρ hρr) _).mp
  apply (actualFullLevel_contMDiff_iff U g D₀.smooth (g q.val-handleHeight Dq)
    (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2 le_rfl).mpr
  exact canonicalLiteralHomeomorph_symm_ambient_smooth D₀ J q hq hρ hρr Φ up

/-- Canonical C-infinity critical surgery-complement diffeomorphism.
Its equivalence and actual inverse are exactly the existing literal map. -/
def canonicalLiteralDiffeomorph :
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (g q.val-handleHeight (indexTwoChart (J.interior.D q) hq))
      (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2)
      (fun w _=>up.1 w.val w.property) up.2.1 up.2.2
    incomingLiteralOpen hρ hρr ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ outgoingLiteralOpen hρ hρr := by
  let Dq := (indexTwoChart (J.interior.D q) hq)
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (g q.val-handleHeight Dq)
    (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2
  let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (g q.val+handleHeight Dq/2)
    (fun w _=>up.1 w.val w.property) up.2.1 up.2.2
  exact { (canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ).toEquiv with
    contMDiff_toFun := canonicalLiteralHomeomorph_smooth D₀ J q hq hρ hρr Φ lo up
    contMDiff_invFun := canonicalLiteralHomeomorph_symm_smooth D₀ J q hq hρ hρr Φ lo up }

@[simp] theorem canonicalLiteralDiffeomorph_toEquiv :
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (g q.val-handleHeight (indexTwoChart (J.interior.D q) hq))
      (fun w _=>lo.1 w.val w.property) lo.2.1 lo.2.2
    let _ := actualFullLevelSmoothChartedSpace U g D₀.smooth (g q.val+handleHeight (indexTwoChart (J.interior.D q) hq)/2)
      (fun w _=>up.1 w.val w.property) up.2.1 up.2.2
    (canonicalLiteralDiffeomorph D₀ J q hq hρ hρr Φ lo up).toEquiv=
      (canonicalLiteralHomeomorph D₀ J q hq hρ hρr Φ).toEquiv := rfl

end Poincare4D.ActualSmoothLiteralCriticalComplement
