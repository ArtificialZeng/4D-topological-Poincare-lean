import ActualWhiteheadExteriorCoverDomain
import ActualUnaryShellDeformationBasic
import ActualWhiteheadOuterGroup

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Set Function Metric Topology
open scoped unitInterval
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualBoundaryPsi (continuous_signedTubeParam₀ injective_signedTubeParam₀)
open ActualFrontier (ShellDeformation)

def signedPrototypeCore (b : Bool) : Set Parameters :=
  range fun u : Real.Angle => signedTubeParam₀ b (zeroTubeParam u)

abbrev SignedPrototypeCoreComplement (b : Bool) :=
  ↥((signedPrototypeCore b)ᶜ)

theorem prototypeExterior_subset_signedCoreComplement (b : Bool) :
    prototypeExterior b ⊆ (signedPrototypeCore b)ᶜ := by
  intro x hx h
  obtain ⟨u, rfl⟩ := h
  exact hx (signedCore_mem_interior b u)

private def tubeCoordinates (b : Bool) : Parameters ≃ₜ range (signedTubeParam₀ b) :=
  ((continuous_signedTubeParam₀ b).subtype_mk (fun x => mem_range_self x)).homeoOfEquivCompactToT2
    (f := Equiv.ofInjective _ (injective_signedTubeParam₀ b))

private def TubePart (b : Bool) : Set (SignedPrototypeCoreComplement b) :=
  Subtype.val ⁻¹' range (signedTubeParam₀ b)

private def readTube {b : Bool} (x : TubePart b) : Parameters :=
  (tubeCoordinates b).symm ⟨x.val.val,x.property⟩

private theorem readTube_read {b : Bool} (x : TubePart b) :
    signedTubeParam₀ b (readTube x) = x.val.val :=
  congrArg Subtype.val ((tubeCoordinates b).apply_symm_apply _)

private theorem readTube_continuous {b : Bool} : Continuous (@readTube b) :=
  (tubeCoordinates b).symm.continuous.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

private theorem readTube_ne_zero {b : Bool} (x : TubePart b) :
    ((readTube x).2 : ℂ) ≠ 0 := by
  intro h
  have he : readTube x = zeroTubeParam (readTube x).1 := Prod.ext rfl (Subtype.ext h)
  apply x.val.property
  exact ⟨(readTube x).1, (congrArg (signedTubeParam₀ b) he).symm.trans (readTube_read x)⟩

private def radialOut (t : unitInterval) (z : ℂ) : ℂ :=
  ((1 - (t : ℝ)) + (t : ℝ) * (2 / ‖z‖)) • z

private theorem radialOut_norm (t : unitInterval) {z : ℂ} (hz : z ≠ 0) :
    ‖radialOut t z‖ = (1 - (t : ℝ)) * ‖z‖ + (t : ℝ) * 2 := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hc : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) * (2 / ‖z‖) :=
    add_nonneg (sub_nonneg.mpr t.property.2) (mul_nonneg t.property.1 (by positivity))
  rw [radialOut, norm_smul, Real.norm_of_nonneg hc, add_mul, mul_assoc, div_mul_cancel₀ _ hp.ne']

private theorem radialOut_le (t : unitInterval) {z : ℂ} (hz : z ≠ 0) (hR : ‖z‖ ≤ 2) :
    ‖radialOut t z‖ ≤ 2 := by
  rw [radialOut_norm t hz]
  have h := mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr t.property.2)
  linarith

private theorem radialOut_ne_zero (t : unitInterval) {z : ℂ} (hz : z ≠ 0) (hR : ‖z‖ ≤ 2) :
    radialOut t z ≠ 0 := by
  apply norm_pos_iff.mp
  rw [radialOut_norm t hz]
  have h := mul_le_mul_of_nonneg_left hR t.property.1
  linarith [norm_pos_iff.mpr hz]

private theorem radialOut_zero (z : ℂ) : radialOut 0 z = z := by
  unfold radialOut
  rw [show ((0 : unitInterval) : ℝ) = 0 from rfl]
  simp

private theorem radialOut_one {z : ℂ} (hz : z ≠ 0) : ‖radialOut 1 z‖ = 2 := by
  rw [radialOut_norm 1 hz, show ((1 : unitInterval) : ℝ) = 1 from rfl]
  simp

private theorem radialOut_fixed (t : unitInterval) {z : ℂ} (hz : ‖z‖ = 2) :
    radialOut t z = z := by
  have hc : (1 - (t : ℝ)) + (t : ℝ) * (2 / ‖z‖) = 1 := by rw [hz]; ring
  rw [radialOut, hc, one_smul]

private def tubeMove {b : Bool} (q : unitInterval × TubePart b) : Parameters :=
  let x := readTube q.2
  (x.1, ⟨radialOut q.1 x.2.val,
    mem_closedBall_zero_iff.mpr (radialOut_le q.1 (readTube_ne_zero q.2)
      (mem_closedBall_zero_iff.mp x.2.property))⟩)

private theorem tubeMove_continuous {b : Bool} : Continuous (@tubeMove b) := by
  let z : unitInterval × TubePart b → ℂ := fun q => (readTube q.2).2.val
  let t : unitInterval × TubePart b → ℝ := fun q => q.1.val
  have hz : Continuous z :=
    continuous_subtype_val.comp (continuous_snd.comp (readTube_continuous.comp continuous_snd))
  have ht : Continuous t := continuous_subtype_val.comp continuous_fst
  have h : Continuous (fun q => ((1 - t q) + t q * (2 / ‖z q‖)) • z q) :=
    ((continuous_const.sub ht).add
      (ht.mul (continuous_const.div hz.norm (fun q => norm_ne_zero_iff.mpr (readTube_ne_zero q.2))))).smul hz
  exact (continuous_fst.comp (readTube_continuous.comp continuous_snd)).prodMk (h.subtype_mk _)

private def tubeCoreMotion {b : Bool} (q : unitInterval × TubePart b) :
    SignedPrototypeCoreComplement b :=
  ⟨signedTubeParam₀ b (tubeMove q), by
    rintro ⟨u,h⟩
    have he := injective_signedTubeParam₀ b h
    have hm := congrArg (fun p : Parameters => p.2.val) he
    have hn := radialOut_ne_zero q.1 (readTube_ne_zero q.2)
      (mem_closedBall_zero_iff.mp (readTube q.2).2.property)
    exact hn hm.symm⟩

private theorem tubeCoreMotion_continuous {b : Bool} : Continuous (@tubeCoreMotion b) :=
  ((continuous_signedTubeParam₀ b).comp tubeMove_continuous).subtype_mk _

private theorem tubeCoreMotion_fixed {b : Bool} (t : unitInterval) (x : TubePart b)
    (hx : x.val.val ∈ prototypeExterior b) : tubeCoreMotion (t,x) = x.val := by
  have hlt : ¬ ‖(readTube x).2.val‖ < 2 := by
    intro h
    apply hx
    simpa only [readTube_read] using signedTube_strict_mem_interior b (readTube x) h
  have hR := le_antisymm (mem_closedBall_zero_iff.mp (readTube x).2.property) (le_of_not_gt hlt)
  have he : tubeMove (t,x) = readTube x :=
    Prod.ext rfl (Subtype.ext (radialOut_fixed t hR))
  exact Subtype.ext ((congrArg (signedTubeParam₀ b) he).trans (readTube_read x))

private def coreMotion (b : Bool) (q : unitInterval × SignedPrototypeCoreComplement b) :
    SignedPrototypeCoreComplement b := by
  classical
  exact if h : q.2 ∈ TubePart b then tubeCoreMotion (q.1,⟨q.2,h⟩) else q.2

private theorem coreMotion_fixed (b : Bool) (t : unitInterval) (x : SignedPrototypeCoreComplement b)
    (hx : x.val ∈ prototypeExterior b) : coreMotion b (t,x) = x := by
  unfold coreMotion
  split
  · rename_i h
    exact tubeCoreMotion_fixed t ⟨x,h⟩ hx
  · rfl

private theorem coreMotion_continuous (b : Bool) : Continuous (coreMotion b) := by
  let Z := unitInterval × SignedPrototypeCoreComplement b
  let A : Set Z := {q | q.2.val ∈ prototypeExterior b}
  let B : Set Z := Prod.snd ⁻¹' TubePart b
  have hq : Continuous (fun q : Z => q.2.val) := continuous_subtype_val.comp continuous_snd
  have hA : IsClosed A := isOpen_interior.isClosed_compl.preimage hq
  have hB : IsClosed B := (isCompact_range (continuous_signedTubeParam₀ b)).isClosed.preimage hq
  have ha : ContinuousOn (coreMotion b) A :=
    continuous_snd.continuousOn.congr (fun q h => coreMotion_fixed b q.1 q.2 h)
  have hb : ContinuousOn (coreMotion b) B := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f : B → unitInterval × TubePart b := fun q => (q.val.1,⟨q.val.2,q.property⟩)
    have hf : Continuous f := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    apply ((@tubeCoreMotion_continuous b).comp hf).congr
    intro q
    have h : q.val.2 ∈ TubePart b := q.property
    simp only [Set.domRestrict_apply, coreMotion, dite_eq_left h]
    rfl
  apply continuousOn_univ.mp ((ha.union_of_isClosed hb hA hB).mono ?_)
  intro q _
  by_cases h : q ∈ B
  · exact Or.inr h
  · change q.2.val ∉ range (signedTubeParam₀ b) at h
    exact Or.inl (fun hi => h (interior_subset hi))

private theorem coreMotion_zero (b : Bool) (x : SignedPrototypeCoreComplement b) :
    coreMotion b (0,x) = x := by
  unfold coreMotion
  split
  · rename_i h
    let y : TubePart b := ⟨x,h⟩
    have he : tubeMove (0,y) = readTube y := Prod.ext rfl (Subtype.ext (radialOut_zero _))
    exact Subtype.ext ((congrArg (signedTubeParam₀ b) he).trans (readTube_read y))
  · rfl

private theorem coreMotion_one_mem (b : Bool) (x : SignedPrototypeCoreComplement b) :
    (coreMotion b (1,x)).val ∈ prototypeExterior b := by
  unfold coreMotion
  split
  · rename_i h
    let y : TubePart b := ⟨x,h⟩
    exact signedTube_mark_mem_exterior _ _ (radialOut_one (readTube_ne_zero y))
  · rename_i h
    change x.val ∉ range (signedTubeParam₀ b) at h
    exact fun hi => h (interior_subset hi)

/-- The literal deleted-core complement strongly deforms onto the original
closed exterior, keeping the entire exterior pointwise fixed. -/
def signedCoreExteriorDeformation (b : Bool) :
    ShellDeformation (SignedPrototypeCoreComplement b) (prototypeExterior b) where
  inclusion := ContinuousMap.inclusion (prototypeExterior_subset_signedCoreComplement b)
  retract := ⟨fun x => ⟨(coreMotion b (1,x)).val,coreMotion_one_mem b x⟩,
    (continuous_subtype_val.comp ((coreMotion_continuous b).comp
      (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  motion := ⟨coreMotion b,coreMotion_continuous b⟩
  zero := coreMotion_zero b
  one _ := rfl
  retract_inclusion x := by
    apply Subtype.ext
    exact congrArg (fun y : SignedPrototypeCoreComplement b => y.val)
      (coreMotion_fixed b 1 ⟨x.val,prototypeExterior_subset_signedCoreComplement b x.property⟩ x.property)

theorem signedCoreExteriorDeformation_pointwise_fixed (b : Bool)
    (t : unitInterval) (x : prototypeExterior b) :
    (signedCoreExteriorDeformation b).motion (t,(signedCoreExteriorDeformation b).inclusion x) =
      (signedCoreExteriorDeformation b).inclusion x :=
  coreMotion_fixed b t _ x.property

/-- The original marked outer map agrees pointwise with the induced map into
the actual deleted-core complement. -/
def signedCoreComplementOuterMark (b : Bool) :
    C(Real.Angle × Real.Angle, SignedPrototypeCoreComplement b) :=
  (signedCoreExteriorDeformation b).inclusion.comp (actualOuterBoundary b)

def signedCoreComplementMeridian (b : Bool) :
    FundamentalGroup (SignedPrototypeCoreComplement b)
      (signedCoreComplementOuterMark b innerPeripheralPhaseBase) :=
  FundamentalGroup.map (signedCoreComplementOuterMark b) innerPeripheralPhaseBase innerMeridianClass

/-- The two meridian-power tests use the same physical outer loop. This
allows a core-complement computation to supply the exterior group. -/
theorem actualOuterMeridian_zpow_eq_one_iff_coreComplement (b : Bool) (k : ℤ) :
    actualOuterMeridian b ^ k = 1 ↔ signedCoreComplementMeridian b ^ k = 1 := by
  let D := signedCoreExteriorDeformation b
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv D.homotopyEquiv.symm
  let j := FundamentalGroup.map D.inclusion (actualOuterBase b)
  have hinj : Function.Injective j := by
    intro g h hgh
    apply CategoryTheory.End.ext
    exact E.fullyFaithfulFunctor.map_injective
      (congrArg (fun z : FundamentalGroup (SignedPrototypeCoreComplement b)
        (D.inclusion (actualOuterBase b)) => z.asHom) hgh)
  have he : signedCoreComplementMeridian b = j (actualOuterMeridian b) := by
    unfold signedCoreComplementMeridian signedCoreComplementOuterMark
    exact fundamentalGroup_map_comp_apply _ _ _ _
  have hp : signedCoreComplementMeridian b ^ k = j (actualOuterMeridian b ^ k) := by
    rw [he, map_zpow]
  constructor
  · intro h
    rw [hp, h, map_one]
  · intro h
    apply hinj
    rw [← hp, h, map_one]

end Poincare4D.ActualDesignDatum
