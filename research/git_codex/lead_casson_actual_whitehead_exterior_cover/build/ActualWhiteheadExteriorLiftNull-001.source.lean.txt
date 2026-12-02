import ActualWhiteheadExteriorCoverDomain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Set Metric Real Topology unitInterval
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualDesignOpenCharts (toPair)

private theorem exteriorLiftBound {b : Bool} (x : prototypeLiftedExterior b) :
    x.val.2 ∈ closedBall (0 : ℂ) 2 := by
  obtain ⟨y,hy⟩ := liftedExterior_projects b x
  have he := congrArg (fun z : PrototypeAmbient => z.2) hy
  change (y.val.2 : ℂ) = x.val.2 at he
  exact he ▸ y.val.2.property

private def exteriorLiftParameter {b : Bool} (x : prototypeLiftedExterior b) : Parameters :=
  ((x.val.1 : Real.Angle), ⟨x.val.2,exteriorLiftBound x⟩)

theorem toPair_exteriorLiftParameter {b : Bool} (x : prototypeLiftedExterior b) :
    toPair (exteriorLiftParameter x) = projectLift x.val := rfl

/-- Restriction of the literal angular covering projection to the full
original exterior, including both marked boundary tori. -/
def exteriorProjection (b : Bool) : C(prototypeLiftedExterior b,prototypeExterior b) := by
  refine ⟨fun x => ⟨exteriorLiftParameter x,?_⟩,?_⟩
  · obtain ⟨y,hy⟩ := liftedExterior_projects b x
    have he : y.val = exteriorLiftParameter x := injective_toPair_parameter hy
    exact he ▸ y.property
  · have h : Continuous (exteriorLiftParameter (b := b)) :=
      (Real.Angle.continuous_coe.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    exact h.subtype_mk _

theorem exteriorProjection_read (b : Bool) (x : prototypeLiftedExterior b) :
    toPair (exteriorProjection b x).val = projectLift x.val := rfl

theorem liftedTubePoint_of_exterior (b : Bool) (x : Parameters)
    (hx : signedTubeParam₀ b x ∈ prototypeExterior b) :
    continuousLiftedTube b x ∈ prototypeLiftedExterior b :=
  ⟨signedTubeParam₀ b x,hx,(continuousLiftedTube_project b x).symm⟩

private def lowerHomotopyAngle {b : Bool} {y : prototypeExterior b} {γ : Path y y}
    (H : γ.Homotopy (.refl y)) : C(I × I,Real.Angle) :=
  ⟨fun p => (H p).val.1,(continuous_fst.comp continuous_subtype_val).comp H.continuous⟩

private def liftPathAngle {b : Bool} {x : prototypeLiftedExterior b} (γ : Path x x) : C(I,ℝ) :=
  ⟨fun t => (γ t).val.1,(continuous_fst.comp continuous_subtype_val).comp γ.continuous⟩

private theorem liftStart {b : Bool} {x : prototypeLiftedExterior b} (γ : Path x x)
    (H : (γ.map (exteriorProjection b).continuous).Homotopy (.refl (exteriorProjection b x)))
    (t : I) : lowerHomotopyAngle H (0,t) = (liftPathAngle γ t : Real.Angle) := by
  change (H (0,t)).val.1 = ((γ t).val.1 : Real.Angle)
  rw [H.apply_zero]
  rfl

/-- A genuine based null-homotopy in the signed prototype exterior lifts
through the angular cover, starting at the prescribed lifted loop. Every
time slice stays in the full lifted exterior. No change of deck sheet or
deletion of an inner boundary point is allowed. -/
theorem lift_exterior_null_homotopy {b : Bool} {x : prototypeLiftedExterior b}
    (γ : Path x x)
    (H : (γ.map (exteriorProjection b).continuous).Homotopy (.refl (exteriorProjection b x))) :
    ∃ L : γ.Homotopy (.refl x), ∀ p, exteriorProjection b (L p) = H p := by
  let A := whiteheadAngleCover.liftHomotopy (lowerHomotopyAngle H) (liftPathAngle γ) (liftStart γ H)
  have hA (p : I × I) : (A p : Real.Angle) = (H p).val.1 :=
    congrFun (whiteheadAngleCover.liftHomotopy_lifts (lowerHomotopyAngle H) (liftPathAngle γ)
      (liftStart γ H)) p
  let F : I × I → ℝ × ℂ := fun p => (A p, (H p).val.2.val)
  have hF (p : I × I) : projectLift (F p) = toPair (H p).val :=
    Prod.ext (hA p) rfl
  let G : C(I × I,prototypeLiftedExterior b) :=
    ⟨fun p => ⟨F p,⟨(H p).val,(H p).property,(hF p).symm⟩⟩,
      (A.continuous.prodMk ((continuous_subtype_val.comp (continuous_snd.comp
        continuous_subtype_val)).comp H.continuous)).subtype_mk _⟩
  have hG (p : I × I) : exteriorProjection b (G p) = H p := by
    apply Subtype.ext
    apply injective_toPair_parameter
    exact hF p
  have hinit (t : I) : G (0,t) = γ t := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact whiteheadAngleCover.liftHomotopy_zero (lowerHomotopyAngle H) (liftPathAngle γ)
        (liftStart γ H) t
    · change (H (0,t)).val.2.val = (γ t).val.2
      rw [H.apply_zero]
      rfl
  have hfixed (t : I) (ht : t ∈ ({0,1} : Set I)) (s : I) : G (s,t) = γ t := by
    have hline : Continuous (fun a : I => A (a,t)) :=
      A.continuous.comp (continuous_id.prodMk continuous_const)
    have hconst (a a' : I) : (A (a,t) : Real.Angle) = (A (a',t) : Real.Angle) := by
      rw [hA,hA,H.eq_fst a ht,H.eq_fst a' ht]
    have he := whiteheadAngleCover.const_of_comp hline hconst s 0
    rw [← hinit t]
    apply Subtype.ext
    refine Prod.ext he ?_
    change (H (s,t)).val.2.val = (H (0,t)).val.2.val
    rw [H.eq_fst s ht,H.eq_fst 0 ht]
  have hend (t : I) : G (1,t) = x := by
    have hline : Continuous (fun a : I => A (1,a)) :=
      A.continuous.comp (continuous_const.prodMk continuous_id)
    have hconst (a a' : I) : (A (1,a) : Real.Angle) = (A (1,a') : Real.Angle) := by
      rw [hA,hA,H.apply_one,H.apply_one]
      rfl
    have he := whiteheadAngleCover.const_of_comp hline hconst t 0
    have h0 : G (1,0) = x := (hfixed 0 (by simp) 1).trans γ.source
    rw [← h0]
    apply Subtype.ext
    refine Prod.ext he ?_
    change (H (1,t)).val.2.val = (H (1,0)).val.2.val
    rw [H.apply_one,H.apply_one]
    rfl
  refine ⟨{ toContinuousMap := G
            map_zero_left := hinit
            map_one_left := hend
            prop' := fun s t ht => hfixed t ht s },hG⟩

end Poincare4D.ActualDesignDatum
