import ProtectedRoundWholeCutTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualProtectedRoundMarkedWholeCut
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualSameGProtectedAmbientCollar
open ActualSameGNormalDiskRounding ActualSameGInverseNormalDiskControl
open ActualUnitCapWholeOuterMark ActualOriginalFiniteSourceFootNormalization
open ActualRealizedPlumbingCut ActualWholeFiniteCutComparison ActualPlumbingCutPresentation
open ActualProtectedMarkedWholeCut ActualSameGMarkedRadialGauge ActualContinuousNormalDiskRounding

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}
  {Dov : SameGMarkedOverlap cap g C P G c β a S R U}

theorem combined_joint_forward (B : ProtectedAmbientCollar Dov) (W : SameGMarkedRadialGauge Dov) :
    Continuous (fun p : ℝ × X => combinedAmbient B W p.1 p.2) :=
  W.joint_forward.comp (continuous_fst.prodMk B.joint_forward.continuous)

theorem combined_joint_inverse (B : ProtectedAmbientCollar Dov) (W : SameGMarkedRadialGauge Dov) :
    Continuous (fun p : ℝ × X => (combinedAmbient B W p.1).symm p.2) :=
  B.joint_inverse.continuous.comp (continuous_fst.prodMk W.joint_inverse)

theorem gauge_maps_U (W : SameGMarkedRadialGauge Dov) (t : ℝ) : MapsTo (W.J t) U U :=
  ActualCompactChartAmbientExtension.coordinate_preserves_carrier
    (W.J t).injective W.support_in_U (fun _ hx => (W.outside_support t).1 hx)

theorem combined_outside (B : ProtectedAmbientCollar Dov) (W : SameGMarkedRadialGauge Dov)
    (t : ℝ) (x : X) (hx : x∉B.support∪W.support) :
    combinedAmbient B W t x=x ∧ (combinedAmbient B W t).symm x=x := by
  have hb : x∉B.support := fun h => hx (Or.inl h)
  have hw : x∉W.support := fun h => hx (Or.inr h)
  have hbf : B.H t x=x := (B.outside_support t).1 hb
  have hbi : (B.H t).symm x=x := (B.outside_support t).2 hb
  have hwf : W.J t x=x := (W.outside_support t).1 hw
  have hwi : (W.J t).symm x=x := (W.outside_support t).2 hw
  change W.J t (B.H t x)=x ∧ (B.H t).symm ((W.J t).symm x)=x
  rw [hbf,hwf,hwi,hbi]
  exact ⟨rfl,rfl⟩

theorem combined_cap_fixed (B : ProtectedAmbientCollar Dov) (W : SameGMarkedRadialGauge Dov)
    (t : ℝ) (x : ℂ) (hx : x∈disk) :
    combinedAmbient B W t (cap x)=cap x ∧ (combinedAmbient B W t).symm (cap x)=cap x := by
  change W.J t (B.H t (cap x))=cap x ∧ (B.H t).symm ((W.J t).symm (cap x))=cap x
  rw [B.fixed_cap t x hx,W.fixed_cap t x hx,W.inverse_fixed_cap t x hx,B.inverse_fixed_cap t x hx]
  exact ⟨rfl,rfl⟩

theorem combined_g_fixed (B : ProtectedAmbientCollar Dov) (W : SameGMarkedRadialGauge Dov)
    (t : ℝ) (y : ℂ) (hy : y∈C) :
    combinedAmbient B W t (g y)=g y ∧ (combinedAmbient B W t).symm (g y)=g y := by
  change W.J t (B.H t (g y))=g y ∧ (B.H t).symm ((W.J t).symm (g y))=g y
  rw [B.fixed_g t y hy,W.fixed_g t y hy,W.inverse_fixed_g t y hy,B.inverse_fixed_g t y hy]
  exact ⟨rfl,rfl⟩

theorem combined_initial (B : ProtectedAmbientCollar Dov) (W : SameGMarkedRadialGauge Dov)
    (x : X) : combinedAmbient B W 0 x=x := by
  change W.J 0 (B.H 0 x)=x
  rw [B.initial,W.initial]
  rfl

/-- Explicit normal-zero branch; no inverse-normal direction is selected at zero. -/
theorem normal_inverse_radial (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (theta : Circle) (w : ℂ) :
    (‖circleNormalBlock Dov theta ((circleNormalBlock Dov theta).inverse w)‖ /
      ‖(circleNormalBlock Dov theta).inverse w‖) • (circleNormalBlock Dov theta).inverse w=
      radialRound (circleNormalBlock Dov theta).inverse w := by
  by_cases hw : w=0
  · subst w
    simp [radialRound]
  · rw [actual_normal_left_inverse Dov theta w]
    rfl

/-- The true inverse of the PURE rounding disk family at ANY actual radius.
No old tube-radius parameter homeomorphism is reused. -/
def inverseRoundParameter
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (Q : ContinuousNormalDiskRounding (circleNormalBlock Dov)) (r : ℝ) (hr : 0<r) :
    Circle × closedBall (0:ℂ) r ≃ₜ Circle × closedBall (0:ℂ) r where
  toEquiv := Equiv.prodCongrRight (fun theta => (Q.disk r hr theta).symm.toEquiv)
  continuous_toFun := continuous_fst.prodMk (Q.disk_joint_inverse r hr)
  continuous_invFun := continuous_fst.prodMk (Q.disk_joint_forward r hr)

theorem inverseRoundParameter_fst
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (Q : ContinuousNormalDiskRounding (circleNormalBlock Dov)) (r : ℝ) (hr : 0<r)
    (p : Circle × closedBall (0:ℂ) r) : (inverseRoundParameter Dov Q r hr p).1=p.1 := rfl

theorem inverseRoundParameter_snd
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (Q : ContinuousNormalDiskRounding (circleNormalBlock Dov)) (r : ℝ) (hr : 0<r)
    (p : Circle × closedBall (0:ℂ) r) :
    ((inverseRoundParameter Dov Q r hr p).2:ℂ)=
      radialRound (circleNormalBlock Dov p.1).inverse p.2.val := by
  exact Q.disk_symm_apply r hr p.1 p.2

theorem range_of_parameter_homeomorph {Y Z : Type} [TopologicalSpace Y]
    (E : Y ≃ₜ Y) (F G : Y → Z) (h : ∀ p,F p=G (E p)) : range F=range G := by
  apply Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    exact ⟨E p,(h p).symm⟩
  · rintro _ ⟨p,rfl⟩
    obtain ⟨q,hq⟩ := E.surjective p
    exact ⟨q,(h q).trans (congrArg G hq)⟩

end Poincare4D.ActualProtectedRoundMarkedWholeCut
#print axioms Poincare4D.ActualProtectedRoundMarkedWholeCut.normal_inverse_radial
#print axioms Poincare4D.ActualProtectedRoundMarkedWholeCut.inverseRoundParameter
