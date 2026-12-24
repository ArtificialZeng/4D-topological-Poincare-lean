import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_RouteB4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual outlet-coordinate rotation law. A rotation of the child's
normal coordinates is distinct from a rotation of the parent's normal
coordinates: the child's inward radial line is a parent normal line.
The following lemmas keep those two operations separate. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff

/-- The actual domain rotation of an outlet fixes its entire zero slice
and has an exact block differential on the attaching circle. -/
theorem swarm_outlet_rotateNormal_differential
    (a : unitCircle → unitCircle) (ha : ∀ u, SmoothAt a u)
    (u : unitCircle) :
    differential (rotateNormal a) (circleInPlane u) = normalRotation (a u) := by
  let z := circleInPlane u
  let A : complexTwoSpace → ℂ := fun p => (a (radialDirection p.1)).val
  have hsm : SmoothAt A z := by
    have hn : z.1 ≠ 0 := unitSphere.ne u
    unfold A
    fun_prop (disch := assumption)
  have hA := hsm.contDiffAt.differentiableAt (by simp)
  have hsnd : HasFDerivAt (fun p : complexTwoSpace => p.2)
      (ContinuousLinearMap.snd ℝ ℂ ℂ) z := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt
  have hprod := hA.hasFDerivAt.mul hsnd
  have hfst : HasFDerivAt (fun p : complexTwoSpace => p.1)
      (ContinuousLinearMap.fst ℝ ℂ ℂ) z := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt
  rw [differential_eq_fderiv]
  have he : rotateNormal a = fun p => (p.1, A p * p.2) := rfl
  change fderiv ℝ (rotateNormal a) z = _
  rw [he]
  change fderiv ℝ (fun p => (p.1, (A * fun q : complexTwoSpace => q.2) p)) z = _
  rw [(hfst.prodMk hprod).fderiv]
  apply ContinuousLinearMap.ext
  intro p
  apply Prod.ext
  · rfl
  · change (A z * p.2 + z.2 * (fderiv ℝ A z) p) = (a u).val * p.2
    simp [A, z, circleInPlane, radialDirection_at]

/-- Postcomposing a chart by a genuine child-domain normal rotation
changes the full frame by the rank-two normal block and fixes its disk
core. In particular no identification of parent and child normals is
needed for this formula. -/
theorem swarm_outlet_child_rotation
    (g : ambientSelfMap) (hg : ∀ u, LocalDiffeoAt g (circleInPlane u))
    (a : unitCircle → unitCircle) (ha : ∀ u, SmoothAt a u) :
    (∀ x : ℂ, (g ∘ rotateNormal a) (x, 0) = g (x, 0)) ∧
    ∀ u, differential (g ∘ rotateNormal a) (circleInPlane u) =
      differential g (circleInPlane u) ∘L normalRotation (a u) := by
  refine ⟨fun x => congrArg g (rotateNormal_base a x), ?_⟩
  intro u
  have he : rotateNormal a (circleInPlane u) = circleInPlane u :=
    rotateNormal_base a u.val
  rw [differential_comp (localDiffeoAt_rotateNormal ha (unitSphere.ne u)).smoothAt
    (he.symm ▸ (hg u).smoothAt), he, swarm_outlet_rotateNormal_differential a ha]

/-- Correct the full four-frame loop of any smooth regular outlet collar
by an actual rotation in its own domain normal coordinates. The correction
can be confined to an arbitrary nonempty open arc of the outlet circle.
This does not assert that the corrected framing still agrees with a
previously prescribed full attaching germ. -/
theorem swarm_outlet_child_nullFrame
    (g : ambientSelfMap) (hg : ∀ u, LocalDiffeoAt g (circleInPlane u))
    {U : Set unitCircle} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ a : unitCircle → unitCircle,
      (∀ u, SmoothAt a u) ∧
      a =ᶠ[𝓝ˢ Uᶜ] (fun _ => 1) ∧
      (∀ x : ℂ, (g ∘ rotateNormal a) (x, 0) = g (x, 0)) ∧
      (∀ u, LocalDiffeoAt (g ∘ rotateNormal a) (circleInPlane u)) ∧
      HasNullFrameLoop (g ∘ rotateNormal a) := by
  let B : unitCircle → complexTwoSpace →L[ℝ] complexTwoSpace :=
    differential g ∘ circleInPlane
  have hB : Continuous B := continuous_iff_continuousAt.mpr fun u =>
    ((hg u).smoothAt.differential_smooth.continuousAt.comp continuous_circleInPlane.continuousAt)
  have hBi : ∀ u, (B u).IsInvertible := fun u =>
    iso_inj (InjectiveDifferential.iff_injective_of_vectorSource.mp (hg u).injectiveDifferential)
  obtain ⟨a, ha, hsupp, hn⟩ :=
    nullhomotopic_conjugated_rotation hU hne hB
      (continuous_const : Continuous (fun _ : unitCircle => (1 : complexTwoSpace →L[ℝ] complexTwoSpace)))
      hBi (fun _ => iso_one _)
  refine ⟨a, ha, hsupp, (swarm_outlet_child_rotation g hg a ha).1, ?_, ?_⟩
  · intro u
    exact (localDiffeoAt_rotateNormal ha (unitSphere.ne u)).join
      ((rotateNormal_base a u.val).symm ▸ hg u)
  · unfold HasNullFrameLoop
    convert hn using 1
    funext u
    rw [Function.comp_apply, (swarm_outlet_child_rotation g hg a ha).2]
    apply ContinuousLinearMap.ext
    intro v
    rfl

/-- The standard outlet chart already contains the child-domain twist
as a right composition. This formula is the actual coordinate transition
for every handle site, including its free second outlet. -/
theorem swarm_outlet_chart_twist_exact
    (C : HandleSites) (p : ScaledDisk) (r : TorusFactor)
    (a : unitCircle → unitCircle) :
    C.outletChart p r a = C.outletChart p r 1 ∘ rotateNormal a := by
  funext z
  simp [HandleSites.outletChart]

/-- In the actual outlet coordinates, the parent's normal coordinate
of a child zero-slice point is the real signed inward distance. -/
theorem swarm_outlet_parent_normal_on_child_core
    (C : HandleSites) (p : ScaledDisk) (r : TorusFactor)
    (a : unitCircle → unitCircle) (x : ℂ) :
    (C.outletChart p r a (x, 0)).2 =
      (r.signedDistance (1 - ‖x‖) : ℂ) := by
  rw [C.outletChart_base]

/-- A parent-normal half-turn, even though it fixes the entire parent
zero section, does not fix the child zero slice. This is a literal
calculation in the OAI outlet coordinates, not an ambient spin argument.
Consequently the parent gauge cannot be substituted for the child-normal
block rotation while holding the child's collar core germ fixed. -/
theorem swarm_outlet_parent_halfturn_changes_child_core
    (C : HandleSites) (p : ScaledDisk) (r : TorusFactor)
    (a : unitCircle → unitCircle) {x : ℂ} (hx : ‖x‖ ≠ 1) :
    changeNormalFrame (id : C.ambientSurface × ℂ → C.ambientSurface × ℂ)
        (fun _ => (-1 : ℂ →L[ℝ] ℂ)) (C.outletChart p r a (x, 0)) ≠
      C.outletChart p r a (x, 0) := by
  intro h
  have he := congrArg Prod.snd h
  change -(C.outletChart p r a (x, 0)).2 = (C.outletChart p r a (x, 0)).2 at he
  rw [swarm_outlet_parent_normal_on_child_core] at he
  have hreal := congrArg Complex.re he
  simp only [Complex.neg_re, Complex.ofReal_re] at hreal
  have hz : r.signedDistance (1 - ‖x‖) = 0 := by linarith
  have hz' := r.injective_signedDistance (hz.trans (r.signedDistance_zero).symm)
  exact hx (by linarith)

/-- On a genuine child disk collar ray, the parent gauge fixes the
point exactly when its value on the parent generator is the identity.
In particular a nontrivial generator correction cannot leave the fixed
child collar core germ untouched. -/
theorem swarm_outlet_parentGauge_ray_iff
    (C : HandleSites) (p : ScaledDisk) (r : TorusFactor)
    (a : unitCircle → unitCircle) (h : C.ambientSurface → unitCircle)
    (u : unitCircle) {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    changeNormalFrame (id : C.ambientSurface × ℂ → C.ambientSurface × ℂ)
        (planeRotation ∘ h) (C.outletChart p r a (t • u.val, 0)) =
      C.outletChart p r a (t • u.val, 0) ↔ h (C.generatingCircle p r u) = 1 := by
  have hn : ‖t • u.val‖ = t := by rw [norm_smul, unitSphere.unit, Real.norm_of_nonneg ht.le, mul_one]
  rw [C.outletChart_base, radialDirection_smul ht, radialDirection_at, hn]
  have hv : (r.signedDistance (1-t) : ℂ) ≠ 0 := by
    intro hz
    have he := r.injective_signedDistance
      ((Complex.ofReal_eq_zero.mp hz).trans (r.signedDistance_zero).symm)
    exact ht1 (by linarith)
  constructor
  · intro he
    have hv' := congrArg Prod.snd he
    change (h (C.generatingCircle p r u)).val * (r.signedDistance (1-t) : ℂ) =
      (r.signedDistance (1-t) : ℂ) at hv'
    apply Subtype.ext
    change (h (C.generatingCircle p r u)).val = (1 : ℂ)
    exact mul_right_cancel₀ hv (hv'.trans (one_mul _).symm)
  · intro he
    simp [changeNormalFrame, he]

/-- Actual quotient normal transition in *child-disk* coordinates:
it is the second block of the full inverse differential transition.
The tangential first block is forced to be the identity because the
two thickenings agree on the child core germ. -/
theorem swarm_outlet_child_transition_blocks
    (f g : ambientSelfMap) (b : ℂ → complexTwoSpace)
    (u : unitCircle)
    (hf : ThickeningAt f b u.val) (hg : ThickeningAt g b u.val) :
    let Δ := inverseDifferential g (circleInPlane u) ∘L differential f (circleInPlane u)
    (∀ v : ℂ, Δ (v,0) = (v,0)) ∧
      secondBlock Δ = frameTransition f g u.val := by
  intro Δ
  constructor
  · intro v
    change inverseDifferential g (circleInPlane u) (differential f (circleInPlane u) (v,0)) = (v,0)
    have he : differential f (circleInPlane u) (v,0) = differential g (circleInPlane u) (v,0) := by
      change differential f (u.val,0) (v,0) = differential g (u.val,0) (v,0)
      rw [hf.der, hg.der]
      simp
    rw [he]
    exact (hg.localDiffeoAt.inv_left (v,0)).trans (tangentProjection_apply_vector _ _)
  · apply ContinuousLinearMap.ext
    intro v
    change (inverseDifferential g (u.val,0) (differential f (u.val,0) (0,v))).2 = _
    rw [frameTransition_eq, normalCoordinate_eq, verticalDifferential_eq hf.smoothAt]

/-- An actual child-collar transition may have shear in its upper-right
block. A rank-two contraction still yields a full null frame loop, without
assuming the stronger (generally false) literal block-diagonal equality
of the differentials. -/
theorem swarm_outlet_child_nullFrame_of_transition
    (f g : ambientSelfMap) (b : ℂ → complexTwoSpace)
    (hf : ∀ u : unitCircle, ThickeningAt f b u.val)
    (hg : ∀ u : unitCircle, ThickeningAt g b u.val)
    (hgn : HasNullFrameLoop g)
    (hA : HomotopicOn (fun u : unitCircle => frameTransition f g u.val)
      (fun _ => 1) univ (isomorphismLocus ℂ ℂ)) :
    HasNullFrameLoop f := by
  let Δ : unitCircle → complexTwoSpace →L[ℝ] complexTwoSpace :=
    fun u => inverseDifferential g (circleInPlane u) ∘L differential f (circleInPlane u)
  have hΔc : Continuous Δ := by
    apply continuous_iff_continuousAt.mpr
    intro u
    have hi : ContinuousAt (inverseDifferential g) (circleInPlane u) :=
      (hg u).localDiffeoAt.smoothAt_inverseDifferential.continuousAt
    have hj : ContinuousAt (differential f) (circleInPlane u) :=
      (hf u).smoothAt.differential_smooth.continuousAt
    exact (hi.comp continuous_circleInPlane.continuousAt).clm_comp
      (hj.comp continuous_circleInPlane.continuousAt)
  have hΔi : ∀ u, (Δ u).IsInvertible := by
    intro u
    change (inverseDifferential g (u.val,0) ∘L differential f (u.val,0)).IsInvertible
    rw [(hg u).localDiffeoAt.inv_flat]
    exact (hg u).localDiffeoAt.iso.inverse.comp (hf u).localDiffeoAt.iso
  have hb := fun u => swarm_outlet_child_transition_blocks f g b u (hf u) (hg u)
  have hdiag := homotopicOn_blockDiagonal (B := fun _ : unitCircle => (1 : ℂ →L[ℝ] ℂ))
    hΔc continuous_const hΔi (fun _ => iso_one _) (fun u v => (hb u).1 v)
  have h1 : HomotopicOn (fun _ : unitCircle => (1 : ℂ →L[ℝ] ℂ)) (fun _ => 1)
      univ (isomorphismLocus ℂ ℂ) :=
    HomotopicOn.refl continuousOn_const (fun _ _ => iso_one _)
  have ht := h1.prodMapLinearMap hA
  have hΔnull : HomotopicOn Δ (fun _ => (1 : complexTwoSpace →L[ℝ] complexTwoSpace))
      univ (isomorphismLocus complexTwoSpace complexTwoSpace) := by
    apply hdiag.trans
    apply ht.congrNear
    · intro u _
      change (1 : ℂ →L[ℝ] ℂ).prodMap (secondBlock (Δ u)) =
        (1 : ℂ →L[ℝ] ℂ).prodMap (frameTransition f g u.val)
      exact congrArg ((1 : ℂ →L[ℝ] ℂ).prodMap) (hb u).2
    · intro u _
      apply ContinuousLinearMap.ext
      intro v
      rfl
  unfold HasNullFrameLoop at hgn ⊢
  have hgg : HomotopicOn (differential g ∘ circleInPlane) (differential g ∘ circleInPlane)
      univ (isomorphismLocus complexTwoSpace complexTwoSpace) :=
    HomotopicOn.refl hgn.cont hgn.maps
  obtain ⟨v,hv,hh⟩ := hgn
  refine ⟨v,hv, ?_⟩
  apply ((hgg.composeLinearMap hΔnull).congrNear ?_ ?_).trans hh
  · intro u _
    apply ContinuousLinearMap.ext
    intro w
    change differential f (circleInPlane u) w =
      differential g (circleInPlane u) (inverseDifferential g (circleInPlane u)
        (differential f (circleInPlane u) w))
    exact (((hg u).localDiffeoAt.inv_right (differential f (circleInPlane u) w)).trans
      (tangentProjection_apply_vector _ _)).symm
  · intro u _
    apply ContinuousLinearMap.ext
    intro w
    rfl

/-- Exact change of the actual rank-two child transition under a
child-domain twist. The normal coordinates are those of the *same*
child core, not the normal bundle of the parent surface. -/
theorem swarm_outlet_child_transition_twist
    (f g : ambientSelfMap) (b : ℂ → complexTwoSpace)
    (hf : ∀ u : unitCircle, ThickeningAt f b u.val)
    (_hg : ∀ u : unitCircle, ThickeningAt g b u.val)
    (a : unitCircle → unitCircle) (ha : ∀ u, SmoothAt a u)
    (u : unitCircle) :
    ThickeningAt (f ∘ rotateNormal a) b u.val ∧
      frameTransition (f ∘ rotateNormal a) g u.val =
        frameTransition f g u.val ∘L planeRotation (a u) := by
  have hfr : ∀ v, LocalDiffeoAt f (circleInPlane v) := fun v => (hf v).localDiffeoAt
  have hF := swarm_outlet_child_rotation f hfr a ha
  have hreg : LocalDiffeoAt (f ∘ rotateNormal a) (circleInPlane u) :=
    (localDiffeoAt_rotateNormal ha (unitSphere.ne u)).join
      ((rotateNormal_base a u.val).symm ▸ hfr u)
  have hs : ThickeningAt (f ∘ rotateNormal a) b u.val :=
    ⟨hreg, (show (fun x : ℂ => (f ∘ rotateNormal a) (x,0)) =ᶠ[𝓝 u.val] (fun x => f (x,0)) from
      Eventually.of_forall hF.1).trans (hf u).agreesOnZero⟩
  refine ⟨hs, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  rw [frameTransition_eq, verticalDifferential_eq hs.smoothAt]
  change normalCoordinate g u.val (differential (f ∘ rotateNormal a) (circleInPlane u) (0,v)) = _
  rw [hF.2]
  change normalCoordinate g u.val (differential f (u.val,0) (0,planeRotation (a u) v)) =
    frameTransition f g u.val (planeRotation (a u) v)
  rw [frameTransition_eq, verticalDifferential_eq (hf u).smoothAt]

/-- Cancel the oriented rank-two transition of an actual child collar by
a smooth child-normal rotation, localized on any open nonempty arc.
The resulting child keeps its complete zero slice, has the same
orientation of the relative normal bundle, and has a null full frame
loop whenever the reference collar has one. This is not a modification
of the parent's normal thickening or an extension of the twist over the
whole child disk. -/
theorem swarm_outlet_child_cancel_oriented_transition
    (f g : ambientSelfMap) (b : ℂ → complexTwoSpace)
    (hf : ∀ u : unitCircle, ThickeningAt f b u.val)
    (hg : ∀ u : unitCircle, ThickeningAt g b u.val)
    (hgn : HasNullFrameLoop g)
    (hpos : ∀ u : unitCircle, detSign (frameTransition f g u.val) = 1)
    {U : Set unitCircle} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ a : unitCircle → unitCircle,
      (∀ u, SmoothAt a u) ∧ a =ᶠ[𝓝ˢ Uᶜ] (fun _ => 1) ∧
      (∀ x : ℂ, (f ∘ rotateNormal a) (x,0) = f (x,0)) ∧
      (∀ u : unitCircle, ThickeningAt (f ∘ rotateNormal a) b u.val) ∧
      HomotopicOn (fun u : unitCircle => frameTransition (f ∘ rotateNormal a) g u.val)
        (fun _ => 1) univ (isomorphismLocus ℂ ℂ) ∧
      HasNullFrameLoop (f ∘ rotateNormal a) := by
  let A : unitCircle → ℂ →L[ℝ] ℂ := fun u => frameTransition f g u.val
  have hA : Continuous A := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (((hf u).frameTransition_smoothAt (hg u)).continuousAt.comp continuous_subtype_val.continuousAt)
  obtain ⟨c,hc,hrot⟩ := homotopic_rotation_family hA (fun u => (hf u).invert (hg u)) hpos
  obtain ⟨a,ha,hsupp,hh⟩ := localize_circleMap hc.inv hU hne
  have haC : Continuous a := continuous_iff_continuousAt.mpr fun u => (ha u).continuousAt
  let B := planeRotation ∘ a
  have hB : HomotopicOn B B univ (isomorphismLocus ℂ ℂ) :=
    HomotopicOn.refl (planeRotation_cont.comp haC).continuousOn
    (fun u _ => planeRotation_invertible (a u))
  have hcC : HomotopicOn c c univ univ := HomotopicOn.refl hc.continuousOn (fun u _ => mem_univ (c u))
  have hm : HomotopicOn (fun u => c u * a u) (fun u => c u * (c u)⁻¹) univ univ :=
    (hcC.sep hh.swap).join (continuous_fst.mul continuous_snd).continuousOn
      (fun u _ => mem_univ _)
  have hp : HomotopicOn (planeRotation ∘ (fun u => c u * a u))
      (planeRotation ∘ (fun u => c u * (c u)⁻¹)) univ (isomorphismLocus ℂ ℂ) :=
    hm.join planeRotation_cont.continuousOn (fun u _ => planeRotation_invertible u)
  have hrotCancel : HomotopicOn (fun u => A u ∘L B u) (fun _ => 1)
      univ (isomorphismLocus ℂ ℂ) := by
    apply (hrot.composeLinearMap hB).trans
    apply hp.congrNear
    · intro u _
      apply ContinuousLinearMap.ext
      intro v
      exact (mul_assoc _ _ _).symm
    · intro u _
      change (1 : ℂ →L[ℝ] ℂ) = planeRotation (c u * (c u)⁻¹)
      rw [mul_inv_cancel, planeRotation_one]
  have hT := fun u => swarm_outlet_child_transition_twist f g b hf hg a ha u
  have hnull : HomotopicOn (fun u : unitCircle => frameTransition (f ∘ rotateNormal a) g u.val)
      (fun _ => 1) univ (isomorphismLocus ℂ ℂ) :=
    hrotCancel.congrNear (fun u _ => (hT u).2) (fun _ _ => rfl)
  refine ⟨a,ha,hsupp,(swarm_outlet_child_rotation f (fun u => (hf u).localDiffeoAt) a ha).1,
    fun u => (hT u).1, hnull, ?_⟩
  exact swarm_outlet_child_nullFrame_of_transition _ g b (fun u => (hT u).1) hg hgn hnull

#print axioms swarm_outlet_rotateNormal_differential
#print axioms swarm_outlet_child_rotation
#print axioms swarm_outlet_child_nullFrame
#print axioms swarm_outlet_chart_twist_exact
#print axioms swarm_outlet_parent_normal_on_child_core
#print axioms swarm_outlet_parent_halfturn_changes_child_core
#print axioms swarm_outlet_parentGauge_ray_iff
#print axioms swarm_outlet_child_transition_blocks
#print axioms swarm_outlet_child_nullFrame_of_transition
#print axioms swarm_outlet_child_transition_twist
#print axioms swarm_outlet_child_cancel_oriented_transition

end Poincare4DModern.Core
