import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_V2Interface4D
import Submission.P4D.OAI.DifferentialTopology.Handles.LocalFraming
import Submission.P4D.OAI.DifferentialTopology.Handles.IsolateCollars

set_option maxSynthPendingDepth 3

noncomputable section


/-! A domain-side normal-frame adjustment, independent of spin or of an
ambient Euclidean chart. The relative normal Euler-number comparison for
attached fourth-level surfaces is a separate geometric step. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles

/-- Extend an arbitrary circle-valued correction on the second generator
of one handle site, up to homotopy, with no change near the base or any other
generator (including its paired first generator). No ambient tangent
trivialization or spin assumption is needed. -/
theorem swarm_level4_secondGauge
    (C : HandleSites) (p : ScaledDisk) (hp : p ∈ C.sites)
    (a : unitCircle → unitCircle) (ha : Continuous a) :
    ∃ h : C.ambientSurface → unitCircle,
      (∀ v, SmoothAt h v) ∧
      HomotopicOn a (h ∘ C.generatingCircle p .second) univ univ ∧
      (∀ v, v ∈ C.sphereChartSource →
        h =ᶠ[𝓝 (C.sphereInclusion v)] (fun _ => 1)) ∧
      (∀ q ∈ C.sites, ∀ u : TorusFactor, (p ≠ q ∨ TorusFactor.second ≠ u) →
        ∀ x, h =ᶠ[𝓝 (C.generatingCircle q u x)] (fun _ => 1)) := by
  obtain ⟨f, hf_sm, hf_support, hf_hom⟩ :=
    localize_circleMap ha isOpen_quarterTurnArc quarterTurnArc_nonempty
  obtain ⟨h, hh_sm, hh_eq, hh_base, hh_other⟩ :=
    C.extend_circle_map_from_generator hp TorusFactor.second hf_sm hf_support
  exact ⟨h, hh_sm, hh_eq.symm ▸ hf_hom, hh_base, hh_other⟩

/-- Cancel the full circle-valued transition loop (not just its image in
the ambient frame group). In particular this cancellation is not restricted
to even winding numbers. Identifying the transition of a particular fourth
level with this loop is an additional geometric obligation. -/
theorem swarm_level4_secondGauge_cancels_loop
    (C : HandleSites) (p : ScaledDisk) (hp : p ∈ C.sites)
    (a : unitCircle → unitCircle) (ha : Continuous a) :
    ∃ h : C.ambientSurface → unitCircle,
      (∀ v, SmoothAt h v) ∧
      HomotopicOn (fun x => a x * h (C.generatingCircle p .second x))
        (fun _ => 1) univ univ ∧
      (∀ v, v ∈ C.sphereChartSource →
        h =ᶠ[𝓝 (C.sphereInclusion v)] (fun _ => 1)) ∧
      (∀ q ∈ C.sites, ∀ u : TorusFactor, (p ≠ q ∨ TorusFactor.second ≠ u) →
        ∀ x, h =ᶠ[𝓝 (C.generatingCircle q u x)] (fun _ => 1)) := by
  have hinv : Continuous (fun x => (a x)⁻¹) := ha.inv
  obtain ⟨h, hs, hh, hb, ho⟩ := swarm_level4_secondGauge C p hp (fun x => (a x)⁻¹) hinv
  refine ⟨h, hs, ?_, hb, ho⟩
  have hconst : HomotopicOn a a univ univ :=
    HomotopicOn.refl ha.continuousOn (fun x _ => mem_univ (a x))
  have hprod := hconst.sep hh.swap
  have hmul : ContinuousOn (fun p : unitCircle × unitCircle => p.1 * p.2) (univ ×ˢ univ) :=
    (continuous_fst.mul continuous_snd).continuousOn
  have hjoined := hprod.join hmul (fun _ _ => mem_univ _)
  exact hjoined.congrNear (fun _ _ => rfl) (fun x _ => (mul_inv_cancel (a x)).symm)


/-- The same correction for arbitrary oriented invertible normal-plane
transition matrices. The corrected GL(2,ℝ) loop contracts to the identity.
The hypothesis is orientability of the normal transition, not ambient spin. -/
theorem swarm_level4_secondGauge_cancels_frame
    (C : HandleSites) (p : ScaledDisk) (hp : p ∈ C.sites)
    (A : unitCircle → ℂ →L[ℝ] ℂ) (hA : Continuous A)
    (hi : ∀ x, (A x).IsInvertible) (hpos : ∀ x, detSign (A x) = 1) :
    ∃ h : C.ambientSurface → unitCircle,
      (∀ v, SmoothAt h v) ∧
      HomotopicOn (fun x => A x ∘L planeRotation (h (C.generatingCircle p .second x)))
        (fun _ => 1) univ (isomorphismLocus ℂ ℂ) ∧
      (∀ v, v ∈ C.sphereChartSource →
        h =ᶠ[𝓝 (C.sphereInclusion v)] (fun _ => 1)) ∧
      (∀ q ∈ C.sites, ∀ u : TorusFactor, (p ≠ q ∨ TorusFactor.second ≠ u) →
        ∀ x, h =ᶠ[𝓝 (C.generatingCircle q u x)] (fun _ => 1)) := by
  obtain ⟨a, ha, hrot⟩ := homotopic_rotation_family hA hi hpos
  obtain ⟨h, hs, hh, hb, ho⟩ := swarm_level4_secondGauge_cancels_loop C p hp a ha
  refine ⟨h, hs, ?_, hb, ho⟩
  let B : unitCircle → ℂ →L[ℝ] ℂ := fun x => planeRotation (h (C.generatingCircle p .second x))
  have hB : Continuous B := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ((hs _).thenComp (planeRotation_smoothAt _)).continuousAt.comp
      (((C.generatingCircle_embeddingOn hp .second).immersionAt x trivial).smoothAt.continuousAt)
  have hyp : HomotopicOn B B univ (isomorphismLocus ℂ ℂ) :=
    HomotopicOn.refl hB.continuousOn (fun x _ => planeRotation_invertible _)
  have ht := hrot.composeLinearMap hyp
  have hz : HomotopicOn
      (planeRotation ∘ (fun x => a x * h (C.generatingCircle p .second x)))
      (planeRotation ∘ (fun _ : unitCircle => 1)) univ (isomorphismLocus ℂ ℂ) :=
    hh.join planeRotation_cont.continuousOn (fun x _ => planeRotation_invertible x)
  apply ht.trans
  apply hz.congrNear
  · intro x _
    apply ContinuousLinearMap.ext
    intro v
    change (a x).1 * ((h (C.generatingCircle p .second x)).1 * v) =
      ((a x * h (C.generatingCircle p .second x)) : unitCircle).1 * v
    exact (mul_assoc _ _ _).symm
  · intro x _
    exact planeRotation_one.symm

/-- Transport one embedded resolution cylinder and its meridional cap into
a manifold chart. The intersection is precisely the attaching circle;
the interior of the cap is disjoint from the resolved cylinder.
The estimate bounds the chart region needed for this local operation.
This is local, not a global simultaneous resolution of the V3 dual. -/
theorem swarm_local_resolved_cap
    {M : Type*} (χ : complexTwoSpace → M) {t r : ℝ}
    (ht : 0 < t) (htr : t ≤ r)
    (hχ : InjOn χ (Metric.closedBall (0 : complexTwoSpace) (r+r))) :
    InjOn (χ ∘ resolutionCylinder t) (closedStrip r) ∧
      InjOn (χ ∘ capParam t) closedUnitDisk ∧
      (χ ∘ resolutionCylinder t) '' closedStrip r ∩ (χ ∘ capParam t) '' closedUnitDisk =
        range (fun u : unitCircle => χ (capParam t u.1)) := by
  have hR : 0 ≤ r := ht.le.trans htr
  have hc (x : openCylinder) (hx : x ∈ closedStrip r) :
      resolutionCylinder t x ∈ Metric.closedBall (0 : complexTwoSpace) (r+r) := by
    apply mem_closedBall_zero_iff.mpr
    exact (norm_resolutionCylinder_le ht x).trans (add_le_add hx htr)
  have hd (z : ℂ) (hz : z ∈ closedUnitDisk) :
      capParam t z ∈ Metric.closedBall (0 : complexTwoSpace) (r+r) := by
    apply mem_closedBall_zero_iff.mpr
    exact (norm_capParam_le ht hz).trans (by linarith)
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy hxy
    exact (resolutionCylinder_embeddingOn ht).injOn (mem_univ x) (mem_univ y)
      (hχ (hc x hx) (hc y hy) hxy)
  · intro x hx y hy hxy
    exact (capParam_embeddingOn ht).injOn (mem_univ x) (mem_univ y)
      (hχ (hd x hx) (hd y hy) hxy)
  · ext y
    constructor
    · rintro ⟨⟨x,hx,he⟩,⟨z,hz,hz'⟩⟩
      have h := on_circle_of_resolutionCylinder_eq_capParam ht
        (hχ (hc x hx) (hd z hz) (he.trans hz'.symm))
      exact ⟨x.1, by change χ (capParam t x.1.1) = y; rw [← h.2]; exact hz'⟩
    · rintro ⟨u,rfl⟩
      have hmem : u.1 ∈ closedUnitDisk :=
        mem_closedBall_zero_iff.mpr (unitSphere.unit u).le
      have he : resolutionCylinder t (u,0) = capParam t u.1 := by
        simp [resolutionCylinder, capParam, (smoothedAbs_radiusProfile ht).valueAtZero]
      exact ⟨⟨(u,0),by simpa using hR,congrArg χ he⟩,⟨u.1,hmem,rfl⟩⟩


section AmbientIndependent
variable {X M : Type*} [TopologicalSpace X]

/-- The normal-gauge homeomorphism in product coordinates. -/
def swarmNormalGauge (h : X → unitCircle) (hh : Continuous h) :
    X × ℂ ≃ₜ X × ℂ where
  toFun p := (p.1, (h p.1).1 * p.2)
  invFun p := (p.1, (h p.1).1⁻¹ * p.2)
  left_inv p := by
    apply Prod.ext
    · rfl
    · change (h p.1).1⁻¹ * ((h p.1).1 * p.2) = p.2
      rw [← mul_assoc, inv_mul_cancel₀ (unitSphere.ne _), one_mul]
  right_inv p := by
    apply Prod.ext
    · rfl
    · change (h p.1).1 * ((h p.1).1⁻¹ * p.2) = p.2
      rw [← mul_assoc, mul_inv_cancel₀ (unitSphere.ne _), one_mul]
  continuous_toFun := continuous_fst.prodMk
    ((continuous_subtype_val.comp (hh.comp continuous_fst)).mul continuous_snd)
  continuous_invFun := continuous_fst.prodMk
    (((continuous_subtype_val.comp (hh.comp continuous_fst)).inv₀
      (fun p => unitSphere.ne (h p.1))).mul continuous_snd)

theorem swarmNormalGauge_zero (h : X → unitCircle) (hh : Continuous h) (x : X) :
    swarmNormalGauge h hh (x, 0) = (x, 0) := by
  change (x, (h x).1 * 0) = (x, 0)
  rw [mul_zero]

theorem swarmNormalGauge_norm (h : X → unitCircle) (hh : Continuous h) (p : X × ℂ) :
    ‖(swarmNormalGauge h hh p).2‖ = ‖p.2‖ := by
  change ‖(h p.1).1 * p.2‖ = _
  rw [norm_mul, mem_sphere_zero_iff_norm.mp (h p.1).2, one_mul]

/-- Changing the normal coordinates leaves the whole thickened carrier
unchanged, not just the central surface, for any ambient target. -/
theorem swarmNormalGauge_carrier (h : X → unitCircle) (hh : Continuous h)
    (j : X × ℂ → M) (S : Set X) (r : ℝ) :
    (j ∘ swarmNormalGauge h hh) '' (S ×ˢ Metric.closedBall (0 : ℂ) r) =
      j '' (S ×ˢ Metric.closedBall (0 : ℂ) r) := by
  have heq : swarmNormalGauge h hh '' (S ×ˢ Metric.closedBall (0 : ℂ) r) =
      S ×ˢ Metric.closedBall (0 : ℂ) r := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq.1, mem_closedBall_zero_iff.mpr
        (by rw [swarmNormalGauge_norm]; exact mem_closedBall_zero_iff.mp hq.2)⟩
    · intro hp
      let q := (swarmNormalGauge h hh).symm p
      have hqeq : swarmNormalGauge h hh q = p := (swarmNormalGauge h hh).apply_symm_apply p
      refine ⟨q, ⟨?_, ?_⟩, hqeq⟩
      · have he := congrArg Prod.fst hqeq
        change q.1 = p.1 at he
        exact he ▸ hp.1
      · apply mem_closedBall_zero_iff.mpr
        rw [← swarmNormalGauge_norm h hh q, hqeq]
        exact mem_closedBall_zero_iff.mp hp.2
  rw [Set.image_comp, heq]

/-- A gauge which is locally the identity on the base is literally the same
framing germ over that region, for maps into any manifold. -/
theorem swarmNormalGauge_agreesNear (h : X → unitCircle) (hh : Continuous h)
    (j : X × ℂ → M) (x : X) (v : ℂ)
    (hx : h =ᶠ[𝓝 x] (fun _ => 1)) :
    j ∘ swarmNormalGauge h hh =ᶠ[𝓝 (x,v)] j := by
  filter_upwards [hx.comp_tendsto (continuousAt_fst : ContinuousAt Prod.fst (x,v))] with p hp
  change j (p.1, (h p.1).1 * p.2) = j p
  change h p.1 = 1 at hp
  rw [hp]
  simp

end AmbientIndependent

#print axioms swarm_local_resolved_cap
#print axioms swarm_level4_secondGauge
#print axioms swarm_level4_secondGauge_cancels_frame
#print axioms swarm_level4_secondGauge_cancels_loop
#print axioms swarmNormalGauge_zero
#print axioms swarmNormalGauge_norm
#print axioms swarmNormalGauge_carrier
#print axioms swarmNormalGauge_agreesNear

end Poincare4DModern.Core
