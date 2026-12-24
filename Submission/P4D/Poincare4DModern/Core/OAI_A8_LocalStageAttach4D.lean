import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_A8_KinkyLayerChart4D
import Submission.P4D.OAI.DifferentialTopology.Handles.StackTowers
import Submission.P4D.OAI.DifferentialTopology.Handles.TowerCoordinates

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A8 Continuation 1 (Module 1): Squeezed Kinky-Disc Stage Inside Any Local Framed Outlet Disk

This module provides the local OAI pushforward and normal-squeezing tools needed to attach
balanced kinky-disc `TowerStage .partiallyCapped` layers directly inside arbitrary local framed
outlet disks `D_o` (`DiffeoOn D_o (zeroSlice closedUnitDisk)`) of a 2-level `.uncapped` body
tower, with arbitrarily small normal thickness `ε_box > 0`, without requiring a global
diffeomorphism of `ℂ × ℂ`:

1. `squeezeNormal_A8 s`: a global `IsDiffeomorphism` of `ℂ × ℂ` fixing `{‖z₁‖ ≥ 15/16}`
   identically (hence preserving `SameBoundaryGerm ... id`) and contracting normal fibers by `s`
   on `{‖z₁‖ ≤ 7/8}`.
2. `FramedCircle.mapOnConvexOpen_A8`, `FramedSurface.mapOnConvexOpen_A8`, and
   `TowerStage.mapOnConvexOpen_A8`: pushforward of framed circles, framed surfaces, and tower
   stages along any smooth local diffeomorphism injective on a convex open set `O` (using
   `hasNullFrameLoop_iff_join` + `homotopicOn_star`, no global diffeomorphism required).
3. `kinkyDisc_oai_stage_in_outletDisk_A8`: upgrades `kinkyDisc_oai_stage_chart_balanced` to place
   `stage.interiorSupport ⊆ D_o '' (ball 0 1 ×ˢ ball 0 ε_box)` and
   `W_o ⊆ D_o '' (ball 0 (1 + δ_box) ×ˢ ball 0 ε_box)` with exact `SameBoundaryGerm` and exact
   collar agreement `Φ_o =ᶠ[𝓝ˢ g.support] ψ`.

Zero `sorry`, zero non-standard axioms, zero anonymous instances (Decision 11).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators RealInnerProductSpace

section

/-! ## Section 1 — Global Normal-Squeeze Diffeomorphism `squeezeNormal_A8` -/

/-- Smooth radial factor equal to `s` for `‖z‖ ≤ 7/8` and `1` for `‖z‖ ≥ 15/16`. -/
def squeezeFactor_A8 (s : ℝ) (z : ℂ) : ℝ :=
  s + (1 - s) * Real.smoothTransition (16 * (‖z‖ ^ 2 - 49 / 64))

lemma contDiff_norm_sq_complex_A8 : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) := by
  have heq : (fun z : ℂ => ‖z‖ ^ 2) = fun z : ℂ => z.re * z.re + z.im * z.im := funext fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [heq]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

lemma contDiff_squeezeFactor_A8 (s : ℝ) : ContDiff ℝ ∞ (squeezeFactor_A8 s) :=
  contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_norm_sq_complex_A8.sub contDiff_const))))

lemma squeezeFactor_A8_pos {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (z : ℂ) :
    0 < squeezeFactor_A8 s z := by
  unfold squeezeFactor_A8
  have h0 : 0 ≤ Real.smoothTransition (16 * (‖z‖ ^ 2 - 49 / 64)) := Real.smoothTransition.nonneg _
  nlinarith

lemma squeezeFactor_A8_le_one {s : ℝ} (hs1 : s ≤ 1) (z : ℂ) :
    squeezeFactor_A8 s z ≤ 1 := by
  unfold squeezeFactor_A8
  have h1 : Real.smoothTransition (16 * (‖z‖ ^ 2 - 49 / 64)) ≤ 1 := Real.smoothTransition.le_one _
  nlinarith

lemma squeezeFactor_A8_eq_s_of_le (s : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 7 / 8) :
    squeezeFactor_A8 s z = s := by
  unfold squeezeFactor_A8
  have hle : 16 * (‖z‖ ^ 2 - 49 / 64) ≤ 0 := by
    have hnn : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith
  rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, add_zero]

lemma squeezeFactor_A8_eq_one_of_ge (s : ℝ) {z : ℂ} (hz : 15 / 16 ≤ ‖z‖) :
    squeezeFactor_A8 s z = 1 := by
  unfold squeezeFactor_A8
  have hge : 1 ≤ 16 * (‖z‖ ^ 2 - 49 / 64) := by nlinarith
  rw [Real.smoothTransition.one_of_one_le hge, mul_one]
  ring

/-- Global normal-fiber squeezing map `(z, w) ↦ (z, squeezeFactor_A8 s z • w)`. -/
def squeezeNormal_A8 (s : ℝ) : OAI.DifferentialTopology.Handles.ambientSelfMap :=
  fun p => (p.1, squeezeFactor_A8 s p.1 • p.2)

/-- Explicit inverse of `squeezeNormal_A8 s` for `0 < s ≤ 1`. -/
def squeezeNormalInv_A8 (s : ℝ) : OAI.DifferentialTopology.Handles.ambientSelfMap :=
  fun p => (p.1, (squeezeFactor_A8 s p.1)⁻¹ • p.2)

lemma squeezeNormalInv_left_A8 {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    LeftInverse (squeezeNormalInv_A8 s) (squeezeNormal_A8 s) := fun p => by
  apply Prod.ext
  · rfl
  · dsimp only [squeezeNormalInv_A8, squeezeNormal_A8]
    rw [smul_smul, inv_mul_cancel₀ (squeezeFactor_A8_pos hs hs1 p.1).ne', one_smul]

lemma squeezeNormalInv_right_A8 {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    RightInverse (squeezeNormalInv_A8 s) (squeezeNormal_A8 s) := fun p => by
  apply Prod.ext
  · rfl
  · dsimp only [squeezeNormalInv_A8, squeezeNormal_A8]
    rw [smul_smul, mul_inv_cancel₀ (squeezeFactor_A8_pos hs hs1 p.1).ne', one_smul]

lemma contDiff_squeezeNormal_A8 (s : ℝ) : ContDiff ℝ ∞ (squeezeNormal_A8 s) :=
  contDiff_fst.prodMk (((contDiff_squeezeFactor_A8 s).comp contDiff_fst).smul contDiff_snd)

lemma contDiff_squeezeNormalInv_A8 {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ContDiff ℝ ∞ (squeezeNormalInv_A8 s) :=
  contDiff_fst.prodMk
    ((((contDiff_squeezeFactor_A8 s).comp contDiff_fst).inv
      (fun p => (squeezeFactor_A8_pos hs hs1 p.1).ne')).smul contDiff_snd)

lemma isDiffeomorphism_squeezeNormal_A8 {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    OAI.DifferentialTopology.IsDiffeomorphism (squeezeNormal_A8 s) := by
  have hl := squeezeNormalInv_left_A8 hs hs1
  have hr := squeezeNormalInv_right_A8 hs hs1
  refine ⟨fun x => ?_, hl.injective, hr.surjective⟩
  exact OAI.DifferentialTopology.InverseGerms.localDiffeoAt (g := squeezeNormalInv_A8 s)
    ⟨⟨OAI.DifferentialTopology.SmoothAt.of_contDiff (contDiff_squeezeNormal_A8 s),
      OAI.DifferentialTopology.SmoothAt.of_contDiff (contDiff_squeezeNormalInv_A8 hs hs1),
      Eventually.of_forall hl⟩, Eventually.of_forall hr⟩

lemma squeezeNormal_A8_eq_id_of_ge (s : ℝ) {p : OAI.DifferentialTopology.Handles.complexTwoSpace}
    (hp : 15 / 16 ≤ ‖p.1‖) : squeezeNormal_A8 s p = p := by
  apply Prod.ext
  · rfl
  · simp [squeezeNormal_A8, squeezeFactor_A8_eq_one_of_ge s hp]

lemma squeezeNormalInv_A8_eq_id_of_ge (s : ℝ) {p : OAI.DifferentialTopology.Handles.complexTwoSpace}
    (hp : 15 / 16 ≤ ‖p.1‖) : squeezeNormalInv_A8 s p = p := by
  apply Prod.ext
  · rfl
  · simp [squeezeNormalInv_A8, squeezeFactor_A8_eq_one_of_ge s hp]

lemma squeezeNormal_A8_sameBoundaryGerm (s : ℝ) :
    OAI.DifferentialTopology.Handles.SameBoundaryGerm (squeezeNormal_A8 s) id := by
  have hop : IsOpen {p : OAI.DifferentialTopology.Handles.complexTwoSpace | (15 / 16 : ℝ) < ‖p.1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
  have hsub : OAI.DifferentialTopology.Handles.attachingCircle ⊆
      {p : OAI.DifferentialTopology.Handles.complexTwoSpace | (15 / 16 : ℝ) < ‖p.1‖} := by
    rintro p hp
    rw [OAI.DifferentialTopology.Handles.attachingCircle_iff] at hp
    change (15 / 16 : ℝ) < ‖p.1‖
    linarith [hp.1]
  exact Filter.eventually_of_mem (hop.mem_nhdsSet.mpr hsub) fun p hp =>
    squeezeNormal_A8_eq_id_of_ge s hp.le

/-! ## Section 2 — Convex-Open Local Pushforward of OAI `FramedSurface` & `TowerStage` -/

lemma postcompose_onConvexOpen_A8
    {f : OAI.DifferentialTopology.Handles.ambientSelfMap}
    {O : Set OAI.DifferentialTopology.Handles.complexTwoSpace}
    (hO_conv : Convex ℝ O) {x₀ : OAI.DifferentialTopology.Handles.complexTwoSpace} (hx₀ : x₀ ∈ O)
    (hf_ld : ∀ x ∈ O, OAI.DifferentialTopology.LocalDiffeoAt f x)
    (g : OAI.DifferentialTopology.Handles.FramedCircle)
    (hg_sub : g.support ⊆ O) :
    OAI.DifferentialTopology.Handles.HasNullFrameLoop (f ∘ g.chart) := by
  have p := OAI.DifferentialTopology.homotopicOn_star (hO_conv.starConvex hx₀)
  exact (OAI.DifferentialTopology.Handles.hasNullFrameLoop_iff_join g.diffeoOn.localDiffeoAt hf_ld
    ((OAI.DifferentialTopology.NullhomotopicIn.to p.swap hx₀).front g.continuous_circle.continuousOn
      (fun u _ => hg_sub (g.circle_mem_image u)))).mpr g.nullFrameLoop

/-- Push forward a `FramedSurface` along a local smooth embedding defined on a convex set `O`. -/
def framedSurfaceMapOnConvexOpen_A8
    (t : OAI.DifferentialTopology.Handles.FramedSurface)
    {f : OAI.DifferentialTopology.Handles.ambientSelfMap}
    {O : Set OAI.DifferentialTopology.Handles.complexTwoSpace}
    (hO_conv : Convex ℝ O) {x₀ : OAI.DifferentialTopology.Handles.complexTwoSpace} (hx₀ : x₀ ∈ O)
    (hf_ld : ∀ x ∈ O, OAI.DifferentialTopology.LocalDiffeoAt f x)
    (hf_inj : InjOn f O)
    (ht_sub : t.image ⊆ O) :
    OAI.DifferentialTopology.Handles.FramedSurface where
  sites := t.sites
  chart := f ∘ t.chart
  diffeoOn := t.diffeoOn.join ⟨hf_ld, hf_inj⟩
    (fun _ hp => ht_sub (t.image_eq ▸ mem_image_of_mem _ hp))
  boundaryFraming :=
    postcompose_onConvexOpen_A8 hO_conv hx₀ hf_ld t.attachingBoundary
      (t.attachingBoundary_subset_image.trans ht_sub)
  twists := t.twists
  smoothTwists := t.smoothTwists
  outletFraming p hi r :=
    postcompose_onConvexOpen_A8 hO_conv hx₀ hf_ld (t.outgoingBoundary (⟨p, hi⟩, r))
      ((t.outgoingBoundary_subset_interior _).trans (sdiff_subset.trans ht_sub))

lemma framedSurfaceMapOnConvexOpen_A8_image
    (t : OAI.DifferentialTopology.Handles.FramedSurface)
    {f : OAI.DifferentialTopology.Handles.ambientSelfMap}
    {O : Set OAI.DifferentialTopology.Handles.complexTwoSpace}
    (hO_conv : Convex ℝ O) {x₀ : OAI.DifferentialTopology.Handles.complexTwoSpace} (hx₀ : x₀ ∈ O)
    (hf_ld : ∀ x ∈ O, OAI.DifferentialTopology.LocalDiffeoAt f x)
    (hf_inj : InjOn f O)
    (ht_sub : t.image ⊆ O) :
    (framedSurfaceMapOnConvexOpen_A8 t hO_conv hx₀ hf_ld hf_inj ht_sub).image = f '' t.image :=
  image_comp f t.parametrization t.sites.surface

private lemma injOn_image_sdiff_A8 {α β : Type*} {f : α → β} {O A B : Set α}
    (hf : InjOn f O) (hA : A ⊆ O) (hB : B ⊆ O) :
    f '' (A \ B) = f '' A \ f '' B := by
  ext y; constructor
  · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩
    refine ⟨⟨x, hxA, rfl⟩, ?_⟩
    rintro ⟨z, hzB, heq⟩
    exact hxB (hf (hB hzB) (hA hxA) heq ▸ hzB)
  · rintro ⟨⟨x, hxA, rfl⟩, hyB⟩
    exact ⟨x, ⟨hxA, fun hxB => hyB ⟨x, hxB, rfl⟩⟩, rfl⟩

private lemma disjoint_image_of_injOn_A8 {α β : Type*} {f : α → β} {O A B : Set α}
    (hf : InjOn f O) (hA : A ⊆ O) (hB : B ⊆ O) (hdisj : Disjoint A B) :
    Disjoint (f '' A) (f '' B) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hxA, rfl⟩ ⟨y, hyB, heq⟩
  exact Set.disjoint_left.mp hdisj hxA (hf (hB hyB) (hA hxA) heq ▸ hyB)

lemma framedSurfaceMapOnConvexOpen_A8_interiorImage
    (t : OAI.DifferentialTopology.Handles.FramedSurface)
    {f : OAI.DifferentialTopology.Handles.ambientSelfMap}
    {O : Set OAI.DifferentialTopology.Handles.complexTwoSpace}
    (hO_conv : Convex ℝ O) {x₀ : OAI.DifferentialTopology.Handles.complexTwoSpace} (hx₀ : x₀ ∈ O)
    (hf_ld : ∀ x ∈ O, OAI.DifferentialTopology.LocalDiffeoAt f x)
    (hf_inj : InjOn f O)
    (ht_sub : t.image ⊆ O) :
    (framedSurfaceMapOnConvexOpen_A8 t hO_conv hx₀ hf_ld hf_inj ht_sub).interiorImage =
      f '' t.interiorImage := by
  unfold OAI.DifferentialTopology.Handles.FramedSurface.interiorImage
  rw [framedSurfaceMapOnConvexOpen_A8_image]
  have hbdy : (framedSurfaceMapOnConvexOpen_A8 t hO_conv hx₀ hf_ld hf_inj ht_sub).attachingBoundary.support =
      f '' t.attachingBoundary.support := by
    change (f ∘ t.attachingBoundary.chart) '' OAI.DifferentialTopology.Handles.attachingCircle = _
    rw [image_comp]; rfl
  rw [hbdy]
  exact (injOn_image_sdiff_A8 hf_inj ht_sub (t.attachingBoundary_subset_image.trans ht_sub)).symm

/-- Push forward a `TowerStage m` along a local smooth embedding defined on a convex set `O`. -/
def towerStageMapOnConvexOpen_A8
    {m : OAI.DifferentialTopology.Handles.StageType}
    (r : OAI.DifferentialTopology.Handles.TowerStage m)
    {f : OAI.DifferentialTopology.Handles.ambientSelfMap}
    {O : Set OAI.DifferentialTopology.Handles.complexTwoSpace}
    (hO_conv : Convex ℝ O) {x₀ : OAI.DifferentialTopology.Handles.complexTwoSpace} (hx₀ : x₀ ∈ O)
    (hf_ld : ∀ x ∈ O, OAI.DifferentialTopology.LocalDiffeoAt f x)
    (hf_inj : InjOn f O)
    (hr_sub : r.support ⊆ O) :
    OAI.DifferentialTopology.Handles.TowerStage m where
  surface := framedSurfaceMapOnConvexOpen_A8 r.surface hO_conv hx₀ hf_ld hf_inj (r.body.trans hr_sub)
  freeFactorUntwisted := r.freeFactorUntwisted
  cap p := by
    classical
    exact if hp : m = OAI.DifferentialTopology.Handles.StageType.partiallyCapped ∧ p ∈ r.surface.sites.sites then
      framedSurfaceMapOnConvexOpen_A8 (r.cap p) hO_conv hx₀ hf_ld hf_inj
        (((r.caps hp.1 hp.2).trans r.nostrict).trans hr_sub)
    else r.cap p
  capsHaveNoSites := by
    intro hm p hp
    have hp' : p ∈ r.surface.sites.sites := hp
    rw [dite_eq_left_of_eq_true (eq_true ⟨hm, hp'⟩)]
    exact r.capsHaveNoSites hm p hp'
  boundaryMatches := by
    intro hm p
    have hp' : p.1 ∈ r.surface.sites.sites := p.2
    rw [dite_eq_left_of_eq_true (eq_true ⟨hm, hp'⟩)]
    exact EventuallyEq.fun_comp (r.boundaryMatches hm ⟨p.1, hp'⟩) f
  disjointCaps := by
    intro hm p₁ hp₁ p₂ hp₂ hne
    classical
    have hp₁' : p₁ ∈ r.surface.sites.sites := hp₁
    have hp₂' : p₂ ∈ r.surface.sites.sites := hp₂
    change Disjoint
      ((if h : m = OAI.DifferentialTopology.Handles.StageType.partiallyCapped ∧ p₁ ∈ r.surface.sites.sites then
        framedSurfaceMapOnConvexOpen_A8 (r.cap p₁) hO_conv hx₀ hf_ld hf_inj
          (((r.caps h.1 h.2).trans r.nostrict).trans hr_sub)
        else r.cap p₁).interiorImage)
      ((if h : m = OAI.DifferentialTopology.Handles.StageType.partiallyCapped ∧ p₂ ∈ r.surface.sites.sites then
        framedSurfaceMapOnConvexOpen_A8 (r.cap p₂) hO_conv hx₀ hf_ld hf_inj
          (((r.caps h.1 h.2).trans r.nostrict).trans hr_sub)
        else r.cap p₂).interiorImage)
    rw [dite_eq_left_of_eq_true (eq_true ⟨hm, hp₁'⟩),
      dite_eq_left_of_eq_true (eq_true ⟨hm, hp₂'⟩),
      framedSurfaceMapOnConvexOpen_A8_interiorImage, framedSurfaceMapOnConvexOpen_A8_interiorImage]
    exact disjoint_image_of_injOn_A8 hf_inj
      (sdiff_subset.trans (((r.caps hm hp₁').trans r.nostrict).trans hr_sub))
      (sdiff_subset.trans (((r.caps hm hp₂').trans r.nostrict).trans hr_sub))
      (r.disjointCaps hm hp₁' hp₂' hne)
  disjointFromSurface := by
    intro hm p hp
    classical
    have hp' : p ∈ r.surface.sites.sites := hp
    change Disjoint
      (framedSurfaceMapOnConvexOpen_A8 r.surface hO_conv hx₀ hf_ld hf_inj (r.body.trans hr_sub)).image
      ((if h : m = OAI.DifferentialTopology.Handles.StageType.partiallyCapped ∧ p ∈ r.surface.sites.sites then
        framedSurfaceMapOnConvexOpen_A8 (r.cap p) hO_conv hx₀ hf_ld hf_inj
          (((r.caps h.1 h.2).trans r.nostrict).trans hr_sub)
        else r.cap p).interiorImage)
    rw [dite_eq_left_of_eq_true (eq_true ⟨hm, hp'⟩),
      framedSurfaceMapOnConvexOpen_A8_image, framedSurfaceMapOnConvexOpen_A8_interiorImage]
    exact disjoint_image_of_injOn_A8 hf_inj
      (r.body.trans hr_sub)
      (sdiff_subset.trans (((r.caps hm hp').trans r.nostrict).trans hr_sub))
      (r.disjointFromSurface hm p hp')

lemma towerStageMapOnConvexOpen_A8_support
    {m : OAI.DifferentialTopology.Handles.StageType}
    (r : OAI.DifferentialTopology.Handles.TowerStage m)
    {f : OAI.DifferentialTopology.Handles.ambientSelfMap}
    {O : Set OAI.DifferentialTopology.Handles.complexTwoSpace}
    (hO_conv : Convex ℝ O) {x₀ : OAI.DifferentialTopology.Handles.complexTwoSpace} (hx₀ : x₀ ∈ O)
    (hf_ld : ∀ x ∈ O, OAI.DifferentialTopology.LocalDiffeoAt f x)
    (hf_inj : InjOn f O)
    (hr_sub : r.support ⊆ O) :
    (towerStageMapOnConvexOpen_A8 r hO_conv hx₀ hf_ld hf_inj hr_sub).support = f '' r.support := by
  classical
  by_cases hm : m = OAI.DifferentialTopology.Handles.StageType.partiallyCapped
  · rw [(towerStageMapOnConvexOpen_A8 r hO_conv hx₀ hf_ld hf_inj hr_sub).support_eq_caps_union hm,
      r.support_eq_caps_union hm, image_union]
    congr 1
    · exact framedSurfaceMapOnConvexOpen_A8_image r.surface hO_conv hx₀ hf_ld hf_inj (r.body.trans hr_sub)
    · rw [image_iUnion]
      refine iUnion_congr fun p => ?_
      rw [image_iUnion]
      refine iUnion_congr fun hp => ?_
      change (if h : m = OAI.DifferentialTopology.Handles.StageType.partiallyCapped ∧ p ∈ r.surface.sites.sites then
        framedSurfaceMapOnConvexOpen_A8 (r.cap p) hO_conv hx₀ hf_ld hf_inj
          (((r.caps h.1 h.2).trans r.nostrict).trans hr_sub)
        else r.cap p).image = _
      rw [dite_eq_left_of_eq_true (eq_true ⟨hm, hp⟩)]
      exact framedSurfaceMapOnConvexOpen_A8_image (r.cap p) hO_conv hx₀ hf_ld hf_inj
        (((r.caps hm hp).trans r.nostrict).trans hr_sub)
  · rw [(towerStageMapOnConvexOpen_A8 r hO_conv hx₀ hf_ld hf_inj hr_sub).support_of_single_sheet hm,
      r.support_of_single_sheet hm]
    exact framedSurfaceMapOnConvexOpen_A8_image r.surface hO_conv hx₀ hf_ld hf_inj (r.body.trans hr_sub)

lemma towerStageMapOnConvexOpen_A8_interiorSupport
    {m : OAI.DifferentialTopology.Handles.StageType}
    (r : OAI.DifferentialTopology.Handles.TowerStage m)
    {f : OAI.DifferentialTopology.Handles.ambientSelfMap}
    {O : Set OAI.DifferentialTopology.Handles.complexTwoSpace}
    (hO_conv : Convex ℝ O) {x₀ : OAI.DifferentialTopology.Handles.complexTwoSpace} (hx₀ : x₀ ∈ O)
    (hf_ld : ∀ x ∈ O, OAI.DifferentialTopology.LocalDiffeoAt f x)
    (hf_inj : InjOn f O)
    (hr_sub : r.support ⊆ O) :
    (towerStageMapOnConvexOpen_A8 r hO_conv hx₀ hf_ld hf_inj hr_sub).interiorSupport =
      f '' r.interiorSupport := by
  rw [(towerStageMapOnConvexOpen_A8 r hO_conv hx₀ hf_ld hf_inj hr_sub).interiorSupport_eq,
    r.interiorSupport_eq, towerStageMapOnConvexOpen_A8_support]
  have hbdy : (towerStageMapOnConvexOpen_A8 r hO_conv hx₀ hf_ld hf_inj hr_sub).surface.attachingBoundary.support =
      f '' r.surface.attachingBoundary.support := by
    change (f ∘ r.surface.attachingBoundary.chart) '' OAI.DifferentialTopology.Handles.attachingCircle = _
    rw [image_comp]; rfl
  rw [hbdy]
  exact (injOn_image_sdiff_A8 hf_inj hr_sub (r.inlet_subset.trans hr_sub)).symm

/-! ## Section 3 — Squeezed Kinky-Disc Stage Inside Any Local Framed Outlet Disk -/

/-- **Local kinky-disc OAI stage attachment inside an outlet disk with arbitrary open interior
target `U_int_model` (for pairwise-disjoint attachment across touching Stage-2 outlets)**:
Given a balanced regular triple-free immersed framed disc `f` and a local framed outlet disk
`D_o` matching the collar `(g, ψ)`, attaches a `.partiallyCapped` OAI stage inside ANY prescribed
open neighborhood `U_int_model ⊇ D_o '' zeroSlice (ball 0 1)` AND inside the arbitrarily thin box
`D_o '' (ball 0 (1 + δ_box) ×ˢ ball 0 ε_box)`, with `Φ '' stage.interiorSupport ⊆ Ω_int`. -/
theorem kinkyDisc_oai_stage_in_outletDisk_open_A8
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K} (f : CInfFramedDisc b)
    (h_reg : ∀ u ∈ ClosedD2, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (f.extMap (euc2ProdToEuc4 (u, 0))) ∘ f.extMap) (euc2ProdToEuc4 (u, 0))))
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D f u = discCoreMap4D f v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_dp_transv : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D f u = discCoreMap4D f v →
      IsManifoldTransverseAt 4 (discCoreMap4D f) (discCoreMap4D f) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D f u = discCoreMap4D f v →
      discCoreMap4D f u = discCoreMap4D f w → u = v ∨ u = w ∨ v = w)
    (h_bal : discSelfInterSignSum orient f = 0)
    {Ω Ω_int : Set M} (hΩ_open : IsOpen Ω) (hΩ_core : Set.range f.core ⊆ Ω)
    (hΩ_int_open : IsOpen Ω_int)
    (hΩ_int_core : ∀ u : Euc2, ‖u‖ < 1 → f.extMap (euc2ProdToEuc4 (u, 0)) ∈ Ω_int)
    (g : OAI.DifferentialTopology.Handles.FramedCircle)
    (ψ : OAI.DifferentialTopology.Handles.complexTwoSpace → M)
    (h_collar : (ψ ∘ g.chart) =ᶠ[𝓝ˢ OAI.DifferentialTopology.Handles.attachingCircle]
      (f.extMap ∘ complexTwoToEuc4CLE_A8))
    (D_o : OAI.DifferentialTopology.Handles.ambientSelfMap)
    (hD_diffeo : OAI.DifferentialTopology.DiffeoOn D_o
      (OAI.DifferentialTopology.Handles.zeroSlice OAI.DifferentialTopology.Handles.closedUnitDisk))
    (hD_germ : OAI.DifferentialTopology.Handles.SameBoundaryGerm D_o g.chart)
    {δ_box ε_box : ℝ} (hδ_box : 0 < δ_box) (hε_box : 0 < ε_box)
    {U_int_model : Set OAI.DifferentialTopology.Handles.complexTwoSpace}
    (hU_model_open : IsOpen U_int_model)
    (hU_model_disk : D_o '' OAI.DifferentialTopology.Handles.zeroSlice (ball (0 : ℂ) 1) ⊆ U_int_model) :
    ∃ (stage : OAI.DifferentialTopology.Handles.TowerStage .partiallyCapped)
      (W : Set OAI.DifferentialTopology.Handles.complexTwoSpace)
      (Φ : OAI.DifferentialTopology.Handles.complexTwoSpace → M),
      IsOpen W ∧
      stage.support ⊆ W ∧
      stage.interiorSupport ⊆ D_o '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_box) ∧
      stage.interiorSupport ⊆ U_int_model ∧
      W ⊆ D_o '' (ball (0 : ℂ) (1 + δ_box) ×ˢ ball (0 : ℂ) ε_box) ∧
      ContMDiffOn (𝓘(ℝ, OAI.DifferentialTopology.Handles.complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W ∧
      InjOn Φ W ∧
      (∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y)) ∧
      (∀ U ⊆ W, IsOpen U → IsOpen (Φ '' U)) ∧
      Φ '' W ⊆ Ω ∧
      Φ '' stage.interiorSupport ⊆ Ω_int ∧
      Φ =ᶠ[𝓝ˢ g.support] ψ ∧
      OAI.DifferentialTopology.Handles.SameBoundaryGerm
        stage.surface.attachingBoundary.chart g.chart ∧
      stage.surface.attachingBoundary.support = g.support ∧
      2 * stage.surface.sites.sites.ncard = (orderedDPSet4D (discCoreMap4D f)).ncard := by
  classical
  -- Step 1: Extend `D_o` to a convex open box `B_box = ball 0 (1 + δ_1) ×ˢ ball 0 ε_1` with smooth inverse `D_inv`.
  have hK_disk : IsCompact
      (OAI.DifferentialTopology.Handles.zeroSlice OAI.DifferentialTopology.Handles.closedUnitDisk) :=
    OAI.DifferentialTopology.Handles.isCompact_closedUnitDisk.prod isCompact_singleton
  obtain ⟨O_D, hO_D_open, hK_sub_OD, hOD_emb⟩ := hD_diffeo.embeddingOn.extends_to_open hK_disk
  -- Refine `O_D` to an open neighborhood where `D_o` is `LocalDiffeoAt` everywhere.
  have hOD_ld_nhd : ∃ O_ld : Set OAI.DifferentialTopology.Handles.complexTwoSpace,
      IsOpen O_ld ∧
      OAI.DifferentialTopology.Handles.zeroSlice OAI.DifferentialTopology.Handles.closedUnitDisk ⊆ O_ld ∧
      O_ld ⊆ O_D ∧
      (∀ x ∈ O_ld, OAI.DifferentialTopology.LocalDiffeoAt D_o x) := by
    let U_ld : Set OAI.DifferentialTopology.Handles.complexTwoSpace :=
      {x ∈ O_D | OAI.DifferentialTopology.LocalDiffeoAt D_o x}
    have hU_open : IsOpen U_ld := by
      rw [isOpen_iff_mem_nhds]
      intro x hx
      have hnear := hx.2.near
      filter_upwards [hO_D_open.mem_nhds hx.1, hnear] with y hy hld
      exact ⟨hy, hld⟩
    exact ⟨U_ld, hU_open, fun x hx => ⟨hK_sub_OD hx, hD_diffeo.localDiffeoAt x hx⟩,
      fun _ h => h.1, fun _ h => h.2⟩
  obtain ⟨O_ld, hO_ld_open, hK_sub_Old, hOld_sub_OD, hOld_ld⟩ := hOD_ld_nhd
  obtain ⟨ρ_D, hρ_D, hthick_D⟩ := hK_disk.exists_thickening_subset_open hO_ld_open hK_sub_Old
  let δ_1 : ℝ := min δ_box (ρ_D / 2)
  let ε_1 : ℝ := min ε_box (ρ_D / 2)
  have hδ_1 : 0 < δ_1 := lt_min hδ_box (half_pos hρ_D)
  have hε_1 : 0 < ε_1 := lt_min hε_box (half_pos hρ_D)
  let B_box : Set OAI.DifferentialTopology.Handles.complexTwoSpace :=
    ball (0 : ℂ) (1 + δ_1) ×ˢ ball (0 : ℂ) ε_1
  have hB_open : IsOpen B_box := isOpen_ball.prod isOpen_ball
  have hB_conv : Convex ℝ B_box := (convex_ball (0 : ℂ) (1 + δ_1)).prod (convex_ball (0 : ℂ) ε_1)
  have h0_B : (0 : OAI.DifferentialTopology.Handles.complexTwoSpace) ∈ B_box :=
    ⟨mem_ball_self (by linarith), mem_ball_self hε_1⟩
  have hB_sub_Old : B_box ⊆ O_ld := by
    intro p hp
    apply hthick_D
    rw [Metric.mem_thickening_iff]
    by_cases h1 : ‖p.1‖ ≤ 1
    · refine ⟨(p.1, 0), ⟨mem_closedBall_zero_iff.mpr h1, rfl⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_zero_right]
      exact lt_of_lt_of_le (mem_ball_zero_iff.mp hp.2) ((min_le_right _ _).trans (by linarith))
    · push Not at h1
      have hne : p.1 ≠ 0 := by intro h0; simp [h0] at h1; linarith
      let q1 : ℂ := (‖p.1‖⁻¹ : ℝ) • p.1
      have hq1_norm : ‖q1‖ = 1 := by
        simp [q1, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
      refine ⟨(q1, 0), ⟨mem_closedBall_zero_iff.mpr hq1_norm.le, rfl⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [dist_eq_norm]
        have hsub : p.1 - q1 = (1 - ‖p.1‖⁻¹) • p.1 := by
          simp [q1, sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1.le)),
          sub_mul, one_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
        have hp1 : ‖p.1‖ < 1 + δ_1 := mem_ball_zero_iff.mp hp.1
        have hδle : δ_1 ≤ ρ_D / 2 := min_le_right _ _
        linarith
      · rw [dist_zero_right]
        exact lt_of_lt_of_le (mem_ball_zero_iff.mp hp.2) ((min_le_right _ _).trans (by linarith))
  have hB_ld : ∀ x ∈ B_box, OAI.DifferentialTopology.LocalDiffeoAt D_o x :=
    fun x hx => hOld_ld x (hB_sub_Old hx)
  have hB_inj : InjOn D_o B_box := hOD_emb.injOn.mono (hB_sub_Old.trans hOld_sub_OD)
  -- Step 2: Run the multi-kink model + self-plumbed gluing from `OAI_A8_KinkyLayerChart4D` (balanced: `boolSignSum σ = 0`).
  obtain ⟨k, a, b_pt, h2k_card, h_in, ha_inj, hb_inj, hab_ne, hab_eq, hdp_iff⟩ :=
    exists_unordered_doublePoints_4D orient f.contMDiff_extMap h_reg h_dp_open h_dp_transv h_no_triple
  have ha_D : ∀ i, a i ∈ ClosedD2 := fun i => by rw [mem_closedBall_zero_iff]; exact (h_in i).1.le
  have hb_D : ∀ i, b_pt i ∈ ClosedD2 := fun i => by rw [mem_closedBall_zero_iff]; exact (h_in i).2.le
  let σ : Fin k → Bool := fun i =>
    decide (frameOrientSign4D orient f.extMap *
      manifoldTransverseSign4D orient (discCoreMap4D f) (discCoreMap4D f) (a i) (b_pt i) = 1)
  have hdp_tr_i : ∀ i : Fin k, IsManifoldTransverseAt 4 (discCoreMap4D f) (discCoreMap4D f) (a i) (b_pt i) :=
    fun i => h_dp_transv (a i) (ha_D i) (b_pt i) (hb_D i) (hab_ne i i) (hab_eq i)
  obtain ⟨hσ_M, hσ_sum⟩ :=
    selfInterTwist4D_eq_sum_bool orient ha_D hb_D ha_inj hb_inj hab_ne hab_eq hdp_tr_i hdp_iff
  have hsum_zero : OAIBridge.boolSignSum σ = 0 :=
    hσ_sum.trans (discSelfInterTwist_eq_zero_of_signSum_zero orient f h_bal)
  obtain ⟨S_M⟩ := exists_normalized_selfPlumbed_map_4D orient f.contMDiff_extMap h_reg
    h_in ha_inj hb_inj hab_ne hab_eq hdp_tr_i hσ_M
  obtain ⟨η_m, F_model, hη_m0, hη_m_le, hFm_cd, hFm_bij, hFm_orient, hFm_dp_eq, hFm_dp_iff,
      hFm_tr, hFm_sign, hFm_outer, hFm_core_surj⟩ :=
    exists_moved_multiKink_model_4D a b_pt σ h_in ha_inj hb_inj hab_ne
  obtain ⟨S_E⟩ := exists_normalized_selfPlumbed_map_4D stdSmoothOrientation4D hFm_cd.contMDiff
    (fun u hu => by simpa using hFm_bij u hu) h_in ha_inj hb_inj hab_ne hFm_dp_eq hFm_tr
    (fun i => by rw [hFm_orient, one_mul, hFm_sign i])
  have hΩ_core' : ∀ u ∈ ClosedD2, f.extMap (euc2ProdToEuc4 (u, 0)) ∈ Ω := by
    intro u hu
    apply hΩ_core
    refine ⟨⟨u, hu⟩, ?_⟩
    change f.framing (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩) = f.extMap (euc2ProdToEuc4 (u, 0))
    exact (f.extMap_eq (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
  obtain ⟨δ, ε, W_euc, Φ_euc, hδ, hδ_lt, hε, hε_lt, hW_euc_eq, hW_euc_open, hΦ_factor,
      hΦ_euc_cd, hΦ_euc_inj, hΦ_euc_bij, hΦ_euc_open, hS1_open_map, hΦ_euc_Ω, _hΦ_euc_core⟩ :=
    exists_glued_selfPlumbed_embedding_4D S_E S_M
      (fun u hu v hv huv heq => (hFm_dp_iff u hu v hv huv).mp heq)
      (fun u hu v hv huv heq => (hdp_iff u hu v hv huv).mp heq)
      hΩ_open hΩ_core'
  -- Step 3: Pull back to `ℂ × ℂ` and build `stage₀` inside `U_in ∩ U_squeeze_src`, then squeeze into `B_box`.
  let D_dom : Set Euc4 := euc2ProdToEuc4 '' (ball (0 : Euc2) (1 + δ) ×ˢ ball (0 : Euc2) ε)
  let W₀ : Set OAI.DifferentialTopology.Handles.complexTwoSpace := complexTwoToEuc4CLE_A8 ⁻¹' W_euc
  let Φ₀ : OAI.DifferentialTopology.Handles.complexTwoSpace → M := Φ_euc ∘ complexTwoToEuc4CLE_A8
  have hW₀_open : IsOpen W₀ := hW_euc_open.preimage complexTwoToEuc4CLE_A8.continuous
  let D_in : Set Euc4 := euc2ProdToEuc4 '' (ball (0 : Euc2) 1 ×ˢ ball (0 : Euc2) ε)
  have hD_in_open : IsOpen D_in := by
    have heq : D_in = euc2ProdToEuc4CLE_A8.symm ⁻¹' (ball (0 : Euc2) 1 ×ˢ ball (0 : Euc2) ε) := by
      ext x; constructor
      · rintro ⟨p, hp, rfl⟩; simpa using hp
      · intro hx; exact ⟨euc4ToEuc2Prod x, hx, euc2ProdToEuc4_euc4ToEuc2Prod x⟩
    rw [heq]; exact (isOpen_ball.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
  have hD_in_sub : D_in ⊆ D_dom := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact ⟨(u, v), ⟨ball_subset_ball (by linarith) hu, hv⟩, rfl⟩
  let U_in : Set OAI.DifferentialTopology.Handles.complexTwoSpace :=
    complexTwoToEuc4CLE_A8 ⁻¹' (S_E.F_tilde '' D_in)
  have hU_in_open : IsOpen U_in :=
    (hS1_open_map D_in hD_in_sub hD_in_open).preimage complexTwoToEuc4CLE_A8.continuous
  have hU_in_sub_W₀ : U_in ⊆ W₀ := by
    intro p hp; rw [Set.mem_preimage, hW_euc_eq]
    exact Set.image_mono hD_in_sub hp
  have hU_in_maps : MapsTo (OAIBridge.multiKinkCore σ) (ball (0 : ℂ) 1) U_in := by
    intro z hz
    obtain ⟨u, hu_lt, hFu⟩ := hFm_core_surj z (mem_ball_zero_iff.mp hz)
    change complexTwoToEuc4CLE_A8 (OAIBridge.multiKinkCore σ z) ∈ S_E.F_tilde '' D_in
    refine ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨mem_ball_zero_iff.mpr hu_lt, mem_ball_self hε⟩, rfl⟩, ?_⟩
    rw [S_E.core_eq u (by rw [mem_ball_zero_iff]; linarith [S_E.hδ₀]), hFu]
  let U_sq_src : Set OAI.DifferentialTopology.Handles.complexTwoSpace :=
    (ball (0 : ℂ) (7 / 8) ×ˢ ball (0 : ℂ) (1 / 2)) ∪ (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_1)
  have hU_sq_open : IsOpen U_sq_src :=
    (isOpen_ball.prod isOpen_ball).union (isOpen_ball.prod isOpen_ball)
  have hU_sq_maps : MapsTo (OAIBridge.multiKinkCore σ) (ball (0 : ℂ) 1) U_sq_src := by
    intro z hz
    by_cases hex : ∃ i : Fin k, z ∈ closedBall (OAIBridge.multiKinkCenter k i) (OAIBridge.multiKinkRadius k)
    · obtain ⟨i, hi⟩ := hex
      obtain ⟨hfst, hsnd⟩ := OAIBridge.multiKinkCore_maps_disk σ hi
      exact Or.inl ⟨ball_subset_ball (by norm_num) (OAIBridge.multiKink_disk_subset_half i hfst),
        mem_ball_zero_iff.mpr (lt_of_lt_of_le hsnd (by linarith [OAIBridge.multiKinkRadius_le_eighth k]))⟩
    · push Not at hex
      have hpl : OAIBridge.multiKinkCore σ z = (z, 0) := by
        unfold OAIBridge.multiKinkCore; rw [dite_eq_right (by push Not; exact hex)]
      rw [hpl]
      exact Or.inr ⟨hz, mem_ball_self hε_1⟩
  let U_int_pre : Set OAI.DifferentialTopology.Handles.complexTwoSpace := U_in ∩ Φ₀ ⁻¹' Ω_int
  have hΦ₀_cont : ContinuousOn Φ₀ W₀ :=
    (hΦ_euc_cd.continuousOn.comp complexTwoToEuc4CLE_A8.continuous.continuousOn (fun _ hx => hx))
  have hU_int_pre_open : IsOpen U_int_pre := by
    have h1 := hΦ₀_cont.isOpen_inter_preimage hW₀_open hΩ_int_open
    rw [show U_int_pre = U_in ∩ (W₀ ∩ Φ₀ ⁻¹' Ω_int) by
      ext x; exact ⟨fun h => ⟨h.1, hU_in_sub_W₀ h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩]
    exact hU_in_open.inter h1
  have hU_int_pre_maps : MapsTo (OAIBridge.multiKinkCore σ) (ball (0 : ℂ) 1) U_int_pre := by
    intro z hz
    refine ⟨hU_in_maps hz, ?_⟩
    obtain ⟨u, hu_lt, hFu⟩ := hFm_core_surj z (mem_ball_zero_iff.mp hz)
    have hD0 : euc2ProdToEuc4 (u, 0) ∈ D_dom :=
      ⟨(u, 0), ⟨mem_ball_zero_iff.mpr (by linarith), mem_ball_self hε⟩, rfl⟩
    change Φ_euc (complexTwoToEuc4CLE_A8 (OAIBridge.multiKinkCore σ z)) ∈ Ω_int
    rw [← hFu, ← S_E.core_eq u (by rw [mem_ball_zero_iff]; linarith [S_E.hδ₀]),
      hΦ_factor _ hD0, S_M.core_eq u (by rw [mem_ball_zero_iff]; linarith [S_M.hδ₀])]
    exact hΩ_int_core u hu_lt
  -- Step 3b: Choose the squeeze factor `s` small enough to also land in `B_box ∩ D_o ⁻¹' U_int_model`.
  let U_pre_D : Set OAI.DifferentialTopology.Handles.complexTwoSpace := B_box ∩ D_o ⁻¹' U_int_model
  have hD_cont_B : ContinuousOn D_o B_box :=
    fun x hx => (hB_ld x hx).smoothAt.continuousAt.continuousWithinAt
  have hU_pre_D_open : IsOpen U_pre_D :=
    hD_cont_B.isOpen_inter_preimage hB_open hU_model_open
  have hzero_sub_preD : OAI.DifferentialTopology.Handles.zeroSlice (ball (0 : ℂ) 1) ⊆ U_pre_D := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    have hw0 : w = 0 := hw
    subst hw0
    exact ⟨⟨ball_subset_ball (by linarith) hz, mem_ball_self hε_1⟩,
      hU_model_disk (mem_image_of_mem D_o ⟨hz, rfl⟩)⟩
  have hK78_comp : IsCompact (closedBall (0 : ℂ) (7 / 8) ×ˢ ({(0 : ℂ)} : Set ℂ)) :=
    (isCompact_closedBall _ _).prod isCompact_singleton
  have hK78_sub : closedBall (0 : ℂ) (7 / 8) ×ˢ ({(0 : ℂ)} : Set ℂ) ⊆ U_pre_D :=
    (prod_mono (closedBall_subset_ball (by norm_num)) Subset.rfl).trans hzero_sub_preD
  obtain ⟨ρ_u, hρ_u, hthick_u⟩ := hK78_comp.exists_thickening_subset_open hU_pre_D_open hK78_sub
  let s : ℝ := min (min ε_1 (ρ_u / 2)) 1
  have hs_pos : 0 < s := lt_min (lt_min hε_1 (half_pos hρ_u)) one_pos
  have hs_le1 : s ≤ 1 := min_le_right _ _
  have hs_le_ε1 : s ≤ ε_1 := (min_le_left _ _).trans (min_le_left _ _)
  have hs_le_ρu : s ≤ ρ_u / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hsq_diffeo := isDiffeomorphism_squeezeNormal_A8 hs_pos hs_le1
  let U_pre_model : Set OAI.DifferentialTopology.Handles.complexTwoSpace :=
    squeezeNormal_A8 s ⁻¹' U_pre_D
  have hU_pre_model_open : IsOpen U_pre_model :=
    hU_pre_D_open.preimage (contDiff_squeezeNormal_A8 s).continuous
  have hU_pre_model_maps : MapsTo (OAIBridge.multiKinkCore σ) (ball (0 : ℂ) 1) U_pre_model := by
    intro z hz
    change squeezeNormal_A8 s (OAIBridge.multiKinkCore σ z) ∈ U_pre_D
    by_cases hex : ∃ i : Fin k, z ∈ closedBall (OAIBridge.multiKinkCenter k i) (OAIBridge.multiKinkRadius k)
    · obtain ⟨i, hi⟩ := hex
      obtain ⟨hfst, hsnd⟩ := OAIBridge.multiKinkCore_maps_disk σ hi
      have h1 : ‖(OAIBridge.multiKinkCore σ z).1‖ < 7 / 8 :=
        mem_ball_zero_iff.mp (ball_subset_ball (by norm_num) (OAIBridge.multiKink_disk_subset_half i hfst))
      have h2 : ‖(OAIBridge.multiKinkCore σ z).2‖ < 1 / 2 :=
        lt_of_lt_of_le hsnd (by linarith [OAIBridge.multiKinkRadius_le_eighth k])
      apply hthick_u
      rw [Metric.mem_thickening_iff]
      refine ⟨((OAIBridge.multiKinkCore σ z).1, 0),
        ⟨mem_closedBall_zero_iff.mpr h1.le, rfl⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simp [squeezeNormal_A8, hρ_u], ?_⟩
      change dist (squeezeFactor_A8 s (OAIBridge.multiKinkCore σ z).1 • (OAIBridge.multiKinkCore σ z).2) 0 < ρ_u
      rw [dist_zero_right, squeezeFactor_A8_eq_s_of_le s h1.le, norm_smul, Real.norm_of_nonneg hs_pos.le]
      nlinarith [norm_nonneg (OAIBridge.multiKinkCore σ z).2]
    · push Not at hex
      have hpl : OAIBridge.multiKinkCore σ z = (z, 0) := by
        unfold OAIBridge.multiKinkCore; rw [dite_eq_right (by push Not; exact hex)]
      rw [hpl]
      have hsq0 : squeezeNormal_A8 s (z, 0) = (z, 0) := by simp [squeezeNormal_A8]
      rw [hsq0]
      exact hzero_sub_preD ⟨hz, rfl⟩
  obtain ⟨stage₀, hst0_germ, hst0_int, hst0_ncard⟩ :=
    OAIBridge.exists_multiKink_towerStage σ ((hU_int_pre_open.inter hU_sq_open).inter hU_pre_model_open)
      (fun z hz => ⟨⟨hU_int_pre_maps hz, hU_sq_maps hz⟩, hU_pre_model_maps hz⟩)
  -- Collar agreement of `Φ₀` with `f.extMap ∘ complexTwoToEuc4CLE_A8` (since `boolSignSum σ = 0`!).
  let η_col : ℝ := min (min S_E.η S_M.η) η_m
  have hη_col_pos : 0 < η_col := lt_min (lt_min S_E.hη0 S_M.hη0) hη_m0
  let U_att : Set OAI.DifferentialTopology.Handles.complexTwoSpace :=
    {p | 1 - η_col < ‖p.1‖ ∧ ‖p.1‖ < 1 + δ ∧ ‖p.2‖ < ε}
  have hU_att_open : IsOpen U_att :=
    (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
      ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))
  have hatt_sub_U : OAI.DifferentialTopology.Handles.attachingCircle ⊆ U_att := by
    rintro p hp
    rw [OAI.DifferentialTopology.Handles.attachingCircle_iff] at hp
    exact ⟨by linarith [hp.1], by linarith [hp.1], by simp [hp.2, hε]⟩
  have hU_att_D : ∀ p ∈ U_att, complexTwoToEuc4CLE_A8 p ∈ D_dom := by
    intro p hp
    refine ⟨(complexToEuc2CLE_A8 p.1, complexToEuc2CLE_A8 p.2), ⟨?_, ?_⟩, rfl⟩
    · rw [mem_ball_zero_iff, complexToEuc2CLE_A8_norm]; exact hp.2.1
    · rw [mem_ball_zero_iff, complexToEuc2CLE_A8_norm]; exact hp.2.2
  have hSE_att : ∀ p ∈ U_att, S_E.F_tilde (complexTwoToEuc4CLE_A8 p) = complexTwoToEuc4CLE_A8 p := by
    intro p hp
    have h1 : complexToEuc2CLE_A8 p.1 ∈ ball (0 : Euc2) (1 + S_E.δ₀) := by
      rw [mem_ball_zero_iff, complexToEuc2CLE_A8_norm]
      exact hp.2.1.trans (by linarith [lt_of_lt_of_le hδ_lt (min_le_left _ _)])
    have h2 : 1 - S_E.η ≤ ‖complexToEuc2CLE_A8 p.1‖ := by
      rw [complexToEuc2CLE_A8_norm]
      have : η_col ≤ S_E.η := (min_le_left _ _).trans (min_le_left _ _)
      linarith [hp.1]
    have h3 : complexToEuc2CLE_A8 p.2 ∈ ball (0 : Euc2) S_E.ε_tilde := by
      rw [mem_ball_zero_iff, complexToEuc2CLE_A8_norm]
      exact hp.2.2.trans (lt_of_lt_of_le hε_lt (min_le_left _ _))
    rw [complexTwoToEuc4CLE_A8_apply, S_E.outer_eq _ h1 h2 _ h3, ← complexTwoToEuc4CLE_A8_apply]
    have hp1m : 1 - η_m ≤ ‖p.1‖ := by
      have : η_col ≤ η_m := min_le_right _ _
      linarith [hp.1]
    rw [hFm_outer p.1 p.2 hp1m, hsum_zero, mul_zero, rotateNormal_circlePow_zero]
  have hSM_att : ∀ p ∈ U_att, S_M.F_tilde (complexTwoToEuc4CLE_A8 p) = f.extMap (complexTwoToEuc4CLE_A8 p) := by
    intro p hp
    have h1 : complexToEuc2CLE_A8 p.1 ∈ ball (0 : Euc2) (1 + S_M.δ₀) := by
      rw [mem_ball_zero_iff, complexToEuc2CLE_A8_norm]
      exact hp.2.1.trans (by linarith [lt_of_lt_of_le hδ_lt (min_le_right _ _)])
    have h2 : 1 - S_M.η ≤ ‖complexToEuc2CLE_A8 p.1‖ := by
      rw [complexToEuc2CLE_A8_norm]
      have : η_col ≤ S_M.η := (min_le_left _ _).trans (min_le_right _ _)
      linarith [hp.1]
    have h3 : complexToEuc2CLE_A8 p.2 ∈ ball (0 : Euc2) S_M.ε_tilde := by
      rw [mem_ball_zero_iff, complexToEuc2CLE_A8_norm]
      exact hp.2.2.trans (lt_of_lt_of_le hε_lt (min_le_right _ _))
    rw [complexTwoToEuc4CLE_A8_apply, S_M.outer_eq _ h1 h2 _ h3]
  have hΦ₀_att : ∀ p ∈ U_att, Φ₀ p = f.extMap (complexTwoToEuc4CLE_A8 p) := by
    intro p hp
    dsimp only [Φ₀, Function.comp_apply]
    have hEq := hΦ_factor (complexTwoToEuc4CLE_A8 p) (hU_att_D p hp)
    rw [hSE_att p hp, hSM_att p hp] at hEq
    exact hEq
  have hatt_sub_W₀ : OAI.DifferentialTopology.Handles.attachingCircle ⊆ W₀ := by
    intro p hp
    have hpU := hatt_sub_U hp
    change complexTwoToEuc4CLE_A8 p ∈ W_euc
    rw [hW_euc_eq, ← hSE_att p hpU]
    exact mem_image_of_mem _ (hU_att_D p hpU)
  have hst0_supp_W₀ : stage₀.support ⊆ W₀ := by
    have hbdy0 : stage₀.surface.attachingBoundary.support = OAI.DifferentialTopology.Handles.attachingCircle := by
      change stage₀.surface.attachingBoundary.chart '' OAI.DifferentialTopology.Handles.attachingCircle = _
      rw [Set.EqOn.image_eq (fun x hx => (hst0_germ.filter_mono (nhds_le_nhdsSet hx)).eq_of_nhds), image_id]
    rw [stage₀.support_eq_union, hbdy0]
    exact union_subset ((hst0_int.trans inter_subset_left).trans
      (inter_subset_left.trans (inter_subset_left.trans hU_in_sub_W₀))) hatt_sub_W₀
  -- Step 4: Apply `squeezeNormal_A8 s` to move `stage₀` inside `(ball 0 1 ×ˢ ball 0 ε_1) ∩ U_pre_D ⊆ B_box`.
  let stage_sq : OAI.DifferentialTopology.Handles.TowerStage .partiallyCapped := stage₀.map hsq_diffeo
  have hsq_maps_src : MapsTo (squeezeNormal_A8 s) U_sq_src (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_1) := by
    rintro p (⟨hp1, hp2⟩ | ⟨hp1, hp2⟩)
    · refine ⟨ball_subset_ball (by norm_num) hp1, ?_⟩
      rw [mem_ball_zero_iff] at hp1 hp2 ⊢
      change ‖squeezeFactor_A8 s p.1 • p.2‖ < ε_1
      rw [squeezeFactor_A8_eq_s_of_le s hp1.le, norm_smul, Real.norm_of_nonneg hs_pos.le]
      nlinarith [norm_nonneg p.2]
    · refine ⟨hp1, ?_⟩
      rw [mem_ball_zero_iff] at hp2 ⊢
      change ‖squeezeFactor_A8 s p.1 • p.2‖ < ε_1
      rw [norm_smul, Real.norm_of_nonneg (squeezeFactor_A8_pos hs_pos hs_le1 p.1).le]
      nlinarith [squeezeFactor_A8_le_one hs_le1 p.1, norm_nonneg p.2]
  have hst_sq_int_eq : stage_sq.interiorSupport = squeezeNormal_A8 s '' stage₀.interiorSupport := by
    rw [stage_sq.interiorSupport_eq, stage₀.interiorSupport_eq, stage₀.map_W]
    have hbdy : stage_sq.surface.attachingBoundary.support =
        squeezeNormal_A8 s '' stage₀.surface.attachingBoundary.support := by
      change (squeezeNormal_A8 s ∘ stage₀.surface.attachingBoundary.chart) ''
        OAI.DifferentialTopology.Handles.attachingCircle = _
      rw [image_comp]; rfl
    rw [hbdy, image_sdiff hsq_diffeo.bijective.1]
  have hst_sq_int : stage_sq.interiorSupport ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_1 := by
    rw [hst_sq_int_eq]
    exact image_subset_iff.mpr (fun x hx => hsq_maps_src (hst0_int hx).1.2)
  have hst_sq_preD : stage_sq.interiorSupport ⊆ U_pre_D := by
    rw [hst_sq_int_eq]
    exact image_subset_iff.mpr (fun x hx => (hst0_int hx).2)
  have hst_sq_germ : OAI.DifferentialTopology.Handles.SameBoundaryGerm
      stage_sq.surface.attachingBoundary.chart id :=
    (hst0_germ.fun_comp (squeezeNormal_A8 s)).trans (squeezeNormal_A8_sameBoundaryGerm s)
  have hst_sq_supp_B : stage_sq.support ⊆ B_box := by
    have hbdysq : stage_sq.surface.attachingBoundary.support = OAI.DifferentialTopology.Handles.attachingCircle := by
      change stage_sq.surface.attachingBoundary.chart '' OAI.DifferentialTopology.Handles.attachingCircle = _
      rw [Set.EqOn.image_eq (fun x hx => (hst_sq_germ.filter_mono (nhds_le_nhdsSet hx)).eq_of_nhds), image_id]
    rw [stage_sq.support_eq_union, hbdysq]
    refine union_subset (hst_sq_int.trans (prod_mono (ball_subset_ball (by linarith)) Subset.rfl)) ?_
    rintro p hp
    rw [OAI.DifferentialTopology.Handles.attachingCircle_iff] at hp
    exact ⟨mem_ball_zero_iff.mpr (by linarith [hp.1]), by simp [hp.2, hε_1]⟩
  let W_sq : Set OAI.DifferentialTopology.Handles.complexTwoSpace :=
    (squeezeNormal_A8 s '' W₀) ∩ B_box
  have hW_sq_open : IsOpen W_sq := (hsq_diffeo.isOpen W₀ hW₀_open).inter hB_open
  have hst_sq_supp_W : stage_sq.support ⊆ W_sq := by
    refine subset_inter ?_ hst_sq_supp_B
    rw [stage₀.map_W]
    exact image_mono hst0_supp_W₀
  let Φ_sq : OAI.DifferentialTopology.Handles.complexTwoSpace → M := Φ₀ ∘ squeezeNormalInv_A8 s
  have hΦ_sq_att : Φ_sq =ᶠ[𝓝ˢ OAI.DifferentialTopology.Handles.attachingCircle]
      (f.extMap ∘ complexTwoToEuc4CLE_A8) := by
    have hop15 : IsOpen {p : OAI.DifferentialTopology.Handles.complexTwoSpace | (15 / 16 : ℝ) < ‖p.1‖} :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
    have hsub15 : OAI.DifferentialTopology.Handles.attachingCircle ⊆
        {p : OAI.DifferentialTopology.Handles.complexTwoSpace | (15 / 16 : ℝ) < ‖p.1‖} := by
      rintro p hp; rw [OAI.DifferentialTopology.Handles.attachingCircle_iff] at hp
      change (15 / 16 : ℝ) < ‖p.1‖; linarith [hp.1]
    filter_upwards [hU_att_open.mem_nhdsSet.mpr hatt_sub_U, hop15.mem_nhdsSet.mpr hsub15] with p hpU hp15
    dsimp only [Φ_sq, Function.comp_apply]
    rw [squeezeNormalInv_A8_eq_id_of_ge s hp15.le, hΦ₀_att p hpU]
  have hΦ_sq_int : Φ_sq '' stage_sq.interiorSupport ⊆ Ω_int := by
    rw [hst_sq_int_eq]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    dsimp only [Φ_sq, Function.comp_apply]
    rw [squeezeNormalInv_left_A8 hs_pos hs_le1]
    exact (hst0_int hx).1.1.2
  -- Step 5: Push `(stage_sq, W_sq, Φ_sq)` forward by `D_o` via `towerStageMapOnConvexOpen_A8`!
  let stage : OAI.DifferentialTopology.Handles.TowerStage .partiallyCapped :=
    towerStageMapOnConvexOpen_A8 stage_sq hB_conv h0_B hB_ld hB_inj hst_sq_supp_B
  let W : Set OAI.DifferentialTopology.Handles.complexTwoSpace := D_o '' W_sq
  have hD_openMap : ∀ U ⊆ B_box, IsOpen U → IsOpen (D_o '' U) := by
    intro U hU hUo
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    exact (hB_ld x (hU hx)).image_mem_nhds (hUo.mem_nhds hx)
  have hW_open : IsOpen W := hD_openMap W_sq inter_subset_right hW_sq_open
  -- Smooth inverse `D_inv` on `D_o '' B_box` via `Function.invFunOn D_o B_box`!
  let D_inv : OAI.DifferentialTopology.Handles.complexTwoSpace →
      OAI.DifferentialTopology.Handles.complexTwoSpace :=
    Function.invFunOn D_o B_box
  have hD_inv_left : ∀ x ∈ B_box, D_inv (D_o x) = x := fun x hx =>
    hB_inj.leftInvOn_invFunOn hx
  have hD_inv_right : ∀ y ∈ D_o '' B_box, D_o (D_inv y) = y := fun y hy =>
    Function.invFunOn_eq hy
  have hD_inv_maps : MapsTo D_inv (D_o '' B_box) B_box := fun _ ⟨x, hx, hEq⟩ =>
    hEq ▸ (hD_inv_left x hx).symm ▸ hx
  have hD_inv_cd : ContDiffOn ℝ ∞ D_inv (D_o '' B_box) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨v, hv⟩ := (hB_ld x hx).inverseGerms
    have hEq_nhd : D_inv =ᶠ[𝓝 (D_o x)] v := by
      have hU_mem : D_o '' B_box ∈ 𝓝 (D_o x) := (hD_openMap B_box Subset.rfl hB_open).mem_nhds (mem_image_of_mem _ hx)
      have hv_in : ∀ᶠ z in 𝓝 (D_o x), v z ∈ B_box :=
        hv.inverseSmoothAt.continuousAt.eventually (hB_open.mem_nhds (by rw [hv.leftInverse_apply]; exact hx))
      filter_upwards [hU_mem, hv_in, hv.rightInverseNear] with z _ hzv hDvz
      have hDvz' : D_o (v z) = z := hDvz
      calc D_inv z = D_inv (D_o (v z)) := by rw [hDvz']
        _ = v z := hD_inv_left _ hzv
    exact (hv.inverseSmoothAt.contDiffAt.congr_of_eventuallyEq hEq_nhd).contDiffWithinAt
  let Φ : OAI.DifferentialTopology.Handles.complexTwoSpace → M := Φ_sq ∘ D_inv
  have hΦ_eq_on_B : ∀ x ∈ B_box, Φ (D_o x) = Φ_sq x := fun x hx => by
    dsimp only [Φ, Function.comp_apply]; rw [hD_inv_left x hx]
  have hΦ_sq_cd : ContMDiffOn (𝓘(ℝ, OAI.DifferentialTopology.Handles.complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_sq W_sq := by
    have hΦ₀_cd : ContMDiffOn (𝓘(ℝ, OAI.DifferentialTopology.Handles.complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ₀ W₀ :=
      hΦ_euc_cd.comp complexTwoToEuc4CLE_A8.contDiff.contMDiff.contMDiffOn (fun _ hx => hx)
    refine hΦ₀_cd.comp (contDiff_squeezeNormalInv_A8 hs_pos hs_le1).contMDiff.contMDiffOn ?_
    rintro _ ⟨⟨x, hxW₀, rfl⟩, _⟩
    change squeezeNormalInv_A8 s (squeezeNormal_A8 s x) ∈ W₀
    rw [squeezeNormalInv_left_A8 hs_pos hs_le1]
    exact hxW₀
  have hΦ_cd : ContMDiffOn (𝓘(ℝ, OAI.DifferentialTopology.Handles.complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W := by
    refine hΦ_sq_cd.comp (hD_inv_cd.contMDiffOn.mono (image_mono inter_subset_right)) ?_
    rintro _ ⟨x, hx, rfl⟩
    change D_inv (D_o x) ∈ W_sq
    rw [hD_inv_left x hx.2]
    exact hx
  have hΦ_sq_inj : InjOn Φ_sq W_sq := by
    intro y₁ hy₁ y₂ hy₂ heq
    have h1 : squeezeNormalInv_A8 s y₁ ∈ W₀ := by
      rcases hy₁.1 with ⟨x₁, hx₁, rfl⟩; rwa [squeezeNormalInv_left_A8 hs_pos hs_le1]
    have h2 : squeezeNormalInv_A8 s y₂ ∈ W₀ := by
      rcases hy₂.1 with ⟨x₂, hx₂, rfl⟩; rwa [squeezeNormalInv_left_A8 hs_pos hs_le1]
    have hinj0 := complexTwoToEuc4CLE_A8.injective (hΦ_euc_inj h1 h2 heq)
    exact (squeezeNormalInv_right_A8 hs_pos hs_le1).injective hinj0
  have hΦ_inj : InjOn Φ W := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ heq
    rw [hΦ_eq_on_B x₁ hx₁.2, hΦ_eq_on_B x₂ hx₂.2] at heq
    rw [hΦ_sq_inj hx₁ hx₂ heq]
  have hsq_inv_bij : ∀ z : OAI.DifferentialTopology.Handles.complexTwoSpace,
      Function.Bijective (fderiv ℝ (squeezeNormalInv_A8 s) z) := fun z => by
    have hcd1 := (contDiff_squeezeNormal_A8 s).differentiable (by simp)
    have hcd2 := (contDiff_squeezeNormalInv_A8 hs_pos hs_le1).differentiable (by simp)
    have hLR : (fderiv ℝ (squeezeNormal_A8 s) (squeezeNormalInv_A8 s z)).comp
        (fderiv ℝ (squeezeNormalInv_A8 s) z) = ContinuousLinearMap.id ℝ _ := by
      have hc := ((hcd1 _).hasFDerivAt.comp z (hcd2 z).hasFDerivAt).fderiv
      have heq : squeezeNormal_A8 s ∘ squeezeNormalInv_A8 s = id := funext (squeezeNormalInv_right_A8 hs_pos hs_le1)
      rw [heq, fderiv_id] at hc; exact hc.symm
    have hRL : (fderiv ℝ (squeezeNormalInv_A8 s) (squeezeNormal_A8 s (squeezeNormalInv_A8 s z))).comp
        (fderiv ℝ (squeezeNormal_A8 s) (squeezeNormalInv_A8 s z)) = ContinuousLinearMap.id ℝ _ := by
      have hc := ((hcd2 _).hasFDerivAt.comp (squeezeNormalInv_A8 s z) (hcd1 _).hasFDerivAt).fderiv
      have heq : squeezeNormalInv_A8 s ∘ squeezeNormal_A8 s = id := funext (squeezeNormalInv_left_A8 hs_pos hs_le1)
      rw [heq, fderiv_id] at hc; exact hc.symm
    rw [squeezeNormalInv_right_A8 hs_pos hs_le1] at hRL
    exact ⟨Function.LeftInverse.injective (fun v => congrArg (fun L => L v) hLR),
      Function.RightInverse.surjective (fun v => congrArg (fun L => L v) hRL)⟩
  have hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y) := by
    rintro _ ⟨x, hx, rfl⟩
    have hΦsq_diff : DifferentiableAt ℝ (chartAt Euc4 (Φ (D_o x)) ∘ Φ_sq) x := by
      rw [hΦ_eq_on_B x hx.2]
      have hcd : ContMDiffAt (𝓘(ℝ, OAI.DifferentialTopology.Handles.complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (Φ_sq x) ∘ Φ_sq) x :=
        ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ_sq x)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hΦ_sq_cd.contMDiffAt (hW_sq_open.mem_nhds hx))
      exact (contMDiffAt_iff_contDiffAt.mp hcd).differentiableAt (by simp)
    have hDinv_diff : DifferentiableAt ℝ D_inv (D_o x) :=
      (hD_inv_cd.contDiffAt ((hD_openMap B_box Subset.rfl hB_open).mem_nhds (mem_image_of_mem _ hx.2))).differentiableAt (by simp)
    have hDinv_bij : Function.Bijective (fderiv ℝ D_inv (D_o x)) := by
      have hD_diff : DifferentiableAt ℝ D_o x := (hB_ld x hx.2).smoothAt.contDiffAt.differentiableAt (by simp)
      have hLR : (fderiv ℝ D_inv (D_o x)).comp (fderiv ℝ D_o x) = ContinuousLinearMap.id ℝ _ := by
        have hev : (D_inv ∘ D_o) =ᶠ[𝓝 x] id :=
          Filter.eventually_of_mem (hB_open.mem_nhds hx.2) fun z hz => hD_inv_left z hz
        have hc := (hDinv_diff.hasFDerivAt.comp x hD_diff.hasFDerivAt).fderiv
        rw [hev.fderiv_eq, fderiv_id] at hc; exact hc.symm
      have hRL : (fderiv ℝ D_o x).comp (fderiv ℝ D_inv (D_o x)) = ContinuousLinearMap.id ℝ _ := by
        have hev : (D_o ∘ D_inv) =ᶠ[𝓝 (D_o x)] id :=
          Filter.eventually_of_mem ((hD_openMap B_box Subset.rfl hB_open).mem_nhds (mem_image_of_mem _ hx.2))
            fun z hz => hD_inv_right z hz
        have hc := ((hD_inv_left x hx.2 ▸ hD_diff).hasFDerivAt.comp (D_o x) hDinv_diff.hasFDerivAt).fderiv
        rw [hev.fderiv_eq, fderiv_id] at hc
        simpa [hD_inv_left x hx.2] using hc.symm
      exact ⟨Function.LeftInverse.injective (fun w => congrArg (fun L => L w) hRL),
        Function.RightInverse.surjective (fun w => congrArg (fun L => L w) hLR)⟩
    have hΦsq_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sq x) ∘ Φ_sq) x) := by
      let u0 := squeezeNormalInv_A8 s x
      have hu0 : u0 ∈ W₀ := by
        rcases hx.1 with ⟨z, hz, rfl⟩
        change squeezeNormalInv_A8 s (squeezeNormal_A8 s z) ∈ W₀
        rw [squeezeNormalInv_left_A8 hs_pos hs_le1]; exact hz
      have h1 : DifferentiableAt ℝ (chartAt Euc4 (Φ_euc (complexTwoToEuc4CLE_A8 u0)) ∘ Φ_euc)
          (complexTwoToEuc4CLE_A8 u0) := by
        have hcd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
            (chartAt Euc4 (Φ_euc (complexTwoToEuc4CLE_A8 u0)) ∘ Φ_euc) (complexTwoToEuc4CLE_A8 u0) :=
          ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ_euc (complexTwoToEuc4CLE_A8 u0))).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            (hΦ_euc_cd.contMDiffAt (hW_euc_open.mem_nhds hu0))
        exact (contMDiffAt_iff_contDiffAt.mp hcd).differentiableAt (by simp)
      have h2 := h1.hasFDerivAt.comp u0 complexTwoToEuc4CLE_A8.hasFDerivAt
      have h3 := h2.comp x ((contDiff_squeezeNormalInv_A8 hs_pos hs_le1).differentiable (by simp) x).hasFDerivAt
      have hfn : (chartAt Euc4 (Φ_sq x) ∘ Φ_sq) =
          (((chartAt Euc4 (Φ_euc (complexTwoToEuc4CLE_A8 u0)) ∘ Φ_euc) ∘ ⇑complexTwoToEuc4CLE_A8) ∘
            squeezeNormalInv_A8 s) := rfl
      rw [hfn, h3.fderiv]
      exact (hΦ_euc_bij _ hu0).comp (complexTwoToEuc4CLE_A8.bijective.comp (hsq_inv_bij x))
    have hΦsq_diff' : DifferentiableAt ℝ (chartAt Euc4 (Φ (D_o x)) ∘ Φ_sq) (D_inv (D_o x)) := by
      rw [hD_inv_left x hx.2]; exact hΦsq_diff
    have hcomp := (hΦsq_diff'.hasFDerivAt.comp (D_o x) hDinv_diff.hasFDerivAt).fderiv
    have hfn2 : (chartAt Euc4 (Φ (D_o x)) ∘ Φ) = (chartAt Euc4 (Φ (D_o x)) ∘ Φ_sq) ∘ D_inv := rfl
    rw [hfn2, hcomp, hD_inv_left x hx.2, hΦ_eq_on_B x hx.2]
    exact hΦsq_bij.comp hDinv_bij
  have hΦ_open : ∀ U ⊆ W, IsOpen U → IsOpen (Φ '' U) := by
    intro U hUW hUo
    let U_pre := D_o ⁻¹' U ∩ W_sq
    have hU_pre_open : IsOpen U_pre := by
      have hD_cont : ContinuousOn D_o B_box :=
        fun x hx => (hB_ld x hx).smoothAt.continuousAt.continuousWithinAt
      have hpre := hD_cont.isOpen_inter_preimage hB_open hUo
      rw [show U_pre = (B_box ∩ D_o ⁻¹' U) ∩ W_sq by
        ext x; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h2.2, h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩⟩]
      exact hpre.inter hW_sq_open
    have hΦU_eq : Φ '' U = Φ_euc '' (complexTwoToEuc4CLE_A8 '' (squeezeNormalInv_A8 s '' U_pre)) := by
      ext m; constructor
      · rintro ⟨y, hyU, rfl⟩
        obtain ⟨x, hxW, rfl⟩ := hUW hyU
        exact ⟨complexTwoToEuc4CLE_A8 (squeezeNormalInv_A8 s x),
          ⟨squeezeNormalInv_A8 s x, ⟨x, ⟨hyU, hxW⟩, rfl⟩, rfl⟩, (hΦ_eq_on_B x hxW.2).symm⟩
      · rintro ⟨_, ⟨_, ⟨x, ⟨hxU, hxW⟩, rfl⟩, rfl⟩, rfl⟩
        exact ⟨D_o x, hxU, hΦ_eq_on_B x hxW.2⟩
    rw [hΦU_eq]
    apply hΦ_euc_open
    · rintro _ ⟨_, ⟨x, ⟨_, hxW⟩, rfl⟩, rfl⟩
      rcases hxW.1 with ⟨z, hz, rfl⟩
      rw [squeezeNormalInv_left_A8 hs_pos hs_le1]
      exact hz
    · have hsq_inv_diffeo : OAI.DifferentialTopology.IsDiffeomorphism (squeezeNormalInv_A8 s) :=
        hsq_diffeo.flip (squeezeNormalInv_left_A8 hs_pos hs_le1)
      exact complexTwoToEuc4CLE_A8.toHomeomorph.isOpenMap _ (hsq_inv_diffeo.isOpen _ hU_pre_open)
  have hΦ_img_eq : Φ '' W = Φ_sq '' W_sq := by
    ext m; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (hΦ_eq_on_B x hx.2).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨D_o x, mem_image_of_mem _ hx, hΦ_eq_on_B x hx.2⟩
  have hΦ_Ω : Φ '' W ⊆ Ω := by
    rw [hΦ_img_eq]
    rintro _ ⟨x, hx, rfl⟩
    rcases hx.1 with ⟨z, hzW₀, rfl⟩
    dsimp only [Φ_sq, Φ₀, Function.comp_apply]
    rw [squeezeNormalInv_left_A8 hs_pos hs_le1]
    exact hΦ_euc_Ω (mem_image_of_mem _ hzW₀)
  have hΦ_int : Φ '' stage.interiorSupport ⊆ Ω_int := by
    rw [towerStageMapOnConvexOpen_A8_interiorSupport]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hΦ_eq_on_B x (hst_sq_supp_B (stage_sq.nostrict hx))]
    exact hΦ_sq_int (mem_image_of_mem _ hx)
  -- Collar agreement `Φ =ᶠ[𝓝ˢ g.support] ψ`:
  have hΦ_collar : Φ =ᶠ[𝓝ˢ g.support] ψ := by
    have hB_att : OAI.DifferentialTopology.Handles.attachingCircle ⊆ B_box := by
      rintro p hp; rw [OAI.DifferentialTopology.Handles.attachingCircle_iff] at hp
      exact ⟨mem_ball_zero_iff.mpr (by linarith [hp.1]), by simp [hp.2, hε_1]⟩
    have hU_all : {p : OAI.DifferentialTopology.Handles.complexTwoSpace |
        p ∈ B_box ∧ D_o p = g.chart p ∧ Φ_sq p = f.extMap (complexTwoToEuc4CLE_A8 p) ∧
        ψ (g.chart p) = f.extMap (complexTwoToEuc4CLE_A8 p)} ∈
        𝓝ˢ OAI.DifferentialTopology.Handles.attachingCircle :=
      Filter.inter_mem (hB_open.mem_nhdsSet.mpr hB_att)
        (Filter.inter_mem hD_germ (Filter.inter_mem hΦ_sq_att h_collar))
    obtain ⟨U_open, hU_isOpen, hatt_U, hU_sub⟩ := _root_.mem_nhdsSet_iff_exists.mp hU_all
    have hVg : g.chart '' U_open ∈ 𝓝ˢ g.support := by
      rw [mem_nhdsSet_iff_forall]
      rintro _ ⟨x, hx, rfl⟩
      exact (g.diffeoOn.localDiffeoAt x hx).image_mem_nhds (hU_isOpen.mem_nhds (hatt_U hx))
    refine Filter.eventually_of_mem hVg ?_
    rintro _ ⟨p, hpU, rfl⟩
    obtain ⟨hpB, hDg, hΦsq, hψp⟩ := hU_sub hpU
    rw [← hDg, hΦ_eq_on_B p hpB, hΦsq, hDg, ← hψp]
  -- Exact boundary germ & support & interior containment & site count:
  have hstage_germ : OAI.DifferentialTopology.Handles.SameBoundaryGerm
      stage.surface.attachingBoundary.chart g.chart :=
    (hst_sq_germ.fun_comp D_o).trans hD_germ
  have hstage_supp_W : stage.support ⊆ W := by
    rw [towerStageMapOnConvexOpen_A8_support]
    exact image_mono hst_sq_supp_W
  have hstage_int_box : stage.interiorSupport ⊆ D_o '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_box) := by
    rw [towerStageMapOnConvexOpen_A8_interiorSupport]
    exact image_mono (hst_sq_int.trans (prod_mono Subset.rfl (ball_subset_ball (min_le_left _ _))))
  have hW_sub_box : W ⊆ D_o '' (ball (0 : ℂ) (1 + δ_box) ×ˢ ball (0 : ℂ) ε_box) :=
    image_mono (inter_subset_right.trans
      (prod_mono (ball_subset_ball (by linarith [min_le_left δ_box (ρ_D / 2)]))
        (ball_subset_ball (min_le_left _ _))))
  have hstage_int_model : stage.interiorSupport ⊆ U_int_model := by
    rw [towerStageMapOnConvexOpen_A8_interiorSupport]
    rintro _ ⟨x, hx, rfl⟩
    exact (hst_sq_preD hx).2
  have hstage_bdy_supp : stage.surface.attachingBoundary.support = g.support :=
    hstage_germ.framedCircle_image_eq
  refine ⟨stage, W, Φ, hW_open, hstage_supp_W, hstage_int_box, hstage_int_model, hW_sub_box,
    hΦ_cd, hΦ_inj, hΦ_bij, hΦ_open, hΦ_Ω, hΦ_int, hΦ_collar, hstage_germ, hstage_bdy_supp, ?_⟩
  change 2 * stage₀.surface.sites.sites.ncard = _
  rw [hst0_ncard, h2k_card]
  rfl

/-- Box-localized specialization of `kinkyDisc_oai_stage_in_outletDisk_open_A8`. -/
theorem kinkyDisc_oai_stage_in_outletDisk_A8
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K} (f : CInfFramedDisc b)
    (h_reg : ∀ u ∈ ClosedD2, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (f.extMap (euc2ProdToEuc4 (u, 0))) ∘ f.extMap) (euc2ProdToEuc4 (u, 0))))
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D f u = discCoreMap4D f v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_dp_transv : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D f u = discCoreMap4D f v →
      IsManifoldTransverseAt 4 (discCoreMap4D f) (discCoreMap4D f) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D f u = discCoreMap4D f v →
      discCoreMap4D f u = discCoreMap4D f w → u = v ∨ u = w ∨ v = w)
    (h_bal : discSelfInterSignSum orient f = 0)
    {Ω Ω_int : Set M} (hΩ_open : IsOpen Ω) (hΩ_core : Set.range f.core ⊆ Ω)
    (hΩ_int_open : IsOpen Ω_int)
    (hΩ_int_core : ∀ u : Euc2, ‖u‖ < 1 → f.extMap (euc2ProdToEuc4 (u, 0)) ∈ Ω_int)
    (g : OAI.DifferentialTopology.Handles.FramedCircle)
    (ψ : OAI.DifferentialTopology.Handles.complexTwoSpace → M)
    (h_collar : (ψ ∘ g.chart) =ᶠ[𝓝ˢ OAI.DifferentialTopology.Handles.attachingCircle]
      (f.extMap ∘ complexTwoToEuc4CLE_A8))
    (D_o : OAI.DifferentialTopology.Handles.ambientSelfMap)
    (hD_diffeo : OAI.DifferentialTopology.DiffeoOn D_o
      (OAI.DifferentialTopology.Handles.zeroSlice OAI.DifferentialTopology.Handles.closedUnitDisk))
    (hD_germ : OAI.DifferentialTopology.Handles.SameBoundaryGerm D_o g.chart)
    {δ_box ε_box : ℝ} (hδ_box : 0 < δ_box) (hε_box : 0 < ε_box) :
    ∃ (stage : OAI.DifferentialTopology.Handles.TowerStage .partiallyCapped)
      (W : Set OAI.DifferentialTopology.Handles.complexTwoSpace)
      (Φ : OAI.DifferentialTopology.Handles.complexTwoSpace → M),
      IsOpen W ∧
      stage.support ⊆ W ∧
      stage.interiorSupport ⊆ D_o '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_box) ∧
      W ⊆ D_o '' (ball (0 : ℂ) (1 + δ_box) ×ˢ ball (0 : ℂ) ε_box) ∧
      ContMDiffOn (𝓘(ℝ, OAI.DifferentialTopology.Handles.complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W ∧
      InjOn Φ W ∧
      (∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y)) ∧
      (∀ U ⊆ W, IsOpen U → IsOpen (Φ '' U)) ∧
      Φ '' W ⊆ Ω ∧
      Φ '' stage.interiorSupport ⊆ Ω_int ∧
      Φ =ᶠ[𝓝ˢ g.support] ψ ∧
      OAI.DifferentialTopology.Handles.SameBoundaryGerm
        stage.surface.attachingBoundary.chart g.chart ∧
      stage.surface.attachingBoundary.support = g.support ∧
      2 * stage.surface.sites.sites.ncard = (orderedDPSet4D (discCoreMap4D f)).ncard := by
  obtain ⟨stage, W, Φ, h1, h2, h3, _, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
    kinkyDisc_oai_stage_in_outletDisk_open_A8 orient f h_reg h_dp_open h_dp_transv h_no_triple h_bal
      hΩ_open hΩ_core hΩ_int_open hΩ_int_core g ψ h_collar D_o hD_diffeo hD_germ hδ_box hε_box
      isOpen_univ (subset_univ _)
  exact ⟨stage, W, Φ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

end

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.isDiffeomorphism_squeezeNormal_A8
#print axioms Poincare4DModern.Core.towerStageMapOnConvexOpen_A8
#print axioms Poincare4DModern.Core.kinkyDisc_oai_stage_in_outletDisk_open_A8
#print axioms Poincare4DModern.Core.kinkyDisc_oai_stage_in_outletDisk_A8
