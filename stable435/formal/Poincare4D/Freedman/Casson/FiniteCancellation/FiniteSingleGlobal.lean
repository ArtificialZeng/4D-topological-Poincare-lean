import Poincare4D.Freedman.Casson.FiniteCancellation.FiniteSingleRadial
import Poincare4D.ExplicitFiniteGeneratorTubes
import Poincare4D.ExplicitFiniteTubeBoundary

/-! The entire one-kink finite model (outer radius eight) is the original
single plumbing (outer radius three). The radial map fixes the entire common
generator corridor, so every complex normal parameter of the literal tube
is retained. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.SingleKink
open Set Metric Topology Function ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing

theorem finite_center (b : Bool) :
    FiniteKinkPorts.center ((0 : Fin 1),b) = GlobalSelfPlumbing.center b := by
  cases b <;> norm_num [FiniteKinkPorts.center,FiniteKinkPorts.centerReal,GlobalSelfPlumbing.center]

theorem finite_base_iff (z : Plane) : z ∈ FiniteKinkPorts.outsideBase 1 ↔
    ‖z‖ ≤ 8 ∧ ∀ b : Bool, z ∉ ball (GlobalSelfPlumbing.center b) portRadius := by
  constructor
  · rintro ⟨hz,hh⟩
    refine ⟨?_,fun b hb => hh (mem_iUnion.mpr ⟨((0 : Fin 1),b),?_⟩)⟩
    · norm_num [mem_closedBall_zero_iff, FiniteKinkPorts.outerRadius] at hz ⊢
      exact hz
    · simpa only [finite_center] using hb
  · rintro ⟨hz,hh⟩
    refine ⟨?_,?_⟩
    · norm_num [mem_closedBall_zero_iff, FiniteKinkPorts.outerRadius] at hz ⊢
      exact hz
    · rintro h
      obtain ⟨⟨k,b⟩,hb⟩ := mem_iUnion.mp h
      have hk : k = (0 : Fin 1) := Subsingleton.elim _ _
      subst k
      exact hh b (by simpa only [finite_center] using hb)

theorem global_base_iff (z : Plane) : z ∈ GlobalSelfPlumbing.outsideBase ↔
    ‖z‖ ≤ 3 ∧ ∀ b : Bool, z ∉ ball (GlobalSelfPlumbing.center b) portRadius := by
  simp only [GlobalSelfPlumbing.outsideBase,mem_sdiff,mem_closedBall_zero_iff,mem_union,not_or]
  constructor
  · rintro ⟨hz,hp,hm⟩
    refine ⟨hz,?_⟩
    intro b
    cases b
    · exact hp
    · exact hm
  · rintro ⟨hz,hh⟩
    exact ⟨hz,hh false,hh true⟩

private theorem norm_le_two_of_hole {z : Plane} (b : Bool)
    (hz : z ∈ ball (GlobalSelfPlumbing.center b) portRadius) : ‖z‖ ≤ 2 := by
  have ht := dist_triangle z (GlobalSelfPlumbing.center b) 0
  rw [dist_zero_right,dist_zero_right,GlobalSelfPlumbing.norm_center] at ht
  have hd := mem_ball.mp hz
  norm_num [portRadius] at hd
  linarith

theorem radial_mem_hole_iff (b : Bool) (z : Plane) :
    radialHomeomorph z ∈ ball (GlobalSelfPlumbing.center b) portRadius ↔
      z ∈ ball (GlobalSelfPlumbing.center b) portRadius := by
  by_cases hz : ‖z‖ ≤ 2
  · rw [radialHomeomorph_fixed hz]
  · constructor
    · intro h
      exact (hz ((radialHomeomorph_norm_le_two_iff z).mp (norm_le_two_of_hole b h))).elim
    · intro h
      exact (hz (norm_le_two_of_hole b h)).elim

theorem radial_mem_base_iff (z : Plane) :
    radialHomeomorph z ∈ GlobalSelfPlumbing.outsideBase ↔ z ∈ FiniteKinkPorts.outsideBase 1 := by
  rw [global_base_iff,finite_base_iff,radialHomeomorph_norm_le_three_iff]
  simp_rw [radial_mem_hole_iff]

def baseHomeomorph : FiniteKinkPorts.Base 1 ≃ₜ GlobalSelfPlumbing.outsideBase where
  toFun z := ⟨radialHomeomorph z,(radial_mem_base_iff z).mpr z.property⟩
  invFun z := ⟨radialHomeomorph.symm z,(radial_mem_base_iff _).mp
    (by rw [Homeomorph.apply_symm_apply]; exact z.property)⟩
  left_inv z := Subtype.ext (radialHomeomorph.symm_apply_apply z)
  right_inv z := Subtype.ext (radialHomeomorph.apply_symm_apply z)
  continuous_toFun := (radialHomeomorph.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (radialHomeomorph.symm.continuous.comp continuous_subtype_val).subtype_mk _

def outsideHomeomorph : FiniteKinkPorts.Outside 1 ≃ₜ GlobalSelfPlumbing.Outside :=
  baseHomeomorph.prodCongr (Homeomorph.refl _)

@[simp] theorem outsideHomeomorph_base (p : FiniteKinkPorts.Outside 1) :
    ((outsideHomeomorph p).1 : Plane) = radialHomeomorph p.1 := rfl

theorem outsideHomeomorph_port (b : Bool) (p : Torus) :
    outsideHomeomorph (FiniteKinkPorts.outsidePort ⟨((0 : Fin 1),b),p⟩) =
      GlobalSelfPlumbing.outsidePorts (b,p) := by
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  change radialHomeomorph (FiniteKinkPorts.center ((0 : Fin 1),b) + (p.1 : Plane)) = _
  rw [finite_center]
  have hb : ‖GlobalSelfPlumbing.center b + (p.1 : Plane)‖ ≤ 2 := by
    have ht := norm_add_le (GlobalSelfPlumbing.center b) (p.1 : Plane)
    rw [GlobalSelfPlumbing.norm_center,mem_sphere_zero_iff_norm.mp p.1.property] at ht
    norm_num [portRadius] at ht
    linarith
  exact radialHomeomorph_fixed hb

def singletonSigmaHomeomorph (F : Fin 1 → Type*) [∀ k, TopologicalSpace (F k)] :
    (Σ k,F k) ≃ₜ F 0 := by
  have hi : Injective (@Sigma.mk (Fin 1) F 0) :=
    fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  have hs : Surjective (@Sigma.mk (Fin 1) F 0) := by
    rintro ⟨k,p⟩
    have hk : k = (0 : Fin 1) := Subsingleton.elim _ _
    subst k
    exact ⟨p,rfl⟩
  exact ((Equiv.ofBijective _ ⟨hi,hs⟩).toHomeomorphOfContinuousOpen
    continuous_sigmaMk isOpenMap_sigmaMk).symm

@[simp] theorem singletonSigmaHomeomorph_zero (F : Fin 1 → Type*)
    [∀ k, TopologicalSpace (F k)] (p : F 0) : singletonSigmaHomeomorph F ⟨0,p⟩ = p :=
  (singletonSigmaHomeomorph F).apply_symm_apply p

def localHomeomorph (sign : Fin 1 → Bool) :
    FiniteKinkPlumbing.LocalPatches sign ≃ₜ LocalPatch (sign 0) :=
  singletonSigmaHomeomorph (fun k => LocalPatch (sign k))

private theorem forward_coherence (sign : Fin 1 → Bool) (a : FiniteKinkPorts.Trace 1) :
    localInclusion (sign 0) (localHomeomorph sign (FiniteKinkPlumbing.localPorts sign a)) =
      outsideInclusion (sign 0) (outsideHomeomorph (FiniteKinkPorts.outsidePort a)) := by
  rcases a with ⟨⟨k,b⟩,p⟩
  have hk : k = (0 : Fin 1) := Subsingleton.elim _ _
  subst k
  rw [outsideHomeomorph_port]
  change localInclusion (sign 0)
    (singletonSigmaHomeomorph (fun k : Fin 1 => LocalPatch (sign k))
      ⟨0,localPorts (sign 0) (b,p)⟩) = _
  rw [singletonSigmaHomeomorph_zero]
  exact innerPort_coherence (sign 0) (b,p)

private theorem backward_coherence (sign : Fin 1 → Bool) (a : Ports) :
    FiniteKinkPlumbing.localsInclusion sign ((localHomeomorph sign).symm (localPorts (sign 0) a)) =
      FiniteKinkPlumbing.outsideInclusion sign (outsideHomeomorph.symm (outsidePorts a)) := by
  rcases a with ⟨b,p⟩
  have he : outsideHomeomorph.symm (outsidePorts (b,p)) =
      FiniteKinkPorts.outsidePort ⟨((0 : Fin 1),b),p⟩ := by
    apply outsideHomeomorph.injective
    rw [Homeomorph.apply_symm_apply,outsideHomeomorph_port]
  rw [he]
  exact FiniteKinkPlumbing.port_coherence sign ⟨((0 : Fin 1),b),p⟩

private def forwardRepresentative (sign : Fin 1 → Bool) :
    FiniteKinkPlumbing.LocalPatches sign ⊕ FiniteKinkPorts.Outside 1 → Space (sign 0) :=
  Sum.elim (localInclusion (sign 0) ∘ localHomeomorph sign)
    (outsideInclusion (sign 0) ∘ outsideHomeomorph)

private def backwardRepresentative (sign : Fin 1 → Bool) :
    LocalPatch (sign 0) ⊕ Outside → FiniteKinkPlumbing.Space sign :=
  Sum.elim (FiniteKinkPlumbing.localsInclusion sign ∘ (localHomeomorph sign).symm)
    (FiniteKinkPlumbing.outsideInclusion sign ∘ outsideHomeomorph.symm)

private theorem forward_rel (sign : Fin 1 → Bool) (u v)
    (h : adjunctionRel (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort u v) :
    forwardRepresentative sign u = forwardRepresentative sign v := by
  rcases h with ⟨a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact forward_coherence sign a
  · exact (forward_coherence sign a).symm

private theorem backward_rel (sign : Fin 1 → Bool) (u v)
    (h : adjunctionRel (localPorts (sign 0)) outsidePorts u v) :
    backwardRepresentative sign u = backwardRepresentative sign v := by
  rcases h with ⟨a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact backward_coherence sign a
  · exact (backward_coherence sign a).symm

def homeomorph (sign : Fin 1 → Bool) : FiniteKinkPlumbing.Space sign ≃ₜ Space (sign 0) where
  toFun := Quot.lift (forwardRepresentative sign) (forward_rel sign)
  invFun := Quot.lift (backwardRepresentative sign) (backward_rel sign)
  left_inv := by
    intro x
    induction x using Quot.ind with
    | mk x =>
      cases x with
      | inl p =>
        change FiniteKinkPlumbing.localsInclusion sign
          ((localHomeomorph sign).symm (localHomeomorph sign p)) = _
        rw [Homeomorph.symm_apply_apply]
        rfl
      | inr p =>
        change FiniteKinkPlumbing.outsideInclusion sign
          (outsideHomeomorph.symm (outsideHomeomorph p)) = _
        rw [Homeomorph.symm_apply_apply]
        rfl
  right_inv := by
    intro x
    induction x using Quot.ind with
    | mk x =>
      cases x with
      | inl p =>
        change localInclusion (sign 0) (localHomeomorph sign ((localHomeomorph sign).symm p)) = _
        rw [Homeomorph.apply_symm_apply]
        rfl
      | inr p =>
        change outsideInclusion (sign 0) (outsideHomeomorph (outsideHomeomorph.symm p)) = _
        rw [Homeomorph.apply_symm_apply]
        rfl
  continuous_toFun := continuous_adjunction_lift _ _ _ (continuous_sum_dom.mpr
    ⟨(isClosedEmbedding_localInclusion (sign 0)).continuous.comp (localHomeomorph sign).continuous,
      (isClosedEmbedding_outsideInclusion (sign 0)).continuous.comp outsideHomeomorph.continuous⟩)
  continuous_invFun := continuous_adjunction_lift _ _ _ (continuous_sum_dom.mpr
    ⟨(FiniteKinkPlumbing.isClosedEmbedding_localsInclusion sign).continuous.comp
        (localHomeomorph sign).symm.continuous,
      (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).continuous.comp
        outsideHomeomorph.symm.continuous⟩)

@[simp] theorem homeomorph_local (sign : Fin 1 → Bool) (p : LocalPatch (sign 0)) :
    homeomorph sign (FiniteKinkPlumbing.localInclusion sign 0 p) = localInclusion (sign 0) p := by
  change localInclusion (sign 0)
    (singletonSigmaHomeomorph (fun k : Fin 1 => LocalPatch (sign k)) ⟨0,p⟩) = _
  rw [singletonSigmaHomeomorph_zero]

@[simp] theorem homeomorph_outside (sign : Fin 1 → Bool) (p : FiniteKinkPorts.Outside 1) :
    homeomorph sign (FiniteKinkPlumbing.outsideInclusion sign p) =
      outsideInclusion (sign 0) (outsideHomeomorph p) := rfl

theorem outsideHomeomorph_corridor (p : TwoKinkGeneratorTubes.CorridorOutside) :
    outsideHomeomorph (FiniteKinkGeneratorTubes.translatedOutside (0 : Fin 1) p) =
      TwoKinkGeneratorTubes.oldOutside p := by
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  have hz : ‖(p.1.val : Plane)‖ ≤ 2 :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [p.1.2.1,p.1.2.2])
  change radialHomeomorph (FiniteKinkGeneratorTubes.translation (0 : Fin 1) p.1) = _
  have he : FiniteKinkGeneratorTubes.translation (0 : Fin 1) (p.1 : Plane) = (p.1 : Plane) := by
    simp [FiniteKinkGeneratorTubes.translation,FiniteKinkGeneratorTubes.blockCenter]
  rw [he,radialHomeomorph_fixed hz]
  rfl

theorem homeomorph_common (sign : Fin 1 → Bool) (x : FiniteKinkGeneratorTubes.CommonSpace sign) :
    homeomorph sign (FiniteKinkGeneratorTubes.actualMap sign x) =
      singletonSigmaHomeomorph (fun k => Space (sign k)) (FiniteKinkGeneratorTubes.oldMap sign x) := by
  induction x using Quot.ind with
  | mk x =>
    cases x with
    | inl p =>
      rcases p with ⟨k,p⟩
      have hk : k = (0 : Fin 1) := Subsingleton.elim _ _
      subst k
      change homeomorph sign (FiniteKinkPlumbing.localInclusion sign 0 p) =
        singletonSigmaHomeomorph (fun k => Space (sign k)) ⟨0,localInclusion (sign 0) p⟩
      rw [homeomorph_local,singletonSigmaHomeomorph_zero]
    | inr p =>
      rcases p with ⟨k,p⟩
      have hk : k = (0 : Fin 1) := Subsingleton.elim _ _
      subst k
      change homeomorph sign (FiniteKinkPlumbing.outsideInclusion sign
        (FiniteKinkGeneratorTubes.translatedOutside (0 : Fin 1) p)) =
        singletonSigmaHomeomorph (fun k => Space (sign k))
          ⟨0,outsideInclusion (sign 0) (TwoKinkGeneratorTubes.oldOutside p)⟩
      rw [homeomorph_outside,outsideHomeomorph_corridor,singletonSigmaHomeomorph_zero]

def globalDiskInclusion (sign : Fin 1 → Bool) :
    closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign 0) →
      closedBall (0 : Plane) (ExplicitPeriodicTube.radius (sign 0)) :=
  Set.inclusion (closedBall_subset_closedBall
    ((ExplicitFiniteGeneratorTubes.radius_lt sign 0).trans (ExplicitProtectedTube.radius_lt (sign 0))).le)

theorem homeomorph_tube (sign : Fin 1 → Bool) (p : ExplicitFiniteGeneratorTubes.SolidTorus sign 0) :
    homeomorph sign (ExplicitFiniteGeneratorTubes.tube sign 0 p) =
      (ExplicitPeriodicTube.tube (sign 0) (p.1,globalDiskInclusion sign p.2) : Space (sign 0)) := by
  change homeomorph sign (FiniteKinkGeneratorTubes.actualMap sign
    (ExplicitFiniteGeneratorTubes.coordinateLift sign 0 p)) = _
  rw [homeomorph_common,ExplicitFiniteGeneratorTubes.coordinateLift_spec]
  change singletonSigmaHomeomorph (fun k => Space (sign k))
    ⟨0,(ExplicitProtectedTube.tube (sign 0)
      (p.1,ExplicitFiniteGeneratorTubes.diskInclusion sign 0 p.2) : Space (sign 0))⟩ = _
  rw [singletonSigmaHomeomorph_zero]
  rfl

end Poincare4D.CoreFramedTubeBridge.SingleKink
