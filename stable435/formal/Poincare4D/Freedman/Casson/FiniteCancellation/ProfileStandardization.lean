import Poincare4D.Freedman.Casson.FiniteCancellation.NormalProfileGerm
import Poincare4D.OpenCoordinateComparison
import DifferentialGeometry.Topology.InvarianceOfDomainManifold

/-! Actual small normal disks in an arbitrary continuous injective profile
are straightened by a genuine ambient homeomorphism of the same sphere. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Poincare4D.CassonTorusPair
open Set Metric Filter Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open StandardKirbyReference

private theorem profile_comparison (Q : C(closedBall (0:Plane) normalRadius,Plane))
    (hQ : Function.Injective Q) (F : Plane≃ₜPlane)
    (hF0 : F (Q ⟨0,by norm_num [normalRadius]⟩)=0) :
    ∃e : OpenPartialHomeomorph Plane Plane, (0:Plane)∈e.source ∧ e 0=0 ∧
      ∀w : closedBall (0:Plane) normalRadius, ‖(w:Plane)‖<normalRadius → e w=F (Q w) := by
  let f := OpenPartialHomeomorph.univBall (0:Plane) normalRadius
  have hf : IsOpenEmbedding f := f.isOpenEmbedding (by simp [f])
  have hfm (x : Plane) : f x∈closedBall (0:Plane) normalRadius := by
    apply ball_subset_closedBall
    rw [←OpenPartialHomeomorph.univBall_target (0:Plane) (by norm_num [normalRadius] : 0<normalRadius)]
    exact f.map_source (by simp [f])
  let j : C(Plane,closedBall (0:Plane) normalRadius) := ⟨fun x=>⟨f x,hfm x⟩,hf.continuous.subtype_mk _⟩
  let g : C(Plane,Plane) := ⟨fun x=>F (Q (j x)),F.continuous.comp (Q.continuous.comp j.continuous)⟩
  have hgi : Function.Injective g := by
    intro x y he
    exact hf.injective (congrArg Subtype.val (hQ (F.injective he)))
  have hgo : IsOpenEmbedding g := .of_continuous_injective_isOpenMap g.continuous hgi
    (fun U hU=>invariance_of_domain_isOpen_image hU g.continuous.continuousOn hgi.injOn)
  let e := OpenCoordinateComparison.comparison f g hf hgo
  have hf0 : f 0=0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have he0 : e 0=0 := by
    rw [←hf0,OpenCoordinateComparison.comparison_apply,hf0]
    change F (Q (j 0))=0
    have hj : j 0=⟨0,by norm_num [normalRadius]⟩ := Subtype.ext hf0
    rw [hj,hF0]
  refine ⟨e,?_,he0,?_⟩
  · rw [←hf0]
    exact OpenCoordinateComparison.comparison_mem_source f g hf hgo 0
  · intro w hw
    have hwt : (w:Plane)∈f.target := by
      rw [OpenPartialHomeomorph.univBall_target (0:Plane) (by norm_num [normalRadius] : 0<normalRadius)]
      exact mem_ball_zero_iff.mpr hw
    have hfInv : f (f.symm w)=w := f.right_inv hwt
    have he := OpenCoordinateComparison.comparison_apply f g hf hgo (f.symm w)
    change e (f (f.symm w))=F (Q (j (f.symm w))) at he
    rw [hfInv] at he
    have hj : j (f.symm w)=w := Subtype.ext hfInv
    exact he.trans (congrArg (fun x=>F (Q x)) hj)

private def sphereReflection (b : Bool) : sphere (0:E4) 1≃ₜsphere (0:E4) 1 := by
  let F : Plane×Plane≃ₜPlane×Plane :=
    (Homeomorph.refl Plane).prodCongr (normalReflection b).toHomeomorph
  let K : Sphere≃ₜSphere := F.subtype (fun z=>by
    change (‖z.1‖^2+‖z.2‖^2=1) ↔ (‖z.1‖^2+‖normalReflection b z.2‖^2=1)
    rw [(normalReflection b).norm_map])
  exact (sphereHomeomorph.symm.trans K).trans sphereHomeomorph

private theorem sphereReflection_chart (b : Bool) (p : ball (0:Plane) 1×Circle) :
    sphereReflection b (sphereProductChart p)=sphereProductChart
      (⟨normalReflection b p.1,by simpa only [mem_ball_zero_iff,(normalReflection b).norm_map] using p.1.property⟩,p.2) := by
  apply sphereHomeomorph.symm.injective
  apply Subtype.ext
  change ((height p.1:Plane)*(p.2:Plane),normalReflection b p.1)=
    ((height (normalReflection b p.1):Plane)*(p.2:Plane),normalReflection b p.1)
  rw [show height (normalReflection b p.1)=height p.1 by unfold height;rw [(normalReflection b).norm_map]]

private theorem ball_preserved (F : Plane≃ₜPlane) {K : Set Plane}
    (hKt : K⊆ball (0:Plane) 1) (hfix : EqOn F id Kᶜ) {z : Plane} (hz : z∈ball (0:Plane) 1) :
    F z∈ball (0:Plane) 1 := by
  by_contra hn
  have h:=hfix (fun h=>hn (hKt h))
  have hh : F z=z := F.injective h
  exact hn (hh.symm ▸ hz)

/-- The profile is an actual continuous injection of the entire closed
normal disk into the standard open disk. Its sufficiently small WHOLE
subdisk, every longitude included, is sent to the canonical product tube.
The small radius is a genuine consequence of the constructed local inverse. -/
theorem exists_profile_standardization (Q : C(closedBall (0:Plane) normalRadius,Plane))
    (hQi : Function.Injective Q) (hQb : ∀w,‖Q w‖<1) :
    ∃B : sphere (0:E4) 1≃ₜsphere (0:E4) 1, ∃ε : ℝ, 0<ε ∧
      ∀w : closedBall (0:Plane) normalRadius, ‖(w:Plane)‖<ε → ∀θ : Circle,
        B (sphereProductChart (⟨Q w,mem_ball_zero_iff.mpr (hQb w)⟩,θ))=
          sphereProductChart (⟨w,mem_ball_zero_iff.mpr
            ((mem_closedBall_zero_iff.mp w.property).trans_lt (by norm_num [normalRadius]))⟩,θ) := by
  obtain ⟨F,K,hK,hKt,hfix,hF0⟩:=exists_profile_center_move
    (Q ⟨0,by norm_num [normalRadius]⟩) (hQb _)
  obtain ⟨e,heS,he0,heQ⟩:=profile_comparison Q hQi F hF0
  obtain ⟨b,J,hJ,hJt,H,_hH0,hHfix,hHgerm⟩:=exists_supported_post_profile_germ e heS he0
    (by norm_num : (0:ℝ)<1/2)
  have hJ1 : J⊆ball (0:Plane) 1 := hJt.trans (ball_subset_ball (by norm_num))
  obtain ⟨A,hA⟩:=exists_sphere_product_extension F K hK hKt hfix
  obtain ⟨D,hD⟩:=exists_sphere_product_extension H J hJ hJ1 hHfix
  obtain ⟨ε,hε,hεg⟩:=Metric.eventually_nhds_iff.mp hHgerm
  let ε' := min ε (normalRadius/2)
  have hε' : 0<ε' := lt_min hε (by norm_num [normalRadius])
  refine ⟨(A.trans D).trans (sphereReflection b),ε',hε',?_⟩
  intro w hw θ
  have hwR : ‖(w:Plane)‖<normalRadius := (hw.trans_le (min_le_right _ _)).trans (by norm_num [normalRadius])
  have hwε : dist (w:Plane) 0<ε := by
    simpa only [dist_zero_right] using hw.trans_le (min_le_left _ _)
  have hFw : F (Q w)∈ball (0:Plane) 1 := ball_preserved F hKt hfix (mem_ball_zero_iff.mpr (hQb w))
  have hHw := hεg hwε
  change H (e (w:Plane))=normalReflection b (w:Plane) at hHw
  rw [heQ w hwR] at hHw
  change sphereReflection b (D (A (sphereProductChart _)))=_
  rw [hA,hD,sphereReflection_chart]
  apply congrArg sphereProductChart
  apply Prod.ext
  · apply Subtype.ext
    change normalReflection b (H (F (Q w)))=(w:Plane)
    rw [hHw]
    cases b <;> simp [normalReflection]
  · rfl

end Poincare4D.CassonTorusPair
