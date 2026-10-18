import Poincare4D.StandardKirbyReference
import DifferentialGeometry.Topology.Homeomorph.Conjugate

/-! Compactly supported planar changes lift through the actual standard
sphere product chart, retaining every longitude and normal parameter. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CassonTorusPair
open Set Metric Topology
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane)
open StandardKirbyReference

/-- The actual whole product chart of the standard sphere, omitting the
opposite core circle. Its inverse reads normal value and longitude phase. -/
def sphereProductChart : C(ball (0:Plane) 1 × Circle,sphere (0:E4) 1) :=
  ⟨fun p=>sphereHomeomorph (swap ((complementCoordinates.symm p).val)),
    sphereHomeomorph.continuous.comp (swap.continuous.comp
      (continuous_subtype_val.comp complementCoordinates.symm.continuous))⟩

theorem isOpenEmbedding_sphereProductChart : IsOpenEmbedding sphereProductChart :=
  sphereHomeomorph.isOpenEmbedding.comp (swap.isOpenEmbedding.comp
    ((isClosedEmbedding_core.isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal).comp
      complementCoordinates.symm.isOpenEmbedding))

/-- The full standard closed tube has precisely these product coordinates. -/
theorem sphereProductChart_tube {r : ℝ} (hr : 0<r) (hr1 : r<1)
    (p : loopCircle×closedBall (0:Plane) r) :
    sphereProductChart (⟨p.2,mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp p.2.property).trans_lt hr1)⟩,
      FiniteOuterTorusTwist.phaseCoordinate p.1)=sphereHomeomorph (tube r hr hr1 p) := rfl

private theorem ball_invariant (F : Plane≃ₜPlane) {K : Set Plane}
    (hK : K⊆ball (0:Plane) 1) (hfix : EqOn F id Kᶜ) (z : Plane) :
    F z∈ball (0:Plane) 1 ↔ z∈ball (0:Plane) 1 := by
  constructor
  · intro hz
    by_contra hn
    have he:=hfix (fun h=>hn (hK h))
    exact hn (by simpa only [he,id_eq] using hz)
  · intro hz
    by_contra hn
    have he:=hfix (fun h=>hn (hK h))
    have hh : F z=z := F.injective he
    exact hn (hh.symm ▸ hz)

/-- Actual planar homeomorphisms with compact support inside the normal
unit disk give actual ambient homeomorphisms of the SAME three-sphere.
The entire closed-tube marking is preserved by the displayed formula. -/
theorem exists_sphere_product_extension (F : Plane≃ₜPlane) (K : Set Plane)
    (hK : IsCompact K) (hKt : K⊆ball (0:Plane) 1) (hfix : EqOn F id Kᶜ) :
    ∃B : sphere (0:E4) 1≃ₜsphere (0:E4) 1,
      ∀p : ball (0:Plane) 1×Circle,
        B (sphereProductChart p)=sphereProductChart
          (⟨F p.1,(ball_invariant F hKt hfix p.1).mpr p.1.property⟩,p.2) := by
  let Fb : ball (0:Plane) 1≃ₜball (0:Plane) 1 :=
    F.subtype (fun z=>(ball_invariant F hKt hfix z).symm)
  let G : ball (0:Plane) 1×Circle≃ₜball (0:Plane) 1×Circle :=
    Fb.prodCongr (Homeomorph.refl _)
  let C : Set (ball (0:Plane) 1×Circle) := {p | (p.1:Plane)∈K}
  have hC : IsCompact C := by
    have hKb : IsCompact (Subtype.val ⁻¹' K : Set (ball (0:Plane) 1)) := by
      apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
      have he : Subtype.val '' (Subtype.val ⁻¹' K : Set (ball (0:Plane) 1))=K := by
        ext z
        constructor
        · rintro ⟨x,hx,rfl⟩; exact hx
        · intro hz; exact ⟨⟨z,hKt hz⟩,hz,rfl⟩
      rwa [he]
    have he : C=(Subtype.val ⁻¹' K : Set (ball (0:Plane) 1)) ×ˢ (univ:Set Circle) := by
      ext p
      simp [C]
    rw [he]
    exact hKb.prod (isCompact_univ : IsCompact (univ:Set Circle))
  have hG : EqOn G id Cᶜ := by
    intro p hp
    apply Prod.ext
    · apply Subtype.ext
      exact hfix hp
    · rfl
  let : Nonempty (ball (0:Plane) 1×Circle) := ⟨(⟨0,by norm_num⟩,1)⟩
  let e := (isOpenEmbedding_sphereProductChart.toOpenPartialHomeomorph sphereProductChart).symm
  have hCt : C⊆e.target := by
    change C⊆(isOpenEmbedding_sphereProductChart.toOpenPartialHomeomorph sphereProductChart).source
    simp
  let B:=e.conjugateHomeomorph G hC hCt hG
  refine ⟨B,?_⟩
  intro p
  have hp : sphereProductChart p∈e.source := by
    change sphereProductChart p∈(isOpenEmbedding_sphereProductChart.toOpenPartialHomeomorph sphereProductChart).target
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact mem_range_self p
  rw [OpenPartialHomeomorph.conjugateHomeomorph_apply,OpenPartialHomeomorph.conjugateMap_of_mem _ _ hp]
  change sphereProductChart (G ((isOpenEmbedding_sphereProductChart.toOpenPartialHomeomorph sphereProductChart).symm (sphereProductChart p)))=_
  rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  rfl

end Poincare4D.CassonTorusPair
