import H1I2Nov18Subpath
import H1I2R3LocalStrata

noncomputable section
open Set Function Topology Filter Metric TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Nearby hit times are joined in the old tail within the original open
support and physical side. Shrinking is done at the image of the retraction,
so the entire replacement path remains in B. -/
theorem hit_joined_classes_open {X B : Set (W U)} (N : NeatFrontier U X)
    (hB : IsOpen B) (s : Side) {p q : W U} (γ : Path p q)
    (hγ : ∀ t, γ t ∈ B ∩ sideSet U s) (a : FrontierHit X γ) :
    IsOpen {b : FrontierHit X γ | JoinedIn (X ∩ (B ∩ sideSet U s))
      (γ.extend a.val) (γ.extend b.val)} := by
  have hExt (u : ℝ) : γ.extend u ∈ B ∩ sideSet U s := by
    have hr : γ.extend u ∈ range γ.extend := ⟨u,rfl⟩
    rw [γ.extend_range] at hr
    obtain ⟨t,ht⟩ := hr
    exact ht ▸ hγ t
  apply isOpen_iff_mem_nhds.mpr
  intro b hb
  change JoinedIn (X ∩ (B ∩ sideSet U s)) (γ.extend a.val) (γ.extend b.val) at hb
  obtain ⟨O,hO,hbO,r,hr,hfix,hstr⟩ := neat_hasLocalRetraction_strata N
    ⟨γ.extend b.val,b.property.2⟩
  let V : Set O := (fun w : O => (r w).val) ⁻¹' B
  have hV : IsOpen V := hB.preimage (continuous_subtype_val.comp hr)
  let D : Set (W U) := Subtype.val '' V
  have hD : IsOpen D := hO.isOpenMap_subtype_val V hV
  have hbD : γ.extend b.val ∈ D := by
    refine ⟨⟨γ.extend b.val,hbO⟩,?_,rfl⟩
    change (r ⟨γ.extend b.val,hbO⟩).val ∈ B
    rw [hfix ⟨γ.extend b.val,hbO⟩ b.property.2]
    exact (hExt b.val).1
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp (hD.preimage γ.continuous_extend) b.val hbD
  let E := ball b.val δ
  have hbE : b.val ∈ E := mem_ball_self hδ
  have hm (t : E) : γ.extend t.val ∈ O := by
    obtain ⟨w,_,hw⟩ := hsub t.property
    exact hw ▸ w.property
  let lift : E → O := fun t => ⟨γ.extend t.val,hm t⟩
  have hLift : Continuous lift :=
    (γ.continuous_extend.comp continuous_subtype_val).subtype_mk _
  let Z := X ∩ (B ∩ sideSet U s)
  have hmem (t : E) : (r (lift t)).val ∈ Z := by
    refine ⟨(r (lift t)).property,?_,hstr s _ (hExt t.val).2⟩
    obtain ⟨w,hw,hwe⟩ := hsub t.property
    have he : w = lift t := Subtype.ext hwe
    exact he ▸ hw
  let f : E → Z := fun t => ⟨(r (lift t)).val,hmem t⟩
  have hf : Continuous f := (continuous_subtype_val.comp (hr.comp hLift)).subtype_mk _
  let A : Set (FrontierHit X γ) := Subtype.val ⁻¹' E
  have hA : A ∈ 𝓝 b := (isOpen_ball.preimage continuous_subtype_val).mem_nhds hbE
  apply Filter.mem_of_superset hA
  intro c hc
  have hcE : c.val ∈ E := hc
  have hj := ((isPathConnected_ball hδ).joinedIn _ hbE _ hcE).joined_subtype.map hf
  have hbEq : (f ⟨b.val,hbE⟩).val = γ.extend b.val := hfix _ b.property.2
  have hcEq : (f ⟨c.val,hcE⟩).val = γ.extend c.val := hfix _ c.property.2
  have hb' : γ.extend b.val ∈ Z := ⟨b.property.2,hExt b.val⟩
  have hc' : γ.extend c.val ∈ Z := ⟨c.property.2,hExt c.val⟩
  have hj' : Joined (⟨γ.extend b.val,hb'⟩ : Z) ⟨γ.extend c.val,hc'⟩ := by
    have hb'' : f ⟨b.val,hbE⟩ = (⟨γ.extend b.val,hb'⟩ : Z) := Subtype.ext hbEq
    have hc'' : f ⟨c.val,hcE⟩ = (⟨γ.extend c.val,hc'⟩ : Z) := Subtype.ext hcEq
    exact hb'' ▸ hc'' ▸ hj
  exact hb.trans ((joinedIn_iff_joined hb' hc').mpr hj')

end Poincare4D.H1.Handle.H1I2
