import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.TwoScaleProp16InterfaceV3_4D
import Mathlib.Topology.TietzeExtension
import Mathlib.Geometry.Manifold.Instances.Sphere

set_option maxSynthPendingDepth 3

noncomputable section


/-! Punctured geometric transverse sphere fillings, with the actual
parametrized normal meridian and the V3 avoidance conditions. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Topology Manifold ContDiff

/-- A loop in a sphere missing a prescribed point extends over a disk
while still missing that point. Stereographic projection and Tietze
extension suffice; no embedded filling is asserted. -/
theorem exists_puncturedSphere_meridianFill
    (p : SphereS2) (γ : C(BoundaryS1, SphereS2))
    (hγ : ∀ z, γ z ≠ p) :
    ∃ F : C(ClosedD2, SphereS2), (∀ z, F (boundaryS1ToD2 z) = γ z) ∧
      ∀ x, F x ≠ p := by
  letI : Fact (Module.finrank ℝ Euc3 = 2 + 1) := ⟨by simp [Euc3]⟩
  let e := stereographic' 2 p
  have hsrc : e.source = {p}ᶜ := stereographic'_source (n := 2) p
  have htgt : e.target = univ := stereographic'_target (n := 2) p
  let β : C(BoundaryS1, Euc2) :=
    ⟨e ∘ γ, e.continuousOn.comp_continuous γ.continuous (fun z => by
      rw [hsrc]; simpa using hγ z)⟩
  letI : TietzeExtension Euc2 :=
    TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph
  obtain ⟨f, hf⟩ := β.exists_restrict_eq isClosed_sphere
  have hs : Continuous e.symm :=
    continuousOn_univ.mp (htgt ▸ e.continuousOn_symm)
  let F : C(ClosedD2, SphereS2) :=
    ⟨fun x => e.symm (f x.1), hs.comp (f.continuous.comp continuous_subtype_val)⟩
  have hmap (x : Euc2) : x ∈ e.target := by rw [htgt]; trivial
  refine ⟨F, ?_, ?_⟩
  · intro z
    change e.symm (f z.1) = γ z
    have hz : f z.1 = β z := congrArg (fun g : C(BoundaryS1, Euc2) => g z) hf
    rw [hz]
    exact e.left_inv (by rw [hsrc]; simpa using hγ z)
  · intro x
    have hx := e.map_target (hmap (f x.1))
    rw [hsrc] at hx
    simpa [F] using hx

/-- The core meridian of the final root surface extends by a punctured
geometric dual sphere. Its whole disk lies in the given control-small
neighborhood, misses the obstructing exterior set, the root core, all
higher-stage thickenings, all old caps, and all foreign bodies, and
misses the protected old collar. This does not yet give a smooth
embedded or thickening-avoiding support. -/
theorem P1BGeometricHandoffV3.exists_rootMeridianFill
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ) :
    ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        (G_W k).stage1.baseMap (euc2ProdToEuc4 (Q.hitBase k, z.1))) ∧
      range D ⊆ interior (N₀ k) ∧
      Disjoint (range D) OG.obstacleWExt ∧
      Disjoint (range D) (G_W k).stage1.toThickened.coreSurface ∧
      (∀ j, Disjoint (range D) ((G_W k).stage2A j).toThickened.thickening) ∧
      (∀ j, Disjoint (range D) ((G_W k).stage2B j).toThickened.thickening) ∧
      (∀ l, k ≠ l → Disjoint (range D) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ l, Disjoint (range D) (G_W l).toEmbeddedCappedGrope4D.capsCarrier) ∧
      Disjoint (range D) (range (OG.outerCollar k).collarMap) := by
  let γ : C(BoundaryS1, SphereS2) :=
    (Q.patch k).comp ⟨boundaryS1ToD2, continuous_boundaryS1ToD2⟩
  have hγ (z : BoundaryS1) : γ z ≠ Q.hitSphere k := by
    intro he
    have h := (Q.patch_embedding k).injective (he.trans (Q.patch_center k).symm)
    have hz := congrArg Subtype.val h
    exact (norm_ne_zero_iff.mpr (show z.1 ≠ 0 from fun he => by
      have hn := norm_eq_one_of_boundaryS1 z
      rw [he, norm_zero] at hn
      exact zero_ne_one hn)) (by rw [show z.1 = 0 from hz, norm_zero])
  obtain ⟨F, hbdy, hmiss⟩ := exists_puncturedSphere_meridianFill (Q.hitSphere k) γ hγ
  let D : C(ClosedD2, M) := (Q.dual k).core.comp F
  have hsub : range D ⊆ range (Q.dual k).framing := by
    rintro x ⟨u, rfl⟩
    exact ⟨(F u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  refine ⟨D, ?_, hsub.trans (Q.dual_sub k), (Q.dual k).disjoint_K.mono_left hsub,
    ?_, fun j => (Q.dual_higherA_clear k j).mono_left hsub,
    fun j => (Q.dual_higherB_clear k j).mono_left hsub,
    fun l h => (Q.dual_foreign_body_clear k l h).mono_left hsub,
    fun l => (Q.dual_caps_clear k l).mono_left hsub,
    (Q.dual_protected_collar_clear k).mono_left hsub⟩
  · intro z
    change (Q.dual k).core (F (boundaryS1ToD2 z)) = _
    rw [hbdy z]
    change (Q.dual k).framing (Q.patch k (boundaryS1ToD2 z), ⟨0, _⟩) = _
    rw [Q.product_patch]
    simp [boundaryS1ToD2]
  · rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ hu
    exact hmiss u (Q.hit_preimage_unique k (F u) hu)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_puncturedSphere_meridianFill
#print axioms Poincare4DModern.Core.P1BGeometricHandoffV3.exists_rootMeridianFill
