import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAIRegularDualLatitudeCap4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Produce a genuine smooth regular framed complementary latitude disk
from the V3 geometric transverse sphere. Its boundary is the actual
stereographic latitude in the product patch, not a presumed round
meridian in the native root coordinates. The entire framing avoids the
root core, but need not avoid the old root thickening. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Topology

/-- Northern stereographic coordinates centered at the chosen hit. -/
def v3LatitudePlus (pole : SphereS2) (u : Euc2) : SphereS2 :=
  ⟨sphereReflectTo pole (sphereS2HemispherePlus u),
    sphereReflectTo_mem_sphere pole (sphereS2HemispherePlus_mem_sphere u)⟩

lemma v3LatitudePlus_continuous (pole : SphereS2) :
    Continuous (v3LatitudePlus pole) :=
  ((continuous_sphereReflectTo pole).comp contDiff_sphereS2HemispherePlus.continuous).subtype_mk _

@[simp] lemma v3LatitudePlus_zero (pole : SphereS2) :
    v3LatitudePlus pole 0 = pole := by
  have h : sphereS2HemispherePlus (0 : Euc2) = northPoleS2.1 := by
    ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
  apply Subtype.ext
  change sphereReflectTo pole (sphereS2HemispherePlus 0) = pole.1
  rw [h, sphereReflectTo_northPole]

set_option maxHeartbeats 800000 in
/-- The open embedded patch contains a complete closed stereographic
latitude disk of sufficiently small positive radius. -/
theorem exists_v3Latitude_radius
    (ι : C(ClosedD2, SphereS2)) (hι : IsEmbedding ι) (pole : SphereS2)
    (hpole : ι ⟨0,mem_closedBall_self zero_le_one⟩ = pole) :
    ∃ (R : ℝ), 0 < R ∧ ∀ u : Euc2, ‖u‖ ≤ R →
      v3LatitudePlus pole u ∈ (ι '' {w : ClosedD2 | (w : Euc2) ∈ OpenD2}) := by
  let O : Set SphereS2 := ι '' {w : ClosedD2 | (w : Euc2) ∈ OpenD2}
  have hO_open : IsOpen O := by
    letI : Fact (Module.finrank ℝ Euc3 = 2 + 1) := ⟨by simp [Euc3]⟩
    let f : OpenD2 → SphereS2 := fun u => ι ⟨u.1, ball_subset_closedBall u.2⟩
    have hfcont : Continuous f := ι.continuous.comp (continuous_subtype_val.subtype_mk _)
    have hfinj : Injective f := fun x y h =>
      Subtype.ext (congrArg (fun u : ClosedD2 => u.1) (hι.injective h))
    have hopen := (isOpenEmbedding_of_continuous_injective_manifold isOpen_ball hfcont hfinj).isOpen_range
    have heq : range f = O := by
      ext x
      constructor
      · rintro ⟨u,rfl⟩
        exact ⟨⟨u.1,ball_subset_closedBall u.2⟩,u.2,rfl⟩
      · rintro ⟨u,hu,rfl⟩
        exact ⟨⟨u.1,hu⟩,rfl⟩
    rwa [heq] at hopen
  let zeroD : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  have hzD : (zeroD : Euc2) ∈ OpenD2 := by
    change (0 : Euc2) ∈ Metric.ball (0 : Euc2) 1
    exact mem_ball_self (by norm_num : (0 : ℝ) < 1)
  have hcenter : pole ∈ O := ⟨zeroD,hzD,hpole⟩
  let V : Set Euc2 := (v3LatitudePlus pole) ⁻¹' O
  have hVopen : IsOpen V := hO_open.preimage (v3LatitudePlus_continuous pole)
  have hzV : (0 : Euc2) ∈ V := by
    change v3LatitudePlus pole 0 ∈ O
    rw [v3LatitudePlus_zero]
    exact hcenter
  have hnhds : V ∈ 𝓝 (0 : Euc2) := hVopen.mem_nhds hzV
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨ε/2, half_pos hε, fun u hu => ?_⟩
  have hu' : u ∈ Metric.ball (0 : Euc2) ε := by
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt hu (by linarith)
  exact hball hu'

/-- The complementary cap agrees with the small plus-chart latitude
on the full parameter boundary. -/
lemma puncturedSphereCap_eq_v3Latitude
    (pole : SphereS2) {R : ℝ} (hR : 0 < R) (z : BoundaryS1) :
    puncturedSphereCap pole hR (boundaryS1ToD2 z) =
      v3LatitudePlus pole (R • z.1) :=
  Subtype.ext (puncturedSphereCap_boundary pole hR z)

section Geometric

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M}
  {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- The entire base coordinate disk of the V3 product patch is in the
strict punctured root base, not just its center. -/
theorem P1BGeometricHandoffV3.patchBase_strict
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ) (v : ClosedD2) :
    Q.hitBase k + Q.patchRadius k • v.1 ∈
      strictRootPuncturedBase (G_W k).stage1.toThickened.genus := by
  have hv : ‖Q.patchRadius k • (v : Euc2)‖ ≤ Q.patchRadius k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Q.patchRadius_pos k)]
    exact mul_le_of_le_one_right (Q.patchRadius_pos k).le (norm_le_one_of_closedD2 v)
  constructor
  · calc
      ‖Q.hitBase k + Q.patchRadius k • v.1‖ ≤
          ‖Q.hitBase k‖ + ‖Q.patchRadius k • v.1‖ := norm_add_le _ _
      _ ≤ ‖Q.hitBase k‖ + Q.patchRadius k := by linarith only [hv]
      _ < 1 := Q.hit_room k
  · intro j
    have htri := norm_sub_le
      (Q.hitBase k + Q.patchRadius k • v.1 -
        punctureCenter (G_W k).stage1.toThickened.genus j)
      (Q.patchRadius k • v.1)
    rw [show Q.hitBase k + Q.patchRadius k • v.1 -
      punctureCenter (G_W k).stage1.toThickened.genus j - Q.patchRadius k • v.1 =
      Q.hitBase k - punctureCenter (G_W k).stage1.toThickened.genus j by abel] at htri
    linarith [Q.hit_avoids_punctures k j]

/-- Full framing injectivity over the actual closed V3 patch follows
from the root chart's compact injectivity and the positive product
radius. There is no claimed injectivity away from this patch. -/
theorem P1BGeometricHandoffV3.patchFraming_injective
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ) :
    Injective (fun p : StandardHandle => (Q.dual k).framing (Q.patch k p.1,p.2)) := by
  let S := (G_W k).stage1
  let co (p : StandardHandle) : Euc4 :=
    euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • p.2.1,p.1.1)
  have hco (p : StandardHandle) :
      co p ∈ handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos := by
    have hs := Q.patchBase_strict k p.2
    let q : StandardHandle := (⟨Q.hitBase k + Q.patchRadius k • p.2.1,
      mem_closedBall_zero_iff.mpr hs.1.le⟩, p.1)
    exact ⟨q,fun j => (hs.2 j).le,rfl⟩
  intro p q h
  change (Q.dual k).framing (Q.patch k p.1,p.2) = (Q.dual k).framing (Q.patch k q.1,q.2) at h
  rw [Q.product_patch k p.1 p.2, Q.product_patch k q.1 q.2] at h
  have hEq : co p = co q := S.injOn_base (hco p) (hco q) h
  have hpq := congrArg euc4ToEuc2Prod hEq
  dsimp only [co] at hpq
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hpq
  exact Prod.ext (Subtype.ext (congrArg Prod.snd hpq))
    (Subtype.ext (smul_right_injective Euc2 (Q.patchRadius_pos k).ne'
      (add_left_cancel (congrArg Prod.fst hpq))))

/-- Equivalent relative injectivity statement on sphere parameters. -/
theorem P1BGeometricHandoffV3.dualFraming_injOn_patch
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ) :
    InjOn (Q.dual k).framing {p : SphereS2 × ClosedD2 | p.1 ∈ range (Q.patch k)} := by
  rintro ⟨x,v⟩ hx ⟨y,w⟩ hy h
  change x ∈ range (Q.patch k) at hx
  change y ∈ range (Q.patch k) at hy
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨s,rfl⟩ := hy
  have hEq : (u,v) = (s,w) := Q.patchFraming_injective k h
  exact Prod.ext (congrArg (fun p : StandardHandle => Q.patch k p.1) hEq)
    (congrArg (fun p : StandardHandle => p.2) hEq)

/-- Regular complementary latitude cap furnished by the genuine
geometric V3 sphere. The boundary is expressed both in stereographic
coordinates and by its actual inverse in the root product patch.
The whole framing lies in the small neighborhood, avoids the root
core and the specified obstacles, but there is no assertion that it
avoids the entire old root thickening. -/
theorem P1BGeometricHandoffV3.exists_regularLatitudeCap
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ) :
    ∃ (R : ℝ) (hR : 0 < R)
      (b : FramedDiskBoundary M OG.obstacleWExt) (C : SmoothCap4D b),
      (∀ u : Euc2, ‖u‖ ≤ R →
        v3LatitudePlus (Q.hitSphere k) u ∈ (Q.patch k '' {w : ClosedD2 | (w : Euc2) ∈ OpenD2})) ∧
      C.disc.extMap = puncturedSphereFramedMap4D (Q.dual k) (Q.hitSphere k) R ∧
      (∀ p : StandardHandle, C.disc.framing p =
        (Q.dual k).framing (puncturedSphereCap (Q.hitSphere k) hR p.1,p.2)) ∧
      (∀ p : attachingRegion, b.map p =
        (Q.dual k).framing (v3LatitudePlus (Q.hitSphere k) (R • p.1.1.1),p.1.2)) ∧
      (∀ p : attachingRegion, ∃ u : ClosedD2, (u : Euc2) ∈ OpenD2 ∧
        Q.patch k u = puncturedSphereCap (Q.hitSphere k) hR p.1.1 ∧
        b.map p = (G_W k).stage1.baseMap
          (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • p.1.2.1,u.1))) ∧
      range C.disc.framing ⊆ interior (N₀ k) ∧
      Disjoint (range C.disc.framing) OG.obstacleWExt ∧
      Disjoint (range C.disc.framing) (G_W k).stage1.toThickened.coreSurface ∧
      (∀ j, Disjoint (range C.disc.framing) ((G_W k).stage2A j).toThickened.thickening) ∧
      (∀ j, Disjoint (range C.disc.framing) ((G_W k).stage2B j).toThickened.thickening) ∧
      (∀ l, k ≠ l →
        Disjoint (range C.disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ l, Disjoint (range C.disc.framing) (G_W l).toEmbeddedCappedGrope4D.capsCarrier) ∧
      Disjoint (range C.disc.framing) (range (OG.outerCollar k).collarMap) := by
  obtain ⟨R,hR,hLat⟩ := exists_v3Latitude_radius (Q.patch k) (Q.patch_embedding k)
    (Q.hitSphere k) (Q.patch_center k)
  let f := puncturedSphereCap (Q.hitSphere k) hR
  let a : C(StandardHandle,SphereS2 × ClosedD2) :=
    ⟨fun p => (f p.1,p.2),(f.continuous.comp continuous_fst).prodMk continuous_snd⟩
  let F : C(StandardHandle,M) := (Q.dual k).framing.comp a
  have ha : Injective a := by
    intro p q h
    have h1 : f p.1 = f q.1 := congrArg (fun x : SphereS2 × ClosedD2 => x.1) h
    have h2 : p.2 = q.2 := congrArg (fun x : SphereS2 × ClosedD2 => x.2) h
    exact Prod.ext (puncturedSphereCap_injective_v3 (Q.hitSphere k) hR h1) h2
  have hFrame (p : StandardHandle) : F p = (Q.dual k).framing (f p.1,p.2) := rfl
  have hRange : range F ⊆ range (Q.dual k).framing := by
    rintro _ ⟨p,rfl⟩
    exact ⟨a p,rfl⟩
  have hLatEq (p : attachingRegion) :
      f p.1.1 = v3LatitudePlus (Q.hitSphere k) (R • p.1.1.1) := by
    let z : BoundaryS1 := ⟨p.1.1.1,p.2⟩
    have hz : boundaryS1ToD2 z = p.1.1 := Subtype.ext rfl
    rw [← hz]
    exact puncturedSphereCap_eq_v3Latitude (Q.hitSphere k) hR z
  have hLatMem (p : attachingRegion) :
      f p.1.1 ∈ Q.patch k '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} := by
    rw [hLatEq]
    apply hLat
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, mem_sphere_zero_iff_norm.mp p.2, mul_one]
  have hBdyPatch (p : attachingRegion) : (a p.1).1 ∈ range (Q.patch k) :=
    image_subset_range _ _ (hLatMem p)
  have hBdyThick (p : attachingRegion) : F p.1 ∈ (G_W k).stage1.toThickened.thickening := by
    obtain ⟨u,_,hu⟩ := hLatMem p
    rw [hFrame, ← hu, Q.product_patch]
    exact ((G_W k).strictBase_core_and_higher (Q.patchBase_strict k p.1.2) u).1
  have hBdyInj : Injective (fun p : attachingRegion => F p.1) := by
    intro p q h
    apply Subtype.ext
    exact ha (Q.dualFraming_injOn_patch k (hBdyPatch p) (hBdyPatch q) h)
  have hBdyCont : Continuous (fun p : attachingRegion => F p.1) :=
    F.continuous.comp continuous_subtype_val
  have hcomp_att : CompactSpace attachingRegion := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
  let b : FramedDiskBoundary M OG.obstacleWExt := {
    map := fun p => F p.1
    isEmbedding := (hBdyCont.isClosedEmbedding hBdyInj).isEmbedding
    disjoint_obstacle := (Q.dual k).disjoint_K.mono_left
      (fun _ ⟨p,hp⟩ => hRange ⟨p.1,hp⟩) }
  have hOpenDisj : Disjoint (F '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p,hp,rfl⟩ ⟨q,hq⟩
    have hqp : F q.1 = F p := hq
    have hpatch : f p.1 ∈ range (Q.patch k) := by
      by_contra hn
      exact Set.disjoint_left.mp (Q.dual_outside_patch_clear k)
        ⟨a p,hn,rfl⟩ (Or.inl (Or.inl (hqp ▸ hBdyThick q)))
    have heq : p = q.1 :=
      ha (Q.dualFraming_injOn_patch k hpatch (hBdyPatch q) hqp.symm)
    have hn : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
    rw [heq, mem_sphere_zero_iff_norm.mp q.2] at hn
    exact (lt_irrefl 1) hn
  let D : CInfFramedDisc b := {
    framing := F
    agrees_boundary := fun _ => rfl
    disjoint_K := (Q.dual k).disjoint_K.mono_left hRange
    locally_injective := fun p => by
      obtain ⟨U,hU,hI⟩ := (Q.dual k).locally_injective (a p)
      refine ⟨a ⁻¹' U,a.continuous.continuousAt.preimage_mem_nhds hU,?_⟩
      intro p₁ hp₁ p₂ hp₂ he
      exact ha (hI hp₁ hp₂ he)
    extMap := puncturedSphereFramedMap4D (Q.dual k) (Q.hitSphere k) R
    contMDiff_extMap := puncturedSphereFramedMap4D_smooth (Q.dual k) (Q.hitSphere k) R
    extMap_eq := puncturedSphereFramedMap4D_eq (Q.dual k) (Q.hitSphere k) hR }
  let C : SmoothCap4D b := {
    disc := D
    bij_fderiv := puncturedSphereFramedMap4D_regular (Q.dual k) (Q.dual_regular k) (Q.hitSphere k) hR
    open_disj_bdy := hOpenDisj }
  have hCoreClear : Disjoint (range F) (G_W k).stage1.toThickened.coreSurface := by
    rw [Set.disjoint_left]
    rintro _ ⟨p,rfl⟩ hc
    by_cases h : f p.1 ∈ range (Q.patch k)
    · obtain ⟨u,hu⟩ := h
      have hne : (u : Euc2) ≠ 0 := by
        intro h0
        have h0' : u = (⟨0,mem_closedBall_self zero_le_one⟩ : ClosedD2) := Subtype.ext h0
        have hc' : f p.1 = Q.hitSphere k := hu.symm.trans
          ((congrArg (Q.patch k) h0').trans (Q.patch_center k))
        exact puncturedSphereCap_avoids_pole (Q.hitSphere k) hR p.1 hc'
      rw [hFrame, ← hu, Q.product_patch] at hc
      exact hne (((G_W k).strictBase_core_and_higher (Q.patchBase_strict k p.2) u).2.1.mp hc)
    · exact Set.disjoint_left.mp (Q.dual_outside_patch_clear k)
        ⟨a p,h,rfl⟩ (Or.inl (Or.inl ((G_W k).stage1.toThickened.coreSurface_subset hc)))
  refine ⟨R,hR,b,C,hLat,rfl,fun _ => rfl,?_,?_,hRange.trans (Q.dual_sub k),
    (Q.dual k).disjoint_K.mono_left hRange,hCoreClear,
    fun j => (Q.dual_higherA_clear k j).mono_left hRange,
    fun j => (Q.dual_higherB_clear k j).mono_left hRange,
    fun l h => (Q.dual_foreign_body_clear k l h).mono_left hRange,
    fun l => (Q.dual_caps_clear k l).mono_left hRange,
    (Q.dual_protected_collar_clear k).mono_left hRange⟩
  · intro p
    change F p.1 = _
    rw [hFrame,hLatEq]
  · intro p
    obtain ⟨u,hu,he⟩ := hLatMem p
    refine ⟨u,hu,he,?_⟩
    change F p.1 = _
    rw [hFrame,← he,Q.product_patch]

end Geometric

#print axioms exists_v3Latitude_radius
#print axioms P1BGeometricHandoffV3.patchFraming_injective
#print axioms P1BGeometricHandoffV3.exists_regularLatitudeCap

end Poincare4DModern.Core
