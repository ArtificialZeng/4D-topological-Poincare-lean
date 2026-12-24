import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAIRootMeridianCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Meridian transport along clear points of the actual root punctured
base. The annulus stays in the old root thickening, but avoids its core
and every higher-stage thickening. This is core avoidance, not exterior
avoidance of the old closed root thickening. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold unitInterval

/-- Interior points of the punctured root base, excluding all seams. -/
def strictRootPuncturedBase (g : ℕ) : Set Euc2 :=
  {p | ‖p‖ < 1 ∧ ∀ j : Fin g, punctureRadius g < ‖p - punctureCenter g j‖}

section Transport

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

/-- A point in a strict base normal fibre lies in the root thickening,
meets the root core iff its normal coordinate is zero, and cannot lie
in a torus piece or in any attached higher-stage thickening. -/
theorem SmoothModelHeight2Grope4D.strictBase_core_and_higher
    (G : SmoothModelHeight2Grope4D b) {x : Euc2}
    (hx : x ∈ strictRootPuncturedBase G.stage1.toThickened.genus) (v : ClosedD2) :
    let z := G.stage1.baseMap (euc2ProdToEuc4 (x,v.1))
    z ∈ G.stage1.toThickened.thickening ∧
    (z ∈ G.stage1.toThickened.coreSurface ↔ (v:Euc2) = 0) ∧
    (∀ j, z ∉ (G.stage2A j).toThickened.thickening) ∧
    (∀ j, z ∉ (G.stage2B j).toThickened.thickening) := by
  let S := G.stage1
  let p : StandardHandle := (⟨x,mem_closedBall_zero_iff.mpr hx.1.le⟩,v)
  have hp : p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun j =>
    (hx.2 j).le
  let z := S.baseMap (handleToEuc4 p)
  have hzBase : z ∈ S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) :=
    ⟨_,⟨p,hp,rfl⟩,rfl⟩
  have hzThick : z ∈ S.toThickened.thickening := by
    rw [S.thickening_eq]
    exact Or.inl hzBase
  have hNoTorus (j : Fin S.toThickened.genus) : z ∉ S.torusMap j '' modelPuncturedTorus4D := by
    intro hmem
    have hj : z ∈ (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
        (S.torusMap j '' modelPuncturedTorus4D) := ⟨hzBase,hmem⟩
    rw [S.base_inter_torus j] at hj
    obtain ⟨_,⟨q,hq,rfl⟩,heq⟩ := hj
    have he := S.injOn_base
      ⟨q,punctureSeam_subset_puncturedDiscBase S.genus_pos j hq,rfl⟩
      ⟨p,hp,rfl⟩ heq
    have hqp := isEmbedding_handleToEuc4.injective he
    subst q
    exact (ne_of_lt (hx.2 j)) (Eq.symm hq)
  have hCoreSub : modelPuncturedTorusCore ⊆ modelPuncturedTorus4D := by
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨(q,⟨0,mem_closedBall_self zero_le_one⟩),⟨hq,trivial⟩,rfl⟩
  refine ⟨hzThick,?_,?_,?_⟩
  · constructor
    · intro hc
      change z ∈ S.toThickened.coreSurface at hc
      rw [S.coreSurface_eq] at hc
      rcases hc with ⟨_,⟨q,hq,rfl⟩,heq⟩ | htor
      · have he := S.injOn_base ⟨q,hq.1,rfl⟩ ⟨p,hp,rfl⟩ heq
        have hqp := isEmbedding_handleToEuc4.injective he
        subst q
        exact hq.2
      · rcases mem_iUnion.mp htor with ⟨j,hj⟩
        exact (hNoTorus j (Set.image_mono hCoreSub hj)).elim
    · intro hv
      change z ∈ S.toThickened.coreSurface
      rw [S.coreSurface_eq]
      exact Or.inl ⟨_,⟨p,⟨hp,hv⟩,rfl⟩,rfl⟩
  · intro j hj
    have he : z ∈ Set.range (S.toThickened.basisA j).map := by
      rw [← G.stage2A_inter_stage1 j]
      exact ⟨hj,hzThick⟩
    exact hNoTorus j ((S.basisA_subset_bdry j he).1)
  · intro j hj
    have he : z ∈ Set.range (S.toThickened.basisB j).map := by
      rw [← G.stage2B_inter_stage1 j]
      exact ⟨hj,hzThick⟩
    exact hNoTorus j ((S.basisB_subset_bdry j he).1)

/-- Exact meridian transport along any path in the clear punctured base.
The two positive normal radii may differ: the transport uses their linear
interpolation. Taking a constant path and final radius 1 gives the radial
annulus reaching the boundary of the V3 product patch. -/
theorem SmoothModelHeight2Grope4D.exists_strictBaseMeridianTransport
    (G : SmoothModelHeight2Grope4D b) {p q : Euc2}
    (α : Path p q) (hα : ∀ t : unitInterval, α t ∈ strictRootPuncturedBase G.stage1.toThickened.genus)
    {ρ ρend : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hρend : 0 < ρend) (hρend₁ : ρend ≤ 1) :
    ∃ A : C(unitInterval × BoundaryS1,M),
      (∀ t z, A (t,z) = G.stage1.baseMap
        (euc2ProdToEuc4 (α t, ((1-(t:ℝ))*ρ+(t:ℝ)*ρend) • z.1))) ∧
      (∀ z : BoundaryS1, A (0,z) = G.stage1.baseMap (euc2ProdToEuc4 (p,ρ • z.1))) ∧
      (∀ z : BoundaryS1, A (1,z) = G.stage1.baseMap (euc2ProdToEuc4 (q,ρend • z.1))) ∧
      range A ⊆ G.stage1.toThickened.thickening ∧
      Disjoint (range A) G.stage1.toThickened.coreSurface ∧
      (∀ j, Disjoint (range A) (G.stage2A j).toThickened.thickening) ∧
      (∀ j, Disjoint (range A) (G.stage2B j).toThickened.thickening) := by
  let S := G.stage1
  let rad : unitInterval → ℝ := fun t => (1-(t:ℝ))*ρ+(t:ℝ)*ρend
  have hradpos (t : unitInterval) : 0 < rad t := by
    by_cases he : (t:ℝ) = 1
    · simpa [rad,he] using hρend
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr (lt_of_le_of_ne t.2.2 he)) hρ)
        (mul_nonneg t.2.1 hρend.le)
  have hradle (t : unitInterval) : rad t ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hρ₁ (sub_nonneg.mpr t.2.2)
    have h2 := mul_le_mul_of_nonneg_left hρend₁ t.2.1
    dsimp [rad]
    linarith
  have hradcont : Continuous rad :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  let ψ : unitInterval × BoundaryS1 → Euc4 := fun w =>
    euc2ProdToEuc4 (α w.1, rad w.1 • w.2.1)
  have hψ : Continuous ψ := contDiff_euc2ProdToEuc4.continuous.comp
    ((α.continuous.comp continuous_fst).prodMk
      ((hradcont.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)))
  have hvnorm (w : unitInterval × BoundaryS1) : ‖rad w.1 • w.2.1‖ = rad w.1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hradpos w.1),
      norm_eq_one_of_boundaryS1 w.2,mul_one]
  let d (w : unitInterval × BoundaryS1) : ClosedD2 :=
    ⟨rad w.1 • w.2.1, mem_closedBall_zero_iff.mpr (by rw [hvnorm]; exact hradle w.1)⟩
  have hψdom (w : unitInterval × BoundaryS1) : ψ w ∈ S.baseOpenDom := by
    let v : StandardHandle :=
      (⟨α w.1,mem_closedBall_zero_iff.mpr (hα w.1).1.le⟩, d w)
    have hv : v ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun j =>
      ((hα w.1).2 j).le
    exact S.base_subset_dom ⟨v,hv,rfl⟩
  let A : C(unitInterval × BoundaryS1,M) :=
    ⟨S.baseMap ∘ ψ, S.contMDiffOn_baseMap.continuousOn.comp_continuous hψ hψdom⟩
  have hgeom (w : unitInterval × BoundaryS1) := G.strictBase_core_and_higher (hα w.1) (d w)
  have hnz (w : unitInterval × BoundaryS1) : (d w : Euc2) ≠ 0 := by
    intro he
    have hc := congrArg norm he
    change ‖rad w.1 • w.2.1‖ = ‖(0:Euc2)‖ at hc
    rw [hvnorm,norm_zero] at hc
    exact (hradpos w.1).ne' hc
  refine ⟨A,fun _ _ => rfl,?_,?_,?_,?_,?_,?_⟩
  · intro z
    change G.stage1.baseMap (euc2ProdToEuc4 (α 0,rad 0 • z.1)) = _
    simp [rad]
  · intro z
    change G.stage1.baseMap (euc2ProdToEuc4 (α 1,rad 1 • z.1)) = _
    simp [rad]
  · rintro _ ⟨w,rfl⟩
    exact (hgeom w).1
  · rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ hw
    exact hnz w ((hgeom w).2.1.mp hw)
  · intro j
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ hw
    exact (hgeom w).2.2.1 j hw
  · intro j
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ hw
    exact (hgeom w).2.2.2 j hw

end Transport
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SmoothModelHeight2Grope4D.strictBase_core_and_higher
#print axioms Poincare4DModern.Core.SmoothModelHeight2Grope4D.exists_strictBaseMeridianTransport
