import Poincare4DModern.Core.OAIRootBaseMeridianTransport4D
import Poincare4DModern.Core.OAIGeometricMeridianFilling4D
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected

/-! Strict punctured-root-base path connectivity and continuous meridian
fillings away from the root core and higher-stage thickenings. The path
transport may enter the inner protected collar and lies in the old
root thickening; no full-body or old-collar disjointness is asserted. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold unitInterval Convex

private lemma rootPath_norm_sq (x : Euc2) : ‖x‖^2 = x 0^2 + x 1^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp [Real.norm_eq_abs,sq_abs]

private lemma rootPath_abs_coord_le (x : Euc2) (j : Fin 2) : |x j| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j

private lemma rootPath_outerBase_mem {g : ℕ} (hg : 1 ≤ g) {x : Euc2}
    (hlo : (1/2 : ℝ) ≤ ‖x‖) (hhi : ‖x‖ < 1) : x ∈ strictRootPuncturedBase g := by
  refine ⟨hhi,fun j => ?_⟩
  by_contra! h
  linarith [punctureBall_norm_lt_quarter hg j h]

/-- Join a clear point of norm at most 1/2 vertically to the outer
annulus. The centers all have second coordinate zero, and keeping the
sign of the second coordinate makes every squared distance to a center
nondecreasing. -/
private theorem rootPath_join_outer {g : ℕ} (_hg : 1 ≤ g) {p : Euc2}
    (hp : p ∈ strictRootPuncturedBase g) :
    ∃ q : Euc2, (1/2 : ℝ) ≤ ‖q‖ ∧ ‖q‖ < 1 ∧
      JoinedIn (strictRootPuncturedBase g) p q := by
  by_cases hpbig : (1/2 : ℝ) ≤ ‖p‖
  · exact ⟨p,hpbig,hp.1,JoinedIn.refl hp⟩
  have hp0 : |p 0| ≤ (1/2 : ℝ) := (rootPath_abs_coord_le p 0).trans (le_of_not_ge hpbig)
  have hp1 : |p 1| ≤ (1/2 : ℝ) := (rootPath_abs_coord_le p 1).trans (le_of_not_ge hpbig)
  let q : Euc2 := WithLp.toLp 2 ![p 0,if p 1 < 0 then -(1/2 : ℝ) else (1/2 : ℝ)]
  have hq0 : q 0 = p 0 := by simp [q]
  have hq1 : q 1 = if p 1 < 0 then -(1/2 : ℝ) else (1/2 : ℝ) := by simp [q]
  have hq1abs : |q 1| = (1/2 : ℝ) := by rw [hq1]; split <;> norm_num
  have hqlo : (1/2 : ℝ) ≤ ‖q‖ := hq1abs ▸ rootPath_abs_coord_le q 1
  have hqhi : ‖q‖ < 1 := by
    have hpsq : (p 0)^2 ≤ (1/2 : ℝ)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp0 2
    have hqsq : (q 1)^2 = (1/2 : ℝ)^2 := by rw [← sq_abs,hq1abs]
    have h := rootPath_norm_sq q
    rw [hq0,hqsq] at h
    nlinarith [norm_nonneg q]
  refine ⟨q,hqlo,hqhi,JoinedIn.of_segment_subset ?_⟩
  rintro x ⟨a,c,ha,hc,hac,rfl⟩
  let x : Euc2 := a • p + c • q
  have hx0 : x 0 = p 0 := by
    simp only [x,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,hq0]
    rw [← add_mul,hac,one_mul]
  have hx1 : x 1 = a * p 1 + c * q 1 := by
    simp [x,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  have hx1sq : (p 1)^2 ≤ (x 1)^2 := by
    by_cases hs : p 1 < 0
    · have hq1' : q 1 = -(1/2 : ℝ) := by simp only [hq1,hs,ite_true]
      have hp1lb : -(1/2 : ℝ) ≤ p 1 := (abs_le.mp hp1).1
      have hcmp : x 1 ≤ p 1 := by
        rw [hx1,hq1']
        nlinarith [mul_nonneg hc (sub_nonneg.mpr hp1lb)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hcmp) (show 0 ≤ -(p 1 + x 1) by linarith)]
    · have hq1' : q 1 = (1/2 : ℝ) := by simp only [hq1,hs,ite_false]
      have hp1ub : p 1 ≤ (1/2 : ℝ) := (abs_le.mp hp1).2
      have hcmp : p 1 ≤ x 1 := by
        rw [hx1,hq1']
        nlinarith [mul_nonneg hc (sub_nonneg.mpr hp1ub)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hcmp) (show 0 ≤ p 1 + x 1 by linarith)]
  have hxhi : ‖x‖ < 1 := by
    have hnp := norm_add_le (a • p) (c • q)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hc] at hnp
    have hsum : a * ‖p‖ + c * ‖q‖ < 1 := by
      by_cases ha0 : a = 0
      · have hc1 : c = 1 := by linarith
        simpa [ha0,hc1] using hqhi
      · nlinarith [mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) (sub_pos.mpr hp.1),
          mul_nonneg hc (sub_nonneg.mpr hqhi.le)]
    exact lt_of_le_of_lt hnp hsum
  refine ⟨hxhi,fun j => ?_⟩
  have hj1 : punctureCenter g j 1 = 0 := by simp [punctureCenter]
  have hsq : ‖p-punctureCenter g j‖^2 ≤ ‖x-punctureCenter g j‖^2 := by
    rw [rootPath_norm_sq,rootPath_norm_sq]
    simp only [PiLp.sub_apply,hx0,hj1,sub_zero]
    linarith [hx1sq]
  have hd : ‖p-punctureCenter g j‖ ≤ ‖x-punctureCenter g j‖ := by
    by_contra! h
    exact (not_lt_of_ge hsq) (pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num : (2:ℕ) ≠ 0))
  exact lt_of_lt_of_le (hp.2 j) hd

/-- The outer annular part joins radially to the circle of radius 1/2. -/
private theorem rootPath_join_circle {g : ℕ} (hg : 1 ≤ g) {q : Euc2}
    (hlo : (1/2 : ℝ) ≤ ‖q‖) (hhi : ‖q‖ < 1) :
    ∃ s : Euc2, s ∈ sphere (0 : Euc2) (1/2 : ℝ) ∧
      JoinedIn (strictRootPuncturedBase g) q s := by
  have hn : 0 < ‖q‖ := by linarith
  let c : ℝ := (1/2)/‖q‖
  have hcpos : 0 < c := div_pos (by norm_num) hn
  have hcle : c ≤ 1 := (div_le_one hn).mpr hlo
  have hcn : c * ‖q‖ = 1/2 := div_mul_cancel₀ _ hn.ne'
  let s : Euc2 := c • q
  have hs : ‖s‖ = 1/2 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hcpos]; exact hcn
  refine ⟨s,mem_sphere_zero_iff_norm.mpr hs,JoinedIn.of_segment_subset ?_⟩
  rintro x ⟨a,b,ha,hb,hab,rfl⟩
  have he : a • q + b • s = (a+b*c) • q := by simp [s,add_smul,smul_smul]
  have hlow : c ≤ a+b*c := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hcle)]
  have hupp : a+b*c ≤ 1 := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hcle)]
  have hpos : 0 < a+b*c := hcpos.trans_le hlow
  rw [he]
  apply rootPath_outerBase_mem hg
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hpos,←hcn]
    exact mul_le_mul_of_nonneg_right hlow hn.le
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hpos]
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right hupp hn.le) hhi

/-- The actual normalized punctured base minus all its closed punctures
is path-connected. -/
theorem isPathConnected_strictRootPuncturedBase {g : ℕ} (hg : 1 ≤ g) :
    IsPathConnected (strictRootPuncturedBase g) := by
  have hsphere : sphere (0 : Euc2) (1/2 : ℝ) ⊆ strictRootPuncturedBase g := by
    intro p hp
    have hn := mem_sphere_zero_iff_norm.mp hp
    exact rootPath_outerBase_mem hg hn.ge (by rw [hn]; norm_num)
  have hrank : 1 < Module.rank ℝ Euc2 := by
    rw [← Module.finrank_eq_rank (R := ℝ) (M := Euc2),finrank_euclideanSpace_fin]; norm_num
  have hpc : IsPathConnected (sphere (0 : Euc2) (1/2 : ℝ)) :=
    isPathConnected_sphere hrank 0 (by norm_num)
  obtain ⟨z,hz⟩ := hpc.nonempty
  refine ⟨z,hsphere hz,fun p hp => ?_⟩
  obtain ⟨q,hqlo,hqhi,hpq⟩ := rootPath_join_outer hg hp
  obtain ⟨s,hs,hqs⟩ := rootPath_join_circle hg hqlo hqhi
  exact ((hpc.joinedIn z hz s hs).mono hsphere).trans (hpq.trans hqs).symm

/-- Paste a boundary-matching annulus to a disk by radial rescaling.
The outside circle has the value of the annulus at time zero. -/
theorem exists_disk_of_boundary_annulus {M : Type} [TopologicalSpace M]
    (A : C(unitInterval × BoundaryS1,M)) (F : C(ClosedD2,M))
    (hmatch : ∀ z : BoundaryS1, A (1,z) = F (boundaryS1ToD2 z)) :
    ∃ D : C(ClosedD2,M), (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = A (0,z)) ∧
      range D ⊆ range F ∪ range A := by
  classical
  let Inner : Set ClosedD2 := {x | ‖(x:Euc2)‖ ≤ 1/2}
  let OuterSet : Set ClosedD2 := {x | (1/2 : ℝ) ≤ ‖(x:Euc2)‖}
  have hI : IsClosed Inner := isClosed_le continuous_subtype_val.norm continuous_const
  have hO : IsClosed OuterSet := isClosed_le continuous_const continuous_subtype_val.norm
  let inn (x : Inner) : ClosedD2 :=
    ⟨(2:ℝ) • x.1.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have hx : ‖(x.1:Euc2)‖ ≤ 1/2 := x.2
      linarith)⟩
  have hInn : Continuous inn := (continuous_subtype_val.comp continuous_subtype_val).const_smul (2:ℝ) |>.subtype_mk _
  have hpos (x : OuterSet) : 0 < ‖(x.1:Euc2)‖ := by
    have hx : (1/2:ℝ) ≤ ‖(x.1:Euc2)‖ := x.2
    linarith
  let out (x : OuterSet) : unitInterval × BoundaryS1 :=
    (⟨2-2*‖(x.1:Euc2)‖,by
      have hx : (1/2:ℝ) ≤ ‖(x.1:Euc2)‖ := x.2
      have hx1 := norm_le_one_of_closedD2 x.1
      exact ⟨by linarith,by linarith⟩⟩,
    ⟨‖(x.1:Euc2)‖⁻¹ • x.1.1,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (hpos x).ne'])⟩)
  have hoX : Continuous (fun x : OuterSet => (x.1:Euc2)) := continuous_subtype_val.comp continuous_subtype_val
  have hOut : Continuous out :=
    ((continuous_const.sub (continuous_const.mul hoX.norm)).subtype_mk _).prodMk
      (((hoX.norm.inv₀ fun x => (hpos x).ne').smul hoX).subtype_mk _)
  have houtside (x : ClosedD2) (hx : x ∉ Inner) : x ∈ OuterSet := by
    change ¬ ‖(x:Euc2)‖ ≤ 1/2 at hx
    change (1/2:ℝ) ≤ ‖(x:Euc2)‖
    exact le_of_not_ge hx
  let f (x : ClosedD2) : M := if hx : x ∈ Inner then F (inn ⟨x,hx⟩)
    else A (out ⟨x,houtside x hx⟩)
  have hglue (x : ClosedD2) (hxi : x ∈ Inner) (hxo : x ∈ OuterSet) :
      F (inn ⟨x,hxi⟩) = A (out ⟨x,hxo⟩) := by
    have hn : ‖(x:Euc2)‖ = 1/2 := le_antisymm hxi hxo
    let y := out ⟨x,hxo⟩
    have ht : y.1 = 1 := by apply Subtype.ext; change 2-2*‖(x:Euc2)‖ = 1; rw [hn]; norm_num
    have hz : boundaryS1ToD2 y.2 = inn ⟨x,hxi⟩ := by
      apply Subtype.ext
      change ‖(x:Euc2)‖⁻¹ • x.1 = (2:ℝ) • x.1
      rw [hn]; norm_num
    change F (inn ⟨x,hxi⟩) = A (y.1,y.2)
    rw [ht,hmatch,hz]
  have hfi : ContinuousOn f Inner := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : Inner.domRestrict f = F ∘ inn := by funext x; exact dite_eq_left x.2
    rw [he]
    exact F.continuous.comp hInn
  have hfo : ContinuousOn f OuterSet := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : OuterSet.domRestrict f = A ∘ out := by
      funext x
      by_cases hx : x.1 ∈ Inner
      · change f x.1 = A (out x)
        rw [show f x.1 = F (inn ⟨x.1,hx⟩) from dite_eq_left hx]
        exact hglue x.1 hx x.2
      · exact dite_eq_right hx
    rw [he]
    exact A.continuous.comp hOut
  have hun : Inner ∪ OuterSet = univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true]
    exact le_total ‖(x:Euc2)‖ (1/2)
  have hc := continuousOn_univ.mp (hun ▸ hfi.union_of_isClosed hfo hI hO)
  refine ⟨⟨f,hc⟩,?_,?_⟩
  · intro z
    let x := boundaryS1ToD2 z
    have hn : ‖(x:Euc2)‖ = 1 := norm_eq_one_of_boundaryS1 z
    have hx : x ∉ Inner := by intro h; change ‖(x:Euc2)‖ ≤ 1/2 at h; linarith
    change f x = A (0,z)
    rw [show f x = A (out ⟨x,houtside x hx⟩) from dite_eq_right hx]
    congr 1
    apply Prod.ext
    · apply Subtype.ext; change 2-2*‖(x:Euc2)‖ = 0; rw [hn]; norm_num
    · apply Subtype.ext; change ‖(x:Euc2)‖⁻¹ • x.1 = z.1; rw [hn]; simp [x,boundaryS1ToD2]
  · rintro _ ⟨x,rfl⟩
    change f x ∈ range F ∪ range A
    by_cases hx : x∈Inner
    · refine Or.inl ⟨inn ⟨x,hx⟩,?_⟩
      simp [f,hx]
    · refine Or.inr ⟨out ⟨x,houtside x hx⟩,?_⟩
      simp [f,hx]

/-- Every positive meridian of radius at most 1 at a clear punctured
base point of the actual V3 root has a continuous disk filling in N₀,
with strict avoidance of the root core and all higher-stage thickenings.
Unlike the distinguished V3 patch filler, no old-collar avoidance is
claimed for the annular transport. -/
theorem P1BGeometricHandoffV3.exists_strictBaseMeridianFill
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (k : OG.κ) {p : Euc2} (hp : p ∈ strictRootPuncturedBase (G_W k).stage1.toThickened.genus)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ D : C(ClosedD2,M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        (G_W k).stage1.baseMap (euc2ProdToEuc4 (p,ρ • z.1))) ∧
      range D ⊆ N₀ k ∧
      Disjoint (range D) (G_W k).stage1.toThickened.coreSurface ∧
      (∀ j, Disjoint (range D) ((G_W k).stage2A j).toThickened.thickening) ∧
      (∀ j, Disjoint (range D) ((G_W k).stage2B j).toThickened.thickening) := by
  have hq : Q.hitBase k ∈ strictRootPuncturedBase (G_W k).stage1.toThickened.genus := by
    refine ⟨?_,fun j => ?_⟩
    · linarith [Q.hit_room k,Q.patchRadius_pos k]
    · linarith [Q.hit_avoids_punctures k j,Q.patchRadius_pos k]
  obtain ⟨α,hα⟩ := (isPathConnected_strictRootPuncturedBase (G_W k).stage1.genus_pos).joinedIn
    p hp (Q.hitBase k) hq
  obtain ⟨A,_,hA0,hA1,hAs,hAc,hAA,hAB⟩ := (G_W k).exists_strictBaseMeridianTransport
    α hα hρ hρ₁ (by norm_num : (0:ℝ) < 1) le_rfl
  obtain ⟨F,hFb,hFs,_,hFc,hFA,hFB,_,_,_⟩ := Q.exists_rootMeridianFill k
  have hmatch (z : BoundaryS1) : A (1,z) = F (boundaryS1ToD2 z) := by
    rw [hA1,hFb,one_smul]
  obtain ⟨D,hDb,hDs⟩ := exists_disk_of_boundary_annulus A F hmatch
  have hAN : range A ⊆ N₀ k := fun x hx => hGW k
    ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier (Or.inl (Or.inl (hAs hx))))
  refine ⟨D,fun z => (hDb z).trans (hA0 z),
    hDs.trans (union_subset (hFs.trans interior_subset) hAN),
    (Disjoint.union_left hFc hAc).mono_left hDs,
    fun j => (Disjoint.union_left (hFA j) (hAA j)).mono_left hDs,
    fun j => (Disjoint.union_left (hFB j) (hAB j)).mono_left hDs⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.isPathConnected_strictRootPuncturedBase
#print axioms Poincare4DModern.Core.exists_disk_of_boundary_annulus
#print axioms Poincare4DModern.Core.P1BGeometricHandoffV3.exists_strictBaseMeridianFill
