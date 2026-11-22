import B4AStatements
import B4AStageInterior
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# LEAD-R16-AGY-B4B, module 3: local IFT chart infrastructure

Provides:
* `ProductChart M`: open product-ball chart straightening `movedUnion M`;
* `doublePoints`, `simple_unique_preimage`, `double_preimages`, `dual_second_not_double`;
* finite-dimensional linear complements (`exists_compl_equiv`) and `det ≠ 0` equivalences (`equivOfDetNeZero`);
* `lift_ift_to_complement`: lifting a `FourSpace` IFT open embedding into `Complement Q`;
* `hasFDerivAt_sheetSum`, `isClosed_otherCores`, `restrict_product_emb`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
open scoped ContinuousMap ContDiff
namespace Poincare4D.Row4Design.B4A
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex)
open PlacementContractR3
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (levelSet isClosed_levelSet)
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2 Poincare4D.Row4Design

/-- The union of the moved cores inside `Complement Q`. -/
def movedUnion {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) : Set (Complement Q) :=
  ⋃ a : PortIndex Q 1, range (M.core a)

/-- The union of the moved cores is closed in `Complement Q`. -/
theorem isClosed_movedUnion {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) :
    IsClosed (movedUnion M) :=
  isClosed_iUnion_of_finite fun a => (M.core_proper a).isClosedMap.isClosed_range

/-- An open product-ball chart in `Complement Q` straightening `movedUnion M` to `(Z₁ × B₂) ∪ (B₁ × Z₂)`. -/
structure ProductChart {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) where
  r₁ : ℝ
  r₂ : ℝ
  hr₁ : 0 < r₁
  hr₂ : 0 < r₂
  Z₁ : Set Plane
  Z₂ : Set Plane
  Φ : ↥(ball (0 : Plane) r₁ ×ˢ ball (0 : Plane) r₂) → Complement Q
  emb : IsOpenEmbedding Φ
  core : ∀ k, Φ k ∈ movedUnion M ↔ k.1.1 ∈ Z₁ ∨ k.1.2 ∈ Z₂

/-- Finite set of double-point preimages of `M.core a`. -/
def doublePoints {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) (a : PortIndex Q 1) :
    Set Plane :=
  range (M.crossings a).first ∪ range (M.crossings a).second

theorem finite_doublePoints {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) (a : PortIndex Q 1) :
    (doublePoints M a).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

theorem simple_unique_preimage {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E)
    (a : PortIndex Q 1) {z₀ : Plane} (hz₀ : z₀ ∉ doublePoints M a) {z : Plane}
    (h : M.core a z = M.core a z₀) : z = z₀ := by
  by_contra hne
  obtain ⟨i, hi | hi⟩ := ((M.crossings a).complete z z₀ hne).mp h
  · exact hz₀ (Or.inr ⟨i, hi.2⟩)
  · exact hz₀ (Or.inl ⟨i, hi.1⟩)

theorem double_preimages {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E)
    (a : PortIndex Q 1) (i : Fin (M.crossings a).count) {z : Plane}
    (h : M.core a z = M.core a ((M.crossings a).first i)) :
    z = (M.crossings a).first i ∨ z = (M.crossings a).second i := by
  by_cases h1 : z = (M.crossings a).first i
  · exact Or.inl h1
  · obtain ⟨j, ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩⟩ := ((M.crossings a).complete z _ h1).mp h
    · have hij : j = i := (M.crossings a).simple j i (hj1.symm ▸ h)
      subst hij
      exact False.elim ((M.crossings a).distinct j (hj1.trans hj2.symm ▸ h1).symm)
    · have hij : j = i := (M.crossings a).simple j i (by rw [hj1])
      subst hij
      exact Or.inr hj2.symm

theorem dual_second_not_double {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E)
    (a : PortIndex Q 1) : (M.geometric a).second ∉ doublePoints M a := by
  rintro (⟨i, hi⟩ | ⟨i, hi⟩)
  · have hinc : M.dual a (M.geometric a).first = M.core a ((M.crossings a).second i) :=
      ((M.geometric a).transverse.incidence).trans (by rw [← hi]; exact ((M.crossings a).transverse i).incidence)
    exact (M.crossings a).distinct i (hi.trans (((M.geometric a).unique _ _).mp hinc).2.symm)
  · have hinc : M.dual a (M.geometric a).first = M.core a ((M.crossings a).first i) :=
      ((M.geometric a).transverse.incidence).trans (by rw [← hi]; exact ((M.crossings a).transverse i).incidence.symm)
    exact (M.crossings a).distinct i ((((M.geometric a).unique _ _).mp hinc).2.trans hi.symm)

theorem exists_compl_equiv (L : Plane →L[ℝ] FourSpace) (hL : Function.Injective L) :
    ∃ (N : Plane →L[ℝ] FourSpace) (e : FourSpace ≃L[ℝ] FourSpace),
      (e : FourSpace →L[ℝ] FourSpace) = L.coprod N := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range L.toLinearMap)
  have hr : Module.finrank ℝ (LinearMap.range L.toLinearMap) = 2 := by
    rw [LinearMap.finrank_range_of_inj hL, Complex.finrank_real_complex]
  have h4 : Module.finrank ℝ FourSpace = 4 := by
    rw [Module.finrank_prod, Complex.finrank_real_complex]
  have hWdim : Module.finrank ℝ Plane = Module.finrank ℝ W := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hW
    rw [hr, h4] at hsum; rw [Complex.finrank_real_complex]; omega
  let eW : Plane ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq Plane W hWdim
  let N : Plane →L[ℝ] FourSpace := (W.subtype.comp eW.toLinearMap).toContinuousLinearMap
  have hinj : Function.Injective (L.coprod N).toLinearMap := by
    intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ huv
    have h1 : L (u₁ - u₂) = N (v₂ - v₁) := by
      have h0 : L u₁ + N v₁ = L u₂ + N v₂ := huv
      rw [map_sub, map_sub]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (N v₂), ← h0, add_comm])
    have hLu0 : L (u₁ - u₂) = 0 := Submodule.disjoint_def.mp hW.disjoint _ ⟨u₁ - u₂, rfl⟩ (h1 ▸ (eW (v₂ - v₁)).property)
    have hNv0 : N (v₂ - v₁) = 0 := h1.symm.trans hLu0
    have hu : u₁ - u₂ = 0 := hL (by simpa using hLu0)
    have hv : v₂ - v₁ = 0 := eW.injective (Subtype.ext hNv0)
    exact Prod.ext (sub_eq_zero.mp hu) (sub_eq_zero.mp hv).symm
  have hbij : Function.Bijective (L.coprod N).toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact ⟨N, (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv, by ext z <;> rfl⟩

def equivOfDetNeZero (A : FourSpace →L[ℝ] FourSpace) (h : LinearMap.det A.toLinearMap ≠ 0) :
    {e : FourSpace ≃L[ℝ] FourSpace // (e : FourSpace →L[ℝ] FourSpace) = A} := by
  have hu : IsUnit A.toLinearMap :=
    (LinearMap.isUnit_iff_isUnit_det A.toLinearMap).mpr (isUnit_iff_ne_zero.mpr h)
  have hbij : Function.Bijective A.toLinearMap := Module.End.isUnit_iff.mp hu
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap hbij).toContinuousLinearEquiv, by ext z <;> rfl⟩

theorem hasFDerivAt_sheetSum {g₁ g₂ : Plane → FourSpace} {w₁ w₂ : Plane} {y₀ : FourSpace}
    (h₁ : ContDiffAt ℝ ∞ g₁ w₁) (h₂ : ContDiffAt ℝ ∞ g₂ w₂) :
    ContDiffAt ℝ ∞ (fun p : FourSpace => g₁ (w₁ + p.1) + g₂ (w₂ + p.2) - y₀) (0, 0) ∧
    HasFDerivAt (fun p : FourSpace => g₁ (w₁ + p.1) + g₂ (w₂ + p.2) - y₀)
      ((fderiv ℝ g₁ w₁).coprod (fderiv ℝ g₂ w₂)) (0, 0) := by
  have h1' : ContDiffAt ℝ ∞ g₁ (w₁ + (0 : Plane)) := by simpa using h₁
  have h2' : ContDiffAt ℝ ∞ g₂ (w₂ + (0 : Plane)) := by simpa using h₂
  refine ⟨((h1'.comp (0, 0) (contDiffAt_const.add contDiffAt_fst)).add
      (h2'.comp (0, 0) (contDiffAt_const.add contDiffAt_snd))).sub contDiffAt_const, ?_⟩
  have hg1 : HasFDerivAt g₁ (fderiv ℝ g₁ w₁) (w₁ + (0 : Plane)) := by
    rw [add_zero]; exact (h₁.differentiableAt (by simp)).hasFDerivAt
  have hg2 : HasFDerivAt g₂ (fderiv ℝ g₂ w₂) (w₂ + (0 : Plane)) := by
    rw [add_zero]; exact (h₂.differentiableAt (by simp)).hasFDerivAt
  have d1 := hg1.comp (0, 0)
    (show HasFDerivAt (fun p : FourSpace => w₁ + p.1) (ContinuousLinearMap.fst ℝ Plane Plane) (0, 0) by
      simpa using (hasFDerivAt_const w₁ (0, 0)).add (hasFDerivAt_fst (𝕜 := ℝ) (x := ((0 : Plane), (0 : Plane)))))
  have d2 := hg2.comp (0, 0)
    (show HasFDerivAt (fun p : FourSpace => w₂ + p.2) (ContinuousLinearMap.snd ℝ Plane Plane) (0, 0) by
      simpa using (hasFDerivAt_const w₂ (0, 0)).add (hasFDerivAt_snd (𝕜 := ℝ) (x := ((0 : Plane), (0 : Plane)))))
  have heq : (fderiv ℝ g₁ w₁).comp (ContinuousLinearMap.fst ℝ Plane Plane) +
      (fderiv ℝ g₂ w₂).comp (ContinuousLinearMap.snd ℝ Plane Plane) - 0 =
      (fderiv ℝ g₁ w₁).coprod (fderiv ℝ g₂ w₂) := by ext z <;> simp
  exact heq ▸ (d1.add d2).sub (hasFDerivAt_const y₀ (0, 0))

def otherCores {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) (a : PortIndex Q 1) :
    Set (Complement Q) :=
  ⋃ b : {b : PortIndex Q 1 // b ≠ a}, range (M.core b.val)

theorem isClosed_otherCores {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) (a : PortIndex Q 1) :
    IsClosed (otherCores M a) :=
  isClosed_iUnion_of_finite fun b => (M.core_proper b.val).isClosedMap.isClosed_range

theorem core_not_mem_otherCores {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E)
    (a : PortIndex Q 1) (z : Plane) : M.core a z ∉ otherCores M a := by
  intro h; obtain ⟨⟨b, hba⟩, w, hw⟩ := mem_iUnion.mp h
  exact disjoint_left.mp (M.disjoint b a hba) ⟨w, hw⟩ ⟨z, rfl⟩

theorem isClosed_lowerSpine_handle (Q : LevelTree) :
    IsClosed (Subtype.val '' lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 : Set (Handle Q)) := by
  have hc : IsCompact (lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1) := by
    apply IsCompact.union
    · exact isCompact_iUnion fun d => isCompact_iUnion fun v =>
        isCompact_range ((blockIn Q 2 d.val (by omega) v).comp
          (FiniteKinkCore.coreDisk (Q.sign d.val v))).continuous
    · exact isCompact_iUnion fun d => isCompact_iUnion fun a =>
        isCompact_range ((blockIn Q 2 d.val (by omega) a.1).comp
          (connecting (SpinesR3Assembly.finiteSpines Q 2) ⟨d.val, by omega⟩ a)).continuous
  exact (hc.image continuous_subtype_val).isClosed

/-- Lift a `FourSpace` IFT open map into `Complement Q` through `E.charts` at an off-boundary point. -/
theorem lift_ift_to_complement {Q : LevelTree} {E : Row3Geometry Q}
    (x₀ : Complement Q) (hx_bd : x₀.val ∉ physicalBoundary Q 2)
    (hx_reg : x₀.val.val ∈ E.charts.regular)
    (F : FourSpace → FourSpace) (eL : FourSpace ≃L[ℝ] FourSpace)
    (hcd : ContDiffAt ℝ ∞ F (0, 0)) (hf : HasFDerivAt F (eL : FourSpace →L[ℝ] FourSpace) (0, 0))
    (hF0 : F (0, 0) = E.charts.chart x₀.val.val x₀.val.val)
    (U : Set (Complement Q)) (hU : IsOpen U) (hxU : x₀ ∈ U) :
    ∃ (r : ℝ) (hr : 0 < r) (Φ : ↥(ball (0 : Plane) r ×ˢ ball (0 : Plane) r) → Complement Q),
      IsOpenEmbedding Φ ∧ range Φ ⊆ U ∧
      (∀ k, (Φ k).val.val = (E.charts.chart x₀.val.val).symm (F k.val)) := by
  let c := E.charts.chart x₀.val.val
  have hxs : x₀.val.val ∈ c.source := E.charts.mem_source x₀.val.val hx_reg
  have hxt : c x₀.val.val ∈ c.target := c.map_source hxs
  have hx3 : x₀.val.val ∉ levelSet Q 3 :=
    not_mem_levelSet_three_of_not_mem_physicalBoundary Q x₀.val hx_bd
  have hxsp : x₀.val.val ∉ Subtype.val '' lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := by
    rintro ⟨y, hy, hyx⟩; exact x₀.property (Subtype.ext hyx ▸ hy)
  let W : Set (Handle Q) :=
    c.source ∩ (levelSet Q 3)ᶜ ∩ (Subtype.val '' lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1)ᶜ
  have hWo : IsOpen W :=
    (c.open_source.inter (isOpen_compl_levelSet_three Q)).inter (isClosed_lowerSpine_handle Q).isOpen_compl
  have hxW : x₀.val.val ∈ W := ⟨⟨hxs, hx3⟩, hxsp⟩
  let liftW : ↥W → Complement Q := fun y =>
    ⟨⟨y.val, compl_levelSet_three_subset_stageSet Q y.property.1.2⟩,
      fun hsp => y.property.2 ⟨_, hsp, rfl⟩⟩
  have hvv : IsEmbedding (fun z : Complement Q => z.val.val) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hlift_emb : IsOpenEmbedding liftW := by
    refine ⟨hvv.of_comp_iff.mp IsEmbedding.subtypeVal, ?_⟩
    have hr : range liftW = (fun z : Complement Q => z.val.val) ⁻¹' W := by
      ext z; exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hz => ⟨⟨z.val.val, hz⟩, Subtype.ext (Subtype.ext rfl)⟩⟩
    rw [hr]; exact hWo.preimage hvv.continuous
  let cU : Set FourSpace := c.target ∩ c.symm ⁻¹' (W ∩ Subtype.val '' (liftW ⁻¹' U))
  have hcUo : IsOpen cU := c.symm.continuousOn.isOpen_inter_preimage c.open_target
    (hWo.inter (hWo.isOpenMap_subtype_val _ (hU.preimage hlift_emb.continuous)))
  have hxcU : F (0, 0) ∈ cU := by
    rw [hF0]; refine ⟨hxt, ?_⟩
    rw [mem_preimage, c.left_inv hxs]
    exact ⟨hxW, ⟨x₀.val.val, hxW⟩, (show liftW ⟨x₀.val.val, hxW⟩ = x₀ from Subtype.ext (Subtype.ext rfl)) ▸ hxU, rfl⟩
  let φ := hcd.toOpenPartialHomeomorph F hf (by simp)
  have hVo : IsOpen (φ.source ∩ F ⁻¹' cU) := φ.continuousOn.isOpen_inter_preimage φ.open_source hcUo
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVo (0, 0)
    ⟨hcd.mem_toOpenPartialHomeomorph_source hf (by simp), hxcU⟩
  have hball_eq : ball (0 : Plane) r ×ˢ ball (0 : Plane) r = ball ((0 : Plane), (0 : Plane)) r := by
    ext ⟨u, v⟩; simp [Prod.dist_eq, max_lt_iff]
  have hBsub : ball (0 : Plane) r ×ˢ ball (0 : Plane) r ⊆ φ.source := by
    rw [hball_eq]; exact hball.trans inter_subset_left
  have hBmap : ∀ k : ↥(ball (0 : Plane) r ×ˢ ball (0 : Plane) r), F k.val ∈ cU := fun k =>
    (hball (hball_eq ▸ k.property)).2
  let B := ball (0 : Plane) r ×ˢ ball (0 : Plane) r
  have hfB_emb : IsOpenEmbedding (fun k : ↥B => F k.val) :=
    φ.isOpenEmbedding_restrict.comp
      (IsOpenEmbedding.inclusion hBsub ((isOpen_ball.prod isOpen_ball).preimage continuous_subtype_val))
  let gB : ↥B → ↥W := fun k => ⟨c.symm (F k.val), (hBmap k).2.1⟩
  have hgB_emb : IsOpenEmbedding gB := by
    have hinc : IsOpenEmbedding (fun k : ↥B => (⟨F k.val, (hBmap k).1⟩ : ↥c.target)) := by
      refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp hfB_emb.isEmbedding, ?_⟩
      have hr : range (fun k : ↥B => (⟨F k.val, (hBmap k).1⟩ : ↥c.target)) =
          Subtype.val ⁻¹' range (fun k : ↥B => F k.val) := by
        ext y; exact ⟨fun ⟨k, hk⟩ => ⟨k, congrArg Subtype.val hk⟩, fun ⟨k, hk⟩ => ⟨k, Subtype.ext hk⟩⟩
      rw [hr]; exact hfB_emb.isOpen_range.preimage continuous_subtype_val
    have hcomp : IsOpenEmbedding (fun k : ↥B => c.symm (F k.val)) :=
      c.symm.isOpenEmbedding_restrict.comp hinc
    refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp hcomp.isEmbedding, ?_⟩
    have hr : range gB = Subtype.val ⁻¹' range (fun k : ↥B => c.symm (F k.val)) := by
      ext y; exact ⟨fun ⟨k, hk⟩ => ⟨k, congrArg Subtype.val hk⟩, fun ⟨k, hk⟩ => ⟨k, Subtype.ext hk⟩⟩
    rw [hr]; exact hcomp.isOpen_range.preimage continuous_subtype_val
  refine ⟨r, hr, liftW ∘ gB, hlift_emb.comp hgB_emb, ?_, fun _ => rfl⟩
  rintro _ ⟨k, rfl⟩
  obtain ⟨y, hyU, hy⟩ := (hBmap k).2.2
  rw [Function.comp_apply, (show gB k = y from Subtype.ext hy.symm)]
  exact hyU

theorem restrict_product_emb {Q : LevelTree} {r r₁ r₂ : ℝ} (h1 : r₁ ≤ r) (h2 : r₂ ≤ r)
    (Φ : ↥(ball (0 : Plane) r ×ˢ ball (0 : Plane) r) → Complement Q) (hΦ : IsOpenEmbedding Φ) :
    IsOpenEmbedding (fun k : ↥(ball (0 : Plane) r₁ ×ˢ ball (0 : Plane) r₂) =>
      Φ ⟨k.val, Metric.ball_subset_ball h1 k.2.1, Metric.ball_subset_ball h2 k.2.2⟩) := by
  have hsub : ball (0 : Plane) r₁ ×ˢ ball (0 : Plane) r₂ ⊆ ball (0 : Plane) r ×ˢ ball (0 : Plane) r :=
    prod_mono (Metric.ball_subset_ball h1) (Metric.ball_subset_ball h2)
  exact hΦ.comp (IsOpenEmbedding.inclusion hsub ((isOpen_ball.prod isOpen_ball).preimage continuous_subtype_val))

end Poincare4D.Row4Design.B4A
