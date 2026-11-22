import R3CInwardWitness

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
open scoped ContinuousMap Manifold

namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3
open Thm51Rows34
open Thm51Rows34.R2 (FourSpace)
open GlobalSelfPlumbing (normalRadius portRadius LocalPatch)
open CassonDesignRealization.ArbitraryTree (isClosedEmbedding_nodeBlock)
open DifferentialGeometry.Topology (invariance_of_domain_isOpen_image_of_finrank_eq)

private theorem faceRadius_lt_portRadius : ThreeStageMeridian.faceRadius < portRadius := by
  norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius, portRadius]

private theorem faceRadius_pos : 0 < ThreeStageMeridian.faceRadius := by
  norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius]

private theorem normalRadius_pos : 0 < normalRadius := by norm_num [normalRadius]

private theorem cross_radii : normalRadius ≤ portRadius := by norm_num [normalRadius, portRadius]

private def patchCoords (negative : Bool) :=
  KinkyPlumbing.closedPlumbingHomeomorph negative cross_radii

private def blockPatch (Q : LevelTree) (m d : ℕ) (hd : d ≤ m) (a : PortIndex Q d) :
    C(LocalPatch (Q.sign d a.1 a.2), Stage Q m) :=
  (blockIn Q m d hd a.1).comp ⟨FiniteKinkPlumbing.localInclusion (Q.sign d a.1) a.2,
    (FiniteKinkPlumbing.isClosedEmbedding_localInclusion (Q.sign d a.1) a.2).continuous⟩

private theorem blockPatch_embedding (Q : LevelTree) (m d : ℕ) (hd : d ≤ m) (a : PortIndex Q d) :
    IsEmbedding (blockPatch Q m d hd a) := by
  have hBlock : IsEmbedding (blockIn Q m d hd a.1) :=
    IsEmbedding.of_comp (blockIn Q m d hd a.1).continuous continuous_subtype_val
      (isClosedEmbedding_nodeBlock Q d a.1).isEmbedding
  exact hBlock.comp (FiniteKinkPlumbing.isClosedEmbedding_localInclusion _ _).isEmbedding

private def radius (ε : ℝ) (t : unitInterval) : ℝ := normalRadius * (1 - ε * (t : ℝ))

private theorem radius_pos {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) (t : unitInterval) :
    0 < radius ε t := by
  apply mul_pos normalRadius_pos
  have h := mul_le_of_le_one_right hε.le (unitInterval.le_one t)
  linarith

private theorem radius_le {ε : ℝ} (hε : 0 < ε) (t : unitInterval) :
    radius ε t ≤ normalRadius := by
  have h := mul_nonneg hε.le (unitInterval.nonneg t)
  exact mul_le_of_le_one_right normalRadius_pos.le (by linarith)

private def radialCoordinates (ε : ℝ) (p : unitInterval × (S1 × S1)) : FourSpace :=
  (radius ε p.1 • (p.2.1 : ℂ), ThreeStageMeridian.faceRadius • (p.2.2 : ℂ))

private theorem radialCoordinates_continuous (ε : ℝ) : Continuous (radialCoordinates ε) := by
  unfold radialCoordinates radius
  fun_prop

private theorem radialCoordinates_cross {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (p : unitInterval × (S1 × S1)) :
    radialCoordinates ε p ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  right
  change ‖radius ε p.1 • (p.2.1 : ℂ)‖ ≤ normalRadius ∧
    ‖ThreeStageMeridian.faceRadius • (p.2.2 : ℂ)‖ ≤ portRadius
  have hu := mem_sphere_zero_iff_norm.mp p.2.1.property
  have hv := mem_sphere_zero_iff_norm.mp p.2.2.property
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (radius_pos hε hε' p.1).le,
    Real.norm_of_nonneg faceRadius_pos.le, hu, hv, mul_one, mul_one]
  exact ⟨radius_le hε _, faceRadius_lt_portRadius.le⟩

private theorem radialCoordinates_injective {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    Function.Injective (radialCoordinates ε) := by
  rintro ⟨t, u, v⟩ ⟨s, u', v'⟩ h
  have hu := mem_sphere_zero_iff_norm.mp u.property
  have hu' := mem_sphere_zero_iff_norm.mp u'.property
  have hnorm := congrArg (fun p : FourSpace => ‖p.1‖) h
  change ‖radius ε t • (u : ℂ)‖ = ‖radius ε s • (u' : ℂ)‖ at hnorm
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (radius_pos hε hε' t).le,
    Real.norm_of_nonneg (radius_pos hε hε' s).le, hu, hu', mul_one, mul_one] at hnorm
  have ht : t = s := by
    apply Subtype.ext
    have hsub : 1 - ε * (t : ℝ) = 1 - ε * (s : ℝ) :=
      mul_left_cancel₀ normalRadius_pos.ne' hnorm
    exact mul_left_cancel₀ hε.ne' (by linarith)
  subst s
  have hfirst : radius ε t • (u : ℂ) = radius ε t • (u' : ℂ) := congrArg Prod.fst h
  have hsecond : ThreeStageMeridian.faceRadius • (v : ℂ) =
      ThreeStageMeridian.faceRadius • (v' : ℂ) := congrArg Prod.snd h
  have heu : u = u' := Subtype.ext ((smul_right_injective ℂ (radius_pos hε hε' t).ne') hfirst)
  have hev : v = v' := Subtype.ext ((smul_right_injective ℂ faceRadius_pos.ne') hsecond)
  rw [heu, hev]

/-- The literal finite-stage radial torus track in the selected signed plumbing block. -/
def radialTorusTrack (Q : LevelTree) (m d : ℕ) (hd : d ≤ m) (a : PortIndex Q d)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) : C(unitInterval × (S1 × S1), Stage Q m) :=
  (blockPatch Q m d hd a).comp
    ⟨fun p => (patchCoords (Q.sign d a.1 a.2)).symm
      ⟨radialCoordinates ε p, radialCoordinates_cross hε hε' p⟩,
      (patchCoords (Q.sign d a.1 a.2)).symm.continuous.comp
        ((radialCoordinates_continuous ε).subtype_mk _)⟩

theorem radialTorusTrack_initial (Q : LevelTree) (m d : ℕ) (hd : d ≤ m) (a : PortIndex Q d)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) (p : S1 × S1) :
    radialTorusTrack Q m d hd a hε hε' (0,p) = distinguishedTorus Q m d hd a.1 a.2 p := by
  have hp : (patchCoords (Q.sign d a.1 a.2)).symm
      ⟨radialCoordinates ε (0,p), radialCoordinates_cross hε hε' (0,p)⟩ =
      torusPatch (Q.sign d a.1 a.2) p := by
    apply (patchCoords (Q.sign d a.1 a.2)).injective
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    change radialCoordinates ε (0,p) = KinkyPlumbing.closedRealization _ _ (torusPatch _ p)
    rw [torusPatch_realization]
    simp [radialCoordinates, radius, torusAmbient]
  change blockPatch Q m d hd a ((patchCoords _).symm ⟨_,_⟩) =
    blockPatch Q m d hd a (torusPatch _ p)
  rw [hp]

theorem radialTorusTrack_embedding (Q : LevelTree) (m d : ℕ) (hd : d ≤ m) (a : PortIndex Q d)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    IsEmbedding (radialTorusTrack Q m d hd a hε hε') := by
  refine ((radialTorusTrack Q m d hd a hε hε').continuous.isClosedEmbedding ?_).isEmbedding
  intro p q hpq
  have h := (blockPatch_embedding Q m d hd a).injective hpq
  have hcoord := (patchCoords (Q.sign d a.1 a.2)).symm.injective h
  exact radialCoordinates_injective hε hε' (congrArg Subtype.val hcoord)

private def strictPatch : Set FourSpace :=
  {p | ‖p.1‖ < normalRadius ∧ ‖p.2‖ < portRadius}

private theorem strictPatch_open : IsOpen strictPatch :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

private theorem strictPatch_cross : strictPatch ⊆ KinkyPlumbing.closedCrossSet normalRadius portRadius :=
  fun _ h => Or.inr ⟨h.1.le, h.2.le⟩

private def patchToStage (Q : LevelTree) (m d : ℕ) (hd : d ≤ m) (a : PortIndex Q d)
    (x : strictPatch) : Stage Q m :=
  blockPatch Q m d hd a ((patchCoords (Q.sign d a.1 a.2)).symm (Set.inclusion strictPatch_cross x))

private theorem patchToStage_embedding (Q : LevelTree) (m d : ℕ) (hd : d ≤ m) (a : PortIndex Q d) :
    IsEmbedding (patchToStage Q m d hd a) := by
  apply (blockPatch_embedding Q m d hd a).comp ((patchCoords _).symm.isEmbedding.comp ?_)
  exact IsEmbedding.of_comp (continuous_inclusion strictPatch_cross) continuous_subtype_val
    IsEmbedding.subtypeVal

private theorem open_of_euclidean_embedding {X : Type} [TopologicalSpace X]
    {U : Set FourSpace} (hU : IsOpen U) {f : U → X} (hf : IsEmbedding f)
    {g : X → FourSpace} (hg : IsEmbedding g) : IsOpen (range f) := by
  classical
  let k : FourSpace → FourSpace := fun x => if hx : x ∈ U then g (f ⟨x,hx⟩) else 0
  have hk (x : U) : k x.val = g (f x) := by simp [k, x.property]
  have hc : ContinuousOn k U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hg.continuous.comp hf.continuous).congr (fun x => (hk x).symm)
  have hi : InjOn k U := by
    intro x hx y hy heq
    exact congrArg Subtype.val (hf.injective (hg.injective
      ((hk ⟨x,hx⟩).symm.trans (heq.trans (hk ⟨y,hy⟩)))))
  have hEq : range f = g ⁻¹' (k '' U) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, hk x⟩
    · rintro ⟨x, hx, hy⟩
      exact ⟨⟨x,hx⟩, hg.injective ((hk ⟨x,hx⟩).symm.trans hy)⟩
  rw [hEq]
  exact (invariance_of_domain_isOpen_image_of_finrank_eq rfl hU hc hi).preimage hg.continuous

private def patchStageChart (Q : LevelTree) (m d : ℕ) (hd : d ≤ m) (a : PortIndex Q d) :
    OpenPartialHomeomorph FourSpace (Stage Q m) := by
  let U : TopologicalSpace.Opens FourSpace := ⟨strictPatch, strictPatch_open⟩
  letI : Nonempty U := ⟨⟨0, by
    change ‖(0 : ℂ)‖ < normalRadius ∧ ‖(0 : ℂ)‖ < portRadius
    norm_num [normalRadius, portRadius]⟩⟩
  have h := patchToStage_embedding Q m d hd a
  have hopen := open_of_euclidean_embedding strictPatch_open h
    ((A9X.handleCoordinates_embedding Q).comp IsEmbedding.subtypeVal)
  exact (U.openPartialHomeomorphSubtypeCoe inferInstance).symm.trans
    ((show IsOpenEmbedding (patchToStage Q m d hd a) from ⟨h, hopen⟩).toOpenPartialHomeomorph _)

private theorem patchToStage_mem_chart (Q : LevelTree) (m d : ℕ) (hd : d ≤ m) (a : PortIndex Q d)
    (x : strictPatch) : patchToStage Q m d hd a x ∈ (patchStageChart Q m d hd a).target := by
  simp [patchStageChart]

/-- An open Euclidean chart of the finite stage excludes its physical boundary. -/
theorem not_physicalBoundary_of_euclideanChart {Q : LevelTree} {m : ℕ} (S : SmoothStage Q m)
    (c : OpenPartialHomeomorph FourSpace (Stage Q m)) {x : Stage Q m} (hx : x ∈ c.target) :
    x ∉ physicalBoundary Q m := by
  let _ := S.charts
  rw [← S.boundary_eq]
  change ¬(𝓡∂ 4).IsBoundaryPoint x
  apply ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).1
  let e := c.trans (chartAt (EuclideanHalfSpace 4) x)
  have hs : c.symm x ∈ e.source := by
    refine ⟨c.map_target hx, ?_⟩
    change c (c.symm x) ∈ (chartAt (EuclideanHalfSpace 4) x).source
    rw [c.right_inv hx]
    exact mem_chart_source _ _
  let f := (𝓡∂ 4) ∘ e
  have hd : Module.finrank ℝ FourSpace = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [Module.finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  have hi : InjOn f e.source :=
    fun _ hu _ hv heq => e.injOn hu hv ((𝓡∂ 4).injective heq)
  have ho := invariance_of_domain_isOpen_image_of_finrank_eq hd e.open_source
    ((𝓡∂ 4).continuous.comp_continuousOn e.continuousOn) hi
  have hmem : extChartAt (𝓡∂ 4) x x ∈ f '' e.source := by
    refine ⟨c.symm x, hs, ?_⟩
    change (𝓡∂ 4) (chartAt (EuclideanHalfSpace 4) x (c (c.symm x))) =
      (𝓡∂ 4) (chartAt (EuclideanHalfSpace 4) x x)
    rw [c.right_inv hx]
  have hsub : f '' e.source ⊆ range (𝓡∂ 4) := by
    rintro _ ⟨y, _, rfl⟩
    exact mem_range_self (e y)
  exact interior_mono hsub (ho.interior_eq.symm ▸ hmem)

theorem radialTorusTrack_off_boundary (Q : LevelTree) (m d : ℕ) (hd : d ≤ m) (a : PortIndex Q d)
    (S : SmoothStage Q m) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (t : unitInterval) (ht : 0 < (t : ℝ)) (p : S1 × S1) :
    radialTorusTrack Q m d hd a hε hε' (t,p) ∉ physicalBoundary Q m := by
  have hr : radius ε t < normalRadius := by
    have hmul := mul_pos hε ht
    exact mul_lt_of_lt_one_right normalRadius_pos (by linarith)
  have hstrict : radialCoordinates ε (t,p) ∈ strictPatch := by
    have hu := mem_sphere_zero_iff_norm.mp p.1.property
    have hv := mem_sphere_zero_iff_norm.mp p.2.property
    change ‖radius ε t • (p.1 : ℂ)‖ < normalRadius ∧
      ‖ThreeStageMeridian.faceRadius • (p.2 : ℂ)‖ < portRadius
    rwa [norm_smul, norm_smul, Real.norm_of_nonneg (radius_pos hε hε' t).le,
      Real.norm_of_nonneg faceRadius_pos.le, hu, hv, mul_one, mul_one, and_iff_left faceRadius_lt_portRadius]
  exact not_physicalBoundary_of_euclideanChart S (patchStageChart Q m d hd a)
    (patchToStage_mem_chart Q m d hd a ⟨_, hstrict⟩)

end Poincare4D.Row34R3
