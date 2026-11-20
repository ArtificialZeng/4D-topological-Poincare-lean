import R3CRow3
import R3CGraft

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped ContinuousMap Manifold ContDiff

namespace ReviewRow34Counter
open Poincare4D
open Poincare4D.Row34R3
open Poincare4D.Thm51Rows34
open Poincare4D.Thm51Rows34.R2 (OrientedCharts FourSpace Plane ImmersedSurface sheetCoordinates
  complementAmbient)
open Poincare4D.PlacementContractR3
open Poincare4D.FiniteBranchingPlumbingTower

/-- 1. Restrict any `OrientedCharts` system to an arbitrary open subset `U ⊆ A.regular`. -/
def restrictOrientedCharts {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    (A : OrientedCharts E X) (U : Set X) (hU : IsOpen U) (hsub : U ⊆ A.regular) :
    OrientedCharts E X where
  regular := U
  open_regular := hU
  chart x := (A.chart x).restrOpen U hU
  source_subset x := fun _ hy => hy.2
  mem_source x hx := ⟨A.mem_source x (hsub hx), hx⟩
  smooth_transition x y := by
    have hEq : EqOn (((A.chart y).restrOpen U hU) ∘ ((A.chart x).restrOpen U hU).symm)
        ((A.chart y) ∘ (A.chart x).symm)
        (((A.chart x).restrOpen U hU).target ∩
          ((A.chart x).restrOpen U hU).symm ⁻¹' ((A.chart y).restrOpen U hU).source) :=
      fun _ _ => rfl
    have hSub : ((A.chart x).restrOpen U hU).target ∩
        ((A.chart x).restrOpen U hU).symm ⁻¹' ((A.chart y).restrOpen U hU).source ⊆
        (A.chart x).target ∩ (A.chart x).symm ⁻¹' (A.chart y).source :=
      fun _ hz => ⟨hz.1.1, hz.2.1⟩
    exact ((A.smooth_transition x y).mono hSub).congr hEq
  positive_transition x y z hzx hzy := by
    have hOpen : IsOpen (((A.chart x).restrOpen U hU).target ∩
        ((A.chart x).restrOpen U hU).symm ⁻¹' ((A.chart y).restrOpen U hU).source) :=
      ((A.chart x).restrOpen U hU).continuousOn_symm.isOpen_inter_preimage
        ((A.chart x).restrOpen U hU).open_target ((A.chart y).restrOpen U hU).open_source
    have hz_mem : (A.chart x) z ∈ ((A.chart x).restrOpen U hU).target ∩
        ((A.chart x).restrOpen U hU).symm ⁻¹' ((A.chart y).restrOpen U hU).source := by
      refine ⟨((A.chart x).restrOpen U hU).map_source hzx, ?_⟩
      change ((A.chart x).symm ((A.chart x) z)) ∈ (A.chart y).source ∩ U
      rw [(A.chart x).left_inv hzx.1]
      exact hzy
    have hEv : (((A.chart y).restrOpen U hU) ∘ ((A.chart x).restrOpen U hU).symm) =ᶠ[𝓝 ((A.chart x) z)]
        ((A.chart y) ∘ (A.chart x).symm) :=
      Filter.eventuallyEq_of_mem (hOpen.mem_nhds hz_mem) (fun _ _ => rfl)
    have hfd : fderiv ℝ (((A.chart y).restrOpen U hU) ∘ ((A.chart x).restrOpen U hU).symm)
        (((A.chart x).restrOpen U hU) z) =
        fderiv ℝ ((A.chart y) ∘ (A.chart x).symm) ((A.chart x) z) := hEv.fderiv_eq
    rw [hfd]
    exact A.positive_transition x y z hzx.1 hzy.1

def restrictImmersed {A : Type*} [TopologicalSpace A]
    {T : LevelTree} (E : Row34R3.Row3Geometry T) (U : Set (Handle T)) (hU : IsOpen U)
    (hsub : U ⊆ E.charts.regular)
    {f : C(A, Thm51Rows34.R2.Complement T)}
    (S : ImmersedSurface (Row34R3.coreAmbient E) f)
    (himg : ∀ a ∈ S.source.regular, (f a).val.val ∈ U) :
    ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines T 2) 1
      (restrictOrientedCharts E.charts U hU hsub)) f where
  source := S.source
  image_regular := himg
  smooth a ha := by
    have hEv : sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines T 2) 1
        (restrictOrientedCharts E.charts U hU hsub)) S.source f a (f a) =ᶠ[𝓝 (S.source.chart a a)]
        sheetCoordinates (Row34R3.coreAmbient E) S.source f a (f a) :=
      Filter.EventuallyEq.of_eq rfl
    exact (S.smooth a ha).congr_of_eventuallyEq hEv
  rank_two a ha := by
    have hEv : sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines T 2) 1
        (restrictOrientedCharts E.charts U hU hsub)) S.source f a (f a) =ᶠ[𝓝 (S.source.chart a a)]
        sheetCoordinates (Row34R3.coreAmbient E) S.source f a (f a) :=
      Filter.EventuallyEq.of_eq rfl
    rw [hEv.fderiv_eq]
    exact S.rank_two a ha

/-- Restricting `E.charts.regular` to ANY open subset `U ⊆ E.charts.regular` covering the cores
and inward tori yields a valid `Row34R3.Row3Geometry Q` with `E'.charts.regular = U`. -/
def restrictRow3Geometry {Q : LevelTree} (E : Row34R3.Row3Geometry Q)
    (U : Set (Handle Q)) (hU : IsOpen U) (hsub : U ⊆ E.charts.regular)
    (hcore : ∀ a z, (E.core a z).val.val ∈ U)
    (htorus : ∀ a p, (E.torus a p).val.val ∈ U) :
    Row34R3.Row3Geometry Q where
  charts := restrictOrientedCharts E.charts U hU hsub
  base := E.base
  core := E.core
  core_proper := E.core_proper
  core_image := E.core_image
  core_immersion a := restrictImmersed E U hU hsub (E.core_immersion a) (fun z _ => hcore a z)
  core_regular := E.core_regular
  core_based := E.core_based
  torus_radius := E.torus_radius
  torus_radius_mem := E.torus_radius_mem
  torus := E.torus
  torus_eq := E.torus_eq
  torus_immersion a := restrictImmersed E U hU hsub (E.torus_immersion a) (fun p _ => htorus a p)
  torus_regular := E.torus_regular
  single a :=
    ⟨(E.single a).first, (E.single a).second,
      ⟨(E.single a).transverse.first_regular, (E.single a).transverse.second_regular,
        (E.single a).transverse.incidence, (E.single a).transverse.determinant_ne⟩,
      (E.single a).unique⟩
  other_core := E.other_core

/-- Refutation of universal `CapInteriorSmoothingTarget` whenever an inward geometry admits an
aspherical open neighborhood `U` of `E.core ∪ E.torus` and `(R.compression a).sphere` is essential. -/
theorem not_capInteriorSmoothing_of_aspherical_nbhd {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2))
    (E : Row34R3.Row3Geometry Q) (a : PortIndex Q 1)
    (U : Set (Handle Q)) (hU : IsOpen U) (hsub : U ⊆ E.charts.regular)
    (hcore : ∀ b z, (E.core b z).val.val ∈ U)
    (htorus : ∀ b p, (E.torus b p).val.val ∈ U)
    (hasph : ∀ g : C(CylinderSphere, Thm51Rows34.R2.Complement Q),
      (∀ s, (g s).val.val ∈ U) → g.Nullhomotopic)
    (hess : ¬ ((R.compression a.1 a.2).sphere).Nullhomotopic) :
    ¬ Row34R3.CapInteriorSmoothingTarget := by
  intro hcap
  let E' := restrictRow3Geometry E U hU hsub hcore htorus
  obtain ⟨f, S, hreg, hhom⟩ := hcap Q R E' a
  have hfU : ∀ s : CylinderSphere, (f s).val.val ∈ U := fun s =>
    S.image_regular s (hreg.symm ▸ mem_univ s)
  obtain ⟨c, hc⟩ := hasph f hfU
  have hcomp : ((R.compression a.1 a.2).sphere).Homotopic f :=
    (A9A.row3UnfoldedRounded_from_compression R a (by norm_num : (0 : ℝ) < 1 / 7) le_rfl).trans hhom
  exact hess ⟨c, hcomp.trans hc⟩

/-- Same refutation for universal `torusCompressionBridgeTarget`. -/
theorem not_torusCompressionBridge_of_aspherical_nbhd {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2))
    (E : Row34R3.Row3Geometry Q) (a : PortIndex Q 1)
    (U : Set (Handle Q)) (hU : IsOpen U) (hsub : U ⊆ E.charts.regular)
    (hcore : ∀ b z, (E.core b z).val.val ∈ U)
    (htorus : ∀ b p, (E.torus b p).val.val ∈ U)
    (hasph : ∀ g : C(CylinderSphere, Thm51Rows34.R2.Complement Q),
      (∀ s, (g s).val.val ∈ U) → g.Nullhomotopic)
    (hess : ¬ ((R.compression a.1 a.2).sphere).Nullhomotopic) :
    ¬ Row34R3.torusCompressionBridgeTarget := by
  intro hbridge
  let E' := restrictRow3Geometry E U hU hsub hcore htorus
  obtain ⟨D⟩ := hbridge Q R E'
  have hfU : ∀ s : CylinderSphere, (D.sphere a s).val.val ∈ U := fun s =>
    (D.immersion a).image_regular s ((D.regular a).symm ▸ mem_univ s)
  obtain ⟨c, hc⟩ := hasph (D.sphere a) hfU
  exact hess ⟨c, (D.from_compression a).trans hc⟩

/-- 2. Purely topological reparametrization of any `Row34R3.SubTower G a` by any homeomorphism
`h` fixing every lower spine and the root mark setwise. No smoothness is checked by `SubTower`. -/
def reparametrizeSubTower {Q : LevelTree} {m : ℕ} {G : GeometricTower Q (m+1)}
    {a : PortIndex Q 0} (P : Row34R3.SubTower G a)
    (h : PlacementContractR3.Stage P.tree m ≃ₜ PlacementContractR3.Stage P.tree m)
    (hspine : ∀ j : Fin (m+1), h '' lowerSpine P.tower.spines j = lowerSpine P.tower.spines j)
    (hroot : h '' range (rootMark P.tree m) = range (rootMark P.tree m)) :
    Row34R3.SubTower G a where
  tree := P.tree
  tower := P.tower
  pin := P.pin
  into := P.into.comp ⟨h, h.continuous⟩
  embedding := P.embedding.comp h.isEmbedding
  range_eq := by
    change range (P.into ∘ h) = branchSet Q m a
    rw [range_comp, h.surjective.range_eq, image_univ, P.range_eq]
  spine_eq j := by
    change (P.into ∘ h) '' lowerSpine P.tower.spines j = _
    rw [image_comp, hspine j, P.spine_eq j]
    congr 1
    change range P.into = range (P.into ∘ h)
    rw [range_comp, h.surjective.range_eq, image_univ]
  root_eq := by
    change (P.into ∘ h) '' range (rootMark P.tree m) = _
    rw [image_comp, hroot, P.root_eq]

/-- 3. Elementary 4D V-crease obstruction: `S = {x | x 3 ≤ |x 0|}` (the image of `{x 3 ≤ 0}` under
the global homeomorphism `h(x) = (x 0, x 1, x 2, x 3 + |x 0|)`) cannot be locally mapped from
`{y | 0 ≤ y 0}` by any `C¹` diffeomorphism `φ`. Combined with `reparametrizeSubTower` and
`B7BPastedBranch.pasted_off_strip` (identity away from the depth-0 seam collar), this refutes
universal `graftTarget` over arbitrary `TopologicalSubTower`s. -/
def vCreaseSet : Set (Fin 4 → ℝ) := {x | x 3 ≤ |x 0|}

theorem vCrease_not_C1_halfSpace
    (φ : OpenPartialHomeomorph (Fin 4 → ℝ) (Fin 4 → ℝ))
    (L : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ))
    (h0src : (0 : Fin 4 → ℝ) ∈ φ.source)
    (hφ0 : φ 0 = 0)
    (hderiv : HasFDerivAt φ (L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) 0)
    (himage : ∀ y ∈ φ.source, φ y ∈ vCreaseSet ↔ 0 ≤ y 0) : False := by
  have h0tgt : (0 : Fin 4 → ℝ) ∈ φ.target := hφ0 ▸ φ.map_source h0src
  have h0symm : φ.symm 0 = 0 := (congrArg φ.symm hφ0.symm).trans (φ.left_inv h0src)
  have hInvDeriv : HasFDerivAt φ.symm (L.symm : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) 0 := by
    have hderiv' : HasFDerivAt φ (L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) (φ.symm 0) := by
      rwa [h0symm]
    exact hderiv'.of_local_left_inverse (φ.continuousAt_symm h0tgt)
      (Filter.eventuallyEq_of_mem (φ.open_target.mem_nhds h0tgt)
        (fun x hx => φ.right_inv hx))
  have hv_nonneg : ∀ (e : Fin 4 → ℝ), (∀ t : ℝ, 0 ≤ t → t • e ∈ vCreaseSet) → 0 ≤ (L.symm e) 0 := by
    intro e he
    have hlin : HasDerivAt (fun t : ℝ => t • e) e (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
    have hInv0 : HasFDerivAt φ.symm (L.symm : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) ((0 : ℝ) • e) := by
      simpa using hInvDeriv
    have hcomp := hInv0.comp_hasDerivAt (0 : ℝ) hlin
    have hray : HasDerivAt (fun t : ℝ => φ.symm (t • e) 0) ((L.symm e) 0) (0 : ℝ) :=
      hasDerivAt_pi.mp hcomp 0
    have hge : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ φ.symm (t • e) 0 := by
      have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t • e ∈ φ.target :=
        ((continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
          (by simpa using φ.open_target.mem_nhds h0tgt))
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht htpos
      have hys : φ.symm (t • e) ∈ φ.source := φ.map_target ht
      have hmemS : φ (φ.symm (t • e)) ∈ vCreaseSet := by
        rw [φ.right_inv ht]; exact he t (le_of_lt htpos)
      exact (himage _ hys).mp hmemS
    have hlim : Filter.Tendsto (fun t : ℝ => t⁻¹ * φ.symm (t • e) 0)
        (𝓝[>] (0 : ℝ)) (𝓝 ((L.symm e) 0)) := by
      have h := hasDerivWithinAt_iff_tendsto_slope.mp (hray.hasDerivWithinAt (s := Ioi 0))
      have hs : (Ioi (0 : ℝ) \ {0}) = Ioi (0 : ℝ) := by
        ext x; simp only [mem_sdiff, mem_Ioi, mem_singleton_iff]; exact ⟨fun h => h.1, fun h => ⟨h, ne_of_gt h⟩⟩
      rw [hs] at h
      refine h.congr (fun t => ?_)
      simp [slope_def_field, h0symm, div_eq_inv_mul]
    have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ * φ.symm (t • e) 0 := by
      filter_upwards [hge, self_mem_nhdsWithin] with t ht htpos
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt htpos)) ht
    exact ge_of_tendsto hlim hnonneg
  let e1 : Fin 4 → ℝ := ![1, 0, 0, 1]
  let e2 : Fin 4 → ℝ := ![-1, 0, 0, 1]
  have he1 : ∀ t : ℝ, 0 ≤ t → t • e1 ∈ vCreaseSet := by
    intro t ht
    change t * 1 ≤ |t * 1|
    rw [mul_one, abs_of_nonneg ht]
  have he2 : ∀ t : ℝ, 0 ≤ t → t • e2 ∈ vCreaseSet := by
    intro t ht
    change t * 1 ≤ |t * (-1)|
    rw [mul_one, mul_neg_one, abs_neg, abs_of_nonneg ht]
  let v : Fin 4 → ℝ := L.symm e1 + L.symm e2
  have hv0 : 0 ≤ v 0 := add_nonneg (hv_nonneg e1 he1) (hv_nonneg e2 he2)
  have hLv : L v = ![0, 0, 0, 2] := by
    change L (L.symm e1 + L.symm e2) = _
    rw [map_add, L.apply_symm_apply, L.apply_symm_apply]
    ext i; fin_cases i <;> norm_num [e1, e2]
  have hlinv : HasDerivAt (fun t : ℝ => t • v) v (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hderiv0 : HasFDerivAt φ (L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) ((0 : ℝ) • v) := by
    simpa using hderiv
  have hrayv := hderiv0.comp_hasDerivAt (0 : ℝ) hlinv
  have hcomp3 : HasDerivAt (fun t : ℝ => φ (t • v) 3) 2 (0 : ℝ) := by
    simpa [hLv] using hasDerivAt_pi.mp hrayv 3
  have hcomp0 : HasDerivAt (fun t : ℝ => φ (t • v) 0) 0 (0 : ℝ) := by
    simpa [hLv] using hasDerivAt_pi.mp hrayv 0
  have hs : (Ioi (0 : ℝ) \ {0}) = Ioi (0 : ℝ) := by
    ext x; simp only [mem_sdiff, mem_Ioi, mem_singleton_iff]; exact ⟨fun h => h.1, fun h => ⟨h, ne_of_gt h⟩⟩
  have hlim3 : Filter.Tendsto (fun t : ℝ => t⁻¹ * φ (t • v) 3) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp (hcomp3.hasDerivWithinAt (s := Ioi 0))
    rw [hs] at h
    refine h.congr (fun t => ?_)
    simp [slope_def_field, hφ0, div_eq_inv_mul]
  have hlim0 : Filter.Tendsto (fun t : ℝ => |t⁻¹ * φ (t • v) 0|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope.mp (hcomp0.hasDerivWithinAt (s := Ioi 0))).abs
    rw [hs, abs_zero] at h
    refine h.congr (fun t => ?_)
    simp [slope_def_field, hφ0, div_eq_inv_mul]
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t⁻¹ * φ (t • v) 3 ≤ |t⁻¹ * φ (t • v) 0| := by
    have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t • v ∈ φ.source :=
      ((continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
        (by simpa using φ.open_source.mem_nhds h0src))
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht htpos
    have htv0 : 0 ≤ (t • v) 0 := mul_nonneg (le_of_lt htpos) hv0
    have hS' : φ (t • v) 3 ≤ |φ (t • v) 0| := (himage _ ht).mpr htv0
    have hinv : 0 ≤ t⁻¹ := inv_nonneg.mpr (le_of_lt htpos)
    calc t⁻¹ * φ (t • v) 3 ≤ t⁻¹ * |φ (t • v) 0| := mul_le_mul_of_nonneg_left hS' hinv
      _ = |t⁻¹ * φ (t • v) 0| := by rw [abs_mul, abs_of_nonneg hinv]
  have h2le0 : (2 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto hlim3 hlim0 hle_ev
  linarith

end ReviewRow34Counter
