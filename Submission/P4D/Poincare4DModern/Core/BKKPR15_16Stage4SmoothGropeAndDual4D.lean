import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SeamCollarAndGlue4D
import Mathlib.Geometry.Euclidean.Inversion.Calculus

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Smooth height-two gropes and transverse dual spheres for Proposition 16.2

Carrier-preserving conversion, transverse meridian sphere construction from a smooth closing map,
and assembly of the hypotheses of the two-scale disc embedding interface.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section HeightTwoConversion

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {K : Set M} {b : FramedDiskBoundary M K}

/-- Finiteness of the four families of top-cap double-point sets of a height-two grope. -/
def SmoothModelGrope4D.HasFiniteTopCapDoublePoints (G : SmoothModelGrope4D b 2) : Prop :=
  (∀ j l, ((G.childA j).childA l).disc.doublePoints.Finite) ∧
  (∀ j l, ((G.childA j).childB l).disc.doublePoints.Finite) ∧
  (∀ j l, ((G.childB j).childA l).disc.doublePoints.Finite) ∧
  (∀ j l, ((G.childB j).childB l).disc.doublePoints.Finite)

private theorem SmoothCap4D.doublePoints_open (C : SmoothCap4D b) (x y : ClosedD2)
    (hne : x ≠ y) (heq : C.disc.core x = C.disc.core y) :
    (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2 := by
  suffices interior_point : ∀ a c : ClosedD2, a ≠ c → C.disc.core a = C.disc.core c →
      (a : Euc 2) ∈ OpenD2 from
    ⟨interior_point x y hne heq, interior_point y x hne.symm heq.symm⟩
  intro a c hac heac
  by_contra ha
  have boundary_of_not_open (z : ClosedD2) (hz : (z : Euc 2) ∉ OpenD2) :
      (z : Euc 2) ∈ Metric.sphere 0 1 :=
    mem_sphere_zero_iff_norm.mpr
      (le_antisymm (mem_closedBall_zero_iff.mp z.2) (not_lt.mp (fun h => hz (mem_ball_zero_iff.mpr h))))
  let zeroDisc : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let pa : attachingRegion := ⟨(a, zeroDisc), boundary_of_not_open a ha⟩
  have hca : C.disc.core a = b.map pa := C.disc.agrees_boundary pa
  by_cases hc : (c : Euc 2) ∈ OpenD2
  · exact Set.disjoint_left.mp C.open_disj_bdy
      ⟨(c, zeroDisc), hc, rfl⟩ ⟨pa, hca.symm.trans heac⟩
  · let pc : attachingRegion := ⟨(c, zeroDisc), boundary_of_not_open c hc⟩
    have hcc : C.disc.core c = b.map pc := C.disc.agrees_boundary pc
    exact hac (congrArg (fun p : attachingRegion => p.1.1)
      (b.isEmbedding.injective (hca.symm.trans (heac.trans hcc))))

private theorem heightOne_bodyCarrier (G : SmoothModelGrope4D b 1) :
    G.bodyCarrier = G.stage.toThickened.thickening := by
  symm
  refine subset_antisymm (Set.subset_union_left.trans Set.subset_union_left) ?_
  exact union_subset
    (union_subset (Subset.rfl) (iUnion_subset G.stage.toThickened.basisA_subset))
    (iUnion_subset G.stage.toThickened.basisB_subset)

/-- Convert a recursive height-two grope with finite top-cap double-point sets to the Proposition
16.2 interface. Openness of each double point follows from the cap's boundary conditions. -/
def SmoothModelGrope4D.toSmoothModelHeight2Grope4D (G : SmoothModelGrope4D b 2)
    (hFinite : G.HasFiniteTopCapDoublePoints) : SmoothModelHeight2Grope4D b where
  stage1 := G.stage
  stage2A := fun j => (G.childA j).stage
  stage2B := fun j => (G.childB j).stage
  stage2A_inter_stage1 := fun j => (heightOne_bodyCarrier (G.childA j)) ▸ G.childA_inter_stage j
  stage2B_inter_stage1 := fun j => (heightOne_bodyCarrier (G.childB j)) ▸ G.childB_inter_stage j
  stage2_pw_disjoint := by
    have h (x : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus) :
        Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (h := 1) (G.childA j))
          (fun j => SmoothModelGrope4D.bodyCarrier (h := 1) (G.childB j)) x =
        Sum.elim (fun j => (G.childA j).stage.toThickened.thickening)
          (fun j => (G.childB j).stage.toThickened.thickening) x := by
      cases x with
      | inl j => exact heightOne_bodyCarrier (G.childA j)
      | inr j => exact heightOne_bodyCarrier (G.childB j)
    intro x y hxy
    rw [← h x, ← h y]
    exact G.child_body_pw hxy
  capAA := fun j l => ((G.childA j).childA l).disc
  capAB := fun j l => ((G.childA j).childB l).disc
  capBA := fun j l => ((G.childB j).childA l).disc
  capBB := fun j l => ((G.childB j).childB l).disc
  cap_open_disjoint_body := by
    have hBody :
        G.stage.toThickened.thickening ∪
          (⋃ j, (G.childA j).stage.toThickened.thickening) ∪
          (⋃ j, (G.childB j).stage.toThickened.thickening) = G.bodyCarrier := by
      simp only [← heightOne_bodyCarrier]
      rfl
    dsimp only
    rw [hBody]
    refine ⟨fun j l => ?_, fun j l => ?_, fun j l => ?_, fun j l => ?_⟩
    · exact (G.child_openCaps_disj_body (.inl j)).mono_left
        (fun _ hx => Or.inl (Set.mem_iUnion.mpr ⟨l, hx⟩))
    · exact (G.child_openCaps_disj_body (.inl j)).mono_left
        (fun _ hx => Or.inr (Set.mem_iUnion.mpr ⟨l, hx⟩))
    · exact (G.child_openCaps_disj_body (.inr j)).mono_left
        (fun _ hx => Or.inl (Set.mem_iUnion.mpr ⟨l, hx⟩))
    · exact (G.child_openCaps_disj_body (.inr j)).mono_left
        (fun _ hx => Or.inr (Set.mem_iUnion.mpr ⟨l, hx⟩))
  cap_bij_fderiv :=
    ⟨fun j l => ((G.childA j).childA l).bij_fderiv, fun j l => ((G.childA j).childB l).bij_fderiv,
     fun j l => ((G.childB j).childA l).bij_fderiv, fun j l => ((G.childB j).childB l).bij_fderiv⟩
  cap_dp_open :=
    ⟨fun j l => ((G.childA j).childA l).doublePoints_open,
     fun j l => ((G.childA j).childB l).doublePoints_open,
     fun j l => ((G.childB j).childA l).doublePoints_open,
     fun j l => ((G.childB j).childB l).doublePoints_open⟩
  cap_finite_dp := hFinite

@[simp] theorem SmoothModelGrope4D.toSmoothModelHeight2Grope4D_stage1
    (G : SmoothModelGrope4D b 2) (hFinite : G.HasFiniteTopCapDoublePoints) :
    (G.toSmoothModelHeight2Grope4D hFinite).stage1 = G.stage := rfl

@[simp] theorem SmoothModelGrope4D.toSmoothModelHeight2Grope4D_bodyCarrier
    (G : SmoothModelGrope4D b 2) (hFinite : G.HasFiniteTopCapDoublePoints) :
    (G.toSmoothModelHeight2Grope4D hFinite).toEmbeddedCappedGrope4D.bodyCarrier = G.bodyCarrier := by
  simp only [SmoothModelGrope4D.toSmoothModelHeight2Grope4D,
    SmoothModelHeight2Grope4D.toEmbeddedCappedGrope4D, EmbeddedCappedGrope4D.bodyCarrier,
    ← heightOne_bodyCarrier]
  rfl

@[simp] theorem SmoothModelGrope4D.toSmoothModelHeight2Grope4D_capsCarrier
    (G : SmoothModelGrope4D b 2) (hFinite : G.HasFiniteTopCapDoublePoints) :
    (G.toSmoothModelHeight2Grope4D hFinite).toEmbeddedCappedGrope4D.capsCarrier = G.capsCarrier := rfl

@[simp] theorem SmoothModelGrope4D.toSmoothModelHeight2Grope4D_carrier
    (G : SmoothModelGrope4D b 2) (hFinite : G.HasFiniteTopCapDoublePoints) :
    (G.toSmoothModelHeight2Grope4D hFinite).toEmbeddedCappedGrope4D.carrier = G.carrier := by
  simp only [SmoothModelGrope4D.toSmoothModelHeight2Grope4D,
    SmoothModelHeight2Grope4D.toEmbeddedCappedGrope4D, EmbeddedCappedGrope4D.carrier,
    EmbeddedCappedSurface4D.carrier, Set.iUnion_union_distrib, union_assoc, ← heightOne_bodyCarrier]
  simp only [SmoothModelGrope4D.carrier, SmoothModelGrope4D.bodyCarrier,
    SmoothModelGrope4D.capsCarrier, smoothModelGropeLevel, Set.iUnion_union_distrib]
  ac_rfl

end HeightTwoConversion

section MultiPuncturedBase

set_option maxHeartbeats 800000 in
/-- The constructor's disk-moving reparametrization carries the canonical open punctured base
onto the open punctured base in the supplied coordinates. -/
theorem SmoothModelSurfaceStage4D.ofMultiPuncturedBase_baseInterior_image
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    {g : ℕ} (hg : 1 ≤ g)
    (u : Fin g → Euc2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j)
    (hu_in : ∀ j, ‖u j‖ + δ j < 1)
    (hu_disj : Pairwise fun j₁ j₂ => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖)
    (F : Euc4 → M) (UF : Set Euc4)
    (hUF_open : IsOpen UF)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hF_bij : ∀ x ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F x) ∘ F) x))
    (hF_dom : handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖} ⊆ UF)
    (hF_inj : Set.InjOn F (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖}))
    (hF_K : Disjoint (F '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖})) K)
    (hF_b : ∀ p : attachingRegion, F (handleToEuc4 p.1) = b.map p)
    (torusMap : Fin g → Euc4 → M) (torusOpenDom : Fin g → Set Euc4)
    (htor_open : ∀ j, IsOpen (torusOpenDom j))
    (htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) (torusOpenDom j))
    (htor_bij : ∀ j, ∀ x ∈ torusOpenDom j,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j x) ∘ torusMap j) x))
    (htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j)
    (htor_inj : ∀ j, Set.InjOn (torusMap j) modelPuncturedTorus4D)
    (htor_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D))
    (htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) K)
    (seamParam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry))
    (hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
      F (handleToEuc4 (⟨u j + δ j • (p.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff]
        calc ‖u j + δ j • (p.1.1 : Euc2)‖ ≤ ‖u j‖ + ‖δ j • (p.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0 j),
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := (hu_in j).le⟩, p.1.2)) =
      torusMap j (torusThickMap
        (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
        (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1
        p.1.2.1))
    (hbase_inter_torus : ∀ j : Fin g,
      (F '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc2) - u l‖})) ∩
        (torusMap j '' modelPuncturedTorus4D) =
      F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u j‖ = δ j}))
    (hseam_open : ∀ (j : Fin g) (p : StandardHandle),
      ‖(p.1 : Euc2) - u j‖ = δ j → (p.2 : Euc2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ F (handleToEuc4 p) ∈ W ∧
        W ⊆ F '' (handleToEuc4 '' (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc2) - u l‖})) ∪
          (torusMap j '' modelPuncturedTorus4DInt) ∪
          F '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2) - u j‖ = δ j} ∩ {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2}))) :
    let S := (SmoothModelSurfaceStage4D.ofMultiPuncturedBase hg u δ hδ0 hu_in hu_disj
      F UF hUF_open hF_cd hF_bij hF_dom hF_inj hF_K hF_b torusMap torusOpenDom
      htor_open htor_cd htor_bij htor_dom htor_inj htor_pw htor_K seamParam hseam_glue
      hbase_inter_torus hseam_open).val
    S.baseMap '' (handleToEuc4 '' (handleInterior ∩
      {p : StandardHandle | ∀ j : Fin S.toThickened.genus,
        punctureRadius S.toThickened.genus < ‖(p.1 : Euc2) - punctureCenter S.toThickened.genus j‖})) =
      F '' (handleToEuc4 '' (handleInterior ∩
        {p : StandardHandle | ∀ j, δ j < ‖(p.1 : Euc2) - u j‖})) := by
  classical
  let gaps : Finset ℝ := insert (1 / 2 : ℝ) (Finset.univ.image fun j : Fin g => 1 - (‖u j‖ + δ j))
  have hgne : gaps.Nonempty := Finset.insert_nonempty _ _
  let η : ℝ := (gaps.min' hgne) / 2
  have hη_pos : 0 < η := by
    dsimp only [η]; apply half_pos; rw [Finset.lt_min'_iff]
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
    · norm_num
    · rcases Finset.mem_image.mp hx' with ⟨j, -, rfl⟩; linarith [hu_in j]
  have hη_le_quarter : η ≤ 1 / 4 := by
    have hle : gaps.min' hgne ≤ 1 / 2 := Finset.min'_le gaps _ (Finset.mem_insert_self _ _)
    dsimp only [η]; linarith
  have hu_in_η : ∀ j, ‖u j‖ + δ j < 1 - η := fun j => by
    have hle : gaps.min' hgne ≤ 1 - (‖u j‖ + δ j) :=
      Finset.min'_le gaps _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
    have hpos_m : 0 < gaps.min' hgne := by dsimp only [η] at hη_pos; linarith
    dsimp only [η]; linarith
  have hv_in_η : ∀ j : Fin g, ‖punctureCenter g j‖ + punctureRadius g < 1 - η := fun j => by
    linarith [punctureCenter_norm_add_radius_lt_quarter hg j, hη_le_quarter]
  have hv_disj : Pairwise fun j₁ j₂ : Fin g =>
      punctureRadius g + punctureRadius g < ‖punctureCenter g j₁ - punctureCenter g j₂‖ := fun j₁ j₂ hne => by
    have hsep := punctureCenter_sep hg hne
    have hrad : punctureRadius g = 1 / (16 * (g : ℝ)) := rfl
    have hpos : (0 : ℝ) < 1 / (16 * (g : ℝ)) := by positivity
    rw [hrad] at hsep ⊢; linarith
  have hψ_ex := exists_2d_disc_moving_diffeo hη_pos (by linarith)
    u (punctureCenter g) δ (fun _ => punctureRadius g) hδ0 (fun _ => punctureRadius_pos hg)
    hu_in_η hv_in_η hu_disj hv_disj
  let ψ : SmoothEucDiffeo 2 := hψ_ex.choose
  have hψ_fix := hψ_ex.choose_spec.1
  have hψ_map := hψ_ex.choose_spec.2
  let lift : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (ψ.toEquiv (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  change (F ∘ lift) '' (handleToEuc4 '' (handleInterior ∩
    {p : StandardHandle | ∀ j : Fin g,
      punctureRadius g < ‖(p.1 : Euc2) - punctureCenter g j‖})) = _
  rw [Set.image_comp]
  congr 1
  have hUnit (x : Euc2) : ‖ψ.toEquiv x‖ < 1 ↔ ‖x‖ < 1 := by
    constructor
    · intro hx
      by_contra! h
      have heq := hψ_fix x (by linarith)
      rw [heq] at hx
      linarith
    · intro hx
      by_contra! h
      have heq := ψ.toEquiv.injective (hψ_fix (ψ.toEquiv x) (by linarith))
      rw [heq] at h
      linarith
  have hOutside (j : Fin g) (x : Euc2) :
      punctureRadius g < ‖x - punctureCenter g j‖ ↔ δ j < ‖ψ.toEquiv x - u j‖ := by
    have hScale {r : ℝ} (hr : 0 < r) (c z : Euc2) (h : ‖z - c‖ ≤ r) :
        ∃ w : Euc2, ‖w‖ ≤ 1 ∧ c + r • w = z := by
      refine ⟨r⁻¹ • (z - c), ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_eq_div, div_le_one hr]
        exact h
      · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
    have hPos := punctureRadius_pos hg
    constructor
    · intro hx
      by_contra! h
      obtain ⟨w, hw, heq⟩ := hScale (hδ0 j) (u j) (ψ.toEquiv x) h
      have hxEq := ψ.toEquiv.injective ((hψ_map j w hw).trans heq)
      rw [← hxEq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hPos] at hx
      nlinarith
    · intro hx
      by_contra! h
      obtain ⟨w, hw, heq⟩ := hScale hPos (punctureCenter g j) x h
      rw [← heq, hψ_map j w hw, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hδ0 j)] at hx
      nlinarith [hδ0 j]
  ext z
  constructor
  · rintro ⟨_, ⟨p, ⟨⟨hp, hv⟩, hP⟩, rfl⟩, rfl⟩
    have hq := (hUnit p.1.1).mpr (mem_ball_zero_iff.mp hp)
    let q : StandardHandle := (⟨ψ.toEquiv p.1.1, mem_closedBall_zero_iff.mpr hq.le⟩, p.2)
    exact ⟨q, ⟨⟨mem_ball_zero_iff.mpr hq, hv⟩, fun j => (hOutside j _).mp (hP j)⟩,
      by simp [q, lift, handleToEuc4]⟩
  · rintro ⟨q, ⟨⟨hq, hv⟩, hQ⟩, rfl⟩
    let x := ψ.toEquiv.symm q.1.1
    have heq : ψ.toEquiv x = q.1.1 := ψ.toEquiv.apply_symm_apply _
    have hx : ‖x‖ < 1 := (hUnit x).mp (heq ▸ mem_ball_zero_iff.mp hq)
    let p : StandardHandle := (⟨x, mem_closedBall_zero_iff.mpr hx.le⟩, q.2)
    refine ⟨handleToEuc4 p, ⟨p, ⟨⟨mem_ball_zero_iff.mpr hx, hv⟩, fun j => ?_⟩, rfl⟩, ?_⟩
    · exact (hOutside j x).mpr (heq ▸ hQ j)
    · simp [p, lift, handleToEuc4, heq]

end MultiPuncturedBase

section Collars

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {K K' : Set M} {b : FramedDiskBoundary M K} {b' : FramedDiskBoundary M K'}

/-- The open punctured base of a model stage lies in its specified open interior. -/
theorem SmoothModelSurfaceStage4D.puncturedBaseInterior_subset_intSet
    (S : SmoothModelSurfaceStage4D b) :
    S.baseMap '' (handleToEuc4 '' (handleInterior ∩
      {p : StandardHandle | ∀ j : Fin S.toThickened.genus,
        punctureRadius S.toThickened.genus < ‖(p.1 : Euc2) - punctureCenter S.toThickened.genus j‖}))
      ⊆ S.toThickened.intSet := by
  rw [S.intSet_eq]
  exact Set.subset_union_left.trans Set.subset_union_left

/-- Carry the inner collar into the stage interior using the punctured-base image identity. -/
theorem outerCollarInnerOpen_subset_stage1_intSet
    (C : OuterWhitneyCollar4D b b') (S : SmoothModelSurfaceStage4D b)
    {g : ℕ} (u : Fin g → Euc2) (δ : Fin g → ℝ) (F_base : Euc4 → M)
    (hBase :
      S.baseMap '' (handleToEuc4 '' (handleInterior ∩
        {p : StandardHandle | ∀ j : Fin S.toThickened.genus,
          punctureRadius S.toThickened.genus < ‖(p.1 : Euc2) - punctureCenter S.toThickened.genus j‖})) =
      F_base '' (handleToEuc4 '' (handleInterior ∩
        {p : StandardHandle | ∀ j, δ j < ‖(p.1 : Euc2) - u j‖})))
    (hCollar : C.collarMap '' outerCollarInnerOpen ⊆
      F_base '' (handleToEuc4 '' (handleInterior ∩
        {p : StandardHandle | ∀ j, δ j < ‖(p.1 : Euc2) - u j‖}))) :
    C.collarMap '' outerCollarInnerOpen ⊆ S.toThickened.intSet :=
  hCollar.trans (hBase ▸ S.puncturedBaseInterior_subset_intSet)

end Collars

section Meridian

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {K K_ext : Set M} {b : FramedDiskBoundary M K}

/-- Construct the framed transverse sphere from a smooth extension of the meridian and its closing
cap. The separation hypothesis covers the complement of the scaled stereographic meridian disc. -/
theorem exists_transverse_framed_sphere_of_meridian_cap
    (G : SmoothModelHeight2Grope4D b) (u_dual : ClosedD2) (ρ_dual : ℝ)
    (hρ : 0 < ρ_dual) (hu : ‖(u_dual : Euc2)‖ + ρ_dual < 1 / 4)
    (hPunctures : ∀ j : Fin G.stage1.toThickened.genus,
      punctureRadius G.stage1.toThickened.genus + ρ_dual <
        ‖(u_dual : Euc2) - punctureCenter G.stage1.toThickened.genus j‖)
    (F : Euc 3 × Euc2 → M)
    (hSmooth : ContMDiff (𝓘(ℝ, Euc 3 × Euc2)) (𝓘(ℝ, Euc4)) ∞ F)
    (hBij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F (x.1, v.1)) ∘ fun z : Euc4 =>
        F (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (hLocal : ∀ p : SphereS2 × ClosedD2,
      ∃ U ∈ 𝓝 p, Set.InjOn (fun q : SphereS2 × ClosedD2 => F (q.1.1, q.2.1)) U)
    (hAvoid : Disjoint (Set.range (fun q : SphereS2 × ClosedD2 => F (q.1.1, q.2.1))) K_ext)
    (hMeridian : ∀ (u v : ClosedD2) (hmem : u_dual.1 + ρ_dual • v.1 ∈ ClosedD2),
      F (sphereS2HemispherePlus (ρ_dual • u.1), v.1) =
        G.stage1.baseMap (handleToEuc4 (⟨u_dual.1 + ρ_dual • v.1, hmem⟩, u)))
    (hClosing : Disjoint
      ((fun q : SphereS2 × ClosedD2 => F (q.1.1, q.2.1)) '' {p : SphereS2 × ClosedD2 |
        p.1.1 ∉ (fun u : ClosedD2 => sphereS2HemispherePlus (ρ_dual • u.1)) '' Set.univ})
      G.toEmbeddedCappedGrope4D.bodyCarrier) :
    ∃ S : CInfFramedSphere M K_ext, S.extMap = F ∧ IsTransverseFramedSphereToStage1 G S := by
  let S : CInfFramedSphere M K_ext :=
    { framing :=
        { toFun := fun q => F (q.1.1, q.2.1)
          continuous_toFun := hSmooth.continuous.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk
              (continuous_subtype_val.comp continuous_snd)) }
      disjoint_K := hAvoid
      locally_injective := hLocal
      extMap := F
      contMDiff_extMap := hSmooth
      extMap_eq := fun _ _ => rfl }
  exact ⟨S, rfl, hBij, u_dual, ρ_dual, hρ, hu, hPunctures, hMeridian, hClosing⟩

end Meridian

section Assembly

-- The collar and neighborhood lemmas below use the construction in
-- BKKPR15_16Stage4Prop16Assembly4D. Its Stage 3 import and the surgery import
-- currently declare the same fully qualified names for two clamp helpers.
private theorem outerCollar_seam_disjoint_outerHalf
    {M : Type} [MetricSpace M] {K K_int : Set M}
    {b : FramedDiskBoundary M K_int} {b_full : FramedDiskBoundary M K}
    (C : OuterWhitneyCollar4D b b_full) :
    Disjoint (Set.range b.map) (C.collarMap '' outerCollarOuterHalf) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq, heq⟩
  have hp : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hseam_norm : ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖ = 1 / 2 := by
    rw [norm_smul, hp]
    norm_num
  have hnorm := congrArg (fun a : outerCollarAnnulus => ‖(a.1.1 : Euc 2)‖)
    (C.isEmbedding.injective (heq.trans (C.seam_eq p).symm))
  change ‖(q.1.1 : Euc 2)‖ = ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖ at hnorm
  change (1 / 2 : ℝ) < ‖(q.1.1 : Euc 2)‖ at hq
  rw [hnorm, hseam_norm] at hq
  exact (lt_irrefl _ hq)

set_option maxHeartbeats 600000 in
/-- Construct the controlled neighborhoods from a small grope and sphere carrier.
The grope may meet its own closed outer half along the attaching region. -/
private theorem exists_stage4_grope_neighborhoods
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
    (S_W : OG.κ → CInfFramedSphere M OG.obstacleWExt)
    (hSmall : ∀ k, HasControlDiameter r (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
      ((G_W k).toEmbeddedCappedGrope4D.carrier ∪ Set.range (S_W k).framing))
    (hOwn : ∀ k, Disjoint ((G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map)
      ((OG.outerCollar k).collarMap '' outerCollarClosedHalf))
    (hCross : ∀ k l, k ≠ l →
      Disjoint ((G_W k).toEmbeddedCappedGrope4D.carrier ∪ Set.range (S_W k).framing)
        (Set.range (OG.outerCollar l).collarMap)) :
    ∃ N₀ : OG.κ → Set M,
      (∀ k, Disjoint (N₀ k) OG.obstacleW) ∧
      (∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k)) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k)) ∧
      (∀ k, Set.range (S_W k).framing ⊆ interior (N₀ k)) ∧
      (∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf)) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap)) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hAnnulus : IsCompact (outerCollarAnnulus : Set StandardHandle) :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnnulus
  let A (k : OG.κ) := (G_W k).toEmbeddedCappedGrope4D.carrier ∪ Set.range (S_W k).framing
  let Foreign (k : OG.κ) := ⋃ l : {l : OG.κ // k ≠ l}, Set.range (OG.outerCollar l.1).collarMap
  let ClosedHalf (k : OG.κ) := (OG.outerCollar k).collarMap '' outerCollarClosedHalf
  have hSphere (k : OG.κ) : Disjoint (Set.range (S_W k).framing) OG.obstacleWExt :=
    (S_W k).disjoint_K
  have hK (k : OG.κ) : IsClosed (OG.obstacleW ∪ Foreign k) :=
    OG.isClosed_obstacleW.union
      ((OG.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion
        (fun l => (isCompact_range (OG.outerCollar l.1).isEmbedding.continuous).isClosed))
  have hA (k : OG.κ) : Disjoint (A k) (OG.obstacleW ∪ Foreign k) :=
    Disjoint.union_right
      (Disjoint.union_left (G_W k).toEmbeddedCappedGrope4D.disjoint_K
        ((hSphere k).mono_right Set.subset_union_left))
      (disjoint_iUnion_right.mpr fun l => hCross k l.1 l.2)
  have hExists (k : OG.κ) :
      ∃ U : Set M, A k ⊆ interior U ∧ Disjoint U (OG.obstacleW ∪ Foreign k) ∧
        HasControlDiameter r (gropeHeightRaisingRadius δ_out) U := by
    obtain ⟨U, _, hAU, hUavoid, _, _, hUsmall⟩ :=
      exists_disjoint_controlled_compact_nbhds P.continuous_r P.proper_r (hK k)
        (A := fun _ : Unit => A k)
        (fun _ => (G_W k).toEmbeddedCappedGrope4D.isCompact_carrier.union
          (isCompact_range (S_W k).framing.continuous))
        (fun _ => hA k) (fun a b hab => (hab (Subsingleton.elim a b)).elim)
        (locallyFinite_of_finite _) (fun _ => hSmall k)
    exact ⟨U (), hAU (), hUavoid (), hUsmall ()⟩
  choose U hAU hUavoid hUsmall using hExists
  let V (k : OG.κ) := interior (U k) \ ClosedHalf k
  let N₀ (k : OG.κ) := V k ∪ Set.range (OG.b_W k).map
  have hNsub (k : OG.κ) : N₀ k ⊆ U k := by
    refine union_subset (Set.sdiff_subset.trans interior_subset) ?_
    exact (G_W k).toEmbeddedCappedGrope4D.bdry_subset_carrier.trans
      (Set.subset_union_left.trans ((hAU k).trans interior_subset))
  have hVint (k : OG.κ) : V k ⊆ interior (N₀ k) :=
    interior_maximal Set.subset_union_left
      (isOpen_interior.sdiff
        (isCompact_outerCollarClosedHalf.image (OG.outerCollar k).isEmbedding.continuous).isClosed)
  have hForeign (k l : OG.κ) (hkl : k ≠ l) :
      Disjoint (N₀ k) (Set.range (OG.outerCollar l).collarMap) :=
    (hUavoid k).mono (hNsub k)
      ((Set.subset_iUnion (fun j : {j : OG.κ // k ≠ j} => Set.range (OG.outerCollar j.1).collarMap)
        ⟨l, hkl⟩).trans Set.subset_union_right)
  refine ⟨N₀, fun k => (hUavoid k).mono (hNsub k) Set.subset_union_left,
    fun k => (hUsmall k).mono (hNsub k), ?_, ?_, ?_, ?_, hForeign⟩
  · intro k x hx
    by_cases hb : x ∈ Set.range (OG.b_W k).map
    · exact Or.inr hb
    · exact Or.inl ⟨hAU k (Or.inl hx), fun hh => Set.disjoint_left.mp (hOwn k) ⟨hx, hb⟩ hh⟩
  · intro k x hx
    exact hVint k ⟨hAU k (Or.inl hx.1), fun hh => Set.disjoint_left.mp (hOwn k) hx hh⟩
  · intro k x hx
    refine hVint k ⟨hAU k (Or.inr hx), fun hh => Set.disjoint_left.mp (hSphere k) hx ?_⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨k, hh⟩)
  · intro k l
    by_cases hkl : k = l
    · subst l
      refine Disjoint.union_left ?_ (outerCollar_seam_disjoint_outerHalf (OG.outerCollar k))
      rw [Set.disjoint_left]
      rintro x hx ⟨p, hp, rfl⟩
      change (1 / 2 : ℝ) < ‖(p.1.1 : Euc 2)‖ at hp
      have hp' : p ∈ outerCollarClosedHalf := hp.le
      exact hx.2 ⟨p, hp', rfl⟩
    · exact (hForeign k l hkl).mono_right (Set.image_subset_range _ _)

/-- The geometric data of Proposition 16.2 needed after the Proposition 16.1 output is fixed. -/
structure TwoScaleProp16_2Stage4Data
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill) where
  grope : ∀ k : OG.κ, SmoothModelGrope4D (OG.b_W k) 2
  finiteDoublePoints : ∀ k, (grope k).HasFiniteTopCapDoublePoints
  sphere : OG.κ → CInfFramedSphere M OG.obstacleWExt
  transverse : ∀ k, IsTransverseFramedSphereToStage1
    ((grope k).toSmoothModelHeight2Grope4D (finiteDoublePoints k)) (sphere k)
  small : ∀ k, HasControlDiameter r
    (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
    ((grope k).carrier ∪ Set.range (sphere k).framing)
  ownClearance : ∀ k, Disjoint ((grope k).carrier \ Set.range (OG.b_W k).map)
    ((OG.outerCollar k).collarMap '' outerCollarClosedHalf)
  crossClearance : ∀ k l, k ≠ l →
    Disjoint ((grope k).carrier ∪ Set.range (sphere k).framing)
      (Set.range (OG.outerCollar l).collarMap)
  sphereBodyDisjoint : ∀ k l, k ≠ l →
    Disjoint (Set.range (sphere k).framing) ((grope l).bodyCarrier)
  bodiesDisjoint : Pairwise fun k l => Disjoint (grope k).bodyCarrier (grope l).bodyCarrier
  capBodyDisjoint : ∀ k l, k ≠ l → Disjoint (grope k).capsCarrier (grope l).bodyCarrier
  innerCollar : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
    (grope k).stage.baseMap '' (handleToEuc4 '' (handleInterior ∩
      {p : StandardHandle | ∀ j : Fin (grope k).stage.toThickened.genus,
        punctureRadius (grope k).stage.toThickened.genus <
          ‖(p.1 : Euc2) - punctureCenter (grope k).stage.toThickened.genus j‖}))

set_option maxHeartbeats 800000 in
/-- Assemble the twelve Pillar 1A clauses from the geometric input at a fixed Prop. 16.1 output. -/
theorem assemble_twoScale_prop16_2
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill) (D : TwoScaleProp16_2Stage4Data OG) :
    ∃ (N₀ : OG.κ → Set M)
      (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (S_W : OG.κ → CInfFramedSphere M OG.obstacleWExt),
      (∀ k, Disjoint (N₀ k) OG.obstacleW) ∧
      (∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k)) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k)) ∧
      (∀ k, Set.range (S_W k).framing ⊆ interior (N₀ k)) ∧
      (∀ k, IsTransverseFramedSphereToStage1 (G_W k) (S_W k)) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ →
        Disjoint (Set.range (S_W k₁).framing) (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf)) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap)) ∧
      Pairwise (fun k₁ k₂ =>
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ →
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (G_W k).stage1.toThickened.intSet) := by
  let G_W (k : OG.κ) := (D.grope k).toSmoothModelHeight2Grope4D (D.finiteDoublePoints k)
  obtain ⟨N₀, hAvoid, hDiam, hGrope, hGropeInt, hSphereInt, hOuter, hOther⟩ :=
    exists_stage4_grope_neighborhoods OG G_W D.sphere
      (by simpa only [G_W, SmoothModelGrope4D.toSmoothModelHeight2Grope4D_carrier] using D.small)
      (by simpa only [G_W, SmoothModelGrope4D.toSmoothModelHeight2Grope4D_carrier] using D.ownClearance)
      (by simpa only [G_W, SmoothModelGrope4D.toSmoothModelHeight2Grope4D_carrier] using D.crossClearance)
  refine ⟨N₀, G_W, D.sphere, hAvoid, hDiam, hGrope, hGropeInt, hSphereInt, D.transverse,
    ?_, hOuter, hOther, ?_, ?_, ?_⟩
  · simpa only [G_W, SmoothModelGrope4D.toSmoothModelHeight2Grope4D_bodyCarrier] using D.sphereBodyDisjoint
  · simpa only [G_W, SmoothModelGrope4D.toSmoothModelHeight2Grope4D_bodyCarrier] using D.bodiesDisjoint
  · simpa only [G_W, SmoothModelGrope4D.toSmoothModelHeight2Grope4D_capsCarrier,
      SmoothModelGrope4D.toSmoothModelHeight2Grope4D_bodyCarrier] using D.capBodyDisjoint
  · intro k
    exact (D.innerCollar k).trans (D.grope k).stage.puncturedBaseInterior_subset_intSet

/-- A uniform supply of Proposition 16.2 data at the master's radii gives its first premise. -/
theorem twoScaleGenuineSmoothCInfDETStatement_of_stage4_and_ch17_18
    (hStage4 :
      ∀ (η_fill : ControlRadius),
        let η₀ : ControlRadius := chainControlRadius η_fill 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∃ (δ_geom : ControlRadius),
          ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
            [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
            (r : M → HalfLine) (K : Set M) (ι : Type)
            (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι),
            ∃ OG : TwoScaleProp16_1Output P δ_out η_fill, Nonempty (TwoScaleProp16_2Stage4Data OG))
    (hP1B :
      ∀ (ε : ControlRadius),
        let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
        let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
        let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
        let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
        let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
        let η₀ : ControlRadius := chainControlRadius η_fill 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
          [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
          {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
          (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
          (OG : TwoScaleProp16_1Output P δ_out η_fill)
          (N₀ : OG.κ → Set M)
          (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
          (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
          (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
          (S_W : OG.κ → CInfFramedSphere M OG.obstacleWExt)
          (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
          (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
          (_hSW_sub : ∀ k, Set.range (S_W k).framing ⊆ interior (N₀ k))
          (_hSW_transv : ∀ k, IsTransverseFramedSphereToStage1 (G_W k) (S_W k))
          (_hSW_offdiag : ∀ k₁ k₂, k₁ ≠ k₂ →
            Disjoint (Set.range (S_W k₁).framing) (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
          (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
          (_hBody_pw : Pairwise (fun k₁ k₂ =>
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
          (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
            (G_W k).stage1.toThickened.intSet),
          Nonempty (FlatFramedDiskFamilyOutput r K ι P.boundary ε)) :
    TwoScaleGenuineSmoothCInfDETStatement :=
  twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_ch17_18 (by
    intro η_fill
    obtain ⟨δ_geom, hGeom⟩ := hStage4 η_fill
    refine ⟨δ_geom, fun r K ι P => ?_⟩
    obtain ⟨OG, ⟨D⟩⟩ := hGeom r K ι P
    obtain ⟨N₀, G_W, S_W, hClauses⟩ := assemble_twoScale_prop16_2 OG D
    exact ⟨OG, N₀, G_W, S_W, hClauses⟩) hP1B

end Assembly

#print axioms TwoScaleProp16_2Stage4Data
#print axioms SmoothModelGrope4D.HasFiniteTopCapDoublePoints
#print axioms SmoothModelGrope4D.toSmoothModelHeight2Grope4D
#print axioms SmoothModelGrope4D.toSmoothModelHeight2Grope4D_stage1
#print axioms SmoothModelGrope4D.toSmoothModelHeight2Grope4D_bodyCarrier
#print axioms SmoothModelGrope4D.toSmoothModelHeight2Grope4D_capsCarrier
#print axioms SmoothModelGrope4D.toSmoothModelHeight2Grope4D_carrier
#print axioms SmoothModelSurfaceStage4D.ofMultiPuncturedBase_baseInterior_image
#print axioms SmoothModelSurfaceStage4D.puncturedBaseInterior_subset_intSet
#print axioms outerCollarInnerOpen_subset_stage1_intSet
#print axioms exists_transverse_framed_sphere_of_meridian_cap
#print axioms assemble_twoScale_prop16_2
#print axioms twoScaleGenuineSmoothCInfDETStatement_of_stage4_and_ch17_18

section EuclideanStage

open EuclideanGeometry

private theorem bijective_fderiv_of_local_leftInverse
    {F G : Euc4 → Euc4} {z : Euc4}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G (F z))
    (hLeft : G ∘ F =ᶠ[𝓝 z] id) :
    Function.Bijective (fderiv ℝ F z) := by
  have h := hLeft.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hG hF, fderiv_id] at h
  have hInj : Function.Injective (fderiv ℝ F z) := by
    intro v w hvw
    have hApp (u : Euc4) : fderiv ℝ G (F z) (fderiv ℝ F z u) = u :=
      congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u) h
    rw [← hApp v, ← hApp w, hvw]
  exact ⟨hInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hInj⟩

private def chordDom : Set Euc4 :=
  {z | ‖euc4FstCLM z‖ < 1 ∧ ‖euc4SndCLM z‖ < 3 / 2}

private theorem isOpen_chordDom : IsOpen chordDom :=
  (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
    (isOpen_lt euc4SndCLM.continuous.norm continuous_const)

private def chord4DInv (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (WithLp.toLp 2 ![chordInv (torusThickInvTheta z),
    chordInv (torusThickInvPhi z)], torusThickInvV z)

private theorem chordMap_bounds {q v : Euc2} (hq : ‖q‖ < 1) (hv : ‖v‖ < 3 / 2) :
    let w := torusChordMap (euc2ProdToEuc4 (q, v))
    w ∈ torusThickOpenDom ∧ torusThickInvTheta w = chordS1 (q 0) ∧
      torusThickInvPhi w = chordS1 (q 1) ∧ torusThickInvV w = v := by
  have hq0 : |q 0| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans_lt hq
  have hq1 : |q 1| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans_lt hq
  have hv0 := abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv)
  have hv1 := abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv)
  have hpos0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith
  have hpos1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith
  let w := torusChordMap (euc2ProdToEuc4 (q, v))
  have hR0 : ‖(euc4ToEuc2Prod w).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    simp only [w, torusChordMap, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4,
      norm_smul, Real.norm_eq_abs, abs_of_pos hpos0, norm_chordS1 (by linarith : |q 0| ≤ 2), mul_one]
  have hR1 : ‖(euc4ToEuc2Prod w).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    simp only [w, torusChordMap, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4,
      norm_smul, Real.norm_eq_abs, abs_of_pos hpos1, norm_chordS1 (by linarith : |q 1| ≤ 2), mul_one]
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · unfold torusThickInvTheta
    rw [hR0]
    simp only [torusChordMap, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul,
      inv_mul_cancel₀ hpos0.ne', one_smul]
  · unfold torusThickInvPhi
    rw [hR1]
    simp only [torusChordMap, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul,
      inv_mul_cancel₀ hpos1.ne', one_smul]
  · unfold torusThickInvV
    rw [hR0, hR1]
    ext i
    fin_cases i <;> simp

private theorem chordMap_leftInverse (z : Euc4) (hz : z ∈ chordDom) :
    chord4DInv (torusChordMap z) = z := by
  let q := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  have hq : ‖q‖ < 1 := hz.1
  have hzEq : euc2ProdToEuc4 (q, v) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
  have hvDom : ‖v‖ < 3 / 2 := hz.2
  obtain ⟨_, hθ, hφ, hv⟩ := chordMap_bounds hq hvDom
  rw [hzEq] at hθ hφ hv
  unfold chord4DInv
  rw [hθ, hφ, hv, chordInv_chordS1, chordInv_chordS1]
  · rw [← hzEq]
    congr 1
  · exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans_lt (by linarith)
  · exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans_lt (by linarith)

private theorem chordMap_smooth : ContDiffOn ℝ ∞ torusChordMap chordDom := by
  have h0 (i : Fin 2) : ContDiffOn ℝ ∞ (fun z => chordS1 (euc4FstCLM z i)) chordDom :=
    contDiffOn_chordS1.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp euc4FstCLM.contDiff).contDiffOn)
      (fun z hz => abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4FstCLM z) i).trans_lt
        (lt_trans hz.1 (by norm_num : (1 : ℝ) < 2))))
  have h1 (i : Fin 2) : ContDiff ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) * euc4SndCLM z i) :=
    contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp euc4SndCLM.contDiff))
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    (((h1 0).contDiffOn.smul (h0 0)).prodMk ((h1 1).contDiffOn.smul (h0 1)))

private theorem chordMap_bijective_fderiv (z : Euc4) (hz : z ∈ chordDom) :
    Function.Bijective (fderiv ℝ torusChordMap z) := by
  let q := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  obtain ⟨hw, hθ, hφ, _⟩ := chordMap_bounds hz.1 hz.2
  have hzEq : euc2ProdToEuc4 (q, v) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
  change torusChordMap (euc2ProdToEuc4 (q, v)) ∈ torusThickOpenDom at hw
  change torusThickInvTheta (torusChordMap (euc2ProdToEuc4 (q, v))) = _ at hθ
  change torusThickInvPhi (torusChordMap (euc2ProdToEuc4 (q, v))) = _ at hφ
  rw [hzEq] at hw hθ hφ
  have hchord (i : Fin 2) : -1 < chordS1 (q i) 0 := by
    have hi : |q i| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q i).trans_lt hz.1
    change -1 < 1 - (q i) ^ 2 / 2
    nlinarith [(abs_lt.mp hi).1, (abs_lt.mp hi).2]
  have hInv := contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hw)
  have hCdTheta : ContDiffAt ℝ ∞ (chordInv ∘ torusThickInvTheta) (torusChordMap z) :=
    (contDiffOn_chordInv.contDiffAt
      ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds
        (show -1 < torusThickInvTheta (torusChordMap z) 0 by rw [hθ]; exact hchord 0))).comp _ hInv.fst
  have hCdPhi : ContDiffAt ℝ ∞ (chordInv ∘ torusThickInvPhi) (torusChordMap z) :=
    (contDiffOn_chordInv.contDiffAt
      ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds
        (show -1 < torusThickInvPhi (torusChordMap z) 0 by rw [hφ]; exact hchord 1))).comp _ hInv.snd.fst
  have hCoords : ContDiffAt ℝ ∞ (fun x => WithLp.toLp 2
      ![chordInv (torusThickInvTheta x), chordInv (torusThickInvPhi x)]) (torusChordMap z) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _
      (contDiffAt_pi.mpr (by
        intro i
        fin_cases i
        · exact hCdTheta
        · exact hCdPhi))
  have hCdInv : ContDiffAt ℝ ∞ chord4DInv (torusChordMap z) :=
    euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _ (hCoords.prodMk hInv.snd.snd)
  have hNear : ∀ᶠ w in 𝓝 z, w ∈ chordDom := isOpen_chordDom.mem_nhds hz
  exact bijective_fderiv_of_local_leftInverse
    ((chordMap_smooth.contDiffAt (isOpen_chordDom.mem_nhds hz)).differentiableAt (by simp))
    (hCdInv.differentiableAt (by simp))
    (hNear.mono fun w hw => chordMap_leftInverse w hw)

private def invertBase (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (inversion (0 : Euc2) (1 / 8) (euc4FstCLM z), euc4SndCLM z)

private theorem invertBase_involutive : Function.Involutive invertBase := by
  intro z
  unfold invertBase
  change euc2ProdToEuc4
    (inversion (0 : Euc2) (1 / 8) (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = z
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, inversion_inversion _ (by norm_num : (1 / 8 : ℝ) ≠ 0)]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

private theorem norm_invertBase_first (z : Euc4) :
    ‖euc4FstCLM (invertBase z)‖ = (1 / 64 : ℝ) / ‖euc4FstCLM z‖ := by
  change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have h := dist_inversion_center (0 : Euc2) (euc4FstCLM z) (1 / 8 : ℝ)
  rw [dist_zero_right, dist_zero_right, show (1 / 8 : ℝ) ^ 2 = 1 / 64 by norm_num] at h
  exact h

private theorem invertBase_smooth {z : Euc4} (hz : euc4FstCLM z ≠ 0) :
    ContDiffAt ℝ ∞ invertBase z :=
  euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _
    ((contDiffAt_const.inversion contDiffAt_const euc4FstCLM.contDiff.contDiffAt hz).prodMk
      euc4SndCLM.contDiff.contDiffAt)

private def modelBaseDom : Set Euc4 :=
  {z | (1 / 32 : ℝ) < ‖euc4FstCLM z‖ ∧ ‖euc4SndCLM z‖ < 3 / 2}

private theorem isOpen_modelBaseDom : IsOpen modelBaseDom :=
  (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
    (isOpen_lt euc4SndCLM.continuous.norm continuous_const)

private theorem invertBase_maps {z : Euc4} (hz : z ∈ modelBaseDom) : invertBase z ∈ chordDom := by
  refine ⟨?_, ?_⟩
  · rw [norm_invertBase_first, div_lt_one (by linarith [hz.1])]
    linarith [hz.1]
  · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ < _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact hz.2

private def genusOneBaseMap : Euc4 → Euc4 := torusChordMap ∘ invertBase

private theorem genusOneBase_smooth : ContDiffOn ℝ ∞ genusOneBaseMap modelBaseDom :=
  chordMap_smooth.comp
    (fun _ hz => (invertBase_smooth (norm_pos_iff.mp (by linarith [hz.1]))).contDiffWithinAt)
    (fun _ => invertBase_maps)

private theorem genusOneBase_bijective_fderiv (z : Euc4) (hz : z ∈ modelBaseDom) :
    Function.Bijective (fderiv ℝ genusOneBaseMap z) := by
  have hinv := (invertBase_smooth (norm_pos_iff.mp (by linarith [hz.1]))).differentiableAt (by simp)
  have hinv' := (invertBase_smooth (z := invertBase z) (norm_pos_iff.mp (by
    rw [norm_invertBase_first]
    exact div_pos (by norm_num) (by linarith [hz.1])))).differentiableAt (by simp)
  unfold genusOneBaseMap
  rw [fderiv_comp z
    ((chordMap_smooth.contDiffAt (isOpen_chordDom.mem_nhds (invertBase_maps hz))).differentiableAt
      (by simp)) hinv]
  exact (chordMap_bijective_fderiv _ (invertBase_maps hz)).comp
    (bijective_fderiv_of_local_leftInverse hinv hinv' (Filter.Eventually.of_forall invertBase_involutive))

private theorem genusOneBase_injOn : InjOn genusOneBaseMap modelBaseDom := by
  intro x hx y hy heq
  apply invertBase_involutive.injective
  have hw := congrArg chord4DInv heq
  exact (chordMap_leftInverse _ (invertBase_maps hx)).symm.trans
    (hw.trans (chordMap_leftInverse _ (invertBase_maps hy)))

private def chordCircle (a : BoundaryS1) (i : Fin 2) : BoundaryS1 :=
  ⟨chordS1 ((1 / 4 : ℝ) * (a : Euc2) i),
    mem_sphere_zero_iff_norm.mpr (norm_chordS1 (by
      have hi : |(a : Euc2) i| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le a.1 i).trans_eq (mem_sphere_zero_iff_norm.mp a.2)
      rw [abs_mul]
      norm_num
      linarith))⟩

private def genusOneSeam (a : BoundaryS1) : torusPuncturedBdry :=
  ⟨(chordCircle a 0, chordCircle a 1), by
    have hi (i : Fin 2) : |(1 / 4 : ℝ) * a.1 i| ≤ 2 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le a.1 i).trans_eq (mem_sphere_zero_iff_norm.mp a.2)
      rw [abs_mul]
      norm_num
      linarith
    change ‖chordS1 ((1 / 4 : ℝ) * a.1 0) - torusBaseE0‖ ^ 2 +
      ‖chordS1 ((1 / 4 : ℝ) * a.1 1) - torusBaseE0‖ ^ 2 = _
    rw [norm_sq_chordS1_sub_e0 (hi 0), norm_sq_chordS1_sub_e0 (hi 1)]
    have h := euc2_norm_sq_expand a.1
    rw [mem_sphere_zero_iff_norm.mp a.2] at h
    nlinarith only [h]⟩

private theorem chordInv_sq {a : Euc2} (ha : ‖a‖ = 1) (h : -1 < a 0) :
    chordInv a ^ 2 = ‖a - torusBaseE0‖ ^ 2 := by
  have hunit := euc2_norm_sq_expand a
  rw [ha] at hunit
  have hPos : 0 < (1 + a 0) / 2 := by linarith
  have h0 : a 1 ^ 2 = (1 - a 0) * (1 + a 0) := by nlinarith
  rw [chordInv, div_pow, Real.sq_sqrt hPos.le, h0, euc2_norm_sq_expand]
  simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
  have hDiv : (1 - a 0) * (1 + a 0) / ((1 + a 0) / 2) = 2 * (1 - a 0) := by
    field_simp [show 1 + a 0 ≠ 0 by linarith]
  rw [hDiv]
  nlinarith

private theorem genusOneSeam_bijective : Function.Bijective genusOneSeam := by
  constructor
  · intro a b heq
    have hBound (x : BoundaryS1) (i : Fin 2) : |(1 / 4 : ℝ) * x.1 i| < 2 := by
      have hi := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x.1 i).trans_eq
        (mem_sphere_zero_iff_norm.mp x.2)
      rw [abs_mul]
      norm_num
      linarith
    have hθ := congrArg (fun x : torusPuncturedBdry => chordInv x.1.1.1) heq
    have hφ := congrArg (fun x : torusPuncturedBdry => chordInv x.1.2.1) heq
    change chordInv (chordS1 ((1 / 4 : ℝ) * a.1 0)) =
      chordInv (chordS1 ((1 / 4 : ℝ) * b.1 0)) at hθ
    change chordInv (chordS1 ((1 / 4 : ℝ) * a.1 1)) =
      chordInv (chordS1 ((1 / 4 : ℝ) * b.1 1)) at hφ
    rw [chordInv_chordS1 (hBound a 0), chordInv_chordS1 (hBound b 0)] at hθ
    rw [chordInv_chordS1 (hBound a 1), chordInv_chordS1 (hBound b 1)] at hφ
    apply Subtype.ext
    ext i
    fin_cases i
    · change a.1 0 = b.1 0
      linarith
    · change a.1 1 = b.1 1
      linarith
  · intro a
    have h (u : BoundaryS1) (hu : ‖u.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16) : -1 < u.1 0 := by
      have hcoord : |(u.1 - torusBaseE0) 0| ≤ ‖u.1 - torusBaseE0‖ :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ _)
      have hnorm : ‖u.1 - torusBaseE0‖ ≤ 1 / 4 := by
        nlinarith [norm_nonneg (u.1 - torusBaseE0)]
      have hl := (abs_le.mp (hcoord.trans hnorm)).1
      change -(1 / 4 : ℝ) ≤ u.1 0 - 1 at hl
      linarith
    have ha := a.2
    change ‖a.1.1.1 - torusBaseE0‖ ^ 2 + ‖a.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 at ha
    have hθ := h a.1.1 (by nlinarith)
    have hφ := h a.1.2 (by nlinarith)
    let u : Euc2 := WithLp.toLp 2 ![4 * chordInv a.1.1.1, 4 * chordInv a.1.2.1]
    have hu : ‖u‖ = 1 := by
      have hsq := euc2_norm_sq_expand u
      change ‖u‖ ^ 2 = (4 * chordInv a.1.1.1) ^ 2 + (4 * chordInv a.1.2.1) ^ 2 at hsq
      have haθ := chordInv_sq (mem_sphere_zero_iff_norm.mp a.1.1.2) hθ
      have haφ := chordInv_sq (mem_sphere_zero_iff_norm.mp a.1.2.2) hφ
      nlinarith only [norm_nonneg u, hsq, haθ, haφ, ha]
    refine ⟨⟨u, mem_sphere_zero_iff_norm.mpr hu⟩, Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
    · change chordS1 ((1 / 4 : ℝ) * (4 * chordInv a.1.1.1)) = _
      rw [show (1 / 4 : ℝ) * (4 * chordInv a.1.1.1) = chordInv a.1.1.1 by ring]
      exact chordS1_chordInv (mem_sphere_zero_iff_norm.mp a.1.1.2) hθ
    · change chordS1 ((1 / 4 : ℝ) * (4 * chordInv a.1.2.1)) = _
      rw [show (1 / 4 : ℝ) * (4 * chordInv a.1.2.1) = chordInv a.1.2.1 by ring]
      exact chordS1_chordInv (mem_sphere_zero_iff_norm.mp a.1.2.2) hφ

private def genusOneSeamHomeomorph : BoundaryS1 ≃ₜ torusPuncturedBdry := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hcont (i : Fin 2) : Continuous (chordCircle · i) := by
    apply Continuous.subtype_mk
    have hp : Continuous (fun x : BoundaryS1 => (1 / 4 : ℝ) * x.1 i) :=
      continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val)
    refine contDiffOn_chordS1.continuousOn.comp_continuous hp fun x => ?_
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x.1 i).trans_eq (mem_sphere_zero_iff_norm.mp x.2)
    constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
  exact (isHomeomorph_iff_continuous_bijective.mpr
    ⟨((hcont 0).prodMk (hcont 1)).subtype_mk _, genusOneSeam_bijective⟩).homeomorph

private def chordPair (q : Euc2) (hq : ‖q‖ < 1) : BoundaryS1 × BoundaryS1 :=
  (⟨chordS1 (q 0), mem_sphere_zero_iff_norm.mpr (norm_chordS1 (by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans_lt hq
    linarith))⟩,
   ⟨chordS1 (q 1), mem_sphere_zero_iff_norm.mpr (norm_chordS1 (by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans_lt hq
    linarith))⟩)

private theorem chordPair_distance (q : Euc2) (hq : ‖q‖ < 1) :
    ‖(chordPair q hq).1.1 - torusBaseE0‖ ^ 2 + ‖(chordPair q hq).2.1 - torusBaseE0‖ ^ 2 = ‖q‖ ^ 2 := by
  have h (i : Fin 2) : |q i| ≤ 2 := by
    have hi := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q i).trans_lt hq
    linarith
  change ‖chordS1 (q 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q 1) - torusBaseE0‖ ^ 2 = _
  rw [norm_sq_chordS1_sub_e0 (h 0), norm_sq_chordS1_sub_e0 (h 1), euc2_norm_sq_expand]

private theorem chordMap_model_iff {q : Euc2} (hq : ‖q‖ < 1) (v : ClosedD2) :
    torusChordMap (euc2ProdToEuc4 (q, v.1)) ∈ modelPuncturedTorus4D ↔ 1 / 4 ≤ ‖q‖ := by
  let c := chordPair q hq
  have hval : torusChordMap (euc2ProdToEuc4 (q, v.1)) = torusThickMap c.1.1 c.2.1 v.1 := by
    simp [torusChordMap, c, chordPair]
  rw [hval]
  constructor
  · rintro ⟨p, hp, heq⟩
    have he : p = (c, v) := torusThickMap_injOn heq
    subst p
    have h : 1 / 16 ≤ ‖c.1.1 - torusBaseE0‖ ^ 2 + ‖c.2.1 - torusBaseE0‖ ^ 2 := hp.1
    rw [chordPair_distance] at h
    nlinarith [norm_nonneg q]
  · intro h
    refine ⟨(c, v), ⟨?_, mem_univ v⟩, rfl⟩
    change 1 / 16 ≤ ‖c.1.1 - torusBaseE0‖ ^ 2 + ‖c.2.1 - torusBaseE0‖ ^ 2
    rw [chordPair_distance]
    nlinarith

private theorem chordMap_mem_modelInt {q : Euc2} (hq : ‖q‖ < 1) (hq' : 1 / 4 < ‖q‖)
    (v : ClosedD2) (hv : (v : Euc2) ∈ OpenD2) :
    torusChordMap (euc2ProdToEuc4 (q, v.1)) ∈ modelPuncturedTorus4DInt := by
  refine ⟨(chordPair q hq, v), ⟨?_, hv⟩, by simp [torusChordMap, chordPair]⟩
  change 1 / 16 < ‖(chordPair q hq).1.1 - torusBaseE0‖ ^ 2 +
    ‖(chordPair q hq).2.1 - torusBaseE0‖ ^ 2
  rw [chordPair_distance]
  nlinarith

private def genusOneBaseBoundary : FramedDiskBoundary Euc4 ∅ := by
  have hdom (p : attachingRegion) : handleToEuc4 p.1 ∈ modelBaseDom :=
    ⟨by simpa [handleToEuc4, euc4FstCLM, mem_sphere_zero_iff_norm.mp p.2] using
      (show (1 / 32 : ℝ) < 1 by norm_num),
     by
      change ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).2‖ < 3 / 2
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      linarith [mem_closedBall_zero_iff.mp p.1.2.2]⟩
  refine ⟨fun p => genusOneBaseMap (handleToEuc4 p.1), ?_, disjoint_empty _⟩
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact :
      IsCompact {p : StandardHandle | (p.1 : Euc2) ∈ Metric.sphere 0 1})
  have hcont : Continuous (fun p : attachingRegion => genusOneBaseMap (handleToEuc4 p.1)) :=
    genusOneBase_smooth.continuousOn.comp_continuous
      (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) hdom
  exact hcont.isClosedEmbedding (fun p q heq =>
    Subtype.ext (isEmbedding_handleToEuc4.injective (genusOneBase_injOn (hdom p) (hdom q) heq))) |>.isEmbedding

private theorem genusOneBase_norm (p : StandardHandle) :
    ‖euc4FstCLM (invertBase (handleToEuc4 p))‖ = (1 / 64 : ℝ) / ‖(p.1 : Euc2)‖ := by
  rw [norm_invertBase_first]
  simp [euc4FstCLM, handleToEuc4]

private theorem genusOneBaseDom_of_ge (p : StandardHandle) (hp : 1 / 16 ≤ ‖(p.1 : Euc2)‖) :
    handleToEuc4 p ∈ modelBaseDom := by
  constructor
  · change (1 / 32 : ℝ) < ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    linarith
  · change ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ < 3 / 2
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    linarith [mem_closedBall_zero_iff.mp p.2.2]

private theorem genusOneBase_in_torus_iff (p : StandardHandle) (hp : 1 / 16 ≤ ‖(p.1 : Euc2)‖) :
    genusOneBaseMap (handleToEuc4 p) ∈ modelPuncturedTorus4D ↔ ‖(p.1 : Euc2)‖ = 1 / 16 := by
  let q := euc4FstCLM (invertBase (handleToEuc4 p))
  have hq : ‖q‖ < 1 := (invertBase_maps (genusOneBaseDom_of_ge p hp)).1
  have hval : genusOneBaseMap (handleToEuc4 p) = torusChordMap (euc2ProdToEuc4 (q, p.2.1)) := by
    simp [genusOneBaseMap, q, invertBase, euc4FstCLM, euc4SndCLM, handleToEuc4]
  rw [hval, chordMap_model_iff hq p.2]
  change 1 / 4 ≤ ‖euc4FstCLM (invertBase (handleToEuc4 p))‖ ↔ _
  rw [genusOneBase_norm, le_div_iff₀ (by linarith)]
  constructor <;> intro heq <;> linarith

private theorem genusOne_seam_open (p : StandardHandle)
    (hp : ‖(p.1 : Euc2)‖ = 1 / 16) (hv : (p.2 : Euc2) ∈ OpenD2) :
    ∃ W : Set Euc4, IsOpen W ∧ genusOneBaseMap (handleToEuc4 p) ∈ W ∧
      W ⊆ genusOneBaseMap '' (handleToEuc4 '' (handleInterior ∩ {q | 1 / 16 < ‖(q.1 : Euc2)‖})) ∪
        modelPuncturedTorus4DInt ∪
        genusOneBaseMap '' (handleToEuc4 '' ({q | ‖(q.1 : Euc2)‖ = 1 / 16} ∩ {q | (q.2 : Euc2) ∈ OpenD2})) := by
  let V : Set Euc4 := {x | (1 / 64 : ℝ) < ‖euc4FstCLM x‖ ∧
    ‖euc4FstCLM x‖ < 1 / 2 ∧ ‖euc4SndCLM x‖ < 1}
  have hV : IsOpen V := (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
    ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  refine ⟨torusChordMap '' V, ?_, ?_, ?_⟩
  · exact isOpen_image_of_contMDiffOn_bijective_fderiv isOpen_chordDom
      chordMap_smooth.contMDiffOn
      (fun z hz => by simpa [chartAt_self_eq] using chordMap_bijective_fderiv z hz)
      hV (fun z hz => ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩)
  · refine ⟨invertBase (handleToEuc4 p), ?_, rfl⟩
    have h : ‖euc4FstCLM (invertBase (handleToEuc4 p))‖ = 1 / 4 := by
      rw [genusOneBase_norm, hp]
      norm_num
    refine ⟨by linarith, by linarith, ?_⟩
    simpa [invertBase, euc4SndCLM, handleToEuc4] using (mem_ball_zero_iff.mp hv)
  · rintro _ ⟨x, hx, rfl⟩
    have hq := hx.2.1
    have hv := hx.2.2
    let v : ClosedD2 := ⟨euc4SndCLM x, mem_closedBall_zero_iff.mpr hv.le⟩
    by_cases hout : 1 / 4 < ‖euc4FstCLM x‖
    · refine Or.inl (Or.inr ?_)
      have h := chordMap_mem_modelInt (by linarith : ‖euc4FstCLM x‖ < 1) hout v
        (mem_ball_zero_iff.mpr hv)
      rw [show euc2ProdToEuc4 (euc4FstCLM x, v.1) = x from euc2ProdToEuc4_euc4ToEuc2Prod x] at h
      exact h
    have hnorm : ‖euc4FstCLM (invertBase x)‖ < 1 := by
      rw [norm_invertBase_first, div_lt_one (by linarith [hx.1])]
      exact hx.1
    have hge : 1 / 16 ≤ ‖euc4FstCLM (invertBase x)‖ := by
      rw [norm_invertBase_first, le_div_iff₀ (by linarith [hx.1])]
      linarith
    let q : StandardHandle := (⟨euc4FstCLM (invertBase x), mem_closedBall_zero_iff.mpr hnorm.le⟩, v)
    have hqeq : handleToEuc4 q = invertBase x := by simp [q, v, invertBase, euc4FstCLM, euc4SndCLM, handleToEuc4]
    have heq : genusOneBaseMap (handleToEuc4 q) = torusChordMap x := by
      rw [hqeq, genusOneBaseMap, Function.comp_apply, invertBase_involutive]
    rcases lt_or_eq_of_le hge with hlt | he
    · exact Or.inl (Or.inl ⟨_, ⟨q, ⟨⟨mem_ball_zero_iff.mpr hnorm, mem_ball_zero_iff.mpr hv⟩, hlt⟩, rfl⟩, heq⟩)
    · exact Or.inr ⟨_, ⟨q, ⟨he.symm, mem_ball_zero_iff.mpr hv⟩, rfl⟩, heq⟩

private theorem torusThickMap_mem_ball_two {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ ≤ 1) :
    torusThickMap θ φ v ∈ Metric.ball (0 : Euc4) 2 := by
  have h0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv)
  have h1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv)
  let z := torusThickMap θ φ v
  have hs : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
    rw [euc2_norm_sq_expand, euc2_norm_sq_expand, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [euc4ToEuc2Prod, mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    ring
  have hpos0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith
  have hpos1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith
  change ‖torusThickMap θ φ v‖ ^ 2 =
    ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ ^ 2 +
      ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ ^ 2 at hs
  unfold torusThickMap at hs
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_smul, hθ, hφ,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos0, abs_of_pos hpos1, mul_one, mul_one] at hs
  change ‖z‖ ^ 2 = _ at hs
  apply mem_ball_zero_iff.mpr
  change ‖z‖ < 2
  have hsq0 := pow_le_pow_left₀ hpos0.le (show 1 + (1 / 4 : ℝ) * v 0 ≤ 5 / 4 by linarith [h0.2]) 2
  have hsq1 := pow_le_pow_left₀ hpos1.le (show 1 + (1 / 4 : ℝ) * v 1 ≤ 5 / 4 by linarith [h1.2]) 2
  nlinarith [norm_nonneg z]

set_option maxHeartbeats 800000 in
/-- A genus-one Euclidean model stage in the radius-two ball. Radial inversion maps the base
annulus into the removed chord disc, so the torus chart is exactly the identity. -/
theorem exists_genusOne_modelStage_ball_two :
    ∃ (b : FramedDiskBoundary Euc4 ∅) (S : SmoothModelSurfaceStage4D b),
      ∃ hGenus : S.toThickened.genus = 1,
        S.torusMap ((0 : Fin 1).cast hGenus.symm) = id ∧
        S.toThickened.thickening ⊆ Metric.ball (0 : Euc4) 2 := by
  let u : Fin 1 → Euc2 := fun _ => 0
  let δ : Fin 1 → ℝ := fun _ => 1 / 16
  have hP (p : StandardHandle) :
      (∀ j : Fin 1, δ j ≤ ‖(p.1 : Euc2) - u j‖) ↔ 1 / 16 ≤ ‖(p.1 : Euc2)‖ := by
    simp [u, δ]
  have hStrict (p : StandardHandle) :
      (∀ j : Fin 1, δ j < ‖(p.1 : Euc2) - u j‖) ↔ 1 / 16 < ‖(p.1 : Euc2)‖ := by
    simp [u, δ]
  have hdom : handleToEuc4 '' {p : StandardHandle | ∀ j, δ j ≤ ‖(p.1 : Euc2) - u j‖} ⊆ modelBaseDom := by
    rintro _ ⟨p, hp, rfl⟩
    exact genusOneBaseDom_of_ge p ((hP p).mp hp)
  have hInter :
      (genusOneBaseMap '' (handleToEuc4 '' {p : StandardHandle | ∀ j, δ j ≤ ‖(p.1 : Euc2) - u j‖})) ∩
        (id '' modelPuncturedTorus4D) =
      genusOneBaseMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1 / 16}) := by
    rw [Set.image_id]
    ext y
    constructor
    · rintro ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, ht⟩
      exact ⟨_, ⟨p, (genusOneBase_in_torus_iff p ((hP p).mp hp)).mp ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      change ‖(p.1 : Euc2)‖ = 1 / 16 at hp
      have hge : (1 / 16 : ℝ) ≤ ‖(p.1 : Euc2)‖ := hp.ge
      exact ⟨⟨_, ⟨p, (hP p).mpr hge, rfl⟩, rfl⟩, (genusOneBase_in_torus_iff p hge).mpr hp⟩
  let S := SmoothModelSurfaceStage4D.ofMultiPuncturedBase (g := 1) (b := genusOneBaseBoundary)
    (by omega) u δ (fun _ => by norm_num [δ]) (fun _ => by norm_num [u, δ])
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
    genusOneBaseMap modelBaseDom isOpen_modelBaseDom genusOneBase_smooth.contMDiffOn
    (fun z hz => by simpa [chartAt_self_eq] using genusOneBase_bijective_fderiv z hz)
    hdom (genusOneBase_injOn.mono hdom) (disjoint_empty _) (fun _ => rfl)
    (fun _ => id) (fun _ => Set.univ) (fun _ => isOpen_univ)
    (fun _ => contMDiff_id.contMDiffOn)
    (fun _ z _ => by simpa [chartAt_self_eq, fderiv_id] using Function.bijective_id)
    (fun _ => Set.subset_univ _) (fun _ _ _ _ _ h => h)
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim) (fun _ => disjoint_empty _)
    (fun _ => genusOneSeamHomeomorph)
    (fun _ p => by
      have hnorm := mem_sphere_zero_iff_norm.mp p.2
      have hInv : inversion (0 : Euc2) (1 / 8) ((1 / 16 : ℝ) • (p.1.1 : Euc2)) =
          (1 / 4 : ℝ) • (p.1.1 : Euc2) := by
        rw [inversion, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
          hnorm]
        simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, smul_smul]
        norm_num
      have hS (a : BoundaryS1) : genusOneSeamHomeomorph a = genusOneSeam a := rfl
      rw [hS]
      change genusOneBaseMap (euc2ProdToEuc4 (0 + (1 / 16 : ℝ) • p.1.1.1, p.1.2.1)) =
        torusThickMap (chordS1 ((1 / 4 : ℝ) * p.1.1.1 0))
          (chordS1 ((1 / 4 : ℝ) * p.1.1.1 1)) p.1.2.1
      rw [zero_add]
      let z := euc2ProdToEuc4 ((1 / 16 : ℝ) • p.1.1.1, p.1.2.1)
      change torusChordMap (euc2ProdToEuc4
        (inversion (0 : Euc2) (1 / 8) (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) = _
      dsimp only [z]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hInv]
      simp only [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul])
    (fun _ => by simpa only [u, δ, sub_zero] using hInter)
    (fun _ p hp hv => by
      have hSet : {p : StandardHandle | ∀ j, δ j < ‖(p.1 : Euc2) - u j‖} =
          {p : StandardHandle | 1 / 16 < ‖(p.1 : Euc2)‖} := Set.ext hStrict
      rw [hSet]
      simpa only [u, δ, sub_zero, Set.image_id] using
        genusOne_seam_open p (by simpa only [u, δ, sub_zero] using hp) hv)
  obtain ⟨hGenus, hThick, _, _⟩ := S.property
  refine ⟨genusOneBaseBoundary, S.val, hGenus, rfl, ?_⟩
  rw [hThick]
  apply union_subset
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hq := (invertBase_maps (genusOneBaseDom_of_ge p ((hP p).mp hp))).1
    let c := chordPair (euc4FstCLM (invertBase (handleToEuc4 p))) hq
    have hval : genusOneBaseMap (handleToEuc4 p) = torusThickMap c.1.1 c.2.1 p.2.1 := by
      simp [genusOneBaseMap, c, chordPair, torusChordMap, invertBase, euc4FstCLM, euc4SndCLM, handleToEuc4]
    rw [hval]
    exact torusThickMap_mem_ball_two (mem_sphere_zero_iff_norm.mp c.1.2)
      (mem_sphere_zero_iff_norm.mp c.2.2) (mem_closedBall_zero_iff.mp p.2.2)
  · apply iUnion_subset
    intro j
    rw [Set.image_id]
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, _, rfl⟩
    exact torusThickMap_mem_ball_two (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)

end EuclideanStage

#print axioms exists_genusOne_modelStage_ball_two

end Poincare4DModern.Core
