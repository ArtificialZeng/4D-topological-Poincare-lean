import I5CStatements
import HLFLocalBase

/-!
# §10 H1 Improvement 5 (`I5C`) — Transversality persistence across off-support handle moves

Proved structural lemmas:
* `fderiv_pos_mul_of_nonneg_iff`: two differentiable functions on a normed space with nonzero
  derivatives at `x₀` agreeing on `{≥ c}` near `x₀` have positively proportional derivatives.
* `neat_comp_fderiv_pos_mul`: same for two `NeatFrontier`s agreeing on an open neighborhood of an
  interior frontier point, pulled back along a smooth `Disk 2 → W U`.
* `TransverseInteriorDisk.transferOffClosure`: a disk outside `closure O` transfers identically.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I5C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

theorem fderiv_pos_mul_of_nonneg_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Set E} (hG : IsOpen G) {x₀ : E} (hx₀ : x₀ ∈ G) {f g : E → ℝ} {c₁ c₂ : ℝ}
    (hf : DifferentiableAt ℝ f x₀) (hg : DifferentiableAt ℝ g x₀)
    (hf0 : f x₀ = c₁) (hg0 : g x₀ = c₂)
    (hfne : fderiv ℝ f x₀ ≠ 0) (hgne : fderiv ℝ g x₀ ≠ 0)
    (hiff : ∀ x ∈ G, c₁ ≤ f x ↔ c₂ ≤ g x) :
    ∃ r : ℝ, 0 < r ∧ fderiv ℝ g x₀ = r • fderiv ℝ f x₀ := by
  let L₁ := fderiv ℝ f x₀
  let L₂ := fderiv ℝ g x₀
  have hpos : ∀ v : E, 0 < L₁ v → 0 ≤ L₂ v := by
    intro v hv
    let φ₁ : ℝ → ℝ := fun t => f (x₀ + t • v)
    let φ₂ : ℝ → ℝ := fun t => g (x₀ + t • v)
    have hlin : HasDerivAt (fun t : ℝ => x₀ + t • v) v 0 := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
    have h0 : x₀ + (0 : ℝ) • v = x₀ := by simp
    have hf' : HasFDerivAt f L₁ (x₀ + (0 : ℝ) • v) := by rw [h0]; exact hf.hasFDerivAt
    have hg' : HasFDerivAt g L₂ (x₀ + (0 : ℝ) • v) := by rw [h0]; exact hg.hasFDerivAt
    have hφ₁ : HasDerivAt φ₁ (L₁ v) 0 := hf'.comp_hasDerivAt 0 hlin
    have hφ₂ : HasDerivAt φ₂ (L₂ v) 0 := hg'.comp_hasDerivAt 0 hlin
    have ht1 : Tendsto (fun t : ℝ => (φ₁ t - φ₁ 0) / t) (𝓝[>] 0) (𝓝 (L₁ v)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hφ₁).mono_left
        (nhdsWithin_mono 0 (fun t ht => ne_of_gt ht))).congr (fun t => by simp [slope_def_field])
    have ht2 : Tendsto (fun t : ℝ => (φ₂ t - φ₂ 0) / t) (𝓝[>] 0) (𝓝 (L₂ v)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hφ₂).mono_left
        (nhdsWithin_mono 0 (fun t ht => ne_of_gt ht))).congr (fun t => by simp [slope_def_field])
    have hev1 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (φ₁ t - φ₁ 0) / t := ht1.eventually (Ioi_mem_nhds hv)
    have hevG : ∀ᶠ t : ℝ in 𝓝[>] 0, x₀ + t • v ∈ G := by
      have hcont : Continuous (fun t : ℝ => x₀ + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact nhdsWithin_le_nhds ((hG.preimage hcont).mem_nhds (by simpa using hx₀))
    have hevPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have hev2 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ (φ₂ t - φ₂ 0) / t := by
      filter_upwards [hev1, hevG, hevPos] with t ht1' htG htpos
      have hfgt : c₁ ≤ f (x₀ + t • v) := by
        have hnum : 0 < φ₁ t - φ₁ 0 := (div_pos_iff_of_pos_right htpos).mp ht1'
        have hφ10 : φ₁ 0 = c₁ := by simp [φ₁, hf0]
        linarith
      have hgge : c₂ ≤ g (x₀ + t • v) := (hiff _ htG).mp hfgt
      have hφ20 : φ₂ 0 = c₂ := by simp [φ₂, hg0]
      exact div_nonneg (by change 0 ≤ g (x₀ + t • v) - φ₂ 0; linarith) htpos.le
    exact ge_of_tendsto ht2 hev2
  have hexw : ∃ w : E, 0 < L₁ w := by
    have hne : ∃ w : E, L₁ w ≠ 0 := by
      by_contra hall; push Not at hall; exact hfne (ContinuousLinearMap.ext hall)
    obtain ⟨w, hw⟩ := hne
    rcases lt_or_gt_of_ne hw with hlt | hgt
    · exact ⟨-w, by rw [map_neg]; linarith⟩
    · exact ⟨w, hgt⟩
  obtain ⟨w, hw⟩ := hexw
  have hker : ∀ u : E, L₁ u = 0 → L₂ u = 0 := by
    have hge : ∀ u : E, L₁ u = 0 → 0 ≤ L₂ u := by
      intro u hu
      by_contra hlt; push Not at hlt
      let ε : ℝ := (-L₂ u) / (2 * (|L₂ w| + 1))
      have hε : 0 < ε := div_pos (neg_pos.mpr hlt) (by positivity)
      have h1 : 0 < L₁ (u + ε • w) := by rw [map_add, map_smul, hu, zero_add, smul_eq_mul]; positivity
      have h2 := hpos (u + ε • w) h1
      rw [map_add, map_smul, smul_eq_mul] at h2
      have hbound : ε * L₂ w ≤ (-L₂ u) / 2 := by
        calc ε * L₂ w ≤ ε * |L₂ w| := mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
          _ ≤ ε * (|L₂ w| + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
          _ = (-L₂ u) / 2 := by unfold ε; field_simp
      linarith
    intro u hu
    have h1 := hge u hu
    have h2 := hge (-u) (by rw [map_neg, hu, neg_zero])
    rw [map_neg] at h2
    linarith
  let r : ℝ := L₂ w / L₁ w
  have heq : L₂ = r • L₁ := by
    ext v
    have hu : L₁ (v - (L₁ v / L₁ w) • w) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt hw), sub_self]
    have h2 := hker _ hu
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h2
    change L₂ v = r * L₁ v
    rw [h2]; unfold r; ring
  have hr_nonneg : 0 ≤ r := div_nonneg (hpos w hw) hw.le
  have hr_ne : r ≠ 0 := fun hr0 => hgne (by rw [hr0, zero_smul] at heq; exact heq)
  exact ⟨r, lt_of_le_of_ne hr_nonneg hr_ne.symm, heq⟩

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem neat_comp_fderiv_pos_mul {X Y O : Set (W U)}
    (N : NeatFrontier U X) (M : NeatFrontier U Y) (hout : Y \ O = X \ O)
    {D : Disk 2 → W U} (hD : ContMDiff 𝓘(ℝ, Disk 2) nativeModel ∞ D)
    {z : Disk 2} (hz_int : D z ∈ interiorStratum U)
    (hz_fr : D z ∈ frontier X) (hz_out : D z ∉ closure O) :
    ∃ r : ℝ, 0 < r ∧ fderiv ℝ (M.ρ ∘ D) z = r • fderiv ℝ (N.ρ ∘ D) z := by
  let w := D z
  have hb := CappedBoundary.boundary_eq_ends (E := Euclidean4) U
  have hin : nativeModel.IsInteriorPoint w := by
    apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint w).mpr
    intro h; exact hz_int (hb ▸ h)
  let φ := extChartAt nativeModel w
  have hmem_t : φ w ∈ interior (range nativeModel) := hin
  have hrange : range nativeModel ∈ 𝓝 (φ w) := mem_interior_iff_mem_nhds.mp hmem_t
  have htarget_nhds : φ.target ∈ 𝓝 (φ w) := by
    rw [← nhdsWithin_eq_nhds.mpr hrange]
    exact extChartAt_target_mem_nhdsWithin (I := nativeModel) w
  have hO_nhds : (closure O)ᶜ ∈ 𝓝 w := isClosed_closure.isOpen_compl.mem_nhds hz_out
  have hsymm_w : φ.symm (φ w) = w := φ.left_inv (mem_extChartAt_source w)
  have hpre_nhds : φ.symm ⁻¹' (closure O)ᶜ ∈ 𝓝 (φ w) := by
    have hcont : ContinuousAt φ.symm (φ w) :=
      (continuousOn_extChartAt_symm (I := nativeModel) w).continuousAt htarget_nhds
    exact hcont.preimage_mem_nhds (by rwa [hsymm_w])
  obtain ⟨G, hGsub, hGopen, hxG⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem htarget_nhds hpre_nhds)
  have hN_mdiff : MDifferentiableAt nativeModel 𝓘(ℝ) N.ρ w := N.smooth.mdifferentiableAt (by simp)
  have hM_mdiff : MDifferentiableAt nativeModel 𝓘(ℝ) M.ρ w := M.smooth.mdifferentiableAt (by simp)
  have hN_diff : DifferentiableAt ℝ (N.ρ ∘ φ.symm) (φ w) :=
    hN_mdiff.differentiableWithinAt_writtenInExtChartAt.differentiableAt hrange
  have hM_diff : DifferentiableAt ℝ (M.ρ ∘ φ.symm) (φ w) :=
    hM_mdiff.differentiableWithinAt_writtenInExtChartAt.differentiableAt hrange
  have hmfN : mfderiv nativeModel 𝓘(ℝ) N.ρ w = fderiv ℝ (N.ρ ∘ φ.symm) (φ w) := by
    unfold mfderiv; simp only [hN_mdiff, ↓reduceIte]; exact fderivWithin_of_mem_nhds hrange
  have hmfM : mfderiv nativeModel 𝓘(ℝ) M.ρ w = fderiv ℝ (M.ρ ∘ φ.symm) (φ w) := by
    unfold mfderiv; simp only [hM_mdiff, ↓reduceIte]; exact fderivWithin_of_mem_nhds hrange
  have hNw : N.ρ w = N.c := (Set.ext_iff.mp (neat_frontier_eq N) w).mp hz_fr
  have hMw : M.ρ w = M.c := (Set.ext_iff.mp (neat_frontier_eq M) w).mp
    ((frontier_eq_off_closure hout hz_out).mpr hz_fr)
  have hNne : fderiv ℝ (N.ρ ∘ φ.symm) (φ w) ≠ 0 := by rw [← hmfN]; exact N.regular w hNw
  have hMne : fderiv ℝ (M.ρ ∘ φ.symm) (φ w) ≠ 0 := by rw [← hmfM]; exact M.regular w hMw
  have hiff : ∀ x ∈ G, N.c ≤ (N.ρ ∘ φ.symm) x ↔ M.c ≤ (M.ρ ∘ φ.symm) x := by
    intro x hx
    have hxO : φ.symm x ∉ closure O := (hGsub hx).2
    have hxX : φ.symm x ∈ X ↔ N.c ≤ N.ρ (φ.symm x) := Set.ext_iff.mp N.eq (φ.symm x)
    have hxY : φ.symm x ∈ Y ↔ M.c ≤ M.ρ (φ.symm x) := Set.ext_iff.mp M.eq (φ.symm x)
    change N.c ≤ N.ρ (φ.symm x) ↔ M.c ≤ M.ρ (φ.symm x)
    rw [← hxX, ← hxY]
    constructor
    · intro h1; have h2 : φ.symm x ∈ X \ O := ⟨h1, fun h => hxO (subset_closure h)⟩
      rw [← hout] at h2; exact h2.1
    · intro h1; have h2 : φ.symm x ∈ Y \ O := ⟨h1, fun h => hxO (subset_closure h)⟩
      rw [hout] at h2; exact h2.1
  obtain ⟨r, hrpos, hr⟩ := fderiv_pos_mul_of_nonneg_iff hGopen hxG hN_diff hM_diff
    (by simp [hsymm_w, hNw]) (by simp [hsymm_w, hMw]) hNne hMne hiff
  refine ⟨r, hrpos, ?_⟩
  have hD_mdiff : MDifferentiableAt 𝓘(ℝ, Disk 2) nativeModel D z := hD.mdifferentiableAt (by simp)
  have hcN : ∀ v, fderiv ℝ (N.ρ ∘ D) z v =
      mfderiv nativeModel 𝓘(ℝ) N.ρ w (mfderiv 𝓘(ℝ, Disk 2) nativeModel D z v) := fun v => by
    have h := mfderiv_comp z hN_mdiff hD_mdiff
    rw [mfderiv_eq_fderiv] at h
    exact DFunLike.congr_fun h v
  have hcM : ∀ v, fderiv ℝ (M.ρ ∘ D) z v =
      mfderiv nativeModel 𝓘(ℝ) M.ρ w (mfderiv 𝓘(ℝ, Disk 2) nativeModel D z v) := fun v => by
    have h := mfderiv_comp z hM_mdiff hD_mdiff
    rw [mfderiv_eq_fderiv] at h
    exact DFunLike.congr_fun h v
  have hM_eq : ∀ u : Euclidean4 × EuclideanSpace ℝ (Fin 1),
      mfderiv nativeModel 𝓘(ℝ) M.ρ w u = r • mfderiv nativeModel 𝓘(ℝ) N.ρ w u := fun u => by
    have h1 : mfderiv nativeModel 𝓘(ℝ) M.ρ w u = fderiv ℝ (M.ρ ∘ φ.symm) (φ w) u :=
      DFunLike.congr_fun hmfM u
    have h2 : mfderiv nativeModel 𝓘(ℝ) N.ρ w u = fderiv ℝ (N.ρ ∘ φ.symm) (φ w) u :=
      DFunLike.congr_fun hmfN u
    rw [h1, h2, hr, smul_apply]; rfl
  ext v
  change fderiv ℝ (M.ρ ∘ D) z v = r • fderiv ℝ (N.ρ ∘ D) z v
  rw [hcM v, hcN v]
  exact hM_eq (mfderiv 𝓘(ℝ, Disk 2) nativeModel D z v)

def TransverseInteriorDisk.transferOffClosure {X Y O B : Set (W U)}
    {N : NeatFrontier U X} (M : NeatFrontier U Y) (hout : Y \ O = X \ O)
    (D : TransverseInteriorDisk X N B) (hdisj : Disjoint D.disk (closure O)) :
    TransverseInteriorDisk Y M B where
  map := D.map
  smooth := D.smooth
  injOn := D.injOn
  immersion := D.immersion
  in_band := D.in_band
  in_interior := D.in_interior
  boundary_frontier := by
    rintro w ⟨z, hz, rfl⟩
    have hout' : D.map z ∉ closure O :=
      disjoint_left.mp hdisj ⟨z, sphere_subset_closedBall hz, rfl⟩
    exact (frontier_eq_off_closure hout hout').mpr (D.boundary_frontier ⟨z, hz, rfl⟩)
  transverse_level := by
    intro z hz hfrY
    have hout' : D.map z ∉ closure O := disjoint_left.mp hdisj ⟨z, hz, rfl⟩
    have hfrX := (frontier_eq_off_closure hout hout').mp hfrY
    obtain ⟨r, hr, heq⟩ := neat_comp_fderiv_pos_mul N M hout D.smooth
      (D.in_interior ⟨z, hz, rfl⟩) hfrX hout'
    rw [heq]; exact smul_ne_zero (ne_of_gt hr) (D.transverse_level z hz hfrX)
  transverse_boundary := by
    intro z hz
    have hcb : z ∈ closedBall (0 : Disk 2) 1 := sphere_subset_closedBall hz
    have hout' : D.map z ∉ closure O := disjoint_left.mp hdisj ⟨z, hcb, rfl⟩
    obtain ⟨r, hr, heq⟩ := neat_comp_fderiv_pos_mul N M hout D.smooth
      (D.in_interior ⟨z, hcb, rfl⟩) (D.boundary_frontier ⟨z, hz, rfl⟩) hout'
    rw [heq, smul_apply, smul_eq_mul]
    exact mul_ne_zero (ne_of_gt hr) (D.transverse_boundary z hz)

theorem interiorMeet_transferOffClosure {X Y O B : Set (W U)}
    {N : NeatFrontier U X} (M : NeatFrontier U Y) (hout : Y \ O = X \ O)
    (D : TransverseInteriorDisk X N B) (hdisj : Disjoint D.disk (closure O)) :
    interiorMeet Y (D.transferOffClosure M hout hdisj) = interiorMeet X D := by
  ext z
  constructor
  · rintro ⟨hz, hfr⟩
    exact ⟨hz, (frontier_eq_off_closure hout
      (disjoint_left.mp hdisj ⟨z, ball_subset_closedBall hz, rfl⟩)).mp hfr⟩
  · rintro ⟨hz, hfr⟩
    exact ⟨hz, (frontier_eq_off_closure hout
      (disjoint_left.mp hdisj ⟨z, ball_subset_closedBall hz, rfl⟩)).mpr hfr⟩

end Poincare4D.H1.Handle.I5C
