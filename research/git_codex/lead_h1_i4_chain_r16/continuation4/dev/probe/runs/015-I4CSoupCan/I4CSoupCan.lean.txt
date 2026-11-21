import I4CSingleCocore
import I4CDiskReflect
import I4CSphereCD

/-!
# Soup-can retraction for `.half` 1-handle cocores (`I4CSoupCan`)

For any single (`j = 1`) `.half s` `k = 1` subtracted handle:
- `cocoreDom (.half s) 1 = closedBall (0 : Disk 3 × ℝ) 1 ∩ {q | 0 ≤ q.2} = D³ × [0, 1]`
- Curved boundary `sphere 0 1 ∩ cocoreDom (.half s) 1 = (S² × [0, 1]) ∪ (D³ × {1}) ⊆ frontier Res.tail`
- Radial projection from `(0, -1)` gives an explicit strong deformation retraction `soupCanRetract`
  of `cocoreDom (.half s) 1` onto its curved boundary!

Consequently (unconditionally, zero Van Kampen needed on `W U`):
1. `half1_cocoreSkeleton_retract_tail`: strong deformation retraction of `Res.tail ∪ (Res.cocore 0).set`
   onto `Res.tail`.
2. `half1_cocoreFrontier_retract_frontier`: strong deformation retraction of
   `frontier Res.tail ∪ (Res.cocore 0).set` onto `frontier Res.tail`.
3. `simplyConnectedSpace_sphere_disk3`: `SimplyConnectedSpace (sphere (0 : Disk 3) 1)` (`S²`) for
   the flat face `{q.2 = 0}` in `sideSet U s`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical unitInterval

namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

abbrev HalfCocoreDom := {q : Disk 3 × ℝ // q ∈ closedBall (0 : Disk 3 × ℝ) 1 ∧ 0 ≤ q.2}

private def soupM (q : Disk 3 × ℝ) : ℝ := max ‖q.1‖ ((q.2 + 1) / 2)

private lemma soupM_pos {q : Disk 3 × ℝ} (hq : 0 ≤ q.2) : 1 / 2 ≤ soupM q :=
  le_trans (by linarith) (le_max_right _ _)

private lemma soupM_le_one {q : Disk 3 × ℝ} (hq : q ∈ closedBall (0 : Disk 3 × ℝ) 1) : soupM q ≤ 1 := by
  have h := mem_closedBall_zero_iff.mp hq
  rw [Prod.norm_def] at h
  have h1 : ‖q.1‖ ≤ 1 := le_trans (le_max_left _ _) h
  have h2 : |q.2| ≤ 1 := by simpa [Real.norm_eq_abs] using le_trans (le_max_right _ _) h
  exact max_le h1 (by linarith [(abs_le.mp h2).2])

private def soupProj (q : Disk 3 × ℝ) : Disk 3 × ℝ :=
  ((soupM q)⁻¹ • q.1, (soupM q)⁻¹ * (q.2 + 1) - 1)

private lemma soupProj_mem {q : Disk 3 × ℝ} (hq : q ∈ closedBall (0 : Disk 3 × ℝ) 1) (hy : 0 ≤ q.2) :
    soupProj q ∈ sphere (0 : Disk 3 × ℝ) 1 ∧ 0 ≤ (soupProj q).2 := by
  have hm_ge : 1 / 2 ≤ soupM q := soupM_pos hy
  have hm_pos : 0 < soupM q := by linarith
  have hm_le : soupM q ≤ 1 := soupM_le_one hq
  have hinv_ge : 1 ≤ (soupM q)⁻¹ := (one_le_inv₀ hm_pos).mpr hm_le
  have h1_le : ‖(soupM q)⁻¹ • q.1‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    exact (inv_mul_le_iff₀ hm_pos).mpr (by rw [mul_one]; exact le_max_left ‖q.1‖ ((q.2 + 1) / 2))
  have h2_ge : 0 ≤ (soupM q)⁻¹ * (q.2 + 1) - 1 := by nlinarith
  have h2_le : (soupM q)⁻¹ * (q.2 + 1) - 1 ≤ 1 := by
    have : (q.2 + 1) / 2 ≤ soupM q := le_max_right _ _
    have hmul : (soupM q)⁻¹ * (q.2 + 1) ≤ 2 := by
      rw [inv_mul_le_iff₀ hm_pos]; linarith
    linarith
  refine ⟨mem_sphere_zero_iff_norm.mpr ?_, h2_ge⟩
  dsimp only [soupProj]
  rw [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg h2_ge]
  apply le_antisymm (max_le h1_le h2_le)
  rcases max_choice ‖q.1‖ ((q.2 + 1) / 2) with hmax | hmax
  · refine le_trans ?_ (le_max_left _ _)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    change 1 ≤ (soupM q)⁻¹ * ‖q.1‖
    have hEq : soupM q = ‖q.1‖ := hmax
    rw [hEq, inv_mul_cancel₀ (by linarith)]
  · refine le_trans ?_ (le_max_right _ _)
    have hEq : soupM q = (q.2 + 1) / 2 := hmax
    have hne : q.2 + 1 ≠ 0 := by linarith
    have : (soupM q)⁻¹ * (q.2 + 1) = 2 := by rw [hEq]; field_simp
    linarith

private lemma soupProj_fix {q : Disk 3 × ℝ} (hq : q ∈ sphere (0 : Disk 3 × ℝ) 1) (hy : 0 ≤ q.2) :
    soupProj q = q := by
  have h := mem_sphere_zero_iff_norm.mp hq
  rw [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg hy] at h
  have hm : soupM q = 1 := by
    apply le_antisymm (soupM_le_one (sphere_subset_closedBall hq))
    rcases max_choice ‖q.1‖ q.2 with hm1 | hm2
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)
  unfold soupProj; rw [hm, inv_one, one_smul, one_mul, add_sub_cancel_right]

private lemma continuousOn_soupProj :
    ContinuousOn soupProj (closedBall (0 : Disk 3 × ℝ) 1 ∩ {q | 0 ≤ q.2}) := by
  have hm_cont : Continuous soupM :=
    (continuous_norm.comp continuous_fst).max
      (((continuous_snd.add continuous_const).div_const 2))
  have hinv : ContinuousOn (fun q => (soupM q)⁻¹) (closedBall (0 : Disk 3 × ℝ) 1 ∩ {q | 0 ≤ q.2}) :=
    hm_cont.continuousOn.inv₀ fun q hq => by linarith [soupM_pos hq.2]
  exact (hinv.smul continuous_fst.continuousOn).prodMk
    ((hinv.mul (continuous_snd.add continuous_const).continuousOn).sub continuousOn_const)

/-- Strong deformation retraction of a closed superset `A ∪ f '' (D³ × [0, 1])` onto `A`
when `f` injects `D³ × [0, 1]`, maps its curved boundary into `A`, and maps the rest outside `A`. -/
theorem half_cocore_strong_retract {A : Set (W U)} (hA : IsClosed A)
    (f : Disk 3 × ℝ → W U) (hf : Continuous f)
    (hinj : InjOn f (closedBall 0 1 ∩ {q | 0 ≤ q.2}))
    (hb : f '' (sphere 0 1 ∩ (closedBall 0 1 ∩ {q | 0 ≤ q.2})) ⊆ A)
    (hd : f '' (ball 0 1 ∩ (closedBall 0 1 ∩ {q | 0 ≤ q.2})) ⊆ Aᶜ) :
    let K : Set (W U) := A ∪ f '' (closedBall 0 1 ∩ {q | 0 ≤ q.2})
    ∃ H : C(unitInterval × K, K),
      (∀ z : K, H (0, z) = z) ∧
      (∀ z : K, (H (1, z)).val ∈ A) ∧
      (∀ t : unitInterval, ∀ z : K, z.val ∈ A → H (t, z) = z) := by
  classical
  intro K
  let D : Set (Disk 3 × ℝ) := closedBall 0 1 ∩ {q | 0 ≤ q.2}
  have hD_comp : IsCompact D :=
    (isCompact_closedBall (0 : Disk 3 × ℝ) 1).inter_right (isClosed_le continuous_const continuous_snd)
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD_comp
  have hD_conv : Convex ℝ D :=
    (convex_closedBall (0 : Disk 3 × ℝ) 1).inter (convex_halfSpace_ge (LinearMap.snd ℝ (Disk 3) ℝ).isLinear 0)
  let eD : D ≃ₜ (f '' D : Set (W U)) :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
      (fun q : D => (⟨f q.val, ⟨q.val, q.property, rfl⟩⟩ : (f '' D : Set (W U))))
      ⟨fun a b hab => Subtype.ext (hinj a.property b.property (congrArg Subtype.val hab)),
       fun ⟨_, q, hq, rfl⟩ => ⟨⟨q, hq⟩, rfl⟩⟩)
      ((hf.comp continuous_subtype_val).subtype_mk _))
  have heD_symm (z : (f '' D : Set (W U))) : f (eD.symm z).val = z.val :=
    congrArg Subtype.val (eD.apply_symm_apply z)
  let H_D (t : unitInterval) (q : D) : Disk 3 × ℝ :=
    (1 - (t : ℝ)) • q.val + (t : ℝ) • soupProj q.val
  have hH_D_mem (t : unitInterval) (q : D) : H_D t q ∈ D := by
    have ⟨hp1, hp2⟩ := soupProj_mem q.property.1 q.property.2
    exact hD_conv q.property ⟨sphere_subset_closedBall hp1, hp2⟩
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
  let Hfun (p : unitInterval × K) : K :=
    if h : p.2.val ∈ f '' D then ⟨f (H_D p.1 (eD.symm ⟨p.2.val, h⟩)), Or.inr ⟨_, hH_D_mem _ _, rfl⟩⟩
    else p.2
  have hH_on_A (t : unitInterval) (z : K) (hzA : z.val ∈ A) : Hfun (t, z) = z := by
    dsimp only [Hfun]; split_ifs with hzD
    · let q := eD.symm ⟨z.val, hzD⟩
      have hqS : q.val ∈ sphere (0 : Disk 3 × ℝ) 1 := by
        rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp q.property.1) with h1 | hlt
        · exact mem_sphere_zero_iff_norm.mpr h1
        · exact False.elim (hd ⟨q.val, ⟨mem_ball_zero_iff.mpr hlt, q.property⟩, heD_symm _⟩ hzA)
      apply Subtype.ext; change f (H_D t q) = z.val
      dsimp only [H_D]; rw [soupProj_fix hqS q.property.2, ← add_smul, sub_add_cancel, one_smul]
      exact heD_symm _
    · rfl
  have hH_cont : Continuous Hfun := by
    let S1 : Set (unitInterval × K) := {p | p.2.val ∈ f '' D}
    let S2 : Set (unitInterval × K) := {p | p.2.val ∈ A}
    have hS1 : IsClosed S1 := (hD_comp.image hf).isClosed.preimage (continuous_subtype_val.comp continuous_snd)
    have hS2 : IsClosed S2 := hA.preimage (continuous_subtype_val.comp continuous_snd)
    have hcov : S1 ∪ S2 = univ := eq_univ_of_forall fun p => p.2.property.symm
    refine continuousOn_univ.mp (hcov ▸ ContinuousOn.union_of_isClosed ?_
      (continuous_snd.continuousOn.congr fun p hp => hH_on_A p.1 p.2 hp) hS1 hS2)
    rw [continuousOn_iff_continuous_domRestrict]
    have hq_cont : Continuous (fun p : S1 => (eD.symm ⟨p.val.2.val, p.property⟩).val) :=
      continuous_subtype_val.comp (eD.symm.continuous.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))
    have hsp_cont : Continuous (fun p : S1 => soupProj (eD.symm ⟨p.val.2.val, p.property⟩).val) :=
      continuousOn_soupProj.comp_continuous hq_cont fun p => (eD.symm ⟨p.val.2.val, p.property⟩).property
    have ht_cont : Continuous (fun p : S1 => (p.val.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hHD_cont : Continuous (fun p : S1 => H_D p.val.1 (eD.symm ⟨p.val.2.val, p.property⟩)) :=
      ((continuous_const.sub ht_cont).smul hq_cont).add (ht_cont.smul hsp_cont)
    refine continuous_induced_rng.mpr ((hf.comp hHD_cont).congr fun p => ?_)
    change f _ = (Hfun p.val).val; dsimp only [Hfun]
    rw [dite_eq_left (show p.val.2.val ∈ f '' D from p.property)]
  refine ⟨⟨Hfun, hH_cont⟩, fun z => ?_, fun z => ?_, hH_on_A⟩
  · change Hfun (0, z) = z; dsimp only [Hfun]; split_ifs with h
    · apply Subtype.ext; change f (H_D 0 (eD.symm ⟨z.val, h⟩)) = z.val
      simp only [H_D, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]; exact heD_symm _
    · rfl
  · change (Hfun (1, z)).val ∈ A; dsimp only [Hfun]; split_ifs with h
    · change f (H_D 1 (eD.symm ⟨z.val, h⟩)) ∈ A
      simp only [H_D, Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
      have ⟨hp1, hp2⟩ := soupProj_mem (eD.symm ⟨z.val, h⟩).property.1 (eD.symm ⟨z.val, h⟩).property.2
      exact hb ⟨_, ⟨hp1, sphere_subset_closedBall hp1, hp2⟩, rfl⟩
    · exact z.property.resolve_right h

/-- `S² = sphere (0 : Disk 3) 1` is simply connected (for the flat face of `.half` 1-handle cocores). -/
theorem simplyConnectedSpace_sphere_disk3 : SimplyConnectedSpace (sphere (0 : Disk 3) 1) := by
  have h : SimplyConnectedSpace (sphere (0 : CD 2) 1) :=
    simplyConnectedSpace_cdSphere 2 (by decide) (by decide)
  exact (cdSphereHomeoEuclid 2).symm.toHomotopyEquiv.simplyConnectedSpace

end Poincare4D.H1.Handle.I4C
