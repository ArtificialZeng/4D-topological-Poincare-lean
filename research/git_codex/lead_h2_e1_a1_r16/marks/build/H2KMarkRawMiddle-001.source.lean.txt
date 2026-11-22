import H2KMarkRelevel
import H2KMarkSubmersion
import A3RCutDepth

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

abbrev markBetweenCaps (O : AnchoredOutput seed) (i : ℕ) : Set (W U) :=
  level U ⁻¹' Ioo (squeezeScale O i/2) (1-squeezeScale O i/2)

theorem markBetweenCaps_open (O : AnchoredOutput seed) (i : ℕ) :
    IsOpen (markBetweenCaps O i) := isOpen_Ioo.preimage (continuous_level U)

theorem mark_inverse_inside (O : AnchoredOutput seed) (i : ℕ) {x : W U}
    (hx : x ∈ markBetweenCaps O i) : inverseLevel O i (level U x) ∈ Ioo (0:ℝ) 1 := by
  let e := squeezeIso (squeezeScale_pos O i)
  have he (u : ℝ) : e u = smoothSqueeze (squeezeScale O i) u := rfl
  have hzero := (smoothSqueeze_endpoints (squeezeScale_pos O i) (squeezeScale_le O i)).1
  have hone := (smoothSqueeze_endpoints (squeezeScale_pos O i) (squeezeScale_le O i)).2
  change e.symm (level U x) ∈ Ioo (0:ℝ) 1
  refine ⟨e.lt_iff_lt.mp ?_,e.lt_iff_lt.mp ?_⟩
  · rw [e.apply_symm_apply,he,hzero]
    exact hx.1
  · rw [e.apply_symm_apply,he,hone]
    exact hx.2

theorem mark_inverse_read (O : AnchoredOutput seed) (i : ℕ) {S : Set (W U)}
    (hS : S ⊆ whole O i) {x : W U} (hx : x ∈ markBetweenCaps O i) :
    x ∈ smoothImage O i hS ↔ markRelevel (inverseLevel O i) x ∈ S := by
  let e := squeezeIso (squeezeScale_pos O i)
  have h := markRelevel_read (mark_inverse_inside O i hx)
  apply smoothImage_read O i hS h.1.symm
  rw [h.2]
  exact (e.apply_symm_apply _).symm

/-- A squeezed chamber away from both physical caps has just the
original signed cut read, evaluated using the smooth inverse squeeze. -/
theorem mark_raw_middle_chart (O : AnchoredOutput seed) (i : ℕ) {n m : ℕ} (hn : n < m)
    (hS : O.ends.raw.tail n \ interior (O.ends.raw.tail m) ⊆ whole O i)
    {T : Set (W U)} (x : T) (hM : x.val ∈ markBetweenCaps O i)
    (hb : x.val ∉ cylinderBoundary U)
    (hT : ∀ᶠ y in 𝓝 x.val, y ∈ T ↔ y ∈ smoothImage O i hS) :
    Nonempty (ShellLocalChart (∅ : Set (W U)) x) := by
  let e := squeezeIso (squeezeScale_pos O i)
  let R : W U → W U := markRelevel (inverseLevel O i)
  let d := a3ShellDepth O n m
  let D := d ∘ R
  have hS' : ∀ᶠ y in 𝓝 x.val, y ∈ T ↔ 0 ≤ D y := by
    filter_upwards [hT,(markBetweenCaps_open O i).mem_nhds hM] with y hy hm
    exact hy.trans ((mark_inverse_read O i hS hm).trans (a3ShellDepth_mem O hn _))
  have hd : ∀ᶠ y in 𝓝 x.val, ContMDiffAt nativeModel 𝓘(ℝ) ∞ D y := by
    filter_upwards [(markBetweenCaps_open O i).mem_nhds hM] with y hy
    exact (a3ShellDepth_smooth O n m).contMDiffAt.comp y
      (markRelevel_smoothAt (inverseLevel_smooth O i) (mark_inverse_inside O i hy))
  have hDx := hS'.self_of_nhds.1 x.property
  rcases hDx.eq_or_lt with hz | hp
  · have hR : Surjective (mfderiv nativeModel nativeModel R x.val) := by
      apply markRelevel_surjective_derivative (inverseLevel_smooth O i) (smoothSqueeze_smooth _)
        e.symm_apply_apply e.apply_symm_apply _ (mark_inverse_inside O i hM)
      change level U x.val ∈ Ioo (0:ℝ) 1
      refine ⟨by linarith [hM.1,squeezeScale_pos O i],by linarith [hM.2,squeezeScale_pos O i]⟩
    have hcut := a3ShellDepth_regular O hn (R x.val) hz.symm
    have hc : Surjective (mvfderiv nativeModel d (R x.val)) := by
      have he : ∃ v, mvfderiv nativeModel d (R x.val) v ≠ 0 := by
        by_contra! h
        apply hcut
        exact ContinuousLinearMap.ext h
      obtain ⟨v,hv⟩ := he
      intro t
      exact ⟨(t / mvfderiv nativeModel d (R x.val) v) • v,
        by rw [map_smul, smul_eq_mul,div_mul_cancel₀ _ hv]⟩
    apply mark_indoor_scalar_chart x hb D hd _ hS'
    change Surjective (mvfderiv nativeModel (d ∘ R) x.val)
    rw [mvfderiv_comp x.val ((a3ShellDepth_smooth O n m).mdifferentiableAt (by simp))
      ((markRelevel_smoothAt (inverseLevel_smooth O i)
        (mark_inverse_inside O i hM)).mdifferentiableAt (by simp))]
    exact hc.comp hR
  · have hpos : ∀ᶠ y in 𝓝 x.val, 0 < D y :=
      hd.self_of_nhds.continuousAt.eventually (lt_mem_nhds hp)
    apply e1a_uncut_chart x _ (notMem_empty _)
    apply mem_interior_iff_mem_nhds.2
    exact (hS'.and hpos).mono (fun _ h => h.1.2 h.2.le)

end Poincare4D.H2K
