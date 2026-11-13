import HTAMap
import HTAAdaptTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {X : Set (W U)} {N : NeatFrontier U X} {S : HandleSiteR2 X N .attach}
  {G : Set (W U)} (T : HAUnadaptedTube S G) (D : HTAAdaptFieldData T)
  (F : HTAFlow (htaNormalizedField T D.b))

theorem htaAdaptTime_unit_slice {e : ℝ} (he : 0 < e) (he80 : e ≤ 1 / 80)
    {x : Disk S.k} (hx : x ∈ attachArc S.placement S.k) {z : Disk (5 - S.k)}
    (hw : (x, z) ∈ modelRegion S.placement S.k) :
    htaAdaptTime T (T.tube (x, e • z)) = N.c - N.ρ (T.tube (x, e • z)) := by
  have hxs : x ∈ sphere (0 : Disk S.k) 1 := by rwa [← hta_attach_sphere (S := S)]
  have hxn : ‖x‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hxs
  have hr := hta_normalScale_region he (by linarith : e ≤ 1) hw
  have hzn : ‖e • z‖ ≤ 1 / 2 := by
    rw [hta_norm_smul he]
    exact (mul_le_mul_of_nonneg_left hw.2.2 he.le).trans (by linarith)
  have hcut : htaNormalCutoff (S := S) (e • z) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    nlinarith [norm_nonneg (e • z)]
  dsimp only [htaAdaptTime]
  rw [T.left_inv _ hr]
  dsimp only [Prod.fst, Prod.snd]
  rw [hcut, hxn, inv_one, one_smul, one_mul]

include T D F in
/-- Uniform staying and the exact flow level law complete the adaptation. -/
theorem hta_correctedTube : Nonempty (HTLocalTube S G) := by
  obtain ⟨A, hA, hKA, hrate⟩ := D.unit_rate T
  have hK : IsCompact (S.core '' attachArc S.placement S.k) := by
    apply IsCompact.image _ S.smooth.continuous
    rw [hta_attach_sphere (S := S)]
    exact isCompact_sphere _ _
  let f : W U × ℝ → W U := fun q => F.map q.1 q.2
  have hf : Continuous f := F.smooth.continuous.comp (continuous_snd.prodMk continuous_fst)
  obtain ⟨R, hR, hKR, _, a, ha, _, hstay⟩ := ha_stay
    (R0 := univ) (ε0 := 1) isOpen_univ hf.continuousOn (fun w => F.zero w)
    zero_lt_one hK (subset_univ _) hA hKA
  let Q : Set (W U) := htaDirectionDomain T ∩ htaAdaptTime T ⁻¹' Ioo (-a) a
  have hQ : IsOpen Q := (htaAdaptTime_smooth T).continuousOn.isOpen_inter_preimage
    (htaDirectionDomain_open T) isOpen_Ioo
  have hKQ : S.core '' attachArc S.placement S.k ⊆ Q := by
    rintro w ⟨x, hx, rfl⟩
    have hp := htaPositiveRegion_core T hx
    refine ⟨⟨hp.1, hta_positive_x_ne_zero T hp⟩, ?_⟩
    have hxn : ‖x‖ = 1 := by simpa [hta_attach_sphere, mem_sphere, dist_zero_right] using hx
    have hx0 : x ≠ 0 := by intro hz; simpa [hz] using hxn
    change htaAdaptTime T (S.core x) ∈ Ioo (-a) a
    rw [htaAdaptTime_core T (hta_attach_coreDom hx) hx0]
    exact ⟨neg_neg_of_pos ha, ha⟩
  obtain ⟨e, he, he80, hsmall⟩ := hta_shrink_normals T (hR.inter hQ)
    (fun w hw => ⟨hKR hw, hKQ hw⟩)
  have hadapt : ∀ x ∈ attachArc S.placement S.k, ∀ z : Disk (5 - S.k),
      (x, z) ∈ modelRegion S.placement S.k →
      htaAdaptHomeomorph T D F (T.tube (x, e • z)) ∈ frontier X := by
    intro x hx z hw
    have hs := hsmall x hx z hw
    let w := T.tube (x, e • z)
    have ht : htaAdaptTime T w ∈ Ioo (-a) a := hs.2.2
    have hlevel := ha_flow_affine (F.curve w) N.ρ (A := A) (ε := a) (r := 1)
      (fun y _ => N.smooth.mdifferentiableAt (by simp))
      (hstay w hs.1) hrate (htaAdaptTime T w) ht
    have htime : htaAdaptTime T w = N.c - N.ρ w := htaAdaptTime_unit_slice T he he80 hx hw
    rw [F.zero, one_mul, htime] at hlevel
    rw [neatLevelTarget_holds U X N]
    change N.ρ (F.map w (htaAdaptTime T w)) = N.c
    rw [htime]
    linarith
  exact ⟨hta_adaptTransport T (htaAdaptHomeomorph T D F)
    (htaAdaptHomeomorph_smooth T D F) (htaAdaptHomeomorph_inv_smooth T D F)
    (fun x hx => htaAdaptHomeomorph_core T D F hx)
    (fun s w hw => (F.strata w (htaAdaptTime T w) s).mpr hw)
    (fun w hw => (F.interior w (htaAdaptTime T w)).mpr hw)
    (fun w hw => F.in_set (D.field_support T) hw (htaAdaptTime T w))
    he (by linarith) hadapt⟩

/-- T4, with exactly the frozen target type. T1 is an explicit input. -/
theorem ha_adaptTubeTarget_holds : ha_adaptTubeTarget U := by
  intro hflow X N S G _ T
  obtain ⟨D⟩ := hta_adaptField_exists T
  obtain ⟨F⟩ := hta_flow_exists hflow (D.field_smooth T) (D.field_tangent T) (D.field_compact T)
  exact hta_correctedTube T D F

end Poincare4D.H1.Handle
