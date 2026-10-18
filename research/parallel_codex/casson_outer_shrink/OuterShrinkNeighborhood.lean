import ActualOuterShrink

/-! Compactness selects a single positive normal factor for any genuine
open neighborhood of the original center circle. The ambient homeomorphism
then moves the ENTIRE original closed solid torus into that neighborhood. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace Poincare4D.CassonOuterShrink
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open Round7FiniteOuterDiskRead Round7PageChartFromCoordinates

theorem exists_scaled_outer_in_open (sign : Fin 1→Bool) (V : Set S3) (hV : IsOpen V)
    (hcircle : ∀z : sphere (0:Plane) 3,finiteOuter sign (z,GlobalPlumbingCore.normalZero)∈V) :
    ∃k : ℝ,∃hk : 0<k,∃hk1 : k≤1,
      ∀p : OuterTorus,finiteOuter sign (scaledOuterParameter hk hk1 p)∈V := by
  have hz : (univ : Set (sphere (0:Plane) 3)) ×ˢ
      ({GlobalPlumbingCore.normalZero} : Set (closedBall (0:Plane) normalRadius)) ⊆
      finiteOuter sign ⁻¹' V := by
    rintro ⟨z,w⟩ ⟨_,hw⟩
    rw [mem_singleton_iff] at hw
    change w=GlobalPlumbingCore.normalZero at hw
    subst w
    exact hcircle z
  obtain ⟨A,B,_,hB,hA,hzB,hAB⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (hV.preimage (finiteOuter sign).continuous) hz
  obtain ⟨ε,hε,hεB⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (hzB (mem_singleton _)))
  let k : ℝ := min 1 (ε/(2*normalRadius))
  have hk : 0<k := lt_min (by norm_num) (div_pos hε (by norm_num [normalRadius]))
  have hk1 : k≤1 := min_le_left _ _
  refine ⟨k,hk,hk1,?_⟩
  intro p
  apply hAB
  refine ⟨hA (mem_univ _),hεB ?_⟩
  rw [mem_ball]
  change dist (k • (p.2:Plane)) (0:Plane)<ε
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg hk.le]
  have hw := mem_closedBall_zero_iff.mp p.2.property
  have hkε : k*(2*normalRadius)≤ε :=
    (le_div_iff₀ (by norm_num [normalRadius])).mp (min_le_right _ _)
  have hkw := mul_le_mul_of_nonneg_left hw hk.le
  linarith

/-- This is a real supported ambient motion, not just containment of a
separately reparametrized smaller torus. Its center circle is fixed pointwise. -/
theorem exists_actual_outer_shrink_into_open (sign : Fin 1→Bool) (V : Set S3) (hV : IsOpen V)
    (hcircle : ∀z : sphere (0:Plane) 3,finiteOuter sign (z,GlobalPlumbingCore.normalZero)∈V) :
    ∃H : S3 ≃ₜ S3,
      H '' range (finiteOuter sign) ⊆ V ∧
      (∀z : sphere (0:Plane) 3,H (finiteOuter sign (z,GlobalPlumbingCore.normalZero))=
        finiteOuter sign (z,GlobalPlumbingCore.normalZero)) ∧
      (∀x∉interior (range (thickOuter sign)),H x=x) := by
  obtain ⟨k,hk,hk1,hsmall⟩ := exists_scaled_outer_in_open sign V hV hcircle
  obtain ⟨H,hH,hfix⟩ := exists_actual_outer_shrink sign hk hk1
  refine ⟨H,?_,?_,hfix⟩
  · rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
    rw [hH]
    exact hsmall p
  · intro z
    rw [hH]
    apply congrArg (finiteOuter sign)
    refine Prod.ext rfl (Subtype.ext ?_)
    change k • (0:Plane)=0
    exact smul_zero k

end Poincare4D.CassonOuterShrink
