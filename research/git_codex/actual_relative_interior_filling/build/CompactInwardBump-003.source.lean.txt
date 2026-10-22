import HalfSpaceInwardCoordinates

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualRelativeInteriorFilling
open ManifoldRelativeImmersion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace HFour X] [IsManifold JFour ∞ X]

def pushAmount (b : C(ℂ,ℝ)) (hb : ∀ z, 0≤b z) (ε : ℝ) (hε : 0≤ε)
    (p : unitInterval × ℂ) : NNReal :=
  ⟨p.1.val*ε*b p.2, mul_nonneg (mul_nonneg p.1.property.1 hε) (hb _)⟩

theorem continuous_pushAmount (b : C(ℂ,ℝ)) (hb : ∀ z, 0≤b z)
    (ε : ℝ) (hε : 0≤ε) : Continuous (pushAmount b hb ε hε) := by
  apply Continuous.subtype_mk
  exact ((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
    (b.continuous.comp continuous_snd)

/-- An actual compact bump and a positive uniform inward margin in the
native halfspace chart. The entire time interval is controlled. -/
theorem exists_buffered_inward_bump
    (e : PartialDiffeomorph JFour JFour X HFour ∞) (f : ℂ→X)
    (K P : Set ℂ) (hf : Continuous f) (hK : IsCompact K) (hP : IsClosed P)
    (hKe : MapsTo f K e.source) (hKP : Disjoint K P) :
    ∃ (b : C(ℂ,ℝ)) (ε : ℝ) (hε : 0<ε) (hb : ∀ z, 0≤b z),
      IsCompact (tsupport b) ∧ tsupport b⊆f⁻¹'e.source ∩ Pᶜ ∧
      EqOn b 1 K ∧ (∀ z, b z≤1) ∧
      ∀ (t : unitInterval) z, z∈tsupport b →
        inward (e (f z)) (pushAmount b hb ε hε.le (t,z))∈e.target := by
  let U := f⁻¹'e.source ∩ Pᶜ
  have hU : IsOpen U := (e.open_source.preimage hf).inter hP.isOpen_compl
  have hKU : K⊆U := fun z hz=>⟨hKe hz,fun hp=>Set.disjoint_left.mp hKP hz hp⟩
  obtain ⟨V,hVo,hKV,hVU,hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨b,hbV,hbK,hb01⟩ :=
    exists_tsupport_one_of_isOpen_isClosed hVo hVc hK.isClosed hKV
  have hBc : IsCompact (tsupport b) :=
    hVc.of_isClosed_subset (isClosed_tsupport b) (hbV.trans subset_closure)
  have hBU : tsupport b⊆U := hbV.trans (subset_closure.trans hVU)
  have hBe : MapsTo f (tsupport b) e.source := fun z hz=>(hBU hz).1
  have hchart : ContinuousOn (fun z=>e (f z)) (tsupport b) :=
    e.contMDiffOn.continuousOn.comp hf.continuousOn hBe
  have hIc : IsCompact ((fun z=>e (f z)) '' tsupport b) := hBc.image_of_continuousOn hchart
  have hIt : (fun z=>e (f z)) '' tsupport b ⊆e.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact e.map_source (hBe hz)
  obtain ⟨ρ,hρ,hρt⟩ := hIc.exists_cthickening_subset_open e.open_target hIt
  let ε := ρ/2
  have hε : 0<ε := half_pos hρ
  let hb : ∀ z, 0≤b z := fun z=>(hb01 z).1
  refine ⟨b,ε,hε,hb,hBc,hBU,hbK,fun z=>(hb01 z).2,?_⟩
  intro t z hz
  apply hρt
  apply mem_cthickening_of_dist_le _ (e (f z)) ρ
    ((fun w=>e (f w)) '' tsupport b) ⟨z,hz,rfl⟩
  rw [inward_dist]
  change t.val*ε*b z≤ρ
  calc
    t.val*ε*b z ≤ 1*ε*1 := mul_le_mul (mul_le_mul_of_nonneg_right t.property.2 hε.le)
      (hb01 z).2 (hb z) (by positivity)
    _ ≤ ρ := by dsimp [ε]; linarith

end Poincare4D.ActualRelativeInteriorFilling
