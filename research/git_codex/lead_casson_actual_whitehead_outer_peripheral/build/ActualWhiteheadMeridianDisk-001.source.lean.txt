import ActualWhiteheadCoreEssential

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualDesignDatum
open Set Metric Real Topology
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

abbrev ParentDisk := closedBall (0 : ℂ) 2

/-- The phase graph touches the original boundary at the full normal circle. -/
def phaseGraphDisk (φ : C(ParentDisk, Real.Angle)) : ParentDisk → Parameters :=
  fun z => (φ z,z)

/-- Twist in the parent, leaving the actual normal parameter fixed. -/
def phaseGraphShear (φ : C(ParentDisk, Real.Angle)) : Parameters ≃ₜ Parameters where
  toFun p := (p.1 + φ p.2,p.2)
  invFun p := (p.1 - φ p.2,p.2)
  left_inv p := Prod.ext (add_sub_cancel_right p.1 (φ p.2)) rfl
  right_inv p := Prod.ext (sub_add_cancel p.1 (φ p.2)) rfl
  continuous_toFun := (continuous_fst.add (φ.continuous.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub (φ.continuous.comp continuous_snd)).prodMk continuous_snd

private def phaseSlitChart : OpenPartialHomeomorph ℝ Real.Angle :=
  AddCircle.openPartialHomeomorphCoe (2 * π) 0

private abbrev SlitParent := phaseSlitChart.source × ParentDisk

private theorem slitParentRange (φ : C(ParentDisk, Real.Angle)) (p : Parameters) :
    p ∈ range (fun z : SlitParent => (phaseGraphShear φ) ((phaseSlitChart z.1.val),z.2)) ↔
      p ∉ range (phaseGraphDisk φ) := by
  constructor
  · rintro ⟨z,rfl⟩ ⟨v,hv⟩
    have he : v = z.2 := congrArg Prod.snd hv
    have ht : phaseSlitChart z.1.val ∈ phaseSlitChart.target := phaseSlitChart.map_source z.1.property
    have hn : phaseSlitChart z.1.val ≠ 0 := fun hz => ht (Set.mem_singleton_iff.mpr hz)
    have h := congrArg Prod.fst hv
    change φ v = phaseSlitChart z.1.val + φ z.2 at h
    rw [he] at h
    exact hn (add_right_cancel (by simpa only [zero_add] using h.symm))
  · intro hp
    have hn : p.1 - φ p.2 ≠ 0 := by
      intro h
      exact hp ⟨p.2,Prod.ext (sub_eq_zero.mp h).symm rfl⟩
    have ht : p.1 - φ p.2 ∈ phaseSlitChart.target := fun h => hn (Set.mem_singleton_iff.mp h)
    let a : phaseSlitChart.target := ⟨p.1 - φ p.2,ht⟩
    let x := phaseSlitChart.toHomeomorphSourceTarget.symm a
    refine ⟨(x,p.2), Prod.ext ?_ rfl⟩
    change phaseSlitChart x.val + φ p.2 = p.1
    have he : phaseSlitChart x.val = p.1 - φ p.2 := phaseSlitChart.right_inv ht
    rw [he,sub_add_cancel]

/-- No phase-graph meridional disk can miss the original signed core,
even after a homeomorphism of the original parent solid torus. -/
theorem signedCore_intersects_homeomorphic_phaseGraphDisk (b : Bool)
    (φ : C(ParentDisk, Real.Angle)) (F : Parameters ≃ₜ Parameters) :
    ∃ u : Real.Angle, ∃ z : ParentDisk, signedTubeParam₀ b (zeroTubeParam u) = F (phaseGraphDisk φ z) := by
  by_contra h
  have hu : ∀ u : Real.Angle, F.symm (signedTubeParam₀ b (zeroTubeParam u)) ∉ range (phaseGraphDisk φ) := by
    intro u hu
    obtain ⟨z,hz⟩ := hu
    exact h ⟨u,z,by rw [hz,F.apply_symm_apply]⟩
  have ht : Convex ℝ phaseSlitChart.source := convex_Ioo _ _
  have hd : Convex ℝ ParentDisk := convex_closedBall _ _
  let : ContractibleSpace phaseSlitChart.source := ht.contractibleSpace
    ⟨π,by change 0 < π ∧ π < 0 + 2 * π; constructor <;> linarith [Real.pi_pos]⟩
  let : ContractibleSpace ParentDisk := hd.contractibleSpace ⟨0,mem_closedBall_self (by norm_num)⟩
  let : LocallyPathConnectedSpace phaseSlitChart.source := ht.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace ParentDisk := hd.locallyPathConnectedSpace
  let e := (phaseSlitChart.toHomeomorphSourceTarget.prodCongr (Homeomorph.refl ParentDisk))
  let r : phaseSlitChart.target × ParentDisk → Parameters := fun z => (z.1.val,z.2)
  have hr : IsEmbedding r := IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  let j : C(SlitParent,Parameters) :=
    ⟨fun x => F (phaseGraphShear φ (r (e x))), F.continuous.comp
      ((phaseGraphShear φ).continuous.comp (hr.continuous.comp e.continuous))⟩
  have hj : IsEmbedding j := F.isEmbedding.comp ((phaseGraphShear φ).isEmbedding.comp
    (hr.comp e.isEmbedding))
  apply signedCore_not_in_simplyConnected_region b j hj
  intro u
  obtain ⟨x,hx⟩ := (slitParentRange φ _).2 (hu u)
  exact ⟨x, (congrArg F hx).trans (F.apply_symm_apply _)⟩

end Poincare4D.ActualDesignDatum
