import Submission.P4D.Port436
import Submission.P4D.OAIBridge.LocalTowerDiskFilling

noncomputable section

/-! A uniform thin closed handle on an OAI filled disk, with inward-side
control and a whole annular band of agreement with the specified germ. -/
open Set Function Filter Topology Metric
open OAI.DifferentialTopology.Handles
noncomputable section
namespace OAIBridge

def closedNormalTube (ρ : ℝ) : Set complexTwoSpace :=
  closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ρ

def inwardNormalTube (ρ : ℝ) : Set complexTwoSpace :=
  ball (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ρ

/-- The thin normal radius is chosen after the filling. All normal fibers
over the open base disk stay inside the inward domain, and a closed annular
band (including the attaching region) retains the original parametrization. -/
theorem exists_inward_framed_tube
    {d : complexTwoSpace ≃ₜ complexTwoSpace} {g : FramedCircle}
    {U W : Set complexTwoSpace} (hu : IsOpen U) (hw : IsOpen W)
    (hc : MapsTo (diskMap d) ClosedD2 W)
    (hi : MapsTo (diskMap d) OpenD2 U) (hg : SameBoundaryGerm d g.chart)
    (hb : InwardBoundary g U) (ρmax : ℝ) (hmax : 0 < ρmax) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρmax ∧
      MapsTo d (closedNormalTube ρ) W ∧
      MapsTo d (inwardNormalTube ρ) U ∧
      ∀ p : complexTwoSpace, 1 - ρ ≤ ‖p.1‖ →
        ‖p.1‖ ≤ 1 + ρ → ‖p.2‖ ≤ ρ → d p = g.chart p := by
  have he : ∀ᶠ p in 𝓝ˢ attachingCircle,
      d p = g.chart p ∧ (d p ∈ U ↔ ‖p.1‖ < 1) := by
    apply eventually_nhdsSet_iff_forall.mpr
    intro p hp
    filter_upwards [hg.compactOpenNhds hp, hb p hp] with q heq hside
    exact ⟨heq, heq.symm ▸ hside⟩
  obtain ⟨A, hAo, hAc, hA⟩ := mem_nhdsSet_iff_exists.mp he
  let Q := d ⁻¹' W ∩ (d ⁻¹' U ∪ A)
  have hQo : IsOpen Q := (hw.preimage d.continuous).inter
    ((hu.preimage d.continuous).union hAo)
  have hQ : MapsTo (diskMap (Homeomorph.refl complexTwoSpace)) ClosedD2 Q := by
    intro z hz
    refine ⟨hc hz, ?_⟩
    by_cases h : ‖z‖ < 1
    · exact Or.inl (hi (mem_ball_zero_iff.mpr h))
    · exact Or.inr (hAc (attachingCircle_iff.mpr
        ⟨le_antisymm (mem_closedBall_zero_iff.mp hz) (le_of_not_gt h), rfl⟩))
  obtain ⟨δ, hδ, ht⟩ := exists_uniform_disk_tube (Homeomorph.refl complexTwoSpace) hQo hQ
  obtain ⟨a, ha, haband⟩ := CommonExterior.exists_thickening he
  let ρ := min (min (δ / 2) a) ρmax
  have hρ : 0 < ρ := lt_min (lt_min (half_pos hδ) ha) hmax
  have hρa : ρ ≤ a := (min_le_left _ _).trans (min_le_right _ _)
  have hρδ : ρ < δ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hsub : closedNormalTube ρ ⊆ Q := by
    intro p hp
    apply ht
    have h1 := mem_closedBall_zero_iff.mp hp.1
    have h2 := mem_closedBall_zero_iff.mp hp.2
    exact ⟨mem_ball_zero_iff.mpr (by linarith), mem_ball_zero_iff.mpr (h2.trans_lt hρδ)⟩
  refine ⟨ρ, hρ, min_le_right _ _, fun p hp => (hsub hp).1, ?_, ?_⟩
  · intro p hp
    have h1 : ‖p.1‖ < 1 := mem_ball_zero_iff.mp hp.1
    have hq := (hsub ⟨mem_closedBall_zero_iff.mpr h1.le, hp.2⟩).2
    exact hq.elim id (fun h => (hA h).2.mpr h1)
  · intro p hp hq hr
    apply (haband p ?_).1
    rw [CommonExterior.closedAnnularBlock_iff]
    exact ⟨by linarith, by linarith, hr.trans hρa⟩

end OAIBridge

#print axioms OAIBridge.exists_inward_framed_tube
