import R11FH4FramingLeaf
import R11FMarkedFit

noncomputable section

namespace Poincare4D.R11F

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5Port H2R5PortBridge H3 H45
open FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {R : OriginalRealization U}
  {S₀ S₁ : Set (W U)} {Q : LevelTree} {ρ : ThreadingRequestR3 R S₀ S₁ Q}

theorem native_frame_reads_full_return_collar (c : ReturnedChartR3 ρ)
    (z : ThreadingContract.CompactHandle Q ρ.radius)
    (hz : ρ.targetFrame.framed.cut < ‖z.1.val‖) :
    (z.1.val,z.2.val) ∈ ρ.targetFrame.frameExtension.source ∧
      ρ.targetFrame.frameExtension (z.1.val,z.2.val) = c.returned.chart z := by
  let y : ThreadingContract.OpenCollar Q ρ.targetFrame.framed.cut :=
    ⟨ThreadingContract.compactInOpen Q ρ.radius ρ.radius_ok.2 z,hz⟩
  exact ⟨ρ.targetFrame.frame_source y,
    (ρ.targetFrame.frame_agree y).trans (returned_full_mark c z hz).symm⟩

/-- The native frame chart covers the entire initial shadow collar for a
uniform positive parameter width, on the given continuous attachment. -/
theorem native_frame_covers_initial_shadow (c : ReturnedChartR3 ρ)
    (d : CoreShadowInput S₁ (rootR Q)) (sameCore : d.core = returnedCore c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (s t : unitInterval), s.val < ε →
      d.shadow (s,t) ∈ ρ.targetFrame.frameExtension.target := by
  have hseam (t : unitInterval) : d.shadow (0,t) ∈ ρ.targetFrame.frameExtension.target := by
    let z : ThreadingContract.CompactHandle Q ρ.radius :=
      (d.root.innerPoint t,zeroNormal ρ.radius ρ.radius_ok.1.le)
    have hz : ρ.targetFrame.framed.cut < ‖z.1.val‖ := by
      change ρ.targetFrame.framed.cut < ‖d.root.root t‖
      rw [d.root.norm_root]
      exact ρ.targetFrame.framed.cut_lt
    have h := native_frame_reads_full_return_collar c z hz
    rw [d.attached t,sameCore]
    exact h.2 ▸ ρ.targetFrame.frameExtension.map_source h.1
  let bad : Set (unitInterval × unitInterval) :=
    d.shadow ⁻¹' (ρ.targetFrame.frameExtension.target)ᶜ
  have hbad : IsClosed bad :=
    ρ.targetFrame.frameExtension.open_target.isClosed_compl.preimage d.shadow.continuous
  let badTime := Prod.fst '' bad
  have hclosed : IsClosed badTime := (hbad.isCompact.image continuous_fst).isClosed
  have hz : (0 : unitInterval) ∈ badTimeᶜ := by
    rintro ⟨⟨s,t⟩,hs,hs0⟩
    change s = 0 at hs0
    subst s
    exact hs (hseam t)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds hz)
  refine ⟨ε,hε,?_⟩
  intro s t hs
  by_contra h
  have hdist : s ∈ ball (0 : unitInterval) ε := by
    rw [Metric.mem_ball]
    change |s.val - 0| < ε
    simpa [abs_of_nonneg s.property.1] using hs
  exact (hball hdist : s ∉ badTime) ⟨(s,t),h,rfl⟩

variable {O : H1.H1Output R} {B : BlueprintR21 O} {F : FlowExportR3 B}

theorem native_B_tower_does_not_cover_glued_disk (Pk : PackageR3 B F)
    (i : ℕ) (j : Fin (Pk.T.Bconstructed (i+1)).count)
    (c : ReturnedChartR3 (Pk.d.base.minusRequest i j)) :
    ¬ range (bCoreShadowOfReturn Pk i j c).glue ⊆
      range (Pk.d.base.minusRequest i j).targetFrame.framed.tower.e := by
  let d := bCoreShadowOfReturn Pk i j c
  let s : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  intro h
  have hmem := h (mem_range_self (annulusInDisk (d.root.annulusMap (s,0))))
  change d.glue (annulusInDisk (d.root.annulusMap (s,0))) ∈ _ at hmem
  rw [d.glue_shadow,Pk.d.base.minus_target i j] at hmem
  exact Pk.d.base.minus_attachment i j |>.shadow_off_towers s 0 (by norm_num [s]) j hmem

theorem native_X_tower_does_not_cover_glued_disk (Pk : PackageR3 B F)
    (i : ℕ) (j : Fin (Pk.X.XT i).count)
    (c : ReturnedChartR3 (Pk.J.Xrequest i j)) :
    ¬ range (xCoreShadowOfReturn Pk i j c).glue ⊆
      range (Pk.J.Xrequest i j).targetFrame.framed.tower.e := by
  let d := xCoreShadowOfReturn Pk i j c
  let s : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  intro h
  have hmem := h (mem_range_self (annulusInDisk (d.root.annulusMap (s,0))))
  change d.glue (annulusInDisk (d.root.annulusMap (s,0))) ∈
    range (Pk.X.targetFrame i j).framed.tower.e at hmem
  rw [d.glue_shadow,Pk.X.target_tower i j] at hmem
  exact Pk.d.base.Xshadow_off_towers i j s 0 (by norm_num [s]) j hmem

end Poincare4D.R11F
