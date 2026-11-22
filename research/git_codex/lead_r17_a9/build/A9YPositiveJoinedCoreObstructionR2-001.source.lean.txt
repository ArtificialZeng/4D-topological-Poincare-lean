import A9YHalfPlaneTaylor
import A9YPositiveJunctionSeamR2

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace Poincare4D.A9Y
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open A9X

/-- On any `SmoothStage unaryTower 2` satisfying `SeamRead S` and any compatible root atlas `C`,
cont5's fixed core map `joinedCore unaryPort` admits NO globally regular immersion in ANY
recharted source coordinates. -/
theorem positiveJoinedCore_no_recharted_immersion (S : SmoothStage unaryTower 2) (hS : SeamRead S)
    (C : OrientedCharts FourSpace (Handle unaryTower)) (hC : RootChartsCompatible S C)
    (I : ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines unaryTower 2) 1 C)
      (joinedCore unaryPort)) :
    I.source.regular ≠ univ := by
  intro hreg
  letI := S.charts
  letI := S.manifold
  let z₀ := positiveJunctionAttachingSource
  let r := FiniteKinkPorts.outerRadius (childCount unaryTower 1 unaryPort)
  have hr : 0 < r := FiniteKinkPorts.outerRadius_pos _
  obtain ⟨φ, q₀, hq₀_mem, hq₀_im0, hq₀_val, ⟨zpos, hzpos_lim, hzpos⟩, hflat_z, ⟨c, zseq, hc, hzseq_lim, hzseq⟩⟩ :=
    positiveJunction_seam_data S hS
  let sc := I.source.chart z₀
  let p₀ := sc z₀
  have hz₀_reg : z₀ ∈ I.source.regular := hreg.symm ▸ mem_univ z₀
  have hz₀_src : z₀ ∈ sc.source := I.source.mem_source z₀ hz₀_reg
  have hp₀_tgt : p₀ ∈ sc.target := sc.map_source hz₀_src
  obtain ⟨hN, hiN⟩ := stageCoreSheet_regular hC I z₀ hz₀_reg φ q₀ hq₀_mem hq₀_val
  let N : Plane → FourSpace := fun x => φ.symm (joinedCore unaryPort (sc.symm x)).val
  have hNp₀ : N p₀ = q₀ := by
    change φ.toOpenPartialHomeomorph.symm (joinedCore unaryPort (sc.symm (sc z₀))).val = q₀
    rw [sc.left_inv hz₀_src, ← hq₀_val]
    exact φ.toOpenPartialHomeomorph.left_inv hq₀_mem
  have hcont_sc : ContinuousAt sc z₀ := sc.continuousAt hz₀_src
  have hcont_symm : ContinuousAt sc.symm p₀ := sc.continuousAt_symm hp₀_tgt
  have hsymm_p₀ : sc.symm p₀ = z₀ := sc.left_inv hz₀_src
  have hpos_acc : ∃ seq : ℕ → Plane, Tendsto seq atTop (𝓝 p₀) ∧ ∀ n, 0 < (N (seq n)).1.im := by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hzpos_lim.eventually (sc.open_source.mem_nhds hz₀_src))
    refine ⟨fun n => sc (zpos (n + N₀)),
      hcont_sc.tendsto.comp (hzpos_lim.comp (tendsto_add_atTop_nat N₀)), fun n => ?_⟩
    obtain ⟨q, hq_src, hq_im, hq_val⟩ := hzpos (n + N₀)
    have hNk : N (sc (zpos (n + N₀))) = q := by
      change φ.toOpenPartialHomeomorph.symm
        (joinedCore unaryPort (sc.symm (sc (zpos (n + N₀))))).val = q
      rw [sc.left_inv (hN₀ (n + N₀) (Nat.le_add_left N₀ n)), ← hq_val]
      exact φ.toOpenPartialHomeomorph.left_inv hq_src
    rwa [hNk]
  have hflat : ∀ᶠ x in 𝓝 p₀, 0 < (N x).1.im → (N x).2 = 0 := by
    have hN_src : ∀ᶠ x in 𝓝 p₀, N x ∈ φ.source :=
      hN.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds (by change N p₀ ∈ φ.source; rw [hNp₀]; exact hq₀_mem))
    have hval_tgt : ∀ᶠ x in 𝓝 p₀,
        (joinedCore unaryPort (sc.symm x)).val ∈ φ.toOpenPartialHomeomorph.target := by
      have hc_val : ContinuousAt (fun x => (joinedCore unaryPort (sc.symm x)).val) p₀ :=
        (continuous_subtype_val.comp (joinedCore unaryPort).continuous).continuousAt.comp hcont_symm
      have hmem : (joinedCore unaryPort (sc.symm p₀)).val ∈ φ.toOpenPartialHomeomorph.target := by
        rw [hsymm_p₀, ← hq₀_val]; exact φ.toOpenPartialHomeomorph.map_source hq₀_mem
      exact hc_val.preimage_mem_nhds (φ.toOpenPartialHomeomorph.open_target.mem_nhds hmem)
    have hN_small : ∀ᶠ x in 𝓝 p₀, (N x).1.im < r / 2 := by
      have hc_im : ContinuousAt (fun x => (N x).1.im) p₀ :=
        (Complex.imCLM.continuous.comp (ContinuousLinearMap.fst ℝ ℂ ℂ).continuous).continuousAt.comp
          hN.continuousAt
      have hq₀_im : (N p₀).1.im < r / 2 := by
        rw [hNp₀, hq₀_im0]; linarith
      exact hc_im.eventually (Iio_mem_nhds hq₀_im)
    have hflat_x := hcont_symm.preimage_mem_nhds (by rw [hsymm_p₀]; exact hflat_z)
    filter_upwards [hN_src, hval_tgt, hN_small, hflat_x] with x hxN hxtgt hx_small hfx hxim
    exact hfx (N x) hxN (φ.toOpenPartialHomeomorph.right_inv hxtgt) hxim hx_small
  have hray : ∃ (c : ℝ) (seq : ℕ → Plane), 0 < c ∧ Tendsto seq atTop (𝓝 p₀) ∧
      ∀ n, seq n ≠ p₀ ∧ c * ‖(N (seq n)).1 - (N p₀).1‖ ^ 2 ≤ (N (seq n)).2.re := by
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hzseq_lim.eventually (sc.open_source.mem_nhds hz₀_src))
    refine ⟨c, fun n => sc (zseq (n + N₁)), hc,
      hcont_sc.tendsto.comp (hzseq_lim.comp (tendsto_add_atTop_nat N₁)), fun n => ?_⟩
    set k := n + N₁
    have hk_src : zseq k ∈ sc.source := hN₁ k (Nat.le_add_left N₁ n)
    obtain ⟨hne, q, hq_src, hq_val, hquad⟩ := hzseq k
    have hne' : sc (zseq k) ≠ p₀ := by
      intro heq
      have := congrArg sc.symm heq
      rw [sc.left_inv hk_src, hsymm_p₀] at this
      exact hne this
    have hNk : N (sc (zseq k)) = q := by
      change φ.toOpenPartialHomeomorph.symm (joinedCore unaryPort (sc.symm (sc (zseq k)))).val = q
      rw [sc.left_inv hk_src, ← hq_val]
      exact φ.toOpenPartialHomeomorph.left_inv hq_src
    rw [hNk, hNp₀]
    exact ⟨hne', hquad⟩
  exact c2_halfplane_ray_obstruction N p₀ hN hiN hpos_acc hflat hray

/-- Compiled refutation of the hypothesis of `positivePinnedGeometryR2OfRechartedCore`:
cont5's fixed `joinedCore unaryPort` admits NO globally regular immersion in `positivePinnedR2`
in ANY source coordinates. -/
theorem positivePinnedR2_joinedCore_immersion_empty :
    IsEmpty {I : JoinedCoreImmersions positivePinnedAtlasR2 // ∀ a, (I a).source.regular = univ} :=
  ⟨fun ⟨I, hI⟩ =>
    positiveJoinedCore_no_recharted_immersion positivePinnedR2.smoothStage positivePinnedR2_seamRead
      positivePinnedAtlasR2 positivePinnedAtlasR2_compatible (I unaryPort) (hI unaryPort)⟩

end Poincare4D.A9Y
