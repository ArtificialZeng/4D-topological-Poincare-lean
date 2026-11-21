import A9XBendRank4
import A9XLeftProperTrack4
import A9XStageWindow

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

def strictRawCoreRead {Q : LevelTree} (a : PortIndex Q 1) (F : ℝ × ℝ → FourSpace)
    (p : ℝ × ℝ) : Stage Q 2 := open Classical in
  if h : unscaleGenerator (F p) ∈ strictStrip then
    strictStageRead a ⟨unscaleGenerator (F p),h⟩
  else (actualExtendedCore Q a 0).val

/-- The strict right-port coordinates preserve smoothness and injectivity
of the two-dimensional differential for a native raw sheet. -/
theorem strictRawCoreRead_regular {Q : LevelTree} (S : SmoothStage Q 2)
    (a : PortIndex Q 1) (F : ℝ × ℝ → FourSpace) (p : ℝ × ℝ)
    (hp : unscaleGenerator (F p) ∈ strictStrip) (hF : ContDiffAt ℝ ∞ F p)
    (hr : Function.Injective (fderiv ℝ F p)) :
    letI := S.charts
    ContMDiffAt 𝓘(ℝ,ℝ × ℝ) (𝓡∂ 4) ∞ (strictRawCoreRead a F) p ∧
      Function.Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) (𝓡∂ 4) (strictRawCoreRead a F) p) := by
  letI := S.charts
  letI := S.manifold
  let A := ThreeStageSmoothAtlas.portMap (Q.sign 1 a.1) (rightPort a)
  let g := fun z => A (F z) + (FiniteKinkPorts.center (rightPort a),0)
  obtain ⟨φ,hsrc,hφ⟩ := S.block_charts 1 one_le_two a.1 (some (rightPort a))
  have he (z : ℝ × ℝ) : g z = nativeStageCoord a (unscaleGenerator (F z)) := by
    dsimp [g,A,nativeStageCoord,nativeStageLinear]
    rw [stripScaling_unscaleGenerator]
  have hm (z : ℝ × ℝ) (hz : unscaleGenerator (F z) ∈ strictStrip) : g z ∈ φ.source := by
    rw [hsrc,he]
    exact nativeStageCoord_mem a ⟨_,hz⟩
  have hc : Continuous (unscaleGenerator : FourSpace → FourSpace) := by
    change Continuous (fun v : FourSpace => ((8 : ℝ) • v.1,(16/3 : ℝ) • v.2))
    fun_prop
  have hnear : ∀ᶠ z in 𝓝 p, unscaleGenerator (F z) ∈ strictStrip :=
    (hc.continuousAt.comp hF.continuousAt).preimage_mem_nhds (strictStrip_open.mem_nhds hp)
  have heq : strictRawCoreRead a F =ᶠ[𝓝 p] φ ∘ g := by
    filter_upwards [hnear] with z hz
    rw [strictRawCoreRead,dite_eq_left hz,strictStageRead_blockChart]
    change _ = φ (g z)
    rw [he z]
    exact (hφ _ (nativeStageCoord_mem a ⟨unscaleGenerator (F z),hz⟩)).symm
  have hg : ContDiffAt ℝ ∞ g p :=
    (A.contDiff.contDiffAt.comp p hF).add contDiffAt_const
  have hd : Function.Injective (fderiv ℝ g p) := by
    have hA : Function.Involutive A :=
      ThreeStageSmoothAtlas.portMap_portMap (Q.sign 1 a.1) (rightPort a)
    have hD : HasFDerivAt g (A.comp (fderiv ℝ F p)) p :=
      (A.hasFDerivAt.comp p (hF.differentiableAt (by simp)).hasFDerivAt).add_const _
    rw [hD.fderiv]
    exact hA.injective.comp hr
  have hg' : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,FourSpace) ∞ g p :=
    contMDiffAt_iff_contDiffAt.mpr hg
  have hin : Function.Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,FourSpace) g p) := by
    rwa [mfderiv_eq_fderiv]
  have hf := φ.isLocalDiffeomorphAt 𝓘(ℝ,FourSpace) (𝓡∂ 4) ∞ (hm p hp)
  refine ⟨(hf.contMDiffAt.comp p hg').congr_of_eventuallyEq heq,?_⟩
  rw [heq.mfderiv_eq, mfderiv_comp p (hf.mdifferentiableAt (by simp)) (hg'.mdifferentiableAt (by simp))]
  exact (tangentSpaceCast (𝓡∂ 4) ((φ ∘ g) p) (strictRawCoreRead a F p)).injective.comp
    ((hf.isInvertible_mfderiv (by simp)).injective.comp hin)

abbrev leftTerminalRaw (p : ℝ × ℝ) : FourSpace := leftBendRaw 1 p.1 p.2

theorem leftBend_stage_regular {Q : LevelTree} (S : SmoothStage Q 2) (a : PortIndex Q 1)
    (u : unitInterval) (hu₀ : 0 < u.val) (hu₁ : u.val < 1) (s : ℝ)
    (hs : |s| ≤ bendWidth u.val) :
    letI := S.charts
    ContMDiffAt 𝓘(ℝ,ℝ × ℝ) (𝓡∂ 4) ∞ (strictRawCoreRead a leftTerminalRaw) (u.val,s) ∧
      Function.Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) (𝓡∂ 4) (strictRawCoreRead a leftTerminalRaw) (u.val,s)) :=
  strictRawCoreRead_regular S a leftTerminalRaw _ (leftBendRaw_strict 1 u hu₀ hu₁ hs)
    (leftBend_terminal_regular u hu₀ hu₁ s).1 (leftBend_terminal_regular u hu₀ hu₁ s).2

/-- The rounded strict sheet is the terminal read of the actual proper
track on the original cylinder marks and cylinder times. -/
theorem leftBend_stage_read {Q : LevelTree} (a : PortIndex Q 1)
    (hb : Q.sign 1 a.1 a.2 = true) (u : unitInterval) (hu₀ : 0 < u.val) (hu₁ : u.val < 1)
    (s : LeftBendParameter) (hs : |s.val| ≤ bendWidth u.val) :
    ∃ z : Plane, (negativeLeftRoundedCore a hb z).val =
      strictRawCoreRead a leftTerminalRaw (u.val,s.val) := by
  let hr := FiniteKinkPorts.outerRadius_pos (childCount Q 1 a)
  obtain ⟨z,hz⟩ := coreExteriorCoordinates_surj hr (leftBendMark a s,u) hu₀
  refine ⟨z.val,?_⟩
  change (negativeLeftCoreTrack a hb (1,z.val)).val = _
  rw [negativeLeftCoreTrack_cylinder,hz,leftBendCylinderTrack_local]
  have hp : unscaleGenerator (leftTerminalRaw (u.val,s.val)) ∈ strictStrip :=
    leftBendRaw_strict 1 u hu₀ hu₁ hs
  rw [strictRawCoreRead,dite_eq_left hp]
  exact rawCoreStage_strict a _ hp

end Poincare4D.A9X
