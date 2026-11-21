import A9XOrdinaryRank5
import A9XJoinMotion5
import A9XActualBendRegular4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius)
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

def portBlockRead {Q : LevelTree} (a : PortIndex Q 1) (j : Bool)
    (F : ℝ × ℝ → FourSpace) (p : ℝ × ℝ) : Stage Q 2 := open Classical in
  if h : F p ∈ ThreeStageSmoothAtlas.blockSrc (some (ordinaryPort a j)) then
    blockIn Q 2 1 one_le_two a.1
      (ThreeStageSmoothAtlas.blockMap (Q.sign 1 a.1) (some (ordinaryPort a j)) ⟨F p,h⟩).val
  else (actualExtendedCore Q a 0).val

theorem portBlockRead_regular {Q : LevelTree} (S : SmoothStage Q 2)
    (a : PortIndex Q 1) (j : Bool) (F : ℝ × ℝ → FourSpace) (p : ℝ × ℝ)
    (hp : F p ∈ ThreeStageSmoothAtlas.blockSrc (some (ordinaryPort a j)))
    (hF : ContDiffAt ℝ ∞ F p) (hr : Function.Injective (fderiv ℝ F p)) :
    letI := S.charts
    ContMDiffAt 𝓘(ℝ,ℝ × ℝ) (𝓡∂ 4) ∞ (portBlockRead a j F) p ∧
      Function.Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) (𝓡∂ 4) (portBlockRead a j F) p) := by
  letI := S.charts
  letI := S.manifold
  obtain ⟨φ,hsrc,hφ⟩ := S.block_charts 1 one_le_two a.1 (some (ordinaryPort a j))
  have hnear : ∀ᶠ z in 𝓝 p, F z ∈ ThreeStageSmoothAtlas.blockSrc (some (ordinaryPort a j)) :=
    hF.continuousAt.preimage_mem_nhds ((ThreeStageSmoothAtlas.isOpen_diskSource _).mem_nhds hp)
  have he : portBlockRead a j F =ᶠ[𝓝 p] φ ∘ F := by
    filter_upwards [hnear] with z hz
    rw [portBlockRead,dite_eq_left hz]
    exact (hφ _ hz).symm
  have hF' : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,FourSpace) ∞ F p :=
    contMDiffAt_iff_contDiffAt.mpr hF
  have hd : Function.Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,FourSpace) F p) := by
    rwa [mfderiv_eq_fderiv]
  have hφ' := φ.isLocalDiffeomorphAt 𝓘(ℝ,FourSpace) (𝓡∂ 4) ∞ (hsrc.symm ▸ hp)
  refine ⟨(hφ'.contMDiffAt.comp p hF').congr_of_eventuallyEq he,?_⟩
  rw [he.mfderiv_eq,mfderiv_comp p (hφ'.mdifferentiableAt (by simp)) (hF'.mdifferentiableAt (by simp))]
  exact (tangentSpaceCast (𝓡∂ 4) ((φ ∘ F) p) (portBlockRead a j F p)).injective.comp
    ((hφ'.isInvertible_mfderiv (by simp)).injective.comp hd)

theorem ordinaryMotion_normal_lt {Q : LevelTree} (a : PortIndex Q 1) (j : Bool)
    (m u : unitInterval) (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2)) (hu : u.val < 1) :
    ‖(ordinaryMotionPoint a j m u s).val.2‖ < normalRadius := by
  change ‖(u.val*normalRadius) • Complex.I‖ < normalRadius
  rw [norm_smul,Complex.norm_I,mul_one,Real.norm_of_nonneg
    (mul_nonneg u.property.1 (by norm_num [normalRadius]))]
  exact mul_lt_of_lt_one_left (by norm_num [normalRadius]) hu

theorem ordinaryTerminalStage_regular {Q : LevelTree} (S : SmoothStage Q 2)
    (a : PortIndex Q 1) (j : Bool) (u : unitInterval)
    (hu₀ : 0 < u.val) (hu₁ : u.val < 1) (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2)) :
    letI := S.charts
    let F := portBlockRead a j (ordinaryTerminalRaw (ordinaryPort a j) (Q.sign 1 a.1 a.2))
    ContMDiffAt 𝓘(ℝ,ℝ × ℝ) (𝓡∂ 4) ∞ F (u.val,s.val) ∧
      Function.Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) (𝓡∂ 4) F (u.val,s.val)) := by
  letI := S.charts
  have hF := ordinaryTerminalRaw_regular (ordinaryPort a j) (Q.sign 1 a.1 a.2) u hu₀ hu₁ s.val
    (ordinaryParameter_bound s)
  exact portBlockRead_regular S a j _ _ (closedPortMem_open (ordinaryMotionPoint a j 1 u s)
    (ordinaryMotion_normal_lt a j 1 u s hu₁)) hF.1 hF.2

theorem ordinaryTerminalStage_read {Q : LevelTree} (a : PortIndex Q 1) (j : Bool)
    (u : unitInterval) (hu₁ : u.val < 1) (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2)) :
    ordinaryJoinMotion a j (1,u,s) =
      portBlockRead a j (ordinaryTerminalRaw (ordinaryPort a j) (Q.sign 1 a.1 a.2)) (u.val,s.val) := by
  let p := ordinaryMotionPoint a j 1 u s
  have h := ordinaryMotion_normal_lt a j 1 u s hu₁
  have he : ordinaryTerminalRaw (ordinaryPort a j) (Q.sign 1 a.1 a.2) (u.val,s.val) ∈
      ThreeStageSmoothAtlas.blockSrc (some (ordinaryPort a j)) := closedPortMem_open p h
  change stageClosedPort a j p = _
  rw [stageClosedPort_strict a j p h,portBlockRead,dite_eq_left he]
  rfl

end Poincare4D.A9X
