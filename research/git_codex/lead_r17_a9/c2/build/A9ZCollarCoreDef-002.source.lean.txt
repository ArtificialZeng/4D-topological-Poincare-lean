import A9ZConeMath
import A9ZLocalArcRank
import A9YSeamCoreHelpers
import SeamFormula

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open Set Metric Topology Filter
open scoped ContDiff Manifold

namespace Poincare4D.A9Y
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open SmoothStageLead (SeamIndex)
open ThreeStageSmoothAtlas (expI jSide jTau jOutT jShift jWC jLocal jOut jPolar jPolarC
  jDisk jPolarOK jPar jParC jSrc JBox2 cReg diskSource cdisk cdisk_out cdisk_le
  jPolarC_OK jPolarC_rho_lt jPolarC_rho_zero jPolarC_of_neg jWC_out jWC_loc
  exists_box2 seamRadius_lt gamma_mem_corridor arcParam_mem)
open A9X

/-! ### Per-port parameters extracted from `SeamRead S` and `exists_box2` -/

abbrev portSeamIdx {Q : LevelTree} (a : PortIndex Q 1) : SeamIndex Q 2 :=
  ⟨1, by decide, (Q.children 1).symm a⟩

structure CollarPortParams {Q : LevelTree} (S : SmoothStage Q 2) (a : PortIndex Q 1) where
  hSeam : SeamRead S
  η_boxF : ℝ
  η_boxT : ℝ
  hηF_pos : 0 < η_boxF
  hηT_pos : 0 < η_boxT
  hboxF : JBox2 (Q.sign 1 a.1 a.2) false (ExplicitFiniteGeneratorTubes.radius (Q.sign 1 a.1) a.2) η_boxF
  hboxT : JBox2 (Q.sign 1 a.1 a.2) true (ExplicitFiniteGeneratorTubes.radius (Q.sign 1 a.1) a.2) η_boxT

/-- Canonical choice of per-port parameters from `SeamRead S`. -/
def collarPortParams {Q : LevelTree} (S : SmoothStage Q 2) (hSeam : SeamRead S)
    (a : PortIndex Q 1) : CollarPortParams S a :=
  let hF := exists_box2 (Q.sign 1 a.1 a.2) false (seamRadius_lt _ (Q.sign 1 a.1) a.2)
  let hT := exists_box2 (Q.sign 1 a.1 a.2) true (seamRadius_lt _ (Q.sign 1 a.1) a.2)
  ⟨hSeam, hF.choose, hT.choose, hF.choose_spec.1, hT.choose_spec.1, hF.choose_spec.2, hT.choose_spec.2⟩

namespace CollarPortParams
variable {Q : LevelTree} {S : SmoothStage Q 2} {a : PortIndex Q 1}

abbrev r (_P : CollarPortParams S a) : ℝ := outerRadius (childCount Q 1 a)
abbrev b (_P : CollarPortParams S a) : Bool := Q.sign 1 a.1 a.2
abbrev δ (_P : CollarPortParams S a) : ℝ := ExplicitFiniteGeneratorTubes.radius (Q.sign 1 a.1) a.2
abbrev seamIdx (_P : CollarPortParams S a) : SeamIndex Q 2 := portSeamIdx a

def ε_seam (P : CollarPortParams S a) : ℝ := (P.hSeam (portSeamIdx a)).choose
def η_seam (P : CollarPortParams S a) : ℝ := (P.hSeam (portSeamIdx a)).choose_spec.choose
def Γ (P : CollarPortParams S a) : FourSpace → Stage Q 2 :=
  (P.hSeam (portSeamIdx a)).choose_spec.choose_spec.choose

theorem hε_pos (P : CollarPortParams S a) : 0 < P.ε_seam :=
  (P.hSeam (portSeamIdx a)).choose_spec.choose_spec.choose_spec.1
theorem hε_lt (P : CollarPortParams S a) : P.ε_seam < (portSeamIdx a).delta :=
  (P.hSeam (portSeamIdx a)).choose_spec.choose_spec.choose_spec.2.1
theorem hη_pos (P : CollarPortParams S a) : 0 < P.η_seam :=
  (P.hSeam (portSeamIdx a)).choose_spec.choose_spec.choose_spec.2.2.1
theorem hη_le (P : CollarPortParams S a) : P.η_seam ≤ 1 / 32 :=
  (P.hSeam (portSeamIdx a)).choose_spec.choose_spec.choose_spec.2.2.2.1
theorem hΓ_per (P : CollarPortParams S a) :
    ∀ q : FourSpace, |q.1.im| < P.ε_seam → ‖q.2‖ < (portSeamIdx a).delta → P.Γ (q.1 + 1, q.2) = P.Γ q :=
  (P.hSeam (portSeamIdx a)).choose_spec.choose_spec.choose_spec.2.2.2.2.1
theorem hΓ_chart (P : CollarPortParams S a) :
    letI := S.charts
    ∀ τ : ℝ, ∃ φ : PartialDiffeomorph 𝓘(ℝ, FourSpace) (𝓡∂ 4) FourSpace (Stage Q 2) ∞,
      φ.source = crossingDomain (portSeamIdx a).delta P.ε_seam τ ∧ ∀ q ∈ φ.source, φ q = P.Γ q :=
  (P.hSeam (portSeamIdx a)).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
def hΓ_seam (P : CollarPortParams S a) :=
  (P.hSeam (portSeamIdx a)).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
def hΓ_child (P : CollarPortParams S a) :=
  (P.hSeam (portSeamIdx a)).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1
def hΓ_out (P : CollarPortParams S a) :=
  (P.hSeam (portSeamIdx a)).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.1
def hΓ_loc (P : CollarPortParams S a) :=
  (P.hSeam (portSeamIdx a)).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.1
def hΓ_cone (P : CollarPortParams S a) :=
  (P.hSeam (portSeamIdx a)).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2

def η_cone (P : CollarPortParams S a) : ℝ := min P.η_seam (min P.η_boxF (min P.η_boxT (1 / 256)))
def D₀ (P : CollarPortParams S a) : ℝ := min (P.ε_seam / 4) (min (P.η_cone / 32) (min (P.r / 64) (1 / 4096)))

theorem r_pos (P : CollarPortParams S a) : 0 < P.r := FiniteKinkPorts.outerRadius_pos _
theorem δ_pos (P : CollarPortParams S a) : 0 < P.δ := ExplicitFiniteGeneratorTubes.radius_pos _ _
theorem δ_lt (P : CollarPortParams S a) : P.δ < 1 / 16 := seamRadius_lt _ _ _

variable (P : CollarPortParams S a)

theorem η_cone_pos : 0 < P.η_cone := lt_min P.hη_pos (lt_min P.hηF_pos (lt_min P.hηT_pos (by norm_num)))
theorem η_cone_le_seam : P.η_cone ≤ P.η_seam := min_le_left _ _
theorem η_cone_le_boxF : P.η_cone ≤ P.η_boxF := (min_le_right _ _).trans (min_le_left _ _)
theorem η_cone_le_boxT : P.η_cone ≤ P.η_boxT := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
theorem η_cone_le : P.η_cone ≤ 1 / 256 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

theorem D₀_pos : 0 < P.D₀ :=
  lt_min (by linarith [P.hε_pos]) (lt_min (by linarith [P.η_cone_pos]) (lt_min (by linarith [P.r_pos]) (by norm_num)))
theorem D₀_le_eps : 2 * P.D₀ ≤ P.ε_seam / 2 := by
  have : P.D₀ ≤ P.ε_seam / 4 := min_le_left _ _; linarith
theorem D₀_le_cone : 2 * P.D₀ ≤ P.η_cone / 16 := by
  have : P.D₀ ≤ P.η_cone / 32 := (min_le_right _ _).trans (min_le_left _ _); linarith
theorem D₀_le_r : P.D₀ ≤ P.r / 32 := by
  have : P.D₀ ≤ P.r / 64 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith [P.r_pos]
theorem D₀_le_small : 2 * P.D₀ ≤ 1 / 2048 := by
  have : P.D₀ ≤ 1 / 4096 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
theorem D₀_lt_norm : 2 * P.D₀ < normalRadius := by have := P.D₀_le_small; norm_num [normalRadius]; linarith
theorem D₀_le_64 : 2 * P.D₀ ≤ 1 / 64 := by linarith [P.D₀_le_small]

theorem hbox (j : Bool) : JBox2 P.b j P.δ (if j then P.η_boxT else P.η_boxF) := by
  cases j; exact P.hboxF; exact P.hboxT
theorem η_cone_le_box (j : Bool) : P.η_cone ≤ if j then P.η_boxT else P.η_boxF := by
  cases j; exact P.η_cone_le_boxF; exact P.η_cone_le_boxT

theorem seam_parent : P.seamIdx.parent = a.1 := by
  change ((Q.children 1) ((Q.children 1).symm a)).1 = a.1; rw [(Q.children 1).apply_symm_apply]
theorem seam_port : HEq P.seamIdx.port a.2 := by
  have h : Q.children 1 ((Q.children 1).symm a) = a := (Q.children 1).apply_symm_apply a
  exact (Sigma.ext_iff.mp h).2

def dParam (lam u : ℝ) : ℝ := lam * collarDepthProf P.r P.D₀ u
def sParam (lam u : ℝ) : ℝ := (1 - lam) * u + lam * collarScaleProf P.r P.D₀ u
def s1Param (lam u τ : ℝ) : ℝ := (1 - chi1 τ) * P.sParam lam u + chi1 τ
def s2Param (lam u τ : ℝ) : ℝ := (1 - chi2 τ) * P.sParam lam u + chi2 τ

theorem dParam_bounds {lam u : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hu1 : u ≤ 1) :
    0 ≤ P.dParam lam u ∧ P.dParam lam u ≤ 2 * P.D₀ := by
  obtain ⟨hd0, hd1⟩ := collarDepthProf_bounds P.r_pos P.D₀_pos P.D₀_le_r hu1
  unfold dParam; exact ⟨mul_nonneg hl0 hd0, (mul_le_of_le_one_left hd0 hl1).trans hd1⟩

theorem sParam_bounds {lam u : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ P.sParam lam u ∧ P.sParam lam u ≤ 1 := by
  obtain ⟨hs0, hs1⟩ := collarScaleProf_bounds P.r_pos P.D₀_pos P.D₀_le_r hu0 hu1
  unfold sParam; exact ⟨by nlinarith, by nlinarith⟩

theorem sParam_pos {lam u : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    0 < P.sParam lam u := by
  have hs := collarScaleProf_pos P.r_pos P.D₀_pos P.D₀_le_r hu0 hu1
  unfold sParam
  rcases hl0.eq_or_lt with rfl | hpos
  · linarith
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hu0.le) (mul_pos hpos hs)

theorem sParam_zero {lam : ℝ} : P.sParam lam 0 = 0 := by
  unfold sParam; rw [collarScaleProf_zero P.r_pos P.D₀_pos P.D₀_le_r]; ring
theorem sParam_one {lam : ℝ} : P.sParam lam 1 = 1 := by
  obtain ⟨_, _, h31, _⟩ := profU_bounds P.r_pos P.D₀_pos P.D₀_le_r
  unfold sParam; rw [collarScaleProf_eq_one P.r_pos P.D₀_pos P.D₀_le_r h31.le]; ring
theorem dParam_one {lam : ℝ} : P.dParam lam 1 = 0 := by
  unfold dParam; rw [collarDepthProf_one, mul_zero]

/-! ### The three overlapping block-level pieces -/

/-- Outside-arc point in the depth-1 parent block for `τ ∈ [1/2, 1]`. -/
def outsidePoint (lam u τ : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hτ : τ ∈ Icc (1 / 2 : ℝ) 1) : FiniteKinkPorts.Outside (Q.kinkCount 1 a.1) :=
  let t : unitInterval := ⟨2 - 2 * τ, arcParam_mem hτ⟩
  let base := (BoundaryPeriodicFamily.outsidePoint P.b t BoundaryPeriodicFamily.zeroTransverse).1
  have hcorr : (base : ℂ) ∈ TwoKinkGeneratorTubes.corridor :=
    gamma_mem_corridor t.2 (by simp [BoundaryPeriodicFamily.zeroTransverse])
  have hrad : P.sParam lam u * (normalRadius - P.dParam lam u) ≤ normalRadius := by
    obtain ⟨hs0, hs1⟩ := P.sParam_bounds hl0 hl1 hu0 hu1
    obtain ⟨hd0, hd1⟩ := P.dParam_bounds hl0 hl1 hu1
    have hND : 0 ≤ normalRadius - P.dParam lam u := by linarith [P.D₀_lt_norm]
    exact (mul_le_of_le_one_left hND hs1).trans (by linarith)
  have hrad0 : 0 ≤ P.sParam lam u * (normalRadius - P.dParam lam u) := by
    obtain ⟨hs0, _⟩ := P.sParam_bounds hl0 hl1 hu0 hu1
    obtain ⟨_, hd1⟩ := P.dParam_bounds hl0 hl1 hu1
    exact mul_nonneg hs0 (by linarith [P.D₀_lt_norm])
  let normPt : closedBall (0 : ℂ) normalRadius :=
    ⟨(P.sParam lam u * (normalRadius - P.dParam lam u)) •
        expI (BoundaryPeriodicFamily.normalAngle P.b (2 - 2 * τ) 0 0), by
      rw [mem_closedBall_zero_iff, norm_smul, ThreeStageSmoothAtlas.norm_expI, mul_one,
        Real.norm_of_nonneg hrad0]; exact hrad⟩
  FiniteKinkGeneratorTubes.translatedOutside a.2 (⟨base, hcorr⟩, normPt)

def outsidePiece (lam u τ : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hτ : τ ∈ Icc (1 / 2 : ℝ) 1) : Stage Q 2 :=
  blockIn Q 2 1 one_le_two a.1
    (FiniteKinkPlumbing.outsideInclusion (Q.sign 1 a.1) (P.outsidePoint lam u τ hl0 hl1 hu0 hu1 hτ))

theorem jSrc_mem_of_cone (j : Bool) {lam u τ : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hu1 : u ≤ 1)
    (hτ : |τ - jTau j| < P.η_cone) :
    ((⟨τ, -P.dParam lam u⟩, 0) : ℂ × ℂ) ∈ jSrc P.δ (if j then P.η_boxT else P.η_boxF) j := by
  obtain ⟨hd0, hd1⟩ := P.dParam_bounds hl0 hl1 hu1
  refine ⟨hτ.trans_le (P.η_cone_le_box j), ?_, by simpa using P.δ_pos⟩
  simp only [abs_neg, abs_of_nonneg hd0]
  exact lt_of_le_of_lt (hd1.trans P.D₀_le_cone) (by linarith [P.η_cone_pos, P.η_cone_le_box j])

theorem cone_cReg_mem (j : Bool) {lam u τ : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hτ : |τ - jTau j| < P.η_cone) :
    jDisk P.b (center ((a.2, j) : Label (Q.kinkCount 1 a.1)))
      (scaleNorm (P.sParam lam u) (jPolarC P.b j (⟨τ, -P.dParam lam u⟩, 0))) ∈
      cReg ((a.2, j) : Label (Q.kinkCount 1 a.1)) := by
  have hmem := P.jSrc_mem_of_cone j hl0 hl1 hu1 hτ
  have hok := jPolarC_OK P.b j (P.hbox j) hmem
  obtain ⟨hs0, hs1⟩ := P.sParam_bounds hl0 hl1 hu0 hu1
  obtain ⟨hd0, _⟩ := P.dParam_bounds hl0 hl1 hu1
  have hρ : (jPolarC P.b j (⟨τ, -P.dParam lam u⟩, 0)).1.im ≤ normalRadius := by
    rcases hd0.eq_or_lt with h0 | hpos
    · exact (jPolarC_rho_zero P.b j (P.hbox j) hmem (by simp [← h0])).le
    · exact (jPolarC_rho_lt P.b j (P.hbox j) hmem (by simp [hpos])).le
  exact jDisk_scaleNorm_cReg P.b (a.2, j) hok hs0 hs1 hρ

/-- Junction-cone point in the depth-1 parent block for `|τ - jTau j| < η_cone`. -/
def conePiece (j : Bool) (lam u τ : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hτ : |τ - jTau j| < P.η_cone) : Stage Q 2 :=
  blockIn Q 2 1 one_le_two a.1
    (cdisk (Q.sign 1 a.1) (a.2, j) ⟨_, P.cone_cReg_mem j hl0 hl1 hu0 hu1 hτ⟩)

theorem local_cross_mem {lam u τ : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hτ : τ ∈ Icc (0 : ℝ) (1 / 2)) :
    localArcScaled P.b (P.s1Param lam u τ) (P.s2Param lam u τ) (P.dParam lam u) τ ∈
      KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  obtain ⟨hs0, hs1⟩ := P.sParam_bounds hl0 hl1 hu0 hu1
  obtain ⟨hd0, hd1⟩ := P.dParam_bounds hl0 hl1 hu1
  obtain ⟨hc10, hc11⟩ := chi1_bounds τ
  obtain ⟨hc20, hc21⟩ := chi2_bounds τ
  exact localArcScaled_mem_closedCrossSet P.b (by unfold s1Param; nlinarith) (by unfold s1Param; nlinarith)
    (by unfold s2Param; nlinarith) (by unfold s2Param; nlinarith) hd0 (hd1.trans P.D₀_le_64) hτ.1 hτ.2

/-- Local-arc point in the depth-1 parent block for `τ ∈ [0, 1/2]`. -/
def localPiece (lam u τ : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hτ : τ ∈ Icc (0 : ℝ) (1 / 2)) : Stage Q 2 :=
  blockIn Q 2 1 one_le_two a.1
    (FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2
      ((KinkyPlumbing.closedPlumbingHomeomorph P.b (by norm_num : normalRadius ≤ portRadius)).symm
        ⟨_, P.local_cross_mem hl0 hl1 hu0 hu1 hτ⟩))

end CollarPortParams
end Poincare4D.A9Y
