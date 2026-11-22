import A9ZCollarCore

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Metric Topology Filter
open scoped ContDiff

namespace Poincare4D.A9Y
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open DifferentialGeometry.Topology (loopCircle)
open SmoothStageLead (SeamIndex eArg childCoord)
open ThreeStageSmoothAtlas (expI jSide jTau jLocal jPolar jPolarC jDisk cReg cdisk cdisk_le
  jPolarC_of_neg jWC_loc parentCoord collarReal)
open A9X

namespace CollarPortParams
variable {Q : LevelTree} {S : SmoothStage Q 2} {a : PortIndex Q 1} (P : CollarPortParams S a)

/-! ### Exterior cylinder evaluation and seam crossing identity `collarCore = P.Γ` -/

theorem collarCore_eq_cylRaw {z : Plane} (hz : P.r ≤ ‖z‖) (τ : unitInterval)
    (hτ : z = ‖z‖ • eArg τ.val) :
    (P.collarCore z).val = P.collarCylRaw 1
      ⟨P.r / ‖z‖, div_nonneg P.r_pos.le (P.r_pos.trans_le hz).le, (div_le_one (P.r_pos.trans_le hz)).mpr hz⟩ τ := by
  have hzpos : 0 < ‖z‖ := P.r_pos.trans_le hz
  have hcoord : coreExteriorCoordinates P.r_pos ⟨z, hz⟩ =
      ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (τ.val : loopCircle),
        ⟨P.r / ‖z‖, div_nonneg P.r_pos.le hzpos.le, (div_le_one hzpos).mpr hz⟩) := by
    apply Prod.ext
    · apply Subtype.ext
      change (P.r / ‖z‖) • z = _
      rw [circleCoord_symm_eq]; conv_lhs => rhs; rw [hτ]
      rw [smul_smul, div_mul_cancel₀ _ hzpos.ne']
    · rfl
  rw [P.collarCore_cylinder ⟨z, hz⟩, hcoord, P.collarCylinderTrack_eval, P.fullTrackRaw_m1]

theorem collarCore_eq_cylRaw_fract (τ₀ : ℝ) {z : Plane} (hz : P.r ≤ ‖z‖) :
    (P.collarCore z).val = P.collarCylRaw 1
      ⟨P.r / ‖z‖, div_nonneg P.r_pos.le (P.r_pos.trans_le hz).le, (div_le_one (P.r_pos.trans_le hz)).mpr hz⟩
      ⟨Int.fract (seamPhaseLift τ₀ z), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ := by
  apply P.collarCore_eq_cylRaw hz
  have hre := seamPhaseLift_reconstruct τ₀ z
  have heArg : eArg (Int.fract (seamPhaseLift τ₀ z)) = eArg (seamPhaseLift τ₀ z) := by
    unfold eArg
    have h : 2 * Real.pi * Int.fract (seamPhaseLift τ₀ z) =
        2 * Real.pi * seamPhaseLift τ₀ z + (-(⌊seamPhaseLift τ₀ z⌋ : ℤ) : ℤ) * (2 * Real.pi) := by
      rw [Int.fract]; push_cast; ring
    rw [h, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  rw [heArg, hre]

theorem hΓ_per_int (k : ℤ) (q : FourSpace) (him : |q.1.im| < P.ε_seam) (hq2 : ‖q.2‖ < P.seamIdx.delta) :
    P.Γ (q.1 + (k : ℂ), q.2) = P.Γ q := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [← add_assoc, P.hΓ_per (q.1 + (n : ℂ), q.2) (by simpa using him) hq2, ih]
  | pred n ih =>
    push_cast at ih ⊢
    have hp := P.hΓ_per (q.1 + (-(n : ℂ) - 1), q.2) (by simpa using him) hq2
    rw [show q.1 + (-(n : ℂ) - 1) + 1 = q.1 + -(n : ℂ) by ring] at hp
    exact hp.symm.trans ih

private theorem port_transport_out {x y : PortIndex Q 1} (h : x = y)
    (o₁ : FiniteKinkPorts.Outside (Q.kinkCount 1 x.1))
    (o₂ : FiniteKinkPorts.Outside (Q.kinkCount 1 y.1))
    (ho : ((o₁.1 : ℂ), (o₁.2 : ℂ)) = ((o₂.1 : ℂ), (o₂.2 : ℂ))) :
    blockIn Q 2 1 one_le_two x.1 (FiniteKinkPlumbing.outsideInclusion (Q.sign 1 x.1) o₁) =
      blockIn Q 2 1 one_le_two y.1 (FiniteKinkPlumbing.outsideInclusion (Q.sign 1 y.1) o₂) := by
  subst h; congr 2; exact Prod.ext (Subtype.ext (congrArg Prod.fst ho)) (Subtype.ext (congrArg Prod.snd ho))

private theorem port_transport_loc {x y : PortIndex Q 1} (h : x = y)
    (p₁ p₂ : ClosedCoreCross) (hp : p₁.val = p₂.val) :
    blockIn Q 2 1 one_le_two x.1 (FiniteKinkPlumbing.localInclusion (Q.sign 1 x.1) x.2
      ((KinkyPlumbing.closedPlumbingHomeomorph (Q.sign 1 x.1 x.2) (by norm_num : normalRadius ≤ portRadius)).symm p₁)) =
    blockIn Q 2 1 one_le_two y.1 (FiniteKinkPlumbing.localInclusion (Q.sign 1 y.1) y.2
      ((KinkyPlumbing.closedPlumbingHomeomorph (Q.sign 1 y.1 y.2) (by norm_num : normalRadius ≤ portRadius)).symm p₂)) := by
  subst h; congr 3; exact Subtype.ext hp

private theorem port_transport_cone {x y : PortIndex Q 1} (h : x = y) (j : Bool)
    (q₁ : cReg ((x.2, j) : Label (Q.kinkCount 1 x.1)))
    (q₂ : cReg ((y.2, j) : Label (Q.kinkCount 1 y.1))) (hq : q₁.val = q₂.val) :
    blockIn Q 2 1 one_le_two x.1 (cdisk (Q.sign 1 x.1) (x.2, j) q₁) =
      blockIn Q 2 1 one_le_two y.1 (cdisk (Q.sign 1 y.1) (y.2, j) q₂) := by
  subst h; congr 2; exact Subtype.ext hq

/-- On the entire open seam annulus `r - ε_seam < ‖z‖ < r + D₀`, `collarCore` coincides identically
with the crossing chart readout `P.Γ (⟨seamPhaseLift τ₀ z, r - ‖z‖⟩, 0)` for BOTH kink signs. -/
theorem collarCore_eq_seamGamma (τ₀ : ℝ) {z : Plane}
    (hlo : P.r - P.ε_seam < ‖z‖) (hhi : ‖z‖ < P.r + P.D₀) :
    (P.collarCore z).val = P.Γ (⟨seamPhaseLift τ₀ z, P.r - ‖z‖⟩, 0) := by
  let w : Vertex Q 2 := (Q.children 1).symm a
  have hwa : Q.children 1 w = a := (Q.children 1).apply_symm_apply a
  have hba : (⟨P.seamIdx.parent, P.seamIdx.port⟩ : PortIndex Q 1) = a := hwa
  have hcount : P.seamIdx.count = childCount Q 1 a := rfl
  have hδpos : 0 < P.seamIdx.delta := lt_trans P.hε_pos P.hε_lt
  have hDlt : P.D₀ < P.ε_seam := by linarith [P.D₀_le_eps, P.hε_pos]
  have him : |P.r - ‖z‖| < P.ε_seam := by rw [abs_lt]; constructor <;> linarith
  have hq2 : ‖(0 : ℂ)‖ < P.seamIdx.delta := by simpa using hδpos
  let q : FourSpace := (⟨seamPhaseLift τ₀ z, P.r - ‖z‖⟩, 0)
  rcases lt_trichotomy ‖z‖ P.r with hlt | heq | hgt
  · have hdisk : (P.collarCore z).val = (actualExtendedCore Q a z).val :=
      (P.collarCore_disk ⟨z, mem_closedBall_zero_iff.mpr hlt.le⟩).trans
        (corePlaneMapStage_disk P.r_pos _ _ _ ⟨z, mem_closedBall_zero_iff.mpr hlt.le⟩).symm
    rw [hdisk]
    obtain ⟨o, ho, hΓ⟩ := P.hΓ_child q him hq2 (by change 0 < P.r - ‖z‖; linarith)
    change P.Γ q = _ at hΓ; rw [hΓ]
    have hact := actualCore_eq_childOutside w z hlt.le o (by
      rw [ho]; unfold childCoord; apply Prod.ext
      · dsimp only [q]
        rw [show outerRadius (portSeamIdx a).count = P.r from congrArg outerRadius hcount,
          show P.r - (P.r - ‖z‖) = ‖z‖ by ring]
        exact seamPhaseLift_reconstruct τ₀ z
      · simp [q])
    simpa only [hwa] using hact.symm
  · have hdisk : (P.collarCore z).val = (actualExtendedCore Q a z).val :=
      (P.collarCore_disk ⟨z, mem_closedBall_zero_iff.mpr heq.le⟩).trans
        (corePlaneMapStage_disk P.r_pos _ _ _ ⟨z, mem_closedBall_zero_iff.mpr heq.le⟩).symm
    rw [hdisk]
    obtain ⟨m, hm1, hm2, hΓ⟩ := P.hΓ_seam q him hq2 (by change P.r - ‖z‖ = 0; linarith)
    change P.Γ q = _ at hΓ; rw [hΓ]
    have hact := actualCore_eq_childMark w (seamPhaseLift τ₀ z) z
      (by change z = P.r • eArg (seamPhaseLift τ₀ z); rw [← heq]; exact (seamPhaseLift_reconstruct τ₀ z).symm)
      m hm1 (by simpa [q] using hm2)
    simpa only [hwa] using hact.symm
  · set τ := Int.fract (seamPhaseLift τ₀ z)
    have hτ0 : 0 ≤ τ := Int.fract_nonneg _
    have hτ1 : τ < 1 := Int.fract_lt_one _
    let q' : FourSpace := (⟨τ, P.r - ‖z‖⟩, 0)
    have hper : P.Γ q = P.Γ q' := by
      have hshift : q.1 = q'.1 + (⌊seamPhaseLift τ₀ z⌋ : ℂ) := by
        apply Complex.ext
        · change seamPhaseLift τ₀ z = Int.fract (seamPhaseLift τ₀ z) + (⌊seamPhaseLift τ₀ z⌋ : ℝ)
          rw [Int.fract]; ring
        · simp [q, q']
      change P.Γ (q.1, 0) = P.Γ (q'.1, 0)
      rw [hshift]
      exact P.hΓ_per_int ⌊seamPhaseLift τ₀ z⌋ q' (by simpa [q'] using him) hq2
    rw [hper]
    set u := P.r / ‖z‖
    have hzpos : 0 < ‖z‖ := P.r_pos.trans hgt
    have hu_gt : profU3 P.r P.D₀ < u := by
      unfold profU3; exact div_lt_div_of_pos_left P.r_pos hzpos hhi
    have hu_lt : u < 1 := (div_lt_one hzpos).mpr hgt
    have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg P.r_pos.le hzpos.le, hu_lt.le⟩
    have hDu : P.dParam 1 u = ‖z‖ - P.r := by
      unfold dParam; rw [one_mul, collarDepthProf_eq_of_ge P.r_pos P.D₀_pos P.D₀_le_r hu_gt.le hu_lt.le]
      dsimp [u]; field_simp [P.r_pos.ne', hzpos.ne']
    have hSu : P.sParam 1 u = 1 := by
      unfold sParam; rw [collarScaleProf_eq_one P.r_pos P.D₀_pos P.D₀_le_r hu_gt.le]; ring
    have hS1u : P.s1Param 1 u τ = 1 := by unfold s1Param; rw [hSu]; ring
    have hS2u : P.s2Param 1 u τ = 1 := by unfold s2Param; rw [hSu]; ring
    have hq'_im : q'.1.im = -(‖z‖ - P.r) := by change P.r - ‖z‖ = -(‖z‖ - P.r); ring
    have hq'_neg : q'.1.im < 0 := by change P.r - ‖z‖ < 0; linarith
    have hq'_eq : ((⟨τ, -P.dParam 1 u⟩, 0) : ℂ × ℂ) = q' :=
      Prod.ext (Complex.ext rfl (by simp [q', hDu])) rfl
    rw [P.collarCore_eq_cylRaw_fract τ₀ hgt.le]
    let uI : unitInterval := ⟨u, hu_mem⟩
    let τI : unitInterval := ⟨τ, hτ0, hτ1.le⟩
    have him' : |q'.1.im| < P.ε_seam := him
    have hcone_match : ∀ (j : Bool) (hτj : |τ - jTau j| < P.η_cone) (hs1 : 0 ≤ jSide j * (τ - jTau j)),
        P.conePiece j 1 u τ zero_le_one le_rfl hu_mem.1 hu_mem.2 hτj = P.Γ q' := fun j hτj hs1 => by
      have hs2 : jSide j * (τ - jTau j) < P.η_seam := by
        have h1 : |jSide j * (τ - jTau j)| < P.η_cone := by
          rw [abs_mul, show |jSide j| = 1 by cases j <;> simp [jSide], one_mul]; exact hτj
        exact lt_of_le_of_lt (le_abs_self _) (h1.trans_le P.η_cone_le_seam)
      obtain ⟨hcr, hΓ⟩ := P.hΓ_cone j q' him' hq2 hq'_neg hs1 hs2
      change P.Γ q' = _ at hΓ; rw [hΓ]; unfold conePiece
      refine port_transport_cone hba.symm j _ _ ?_
      dsimp only
      have hsign : Q.sign 1 P.seamIdx.parent P.seamIdx.port = P.b := by
        change Q.sign 1 (⟨P.seamIdx.parent, P.seamIdx.port⟩ : PortIndex Q 1).1
          (⟨P.seamIdx.parent, P.seamIdx.port⟩ : PortIndex Q 1).2 = P.b
        rw [hba]
      have hcen : center ((P.seamIdx.port, j) : Label (Q.kinkCount 1 P.seamIdx.parent)) =
          center ((a.2, j) : Label (Q.kinkCount 1 a.1)) := by
        have : ∀ (x y : PortIndex Q 1), x = y →
            center ((x.2, j) : Label (Q.kinkCount 1 x.1)) = center ((y.2, j) : Label (Q.kinkCount 1 y.1)) := by
          rintro x _ rfl; rfl
        exact this ⟨P.seamIdx.parent, P.seamIdx.port⟩ a hba
      rw [hSu, scaleNorm_one, hq'_eq, jPolarC_of_neg P.b j hq'_neg, hsign, hcen]
    have hloc_match : ∀ (hτhalf : τ ≤ 1 / 2) (hlo_c : P.η_cone / 2 ≤ τ) (hhi_c : τ ≤ 1 / 2 - P.η_cone / 2),
        P.localPiece 1 u τ zero_le_one le_rfl hu_mem.1 hu_mem.2 ⟨hτ0, hτhalf⟩ = P.Γ q' := fun hτhalf hlo_c hhi_c => by
      have hloc_eq : localArcScaled P.b (P.s1Param 1 u τ) (P.s2Param 1 u τ) (P.dParam 1 u) τ =
          collarReal P.b ((q'.1.re, q'.2), -q'.1.im) := by
        rw [hS1u, hS2u, localArcScaled_one, hDu]; simp [q']
      have hsign : Q.sign 1 P.seamIdx.parent P.seamIdx.port = P.b := by
        change Q.sign 1 (⟨P.seamIdx.parent, P.seamIdx.port⟩ : PortIndex Q 1).1
          (⟨P.seamIdx.parent, P.seamIdx.port⟩ : PortIndex Q 1).2 = P.b; rw [hba]
      have hcone_to_loc : ∀ (j : Bool) (hlo_j : P.η_cone / 2 ≤ jSide j * (τ - jTau j))
          (hcr : jDisk (Q.sign 1 P.seamIdx.parent P.seamIdx.port) (center ((P.seamIdx.port, j) : Label (Q.kinkCount 1 P.seamIdx.parent)))
              (jPolar (Q.sign 1 P.seamIdx.parent P.seamIdx.port) j q') ∈ cReg ((P.seamIdx.port, j) : Label (Q.kinkCount 1 P.seamIdx.parent))),
          P.Γ q' = blockIn Q 2 1 one_le_two P.seamIdx.parent (cdisk (Q.sign 1 P.seamIdx.parent) (P.seamIdx.port, j) ⟨_, hcr⟩) →
          P.localPiece 1 u τ zero_le_one le_rfl hu_mem.1 hu_mem.2 ⟨hτ0, hτhalf⟩ = P.Γ q' := fun j hlo_j hcr hΓ => by
        rw [hΓ]
        have hpol : jPolar P.b j q' = jLocal P.b j q' := by
          rw [← jPolarC_of_neg P.b j hq'_neg]; unfold jPolarC
          rw [jWC_loc j (by change 0 < jSide j * (τ - jTau j); linarith [P.η_cone_pos])
            (by change -(P.r - ‖z‖) ≤ 2 * (jSide j * (τ - jTau j)); linarith [P.D₀_le_cone, P.η_cone_pos]), zero_smul, add_zero]
        have hp := patchCoord_jDisk_scaleNorm_jLocal (Q.sign 1 a.1) a.2 j 1 (‖z‖ - P.r) τ
        rw [scaleNorm_one, show ((⟨τ, -(‖z‖ - P.r)⟩, 0) : ℂ × ℂ) = q' from Prod.ext (Complex.ext rfl (by simp [q'])) rfl] at hp
        have hdist : dist (jDisk P.b (center ((a.2, j) : Label (Q.kinkCount 1 a.1))) (jLocal P.b j q')).1
            (center ((a.2, j) : Label (Q.kinkCount 1 a.1))) ≤ portRadius := by
          unfold jDisk; simp only [dist_eq_norm, add_sub_cancel_left]
          obtain ⟨hd0, hd1⟩ := P.dParam_bounds zero_le_one le_rfl hu_mem.2
          obtain ⟨hl1, hl2, hu1', hu2', _⟩ := collarRadii_local_bounds P.b hd0 (hd1.trans P.D₀_le_64) hτ0 hτhalf
          have hjb : (ThreeStageSmoothAtlas.jBase P.b q').1 = localSigma P.b (‖z‖ - P.r) τ := by
            unfold ThreeStageSmoothAtlas.jBase localSigma ThreeStageSmoothAtlas.jS
            simp [q', ThreeStageSmoothAtlas.lineMap_real, localS]
          have hre : (jLocal P.b j q').1.re = if j then ThreeStageSmoothAtlas.collarRadius2 (‖z‖ - P.r) (localSigma P.b (‖z‖ - P.r) τ)
              else ThreeStageSmoothAtlas.collarRadius1 (‖z‖ - P.r) (localSigma P.b (‖z‖ - P.r) τ) := by
            rw [ThreeStageSmoothAtlas.jLocal_eq]; cases j <;> simp [q', hjb]
          have hre_nn : 0 ≤ (jLocal P.b j q').1.re := by
            rw [hre]; rw [hDu] at hl1 hl2; cases j <;> simp <;> linarith [P.D₀_lt_norm, hhi]
          rw [norm_smul, ThreeStageSmoothAtlas.norm_expI, mul_one, Real.norm_of_nonneg hre_nn, hre]
          rw [hDu] at hu1' hu2'; cases j <;> simp <;> linarith [hgt]
        have hstep : blockIn Q 2 1 one_le_two P.seamIdx.parent (cdisk (Q.sign 1 P.seamIdx.parent) (P.seamIdx.port, j) ⟨_, hcr⟩) =
            blockIn Q 2 1 one_le_two a.1 (cdisk (Q.sign 1 a.1) (a.2, j) ⟨_, by
              have : ∀ (x y : PortIndex Q 1), x = y →
                  jDisk (Q.sign 1 x.1 x.2) (center ((x.2, j) : Label (Q.kinkCount 1 x.1))) (jPolar (Q.sign 1 x.1 x.2) j q') ∈ cReg ((x.2, j) : Label (Q.kinkCount 1 x.1)) →
                  jDisk (Q.sign 1 y.1 y.2) (center ((y.2, j) : Label (Q.kinkCount 1 y.1))) (jPolar (Q.sign 1 y.1 y.2) j q') ∈ cReg ((y.2, j) : Label (Q.kinkCount 1 y.1)) := by
                rintro x _ rfl h; exact h
              exact this ⟨P.seamIdx.parent, P.seamIdx.port⟩ a hba hcr⟩) :=
          port_transport_cone hba j _ _ (by
            have : ∀ (x y : PortIndex Q 1), x = y →
                jDisk (Q.sign 1 x.1 x.2) (center ((x.2, j) : Label (Q.kinkCount 1 x.1))) (jPolar (Q.sign 1 x.1 x.2) j q') =
                jDisk (Q.sign 1 y.1 y.2) (center ((y.2, j) : Label (Q.kinkCount 1 y.1))) (jPolar (Q.sign 1 y.1 y.2) j q') := by
              rintro x _ rfl; rfl
            exact this ⟨P.seamIdx.parent, P.seamIdx.port⟩ a hba)
        rw [hstep, cdisk_le _ _ _ (by simpa [hpol] using hdist)]
        unfold localPiece; congr 3; apply Subtype.ext; dsimp only
        rw [hpol, hp, show (if j then (1 : ℝ) else 1) = 1 by cases j <;> rfl, hS1u, hS2u, hDu]
      by_cases hcL : τ < P.η_seam
      · obtain ⟨hcr, hΓ⟩ := P.hΓ_cone false q' him' hq2 hq'_neg
          (by change 0 ≤ jSide false * (τ - jTau false); simp [jSide, jTau, hτ0])
          (by change jSide false * (τ - jTau false) < P.η_seam; simp [jSide, jTau, hcL])
        exact hcone_to_loc false (by simp [jSide, jTau, hlo_c]) hcr hΓ
      · by_cases hcR : τ ≤ 1 / 2 - P.η_seam
        · obtain ⟨hcr, hΓ⟩ := P.hΓ_loc q' him' hq2 hq'_neg (not_lt.mp hcL) hcR
          change P.Γ q' = _ at hΓ; rw [hΓ]; unfold localPiece
          refine port_transport_loc hba.symm _ _ ?_
          dsimp only; rw [hloc_eq, hsign]
        · obtain ⟨hcr, hΓ⟩ := P.hΓ_cone true q' him' hq2 hq'_neg
            (by change 0 ≤ jSide true * (τ - jTau true); simp [jSide, jTau]; linarith)
            (by change jSide true * (τ - jTau true) < P.η_seam; simp [jSide, jTau]; linarith [not_le.mp hcR])
          exact hcone_to_loc true (by simp [jSide, jTau]; linarith) hcr hΓ
    by_cases h1 : τ < P.η_cone
    · rw [P.collarCylRaw_eq_cone_false 1 uI τI h1]
      exact hcone_match false (by simp [jTau, abs_of_nonneg hτ0, h1]) (by simp [jSide, jTau, hτ0])
    · by_cases h2 : τ ≤ 1 / 2 - P.η_cone / 2
      · rw [P.collarCylRaw_eq_local 1 uI τI (by linarith [P.η_cone_pos]) h2]
        exact hloc_match (by linarith [P.η_cone_pos]) (by linarith [P.η_cone_pos]) h2
      · by_cases h3 : τ < 1 / 2
        · rw [P.collarCylRaw_eq_cone_true 1 uI τI (by linarith [P.η_cone_pos]) h3.le]
          exact hcone_match true (by simp only [jTau, ite_true]; rw [abs_lt]; constructor <;> linarith [P.η_cone_pos])
            (by simp [jSide, jTau]; linarith)
        · rw [P.collarCylRaw_eq_outside 1 uI τI (not_lt.mp h3)]
          obtain ⟨o, ho, hΓ⟩ := P.hΓ_out q' him' hq2 hq'_neg (not_lt.mp h3) hτ1.le
          change P.Γ q' = _ at hΓ; rw [hΓ]; unfold outsidePiece
          refine port_transport_out hba.symm _ _ ?_
          obtain ⟨oc1, oc2⟩ := P.outsidePoint_coords zero_le_one le_rfl hu_mem.1 hu_mem.2 ⟨not_lt.mp h3, hτ1.le⟩
          change (((P.outsidePoint 1 u τ zero_le_one le_rfl hu_mem.1 hu_mem.2 ⟨not_lt.mp h3, hτ1.le⟩).1 : ℂ),
            ((P.outsidePoint 1 u τ zero_le_one le_rfl hu_mem.1 hu_mem.2 ⟨not_lt.mp h3, hτ1.le⟩).2 : ℂ)) = _
          rw [oc1, oc2, hSu, hDu, one_mul, ho]
          have hpar : parentCoord (Q.sign 1 P.seamIdx.parent) P.seamIdx.port q' =
              parentCoord (Q.sign 1 a.1) a.2 q' := by
            have : ∀ (x y : PortIndex Q 1), x = y →
                parentCoord (Q.sign 1 x.1) x.2 q' = parentCoord (Q.sign 1 y.1) y.2 q' := by rintro x _ rfl; rfl
            exact this ⟨P.seamIdx.parent, P.seamIdx.port⟩ a hba
          rw [hpar]; unfold parentCoord; simp [q', sub_eq_add_neg]; ring_nf; left; exact Circle.coe_exp _

end CollarPortParams
end Poincare4D.A9Y
