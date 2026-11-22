import A9ZCollarInjPairs
import A9XCrossingsReduction6
import A9XCoreBlockSeparation6

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.style.haveILetI false
open Set Metric Topology Filter
open scoped ContDiff Manifold

namespace Poincare4D.A9Y
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open Row4Design (NormalCrossings)
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open SmoothStageLead (eArg)
open ThreeStageSmoothAtlas (jSide jTau)
open A9X

namespace CollarPortParams
variable {Q : LevelTree} {S : SmoothStage Q 2} {a : PortIndex Q 1} (P : CollarPortParams S a)

/-! ### Global strict-exterior injectivity, no exterior double points, and `NormalCrossings` -/

theorem collarCylRaw_strict_inj {u₁ u₂ τ₁ τ₂ : unitInterval}
    (hu1 : u₁.val ∈ Ioo (0 : ℝ) 1) (hu2 : u₂.val ∈ Ioo (0 : ℝ) 1)
    (hτ1 : τ₁.val < 1) (hτ2 : τ₂.val < 1)
    (heq : P.collarCylRaw 1 u₁ τ₁ = P.collarCylRaw 1 u₂ τ₂) : u₁ = u₂ ∧ τ₁ = τ₂ := by
  have hstep : ∀ {ua ub ta tb : unitInterval}, ua.val ∈ Ioo (0 : ℝ) 1 → ub.val ∈ Ioo (0 : ℝ) 1 →
      ta.val < 1 → tb.val < 1 → ta.val ≤ tb.val →
      P.collarCylRaw 1 ua ta = P.collarCylRaw 1 ub tb → ua = ub ∧ ta = tb := by
    intro ua ub ta tb hua hub hta htb hle he
    by_cases haF : ta.val ≤ P.D₀
    · by_cases hbF : tb.val < P.η_cone
      · rw [P.collarCylRaw_eq_cone_false 1 ua ta (lt_of_le_of_lt haF (by linarith [P.D₀_le_cone, P.D₀_pos])),
          P.collarCylRaw_eq_cone_false 1 ub tb hbF] at he
        obtain ⟨hu, ht⟩ := P.collarCyl_cone_same false hua hub _ _ he; exact ⟨hu, Subtype.ext ht⟩
      · by_cases hbT : |tb.val - 1 / 2| < P.η_cone
        · exfalso
          have hb_eq : P.collarCylRaw 1 ub tb = P.conePiece true 1 ub.val tb.val zero_le_one le_rfl ub.2.1 ub.2.2 (by simpa [jTau] using hbT) := by
            rcases le_or_gt tb.val (1 / 2) with h | h
            · exact P.collarCylRaw_eq_cone_true 1 ub tb (by linarith [(abs_lt.mp hbT).1]) h
            · rw [P.collarCylRaw_eq_outside 1 ub tb h.le]
              exact (P.conePiece_eq_outsidePiece true zero_le_one le_rfl ub.2.1 ub.2.2 ⟨h.le, tb.2.2⟩ (by simpa [jTau] using hbT)).symm
          rw [P.collarCylRaw_eq_cone_false 1 ua ta (lt_of_le_of_lt haF (by linarith [P.D₀_le_cone, P.D₀_pos])), hb_eq] at he
          exact P.collarCyl_cone_diff hua hub _ _ he
        · by_cases hbF2 : 1 - P.η_cone < tb.val
          · rw [P.collarCylRaw_eq_cone_false 1 ua ta (lt_of_le_of_lt haF (by linarith [P.D₀_le_cone, P.D₀_pos])),
              P.collarCylRaw_eq_outside 1 ub tb (by linarith [P.η_cone_le])] at he
            have hbo := P.conePiece_eq_outsidePiece false zero_le_one le_rfl ub.2.1 ub.2.2 ⟨by linarith [P.η_cone_le], tb.2.2⟩
              (by simp only [jTau, Bool.false_eq_true, ite_false, sub_zero]; rw [abs_lt]; constructor <;> linarith)
            change P.conePiece false 1 ua.val ta.val _ _ _ _ _ = P.outsidePiece 1 ub.val tb.val _ _ _ _ _ at he
            rw [← hbo] at he
            obtain ⟨_, ht⟩ := P.collarCyl_cone_same false hua hub _ _ he
            simp at ht; exfalso; linarith [ta.2.1, htb]
          · exfalso; apply P.collarCyl_cone_ne_away false hua hub (by simp [jSide, jTau, ta.2.1]) (by simp [jSide, jTau, haF]) ?_ he
            rcases le_or_gt tb.val (1 / 2) with h | h
            · left; exact ⟨not_lt.mp hbF, by have := not_lt.mp hbT; rw [abs_of_nonpos (by linarith)] at this; linarith⟩
            · right; exact ⟨by have := not_lt.mp hbT; rw [abs_of_pos (by linarith)] at this; linarith, not_lt.mp hbF2⟩
    · by_cases haL : ta.val ≤ 1 / 2 - P.D₀
      · have h_to_loc : ∀ (u t : unitInterval) (_h1 : P.D₀ < t.val) (h2 : t.val ≤ 1 / 2 - P.D₀),
            P.collarCylRaw 1 u t = P.localPiece 1 u.val t.val zero_le_one le_rfl u.2.1 u.2.2 ⟨t.2.1, by linarith [P.D₀_pos, h2]⟩ := fun u t h1 h2 => by
          rcases lt_or_ge t.val (P.η_cone / 2) with hc1 | hc1
          · rw [P.collarCylRaw_eq_cone_false 1 u t (by linarith [P.η_cone_pos])]
            exact P.conePiece_eq_localPiece false zero_le_one le_rfl u.2.1 u.2.2 ⟨t.2.1, by linarith [P.D₀_pos]⟩ _
              (by simp only [jSide, jTau, Bool.false_eq_true, ite_false, one_mul, sub_zero]; linarith [P.D₀_pos, h1])
              (by simp only [jSide, jTau, Bool.false_eq_true, ite_false, one_mul, sub_zero]; linarith [(P.dParam_bounds zero_le_one le_rfl u.2.2).2, h1])
          · rcases le_or_gt t.val (1 / 2 - P.η_cone / 2) with hc2 | hc2
            · exact P.collarCylRaw_eq_local 1 u t hc1 hc2
            · rw [P.collarCylRaw_eq_cone_true 1 u t (by linarith [P.η_cone_pos]) (by linarith [P.D₀_pos])]
              exact P.conePiece_eq_localPiece true zero_le_one le_rfl u.2.1 u.2.2 ⟨t.2.1, by linarith [P.D₀_pos]⟩ _
                (by simp only [jSide, jTau, ite_true]; linarith [P.D₀_pos, h2])
                (by simp only [jSide, jTau, ite_true]; linarith [(P.dParam_bounds zero_le_one le_rfl u.2.2).2, h2])
        have ha_loc := h_to_loc ua ta (not_le.mp haF) haL
        by_cases hbL : tb.val ≤ 1 / 2 - P.D₀
        · rw [ha_loc, h_to_loc ub tb (lt_of_lt_of_le (not_le.mp haF) hle) hbL] at he
          exact P.collarCyl_loc_same hua hub (by linarith [P.D₀_pos]) (by linarith [P.D₀_pos]) he
        · by_cases hbT : tb.val ≤ 1 / 2
          · by_cases haT : 1 / 2 - P.η_cone < ta.val
            · rw [P.collarCylRaw_eq_cone_true 1 ua ta haT (by linarith [P.D₀_pos]),
                P.collarCylRaw_eq_cone_true 1 ub tb (by linarith [not_le.mp hbL, P.D₀_le_cone, P.D₀_pos]) hbT] at he
              obtain ⟨hu, ht⟩ := P.collarCyl_cone_same true hua hub _ _ he; exact ⟨hu, Subtype.ext ht⟩
            · by_cases haF2 : ta.val < P.η_cone
              · rw [P.collarCylRaw_eq_cone_false 1 ua ta haF2,
                  P.collarCylRaw_eq_cone_true 1 ub tb (by linarith [not_le.mp hbL, P.D₀_le_cone, P.D₀_pos]) hbT] at he
                exact (P.collarCyl_cone_diff hua hub _ _ he).elim
              · exact (P.collarCyl_cone_ne_away true hub hua (by simp [jSide, jTau]; linarith)
                  (by simp [jSide, jTau]; linarith [not_le.mp hbL]) (Or.inl ⟨not_lt.mp haF2, not_lt.mp haT⟩) he.symm).elim
          · rw [ha_loc, P.collarCylRaw_eq_outside 1 ub tb (le_of_not_ge hbT)] at he
            exact (P.collarCyl_loc_ne_out hua (by linarith [P.D₀_pos]) (le_of_not_ge hbT) he).elim
      · by_cases haT : ta.val ≤ 1 / 2
        · by_cases hbT : tb.val < 1 / 2 + P.η_cone
          · have hb_eq : P.collarCylRaw 1 ub tb = P.conePiece true 1 ub.val tb.val zero_le_one le_rfl ub.2.1 ub.2.2
                (by simp only [jTau, ite_true]; rw [abs_lt]; constructor <;> linarith [not_le.mp haL, P.D₀_le_cone, P.D₀_pos]) := by
              rcases le_or_gt tb.val (1 / 2) with h | h
              · exact P.collarCylRaw_eq_cone_true 1 ub tb (by linarith [not_le.mp haL, P.D₀_le_cone, P.D₀_pos]) h
              · rw [P.collarCylRaw_eq_outside 1 ub tb h.le]
                exact (P.conePiece_eq_outsidePiece true zero_le_one le_rfl ub.2.1 ub.2.2 ⟨h.le, tb.2.2⟩ _).symm
            rw [P.collarCylRaw_eq_cone_true 1 ua ta (by linarith [not_le.mp haL, P.D₀_le_cone, P.D₀_pos]) haT, hb_eq] at he
            obtain ⟨hu, ht⟩ := P.collarCyl_cone_same true hua hub _ _ he; exact ⟨hu, Subtype.ext ht⟩
          · by_cases hbF2 : 1 - P.η_cone < tb.val
            · rw [P.collarCylRaw_eq_cone_true 1 ua ta (by linarith [not_le.mp haL, P.D₀_le_cone, P.D₀_pos]) haT,
                P.collarCylRaw_eq_outside 1 ub tb (by linarith [P.η_cone_le])] at he
              have hbo := P.conePiece_eq_outsidePiece false zero_le_one le_rfl ub.2.1 ub.2.2 ⟨by linarith [P.η_cone_le], tb.2.2⟩
                (by simp only [jTau, Bool.false_eq_true, ite_false, sub_zero]; rw [abs_lt]; constructor <;> linarith)
              change P.conePiece true 1 ua.val ta.val _ _ _ _ _ = P.outsidePiece 1 ub.val tb.val _ _ _ _ _ at he
              rw [← hbo] at he
              exact (P.collarCyl_cone_diff hub hua _ _ he.symm).elim
            · exact (P.collarCyl_cone_ne_away true hua hub (by simp [jSide, jTau]; linarith)
                (by simp [jSide, jTau]; linarith [not_le.mp haL]) (Or.inr ⟨not_lt.mp hbT, not_lt.mp hbF2⟩) he).elim
        · rw [P.collarCylRaw_eq_outside 1 ua ta (le_of_not_ge haT), P.collarCylRaw_eq_outside 1 ub tb (by linarith [not_le.mp haT])] at he
          exact P.collarCyl_out_same hua hub (le_of_not_ge haT) (by linarith [not_le.mp haT]) he
  rcases le_total τ₁.val τ₂.val with h | h
  · exact hstep hu1 hu2 hτ1 hτ2 h heq
  · exact (hstep hu2 hu1 hτ2 hτ1 h heq.symm).imp Eq.symm Eq.symm

theorem collarCore_noExteriorDoublePoints (x y : Plane) (hd : P.r < ‖x‖ ∨ P.r < ‖y‖)
    (hxy : P.collarCore x = P.collarCore y) : x = y := by
  have hdisk_ne_ext : ∀ a' b' : Plane, ‖a'‖ < P.r → P.r ≤ ‖b'‖ → P.collarCore a' ≠ P.collarCore b' := fun a' b' ha hb he => by
    obtain ⟨q, hq⟩ := joinedCore_diskInterior_read_child a a' ha
    have ha_eq : (P.collarCore a').val = (joinedCore a a').val :=
      (P.collarCore_disk ⟨a', mem_closedBall_zero_iff.mpr ha.le⟩).trans (joinTrack_disk a 1 ⟨a', mem_closedBall_zero_iff.mpr ha.le⟩).symm
    obtain ⟨p, hp, _⟩ := P.collarCylRaw_interior_iff ⟨P.r / ‖b'‖, div_nonneg P.r_pos.le (P.r_pos.trans_le hb).le,
      (div_le_one (P.r_pos.trans_le hb)).mpr hb⟩ ⟨Int.fract (seamPhaseLift 0 b'), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      (div_pos P.r_pos (P.r_pos.trans_le hb))
    have hb_eq : (P.collarCore b').val = blockIn Q 2 1 one_le_two a.1 p := (P.collarCore_eq_cylRaw_fract 0 hb).trans hp
    have h := (ha_eq.symm.trans (congrArg Subtype.val he) |>.trans hb_eq)
    rw [hq] at h
    have hn := SmoothStageLead.nodeBlock_eq_of_interior Q q.property (congrArg Subtype.val h)
    exact (by decide : (2 : ℕ) ≠ 1) (congrArg (fun t : CassonDesignRealization.ArbitraryTree.InfiniteCorrected.BlockSum Q => t.1.1) hn)
  have hseam_ne_strict : ∀ a' b' : Plane, ‖a'‖ = P.r → P.r < ‖b'‖ → P.collarCore a' ≠ P.collarCore b' := fun a' b' ha hb he => by
    let ua : unitInterval := ⟨P.r / ‖a'‖, div_nonneg P.r_pos.le (ha.symm ▸ P.r_pos.le), (div_le_one (ha.symm ▸ P.r_pos)).mpr ha.ge⟩
    let ub : unitInterval := ⟨P.r / ‖b'‖, div_nonneg P.r_pos.le (P.r_pos.trans hb).le, (div_le_one (P.r_pos.trans hb)).mpr hb.le⟩
    obtain ⟨pa, hpa, hpa_int⟩ := P.collarCylRaw_interior_iff ua ⟨Int.fract (seamPhaseLift 0 a'), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ (div_pos P.r_pos (ha.symm ▸ P.r_pos))
    obtain ⟨pb, hpb, hpb_int⟩ := P.collarCylRaw_interior_iff ub ⟨Int.fract (seamPhaseLift 0 b'), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ (div_pos P.r_pos (P.r_pos.trans hb))
    have heq_p : pa = pb := SmoothStageLead.blockIn_injective Q 2 1 one_le_two a.1
      (hpa.symm.trans ((P.collarCore_eq_cylRaw_fract 0 ha.ge).symm.trans ((congrArg Subtype.val he).trans ((P.collarCore_eq_cylRaw_fract 0 hb.le).trans hpb))))
    have h1 : ub.val < 1 := (div_lt_one (P.r_pos.trans hb)).mpr hb
    have h2 : ¬ ua.val < 1 := by change ¬ P.r / ‖a'‖ < 1; rw [ha, div_self P.r_pos.ne']; exact lt_irrefl 1
    exact h2 (hpa_int.mp (heq_p ▸ hpb_int.mpr h1))
  have hstrict : P.r < ‖x‖ → P.r < ‖y‖ → x = y := fun hx hy => by
    let ux : unitInterval := ⟨P.r / ‖x‖, div_nonneg P.r_pos.le (P.r_pos.trans hx).le, (div_le_one (P.r_pos.trans hx)).mpr hx.le⟩
    let uy : unitInterval := ⟨P.r / ‖y‖, div_nonneg P.r_pos.le (P.r_pos.trans hy).le, (div_le_one (P.r_pos.trans hy)).mpr hy.le⟩
    let τx : unitInterval := ⟨Int.fract (seamPhaseLift 0 x), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    let τy : unitInterval := ⟨Int.fract (seamPhaseLift 0 y), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hc : P.collarCylRaw 1 ux τx = P.collarCylRaw 1 uy τy :=
      (P.collarCore_eq_cylRaw_fract 0 hx.le).symm.trans ((congrArg Subtype.val hxy).trans (P.collarCore_eq_cylRaw_fract 0 hy.le))
    obtain ⟨hu, hτ⟩ := P.collarCylRaw_strict_inj ⟨div_pos P.r_pos (P.r_pos.trans hx), (div_lt_one (P.r_pos.trans hx)).mpr hx⟩
      ⟨div_pos P.r_pos (P.r_pos.trans hy), (div_lt_one (P.r_pos.trans hy)).mpr hy⟩ (Int.fract_lt_one _) (Int.fract_lt_one _) hc
    have hnorm : ‖x‖ = ‖y‖ := by
      have h1 : P.r / ‖x‖ = P.r / ‖y‖ := congrArg Subtype.val hu
      have hnx := (P.r_pos.trans hx).ne'; have hny := (P.r_pos.trans hy).ne'
      field_simp [P.r_pos.ne', hnx, hny] at h1; exact h1.symm
    have hτval : Int.fract (seamPhaseLift 0 x) = Int.fract (seamPhaseLift 0 y) := congrArg Subtype.val hτ
    have heArg : ∀ z : Plane, eArg (Int.fract (seamPhaseLift 0 z)) = eArg (seamPhaseLift 0 z) := fun z => by
      unfold eArg; rw [show 2 * Real.pi * Int.fract (seamPhaseLift 0 z) =
        2 * Real.pi * seamPhaseLift 0 z + (-(⌊seamPhaseLift 0 z⌋ : ℤ) : ℤ) * (2 * Real.pi) by rw [Int.fract]; push_cast; ring,
        Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    calc x = ‖x‖ • eArg (seamPhaseLift 0 x) := (seamPhaseLift_reconstruct 0 x).symm
      _ = ‖y‖ • eArg (Int.fract (seamPhaseLift 0 x)) := by rw [hnorm, heArg]
      _ = ‖y‖ • eArg (Int.fract (seamPhaseLift 0 y)) := by rw [hτval]
      _ = ‖y‖ • eArg (seamPhaseLift 0 y) := by rw [heArg]
      _ = y := seamPhaseLift_reconstruct 0 y
  rcases hd with hx | hy
  · rcases lt_trichotomy ‖y‖ P.r with h | h | h
    · exact (hdisk_ne_ext y x h hx.le hxy.symm).elim
    · exact (hseam_ne_strict y x h hx hxy.symm).elim
    · exact hstrict hx h
  · rcases lt_trichotomy ‖x‖ P.r with h | h | h
    · exact (hdisk_ne_ext x y h hy.le hxy).elim
    · exact (hseam_ne_strict x y h hy hxy).elim
    · exact hstrict h hy

/-! ### `NormalCrossings` for `collarCoreImmersion` on a single-kink child disk -/

private theorem collarCore_eq_joinedCore_on_disk {z : Plane} (hz : ‖z‖ ≤ P.r) :
    P.collarCore z = joinedCore a z :=
  Subtype.ext ((P.collarCore_disk ⟨z, mem_closedBall_zero_iff.mpr hz⟩).trans
    (joinTrack_disk a 1 ⟨z, mem_closedBall_zero_iff.mpr hz⟩).symm)

def collarCore_normalCrossings (C : OrientedCharts FourSpace (Handle Q))
    (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular)
    (k : Fin (childCount Q 1 a)) (hk : ∀ j, j = k) :
    NormalCrossings (P.collarCoreImmersion C hC hcover) where
  count := 1
  first _ := center (k, false)
  second _ := center (k, true)
  distinct _ := child_centres_distinct k
  transverse _ := by
    have hlt : ∀ j : Bool, ‖center (k, j)‖ < P.r := fun j => by
      have h1 := FiniteKinkPorts.norm_center_le (k, j); unfold CollarPortParams.r outerRadius; linarith
    have hmeet : P.collarCore (center (k, false)) = P.collarCore (center (k, true)) := by
      rw [P.collarCore_eq_joinedCore_on_disk (hlt false).le, P.collarCore_eq_joinedCore_on_disk (hlt true).le]
      exact joinedCore_child_centres_meet a k
    refine ⟨mem_univ _, mem_univ _, hmeet, ?_⟩
    unfold intersectionDerivative
    have hsheet : ∀ j : Bool,
        sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C)
          (standardCharts Plane) P.collarCore (center (k, j)) (P.collarCore (center (k, false))) =ᶠ[𝓝 (center (k, j))]
        fun w : Plane => C.chart (joinedCore a (center (k, false))).val.val (joinedCore a w).val.val := fun j => by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (hlt j)] with w hw
      change C.chart (P.collarCore (center (k, false))).val.val (P.collarCore w).val.val = _
      rw [P.collarCore_eq_joinedCore_on_disk (hlt false).le, P.collarCore_eq_joinedCore_on_disk hw.le]
    change LinearMap.det ((fderiv ℝ
      (sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C)
        (standardCharts Plane) P.collarCore (center (k, false)) (P.collarCore (center (k, false)))) (center (k, false))).coprod
      (fderiv ℝ (sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C)
        (standardCharts Plane) P.collarCore (center (k, true)) (P.collarCore (center (k, false)))) (center (k, true)))).toLinearMap ≠ 0
    rw [(hsheet false).fderiv_eq, (hsheet true).fderiv_eq]
    exact joinedCore_child_crossing_det S C hC hcover a k
  complete x y hne := by
    constructor
    · intro hxy
      have hx : ‖x‖ ≤ P.r := le_of_not_gt fun hx => hne (P.collarCore_noExteriorDoublePoints x y (Or.inl hx) hxy)
      have hy : ‖y‖ ≤ P.r := le_of_not_gt fun hy => hne (P.collarCore_noExteriorDoublePoints x y (Or.inr hy) hxy)
      let X : FiniteKinkCore.SourceDisk (childCount Q 1 a) := ⟨x, mem_closedBall_zero_iff.mpr hx⟩
      let Y : FiniteKinkCore.SourceDisk (childCount Q 1 a) := ⟨y, mem_closedBall_zero_iff.mpr hy⟩
      let v := (Q.children 1).symm a
      have H : extendedCoreDiskStage Q a X = extendedCoreDiskStage Q a Y :=
        (P.collarCore_disk X).symm.trans ((congrArg Subtype.val hxy).trans (P.collarCore_disk Y))
      rcases childDisk_coincidence_classification (Q.sign 2 v) X Y (SmoothStageLead.blockIn_injective Q 2 2 le_rfl v H) with he | ⟨j, hj⟩
      · exact (hne (congrArg Subtype.val he)).elim
      · rw [hk j] at hj
        exact ⟨0, hj.imp (fun ⟨hx', hy'⟩ => ⟨hx'.symm, hy'.symm⟩) (fun ⟨hx', hy'⟩ => ⟨hy'.symm, hx'.symm⟩)⟩
    · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hlt : ∀ j : Bool, ‖center (k, j)‖ < P.r := fun j => by have := FiniteKinkPorts.norm_center_le (k, j); unfold CollarPortParams.r outerRadius; linarith
        rw [P.collarCore_eq_joinedCore_on_disk (hlt false).le, P.collarCore_eq_joinedCore_on_disk (hlt true).le]
        exact joinedCore_child_centres_meet a k
      · have hlt : ∀ j : Bool, ‖center (k, j)‖ < P.r := fun j => by have := FiniteKinkPorts.norm_center_le (k, j); unfold CollarPortParams.r outerRadius; linarith
        rw [P.collarCore_eq_joinedCore_on_disk (hlt false).le, P.collarCore_eq_joinedCore_on_disk (hlt true).le]
        exact (joinedCore_child_centres_meet a k).symm
  simple i j _ := Subsingleton.elim i j

end CollarPortParams
end Poincare4D.A9Y
