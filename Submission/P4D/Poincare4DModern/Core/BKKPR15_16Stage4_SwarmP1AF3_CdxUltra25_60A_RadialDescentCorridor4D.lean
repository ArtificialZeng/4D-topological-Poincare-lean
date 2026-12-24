import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_RadialTaperMeridian4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A radial descent at the selected old Case-A shell angle reaches
the common radial gap even if the different shell heights do not agree.
The entire positive-width band, rather than only its circular core,
avoids every foreign shell in a separated angular family. Transport by
the radial taper preserves this separation for the actual wide shells. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- A full four-dimensional band in the meridian coordinates:
the angular coordinates vary independently while the normal radius
decreases, without passing through the Stage-1 radial wall. -/
def cdxUltra25_radialDescentBand (τ φ δ a b : ℝ) : Set Euc4 :=
  {z | ∃ (α ψ : ℝ) (v : Euc 2),
    |α-τ| ≤ δ ∧ |ψ-φ| ≤ δ ∧ a ≤ ‖v‖ ∧ ‖v‖ ≤ b ∧
    z = torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v}

private theorem cdxUltra25_antiAngle_inj_small {a b : ℝ}
    (ha : |a| ≤ 1/4) (hb : |b| ≤ 1/4)
    (h : rotAngle2D a torusAntiE0 = rotAngle2D b torusAntiE0) : a = b := by
  have hs : Real.sin a = Real.sin b := by
    simpa [rotAngle2D_torusAntiE0] using congrArg (fun u : Euc 2 => -u 1) h
  have hπ := Real.two_le_pi
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have haI : a ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith,by linarith⟩
  have hbI : b ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith,by linarith⟩
  rw [← Real.arcsin_sin haI.1 haI.2, ← Real.arcsin_sin hbI.1 hbI.2, hs]

theorem cdxUltra25_radialDescentBand_coordinates {τ φ δ a b : ℝ}
    (_hlo : 1 < a) (hhi : b < 5/4) {z : Euc4}
    (hz : z ∈ cdxUltra25_radialDescentBand τ φ δ a b) :
    z ∈ swarmParTorusOpenDom ∧
    a ≤ ‖torusThickInvV z‖ ∧ ‖torusThickInvV z‖ ≤ b ∧
    ∃ α : ℝ, |α-τ| ≤ δ ∧ torusThickInvTheta z = rotAngle2D α torusAntiE0 := by
  obtain ⟨α,ψ,v,hα,hψ,hv₁,hv₂,rfl⟩ := hz
  have hθ : ‖rotAngle2D α torusAntiE0‖ = 1 := by rw [norm_rotAngle2D,norm_torusAntiE0]
  have hφ : ‖rotAngle2D ψ torusBaseE0‖ = 1 := by rw [norm_rotAngle2D,norm_torusBaseE0]
  have hv (i : Fin 2) : |v i| < 5/4 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt (hv₂.trans_lt hhi)
  have hI := torusThickInv_leftInverse_open hθ hφ
    ((hv 0).trans (by norm_num)) ((hv 1).trans (by norm_num))
  refine ⟨⟨hI.2.2.2,?_⟩,?_,?_,α,hα,hI.1⟩
  · simp only [Set.mem_ofPred_eq, hI.2.2.1]; exact ⟨hv 0,hv 1⟩
  · rw [hI.2.2.1]; exact hv₁
  · rw [hI.2.2.1]; exact hv₂

/-- Every normal circle of the band is present, including both ends. -/
theorem cdxUltra25_radialDescentBand_circle {τ φ δ a b R : ℝ}
    (hδ : 0 ≤ δ) (hR : a ≤ R ∧ R ≤ b) (ha : 0 ≤ a)
    (u : Euc 2) (hu : ‖u‖ = 1) :
    torusThickMap (rotAngle2D τ torusAntiE0) (rotAngle2D φ torusBaseE0)
      (R • u) ∈ cdxUltra25_radialDescentBand τ φ δ a b := by
  have hRadius : ‖R • u‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg (ha.trans hR.1),hu,mul_one]
  refine ⟨τ,φ,R • u,by simpa,by simpa,?_,?_,rfl⟩
  · rw [hRadius]; exact hR.1
  · rw [hRadius]; exact hR.2

private theorem cdxUltra25_oldShell_angle_bound
    {τ φ s ε_s ε_t0 ε_t1 : ℝ} (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (sgn : Bool) {z : Euc4}
    (hz : z ∈ s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) :
    ∃ β : ℝ, |β-τ| ≤ ε_t1 ∧ torusThickInvTheta z = rotAngle2D β torusAntiE0 := by
  rw [s2bShellPinched_image_fullThick] at hz
  obtain ⟨w,hw,rfl⟩ := hz
  have hmid := s2bShellMid_mem_and_leftInv false hp sgn (s2b_fullThick_sub_openDom hw)
  let t := tgReflY2D (!sgn) (torusThickInvV w)
  refine ⟨τ + ε_t1 * t 1,?_,hmid.2.2.2.2.2.1⟩
  have ht : |t 1| ≤ 1 := by
    have h := (s2b_fullThick_v_le_one hw).2
    dsimp [t]
    cases sgn <;> simpa [tgReflY2D] using h
  rw [add_sub_cancel_left,abs_mul,abs_of_pos hp.hεt1_pos]
  exact mul_le_of_le_one_right hp.hεt1_pos.le ht

/-- The band cannot hit a single foreign Case-A shell with a separated
central angle. It need not be below that foreign shell's radial height. -/
theorem cdxUltra25_radialDescentBand_clear_foreign
    {τ φ δ a b τ' φ' s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ' φ' s ε_s ε_t0 ε_t1)
    (hlo : 1 < a) (hhi : b < 5/4)
    (hτ : |τ| ≤ 1/16) (hδ : 0 ≤ δ) (hδ_le : δ ≤ 1/16)
    (hsep : δ + ε_t1 < |τ-τ'|) (sgn : Bool) :
    Disjoint (cdxUltra25_radialDescentBand τ φ δ a b)
      (s2bShellPinched false τ' φ' s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) := by
  rw [Set.disjoint_left]
  intro z hz hzs
  obtain ⟨_,_,_,α,hα,hαeq⟩ := cdxUltra25_radialDescentBand_coordinates hlo hhi hz
  obtain ⟨β,hβ,hβeq⟩ := cdxUltra25_oldShell_angle_bound hp sgn hzs
  have ha : |α| ≤ 1/4 := by
    have h := abs_add_le (α-τ) τ
    rw [sub_add_cancel] at h
    linarith
  have hb : |β| ≤ 1/4 := by
    have h := abs_add_le (β-τ') τ'
    rw [sub_add_cancel] at h
    linarith [hp.hτ_abs,hp.hεt1_le,hp.hεs_le]
  have heq := cdxUltra25_antiAngle_inj_small ha hb (hαeq.symm.trans hβeq)
  have hh := abs_add_le (τ-α) (α-τ')
  rw [show τ-α+(α-τ') = τ-τ' by ring,abs_sub_comm τ α,heq] at hh
  rw [heq] at hα
  linarith

/-- Own-shell clearance is radial, independent of angular width. -/
theorem cdxUltra25_radialDescentBand_clear_own
    {τ φ δ a b s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (hlo : 1 < a) (hhi : b < 5/4)
    (hgap : b < 1+ε_s-ε_t0) (sgn : Bool) :
    Disjoint (cdxUltra25_radialDescentBand τ φ δ a b)
      (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) := by
  rw [Set.disjoint_left]
  intro z hz hzs
  have hu := (cdxUltra25_radialDescentBand_coordinates hlo hhi hz).2.2.1
  have hl := cdxUltra25_oldShell_radial_lower hp sgn z hzs
  linarith

/-- Full new descent band transported to wide coordinates. All foreign
shell heights may vary. Only central angle separation, the own gap,
and the existing common radial taper threshold are used. -/
theorem cdxUltra25_taperedDescentBand_clear_shell_family
    {ι : Type} (p : ι) (τ φ s ε_s ε_t0 ε_t1 : ι → ℝ)
    (hp : ∀ q, S2BShellParams (τ q) (φ q) (s q) (ε_s q) (ε_t0 q) (ε_t1 q))
    (sgn : ι → Bool) {δ a b lo hi : ℝ}
    (hδ : 0 ≤ δ) (hδ_le : δ ≤ 1/16) (hlo : 1 < a) (hhi : b < 5/4)
    (hgap : b < 1+ε_s p-ε_t0 p)
    (hsep : ∀ q, p ≠ q → δ + ε_t1 q < |τ p-τ q|)
    (hTlo : 0 ≤ lo) (hT : lo < hi)
    (hTh : ∀ q, hi ≤ 1+ε_s q-ε_t0 q) :
    Disjoint
      (cdxUltra25_radialTaperTwist (Real.pi/2+1/8) lo hi ''
        cdxUltra25_radialDescentBand (τ p) (φ p) δ a b)
      (⋃ q, cdxUltra25_widePinchedA (τ q) (φ q) (s q) (ε_s q)
        (ε_t0 q) (ε_t1 q) (sgn q) '' swarmFullThickTorus4D) := by
  apply disjoint_iUnion_right.mpr
  intro q
  apply cdxUltra25_radialTaper_transport_caseA hTlo hT (hp q) (sgn q) (hTh q)
  by_cases heq : p = q
  · subst q
    exact cdxUltra25_radialDescentBand_clear_own (hp p) hlo hhi hgap _
  · exact cdxUltra25_radialDescentBand_clear_foreign (hp q) hlo hhi
      (hp p).hτ_abs hδ hδ_le (hsep q heq) _

/-- The sharpened angular separation supplied by the selected Case-A
plan automatically produces a positive-width descent band compatible
with a shortened exit. Its low-radius end is in the identity region
of the actual taper and below every shell. No common-height condition
on the shells is introduced. -/
theorem cdxUltra25_exists_taperedDescentBand
    {ι : Type} (p : ι) (τ φ s ε_s ε_t0 ε_t1 : ι → ℝ)
    (hp : ∀ q, S2BShellParams (τ q) (φ q) (s q) (ε_s q) (ε_t0 q) (ε_t1 q))
    (sgn : ι → Bool) {μ τ_m d : ℝ}
    (hμ : 0 < μ) (hμ_le : ∀ q, μ ≤ ε_s q-ε_t0 q)
    (hτm : 0 < τ_m) (hτm_le : τ_m ≤ 1/64)
    (hτsep : ∀ q, p ≠ q → τ_m/2 < |τ p-τ q|)
    (hεt1 : ∀ q, ε_t1 q ≤ τ_m/64)
    (hd : 0 < d) (_hd' : d ≤ 1/16)
    (hdt : d * ε_t0 p ≤ μ/4) :
    let lo := 1+μ/4
    let hi := 1+μ/2
    ∃ δ a b : ℝ, 0 < δ ∧ 1 < a ∧ a < b ∧ b < 5/4 ∧ a = lo ∧
      1+ε_s p-(1+d)*ε_t0 p < b ∧ b < 1+ε_s p-ε_t0 p ∧
      Disjoint
        (cdxUltra25_radialTaperTwist (Real.pi/2+1/8) lo hi ''
          cdxUltra25_radialDescentBand (τ p) (φ p) δ a b)
        (⋃ q, cdxUltra25_widePinchedA (τ q) (φ q) (s q) (ε_s q)
          (ε_t0 q) (ε_t1 q) (sgn q) '' swarmFullThickTorus4D) ∧
      ∀ u : Euc 2, ‖u‖ = 1 →
        torusThickMap (rotAngle2D (τ p) torusAntiE0) (rotAngle2D (φ p) torusBaseE0)
          (a • u) ∈
          cdxUltra25_radialTaperTwist (Real.pi/2+1/8) lo hi ''
            cdxUltra25_radialDescentBand (τ p) (φ p) δ a b := by
  intro lo hi
  let δ := τ_m / 64
  let a := lo
  let b := 1+ε_s p-(1+d/2)*ε_t0 p
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have ha : 1 < a := by dsimp [a,lo]; linarith
  have hdε : 0 < d*ε_t0 p := mul_pos hd (hp p).hεt0_pos
  have hGap : b < 1+ε_s p-ε_t0 p := by dsimp [b]; linarith [hdε]
  have hGap' : 1+ε_s p-(1+d)*ε_t0 p < b := by dsimp [b]; linarith [hdε]
  have hb : b < 5/4 := by linarith [(hp p).hεs_le,(hp p).hεt0_pos]
  have hab : a < b := by dsimp [a,b,lo]; linarith [hμ_le p,hdt]
  have hδle : δ ≤ 1/16 := by dsimp [δ]; linarith
  have hsep : ∀ q, p ≠ q → δ + ε_t1 q < |τ p-τ q| := by
    intro q hq
    dsimp [δ]
    linarith [hτsep q hq,hεt1 q]
  have htlo : 0 ≤ lo := by dsimp [lo]; linarith
  have hthi : lo < hi := by dsimp [lo,hi]; linarith
  have hth : ∀ q, hi ≤ 1+ε_s q-ε_t0 q := by
    intro q
    dsimp [hi]
    linarith [hμ_le q]
  refine ⟨δ,a,b,hδ,ha,hab,hb,rfl,hGap',hGap,
    cdxUltra25_taperedDescentBand_clear_shell_family p τ φ s ε_s ε_t0 ε_t1 hp sgn
      hδ.le hδle ha hb hGap hsep htlo hthi hth,?_⟩
  intro u hu
  let z := torusThickMap (rotAngle2D (τ p) torusAntiE0) (rotAngle2D (φ p) torusBaseE0) (a • u)
  have hz := cdxUltra25_radialDescentBand_circle (τ := τ p) (φ := φ p)
    hδ.le (show a ≤ a ∧ a ≤ b from ⟨le_rfl,hab.le⟩) (by linarith : 0 ≤ a) u hu
  refine ⟨z,hz,?_⟩
  have hRad : ‖torusThickInvV z‖ ≤ lo :=
    (cdxUltra25_radialDescentBand_coordinates ha (show a < 5/4 from hab.trans hb)
      (cdxUltra25_radialDescentBand_circle (τ := τ p) (φ := φ p) hδ.le
        (show a ≤ a ∧ a ≤ a from ⟨le_rfl,le_rfl⟩) (by linarith : 0 ≤ a) u hu)).2.2.1
  exact cdxUltra25_radialTaperTwist_eq_id _ htlo hthi hRad

#print axioms cdxUltra25_radialDescentBand_coordinates
#print axioms cdxUltra25_radialDescentBand_circle
#print axioms cdxUltra25_radialDescentBand_clear_foreign
#print axioms cdxUltra25_radialDescentBand_clear_own
#print axioms cdxUltra25_taperedDescentBand_clear_shell_family
#print axioms cdxUltra25_exists_taperedDescentBand

end Poincare4DModern.Core
