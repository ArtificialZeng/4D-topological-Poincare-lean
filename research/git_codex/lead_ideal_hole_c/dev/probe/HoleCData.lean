import HoleCGeometry
import HoleCIndex
import HoleCFrontier
import HoleCFibres

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign
open Set Metric
open Poincare4D.BingShrinking.Whitehead (Ambient stageT)
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapCentre gapHalfWidth gapHalfWidth_pos)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint closedGap)

/-- Fixed geometric and quotient data, chosen before the tolerance. -/
structure HoleCBase (P : List Bool → Set (List Step)) (θ : List Bool → List Step → ℝ × ℝ → ℝ)
    (e : List Bool) (p : List Step) (lam₁ : ℝ) {Xc Xm : Type} [MetricSpace Xc] [MetricSpace Xm]
    (qc : ↥coreK → Xc) (qm : ↥coreK → Xm) where
  r₀ : ℝ
  δ₀ : ℝ
  L : ℝ
  r_lt : r₀ < 2
  δ_pos : 0 < δ₀
  one_lt : 1 < lam₁
  lam_lt : lam₁ < L
  L_lt : L < 1 + (2 - r₀) / 4
  L_disk : (L - 1) * gapHalfWidth e < δ₀
  L_two : L ≤ 2
  margin : ∀ (d : Bool) (r : List Step), r ≠ [] → p ++ r ∈ P (e ++ [d]) →
    ∀ x ∈ pathMap r '' stageT, ‖x.2‖ ≤ r₀
  faces : ∀ X ∈ closedHole e p, (∀ n : ℕ, SameStagePiece P n X X) →
    ∃ X₀ ∈ faceModel e, ‖X₀.2.2‖ ≤ r₀ ∧ X = lift4 (pathMap p) X₀
  disk : ∀ X ∈ placedDisk p (θ e p), (X.1, X.2.2) ∈ pathMap p '' stageT →
    X.2.1 = gapCentre e ∨ ∀ y ∈ closedGap e, δ₀ ≤ |X.2.1 - y|
  a : Xc → Xm
  a_cont : Continuous a
  a_surj : Function.Surjective a
  aq : ∀ x, a (qc x) = qm x
  k : OpenPartialHomeomorph Ambient Xc
  k_source : k.source = holeCSingletonLocus P θ e p
  k_apply : ∀ x, k x = qc (coreProj x)

variable {P : List Bool → Set (List Step)} {ρ ε κ : List Bool → ℝ}
  {W : List Bool → List Step → ℝ} {θ : List Bool → List Step → ℝ × ℝ → ℝ}
  {e : List Bool} {p : List Step} {lam₁ : ℝ}
  {Xc Xm : Type} [MetricSpace Xc] [MetricSpace Xm]
  {qc : ↥coreK → Xc} {qm : ↥coreK → Xm}

theorem exists_holeCBase (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    (hp : p ∈ P e) : ∃ L₀ : ℝ, 1 < L₀ ∧ ∀ lam₁ : ℝ, 1 < lam₁ → lam₁ < L₀ →
      ∀ {Xc Xm : Type} [MetricSpace Xc] [MetricSpace Xm] (qc : ↥coreK → Xc) (qm : ↥coreK → Xm),
        IsHoleCQuotient P θ e p qc → IsHoleModQuotient P θ e p lam₁ qm →
          Nonempty (HoleCBase P θ e p lam₁ qc qm) := by
  obtain ⟨r₀, hr, hmargin, hfaces⟩ := exists_face_margin hP hp
  obtain ⟨δ₀, hδ, hdisk⟩ := disk_in_tube hne hF hp
  let L₀ := min (min (1 + (2 - r₀) / 4) (1 + δ₀ / gapHalfWidth e)) 2
  have hj := gapHalfWidth_pos e
  refine ⟨L₀, lt_min (lt_min (by linarith) (by have := div_pos hδ hj; linarith)) (by norm_num), ?_⟩
  intro lam₁ h1 hl Xc Xm _ _ qc qm hqc hqm
  let L := (lam₁ + L₀) / 2
  have hLL : L < L₀ := by dsimp [L]; linarith
  have hlL : lam₁ < L := by dsimp [L]; linarith
  have hLr : L < 1 + (2 - r₀) / 4 := hLL.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hLd : L < 1 + δ₀ / gapHalfWidth e := hLL.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hLδ : (L - 1) * gapHalfWidth e < δ₀ := by
    have hh : L - 1 < δ₀ / gapHalfWidth e := by linarith
    simpa only [div_mul_cancel₀ _ hj.ne'] using mul_lt_mul_of_pos_right hh hj
  obtain ⟨a, ha, has, haq, -⟩ := exists_holeCFactor hP hp hfaces h1.le qc hqc qm hqm
  obtain ⟨k, hkS, hk⟩ := exists_holeCQuotientChart hP hne hρ hF hp qc hqc
  exact ⟨{
    r₀ := r₀, δ₀ := δ₀, L := L, r_lt := hr, δ_pos := hδ, one_lt := h1, lam_lt := hlL,
    L_lt := hLr, L_disk := hLδ, L_two := (hLL.trans_le (min_le_right _ _)).le,
    margin := hmargin, faces := hfaces, disk := hdisk, a := a, a_cont := ha, a_surj := has, aq := haq,
    k := k, k_source := hkS, k_apply := hk }⟩

/-- Data at one tolerance; both moduli and all four depths use the same base and factor map. -/
structure HoleCData (B : HoleCBase P θ e p lam₁ qc qm) (tol : ℝ) where
  tol_pos : 0 < tol
  ηc : ℝ
  ηm : ℝ
  ηc_pos : 0 < ηc
  ηm_pos : 0 < ηm
  modc : ∀ u ∈ Icc 0 B.L, ∀ v ∈ Icc 0 B.L, ∀ X ∈ faceModel e, ‖X.2.2‖ ≤ B.r₀ → |u-v| < ηc →
    dist (holeCParam qc e p u X) (holeCParam qc e p v X) < tol / 3
  modm : ∀ u ∈ Icc 0 B.L, ∀ v ∈ Icc 0 B.L, ∀ X ∈ faceModel e, ‖X.2.2‖ ≤ B.r₀ → |u-v| < ηm →
    dist (holeCParam qm e p u X) (holeCParam qm e p v X) < tol / 3
  K : ℕ
  smallm : ∀ d : Bool, ∀ r ∈ holeCModelIdx P e p d K, ∀ x ∈ tube3 r, ∀ y ∈ tube3 r, ∀ u ∈ Icc 0 lam₁,
    dist (holeCParam qm e p u (x.1, holeCFaceLevel e d, x.2))
      (holeCParam qm e p u (y.1, holeCFaceLevel e d, y.2)) < tol / 3
  smallc : ∀ d : Bool, ∀ r ∈ holeCModelIdx P e p d K, ∀ x ∈ tube3 r, ∀ y ∈ tube3 r,
    dist (holeCParam qc e p 1 (x.1, holeCFaceLevel e d, x.2))
      (holeCParam qc e p 1 (y.1, holeCFaceLevel e d, y.2)) < tol / 3

theorem exists_holeCData (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hF : IsDiskFamily P ρ ε κ W θ) (hp : p ∈ P e)
    (hqc : IsHoleCQuotient P θ e p qc) (hqm : IsHoleModQuotient P θ e p lam₁ qm)
    (B : HoleCBase P θ e p lam₁ qc qm) {tol : ℝ} (htol : 0 < tol) : Nonempty (HoleCData B tol) := by
  have ht : 0 < tol / 3 := by linarith
  obtain ⟨ηc, hc, hmc⟩ := exists_holeCParam_modulus qc hqc.1 e p B.r_lt.le B.L_lt.le B.L_two ht
  obtain ⟨ηm, hm, hmm⟩ := exists_holeCParam_modulus qm hqm.1 e p B.r_lt.le B.L_lt.le B.L_two ht
  have hsmallm := fun d : Bool => holeCModel_small_mod hP hne hF hp B.r_lt.le
    (B.lam_lt.le.trans B.L_lt.le) (B.lam_lt.le.trans B.L_two) B.margin qm hqm d ht
  have hsmallc := fun d : Bool => holeCModel_small_face hP hp B.r_lt.le B.margin qc hqc d ht
  choose Nm hNm using hsmallm
  choose Nc hNc using hsmallc
  let K := max (max (Nm false) (Nm true)) (max (Nc false) (Nc true))
  have hmK : ∀ d, Nm d ≤ K := by intro d; cases d <;> dsimp [K] <;> omega
  have hcK : ∀ d, Nc d ≤ K := by intro d; cases d <;> dsimp [K] <;> omega
  exact ⟨{
    tol_pos := htol, ηc := ηc, ηm := ηm, ηc_pos := hc, ηm_pos := hm,
    modc := hmc, modm := hmm, K := K, smallm := fun d => hNm d K (hmK d), smallc := fun d => hNc d K (hcK d) }⟩

namespace HoleCData
variable {B : HoleCBase P θ e p lam₁ qc qm} {tol : ℝ} (D : HoleCData B tol)
def lo : ℝ := min (D.ηc / 4) (1 / 4)
def delta : ℝ := min (min (D.ηc / 4) (1 / 4)) ((lam₁ - 1) / 4)
def gamma : ℝ := min (D.ηm / 2) (B.L - lam₁)
def s : ℝ := min (min (D.ηc / 8) (D.ηm / 8)) (min (D.lo / 2) (D.delta / 2))
def n0 (side : Bool) : ℝ := if side then 1 + D.delta / 2 else D.lo / 2
def n1 (side : Bool) : ℝ := if side then 1 + D.delta else D.lo
def n2 (side : Bool) : ℝ := if side then lam₁ else 1 - D.delta
def n3 (side : Bool) : ℝ := if side then lam₁ + D.gamma else 1 - D.delta / 2

theorem lo_pos : 0 < D.lo := lt_min (by have := D.ηc_pos; linarith) (by norm_num)
theorem delta_pos : 0 < D.delta := lt_min D.lo_pos (by have := B.one_lt; linarith)
theorem gamma_pos : 0 < D.gamma := lt_min (by have := D.ηm_pos; linarith) (by have := B.lam_lt; linarith)
theorem s_pos : 0 < D.s := lt_min (lt_min (by have := D.ηc_pos; linarith) (by have := D.ηm_pos; linarith))
  (lt_min (by have := D.lo_pos; linarith) (by have := D.delta_pos; linarith))

theorem bounds : D.lo ≤ D.ηc / 4 ∧ D.lo ≤ 1/4 ∧ D.delta ≤ D.ηc / 4 ∧ D.delta ≤ 1/4 ∧
    D.delta ≤ (lam₁-1)/4 ∧ D.gamma ≤ D.ηm/2 ∧ D.gamma ≤ B.L-lam₁ ∧
    D.s ≤ D.ηc/8 ∧ D.s ≤ D.ηm/8 ∧ D.s ≤ D.lo/2 ∧ D.s ≤ D.delta/2 := by
  dsimp [lo, delta, gamma, s]
  exact ⟨min_le_left _ _, min_le_right _ _, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _, min_le_left _ _, min_le_right _ _,
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

theorem numerical : 4*D.s < D.ηc ∧ D.gamma+2*D.s < D.ηm ∧ 2*D.s ≤ D.lo ∧ 2*D.s ≤ D.delta ∧
    2*D.lo < D.ηc ∧ 2*D.delta < D.ηc ∧ 1+2*D.delta ≤ lam₁ := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := D.bounds
  have hc := D.ηc_pos
  have hm := D.ηm_pos
  have hl := B.one_lt
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem nodes (side : Bool) : D.n0 side < D.n1 side ∧ D.n1 side < D.n2 side ∧ D.n2 side < D.n3 side ∧
    0 < D.n0 side ∧ D.n3 side ≤ B.L ∧
    (D.n3 side < 1 ∨ 1 < D.n0 side) ∧
    D.n2 side-D.n1 side ≤ 2 ∧ 2*(D.n1 side-D.n0 side) ≤ 2 ∧ 2*(D.n3 side-D.n2 side) ≤ 2 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := D.bounds
  have hp := D.lo_pos
  have hd := D.delta_pos
  have hg := D.gamma_pos
  have hl := B.one_lt
  have hL := B.lam_lt
  have htwo := B.L_two
  cases side <;> dsimp [n0,n1,n2,n3] <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by first | left; linarith | right; linarith, by linarith, by linarith, by linarith⟩

def window (side : Bool) : ℝ ≃ₜ ℝ := plH (D.nodes side).1 (D.nodes side).2.1 (D.nodes side).2.2.1

theorem window_mem (side : Bool) {t : ℝ} (ht : |t| ≤ 1) : D.window side t ∈ Icc (D.n0 side) (D.n3 side) :=
  plFun_mem (D.nodes side).1 (D.nodes side).2.1 (D.nodes side).2.2.1 ht

theorem window_lip (side : Bool) (t u : ℝ) : |D.window side t - D.window side u| ≤ 2*|t-u| := by
  exact plFun_abs_sub_le (D.nodes side).1 (D.nodes side).2.1 (D.nodes side).2.2.1
    (D.nodes side).2.2.2.2.2.2.1 (D.nodes side).2.2.2.2.2.2.2.1 (D.nodes side).2.2.2.2.2.2.2.2 t u
theorem window_valid (side : Bool) {t : ℝ} (ht : |t| ≤ 1) :
    0 < D.window side t ∧ D.window side t ≤ B.L ∧ D.window side t ≠ 1 := by
  obtain ⟨hl,hu⟩ := D.window_mem side ht
  have hn := D.nodes side
  refine ⟨hn.2.2.2.1.trans_le hl, hu.trans hn.2.2.2.2.1, ?_⟩
  intro he
  rcases hn.2.2.2.2.2.1 with hh | hh <;> rw [he] at hl hu <;> linarith

end HoleCData
namespace HoleCBase
variable (B : HoleCBase P θ e p lam₁ qc qm)
theorem aq_param (u : ℝ) (X : Ambient) :
    B.a (holeCParam qc e p u X) = holeCParam qm e p u X := B.aq _
theorem param_core {u : ℝ} (hu : u ∈ Icc 0 B.L) {X : Ambient}
    (hX : X ∈ faceModel e) (hXr : ‖X.2.2‖ ≤ B.r₀) : holeRay e p u X ∈ coreK :=
  holeRay_mem_coreK_nonneg B.r_lt.le hu.1 (hu.2.trans B.L_lt.le) (hu.2.trans B.L_two) hX hXr

theorem param_singleton (hP : IsPathDesign P) {u : ℝ} (hu : 0 < u) (huL : u ≤ B.L) (hu1 : u ≠ 1)
    {X : Ambient} (hX : X ∈ faceModel e) (hXr : ‖X.2.2‖ ≤ B.r₀) :
    holeRay e p u X ∈ holeCSingletonLocus P θ e p := by
  have hd : (u-1)*gapHalfWidth e < B.δ₀ :=
    (mul_le_mul_of_nonneg_right (by linarith : u-1 ≤ B.L-1) (gapHalfWidth_pos e).le).trans_lt B.L_disk
  exact holeRay_mem_singletonLocus hP B.r_lt.le B.disk B.δ_pos hu (huL.trans B.L_lt.le)
    (huL.trans B.L_two) hd hu1 hX hXr

theorem face_level_ne (d : Bool) : holeCFaceLevel e d ≠ gapCentre e := by
  have hj := gapHalfWidth_pos e
  have hc := gapCentre_eq e
  have hw := gapHalfWidth_eq e
  cases d <;> dsimp [holeCFaceLevel] <;> intro he <;> linarith
end HoleCBase
end Poincare4D.IdealDesign
