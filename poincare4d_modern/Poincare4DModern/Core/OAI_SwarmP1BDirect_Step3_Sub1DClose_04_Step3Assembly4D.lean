import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_02_Prop181Interface4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03B1_DualCoreRooms4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_01_GenPosAndHopHelpers4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_P181_02B1_CollarRestoreAndPushContract4D

/-!
# Pillar 1B Direct V2 Step 3A — BKKPR Prop. 18.1 Step 3 Assembly Theorem (`k = 3`)
(`OAI_SwarmP1BDirect_Step3_Sub1DClose_04_Step3Assembly4D`)

Assembles literal **`P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate`** (`Step3_Sub1DClose_02`)
by executing the complete countable locally-finite global `(-)`-side separation driver (`Nat.rec`
over `enum : P1BStep3Step3NegIdx P2 → ℕ` + inner `Finset.induction` over colliding pairs `(a, b)`
with `enum a < enum b` + immediate `enum c + 1` stabilization + zero-blowup mixed-chain jump
`(12, 40) + 2*(12, 40) = (36, 120) ≤ (48, 499)`), reducing Step 3 to **`k = 3`** named pieces:

1. **`P1BStep3Step3_P1_NegGenPosAndHandleRooms`**: global general position of `P2.G7_neg` at
   `(12, 40)` plus globally pairwise-disjoint private open handle rooms `Ω_h` at `(3, 10)`.
2. **`P1BStep3Step3_P2_Half2FPlusAndHandleSlots`**: simultaneous Half-2 contraction of `P2.G7_pos₂`
   into balanced `F7_pos` at `(3, 10)` together with `M_h h` pairwise-disjoint concrete height-2
   dual slots `(T_slot, D_slot)` per handle inside `Ω_h h`.
3. **`P1BStep3Step3_P3_SinglePairSlotClear`**: single-pair Stage-3 clearing of one colliding
   `(-)`-side pair `(a, b)` using ONE live slot on `handle(b)` while protecting `K_prot` (all
   other caps, `F7_pos`, and other-handle slots) and shrinking remaining slots on `handle(b)`
   in place.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Step 3 Indices, Mixed-Chain Rooms, and Boundary Disjointness -/

section Step3IndicesAndRooms

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Index type of all `(-)`-side Stage-6 terminal outlets across all `k : OG.κ`. -/
abbrev P1BStep3Step3NegIdx (P2 : P1BStep3Prop181Step2Data D H5) :=
  Σ k : OG.κ, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}

/-- Index type of all `(+)`-side Stage-6 terminal outlets across all `k : OG.κ`. -/
abbrev P1BStep3Step3PosIdx (P2 : P1BStep3Prop181Step2Data D H5) :=
  Σ k : OG.κ, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}

/-- Index type of all `(-)`-side Stage-2 handles `(l, i₁, i₂)` (`isPlus2 i₂ = false`). -/
abbrev P1BStep3Step3HandleIdx (P2 : P1BStep3Prop181Step2Data D H5) :=
  P1BStep3UniDualMinusStage3Idx P2

/-- Owning `(-)`-side Stage-2 handle `(k, i₁, i₂)` of a `(-)`-side terminal `a`. -/
def p1bStep3_step3_negHandleOf (P2 : P1BStep3Prop181Step2Data D H5)
    (a : P1BStep3Step3NegIdx P2) : P1BStep3Step3HandleIdx P2 :=
  let σ := (P2.dec₂ a.1).terminalToSigma a.2.1
  ⟨a.1, σ.1.1, ⟨σ.1.2.1, a.2.2⟩⟩

/-- Open mixed-chain ball of radius `(m_eps, m_del)` around `T6`'s anchor collar point. -/
def p1bStep3_step3_mixedBall {k : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D H5.U k) (m_eps m_del : ℕ) : Set M :=
  {x : M | P1BStep3MixedChain r ε m_eps m_del x (T6.collar.collarMap p1bStep3_t6_anchorCollarPt)}

lemma p1bStep3_step3_mixedBall_isOpen {k : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D H5.U k) {m_eps m_del : ℕ} (h : 1 ≤ m_eps ∨ 1 ≤ m_del) :
    IsOpen (p1bStep3_step3_mixedBall T6 m_eps m_del) :=
  p1bStep3_mixedChain_isOpen_left P.continuous_r h _

lemma p1bStep3_step3_mixedBall_mono {k : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D H5.U k) {a₁ b₁ a₂ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    p1bStep3_step3_mixedBall T6 a₁ b₁ ⊆ p1bStep3_step3_mixedBall T6 a₂ b₂ :=
  fun _ hx => p1bStep3_mixedChain_mono ha hb hx

lemma p1bStep3_step3_H5U_sub_mixedBall {k : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D H5.U k) {m_eps m_del : ℕ} (hd : 1 ≤ m_del) :
    H5.U k ⊆ p1bStep3_step3_mixedBall T6 m_eps m_del :=
  fun _ hx => p1bStep3_mixedChain_mono (Nat.zero_le _) hd (p1bStep3_mixedChain_of_mem_H5U T6 hx)

/-- Zero-blowup mixed-chain jump update: jumping from `S_orig ⊆ B(k, a_s, b_s)` across a hit
`x₀ ∈ S_orig ∩ S_tgt` into `B(l, a_t, b_t)` lands inside `B(k, a_s + 2*a_t, b_s + 2*b_t)`. -/
lemma p1bStep3_step3_mixedJump_update
    {k l : OG.κ} (T6k : P1BDirectRerootedSixLevel D H5.U k) (T6l : P1BDirectRerootedSixLevel D H5.U l)
    {a_s b_s a_t b_t : ℕ} {S_orig S_curr S_next S_tgt : Set M}
    (hOrig : S_orig ⊆ p1bStep3_step3_mixedBall T6k a_s b_s)
    (hTgt : S_tgt ⊆ p1bStep3_step3_mixedBall T6l a_t b_t)
    (hCurr : S_curr ⊆ p1bStep3_step3_mixedBall T6k (a_s + 2 * a_t) (b_s + 2 * b_t))
    (hHit : (S_orig ∩ S_tgt).Nonempty)
    (hNext : S_next ⊆ S_curr ∪ p1bStep3_step3_mixedBall T6l a_t b_t) :
    S_next ⊆ p1bStep3_step3_mixedBall T6k (a_s + 2 * a_t) (b_s + 2 * b_t) := by
  obtain ⟨x₀, hx₀_o, hx₀_t⟩ := hHit
  intro y hy
  rcases hNext hy with hyC | hyR
  · exact hCurr hyC
  · exact p1bStep3_mixedChain_mono (by omega) (by omega)
      (p1bStep3_mixedChain_jump (hOrig hx₀_o) (hTgt hx₀_t) hyR)

/-- Union of all OTHER `(-)`-side Stage-2 subtrees `h₂(i₁', i₂')` inside the same tower `T6₂ h.1`. -/
def p1bStep3_step3_otherMinusH2 (P2 : P1BStep3Prop181Step2Data D H5)
    (h : P1BStep3Step3HandleIdx P2) : Set M :=
  ⋃ (i₁' : (P2.dec₂ h.1).r₁.Outlet)
    (i₂' : {i₂' : ((P2.dec₂ h.1).r₂ i₁').Outlet // (P2.dec₂ h.1).isPlus2 i₂' = false})
    (_ : (⟨i₁', i₂'⟩ : Σ i₁', {i₂' : ((P2.dec₂ h.1).r₂ i₁').Outlet // (P2.dec₂ h.1).isPlus2 i₂' = false}) ≠
        ⟨h.2.1, h.2.2⟩),
    (P2.T6₂ h.1).Φ '' ((P2.dec₂ h.1).h₂ i₁' i₂'.1).support

lemma p1bStep3_step3_negIdx_countable (P2 : P1BStep3Prop181Step2Data D H5) :
    Countable (P1BStep3Step3NegIdx P2) := by
  have : Countable (Σ k : OG.κ, (P2.T6₂ k).tower.Terminal) :=
    p1bStep3_t6_terminals_countable P2.T6₂
  let f : P1BStep3Step3NegIdx P2 → Σ k : OG.κ, (P2.T6₂ k).tower.Terminal := fun a => ⟨a.1, a.2.1⟩
  have hf : Function.Injective f := by
    rintro ⟨k₁, ⟨t₁, h₁⟩⟩ ⟨k₂, ⟨t₂, h₂⟩⟩ heq
    simp only [f, Sigma.mk.inj_iff] at heq
    rcases heq with ⟨rfl, hheq⟩
    cases eq_of_heq hheq
    rfl
  exact hf.countable

lemma p1bStep3_step3_outlet_bdyCore_eq {k : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D H5.U k) (t : T6.tower.Terminal)
    (F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      (T6.tower.terminalBoundary t) T6.Φ (T6.D_o t) (T6.U_mod t)) :
    F.disc.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ = 1} =
      T6.Φ '' (T6.tower.terminalBoundary t).support := by
  ext y; constructor
  · rintro ⟨u, hu1, rfl⟩
    let p : complexTwoSpace := (complexToEuc2CLE_A8.symm u.1, 0)
    have hp_att : p ∈ attachingCircle :=
      attachingCircle_iff.mpr ⟨by simp only [p, complexToEuc2CLE_A8_symm_norm]; exact hu1, rfl⟩
    have hp_euc : complexTwoToEuc4CLE_A8 p = handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [p, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
    have hcol := F.collar.self_of_nhdsSet hp_att
    change T6.Φ ((T6.tower.terminalBoundary t).chart p) =
      F.disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
    rw [hp_euc, F.disc.disc.extMap_eq] at hcol
    exact ⟨_, ⟨p, hp_att, rfl⟩, hcol⟩
  · rintro ⟨_, ⟨p, hp_att, rfl⟩, rfl⟩
    have hp := attachingCircle_iff.mp hp_att
    let u : ClosedD2 := ⟨complexToEuc2CLE_A8 p.1,
      by rw [mem_closedBall_zero_iff, complexToEuc2CLE_A8_norm, hp.1]⟩
    have hu1 : ‖(u : Euc 2)‖ = 1 := by simp [u, hp.1]
    have hp_euc : complexTwoToEuc4CLE_A8 p = handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [u, complexTwoToEuc4CLE_A8_apply, handleToEuc4, hp.2]
    have hcol := F.collar.self_of_nhdsSet hp_att
    change T6.Φ ((T6.tower.terminalBoundary t).chart p) =
      F.disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
    rw [hp_euc, F.disc.disc.extMap_eq] at hcol
    exact ⟨u, hu1, hcol.symm⟩

end Step3IndicesAndRooms

/-! ## Section 2 — Concrete Handle Dual-Slot Environments and Global `(-)`-Side Family -/

section Step3SlotAndNegFamily

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Global general-position, body-clear, obstacle-clear, `(m_eps, m_del)`-mixed-chain bounded
family of `(-)`-side balanced outlet disks on `P2.T6₂`. -/
structure P1BStep3Step3NegFamily (P2 : P1BStep3Prop181Step2Data D H5) (m_eps m_del : ℕ) where
  cap : ∀ a : P1BStep3Step3NegIdx P2,
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ a.1).tower.terminalBoundary a.2.1) (P2.T6₂ a.1).Φ
      ((P2.T6₂ a.1).D_o a.2.1) ((P2.T6₂ a.1).U_mod a.2.1)
  open_own : ∀ (a : P1BStep3Step3NegIdx P2) (u : Euc2), ‖u‖ < 1 →
    (cap a).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ a.1).baseCarrier
  foreign_base : ∀ (a : P1BStep3Step3NegIdx P2) (l : OG.κ), l ≠ a.1 →
    Disjoint (range (cap a).disc.disc.core) (P2.T6₂ l).baseCarrier
  obs_clear : ∀ a : P1BStep3Step3NegIdx P2,
    Disjoint (range (cap a).disc.disc.core) OG.obstacleWExt
  mixed : ∀ a : P1BStep3Step3NegIdx P2,
    range (cap a).disc.disc.core ⊆ p1bStep3_step3_mixedBall (P2.T6₂ a.1) m_eps m_del
  transv : ∀ (a b : P1BStep3Step3NegIdx P2) (x y : ClosedD2),
    (a, x) ≠ (b, y) → (cap a).disc.disc.core x = (cap b).disc.disc.core y →
    ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (cap a).disc.disc) (discCoreMap4D (cap b).disc.disc) x.1 y.1 ≠ 0 ∧
    IsManifoldTransverseAt 4
      (discCoreMap4D (cap a).disc.disc) (discCoreMap4D (cap b).disc.disc) x.1 y.1
  fin_dp : ∀ a b : P1BStep3Step3NegIdx P2,
    {p : ClosedD2 × ClosedD2 | (a, p.1) ≠ (b, p.2) ∧
      (cap a).disc.disc.core p.1 = (cap b).disc.disc.core p.2}.Finite
  no_triple : ∀ (a b c : P1BStep3Step3NegIdx P2) (x y z : ClosedD2),
    (a, x) ≠ (b, y) → (a, x) ≠ (c, z) → (b, y) ≠ (c, z) →
    (cap a).disc.disc.core x = (cap b).disc.disc.core y →
    (cap a).disc.disc.core x ≠ (cap c).disc.disc.core z

def P1BStep3Step3NegFamily.mono {P2 : P1BStep3Prop181Step2Data D H5}
    {a₁ b₁ a₂ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (F : P1BStep3Step3NegFamily P2 a₁ b₁) :
    P1BStep3Step3NegFamily P2 a₂ b₂ where
  cap := F.cap
  open_own := F.open_own
  foreign_base := F.foreign_base
  obs_clear := F.obs_clear
  mixed := fun a => (F.mixed a).trans (p1bStep3_step3_mixedBall_mono (P2.T6₂ a.1) ha hb)
  transv := F.transv
  fin_dp := F.fin_dp
  no_triple := F.no_triple

lemma P1BStep3Step3NegFamily.locallyFinite {P2 : P1BStep3Prop181Step2Data D H5}
    {m_eps m_del : ℕ} (he : 2 * m_eps ≤ 98) (hd : 2 * m_del ≤ 1000)
    (F : P1BStep3Step3NegFamily P2 m_eps m_del) :
    LocallyFinite (fun a : P1BStep3Step3NegIdx P2 => range (F.cap a).disc.disc.core) :=
  p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂
    (I := fun k => {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false})
    he hd (fun k t => range (F.cap ⟨k, t⟩).disc.disc.core)
    (fun k t _ hx => F.mixed ⟨k, t⟩ hx)

/-- Concrete per-handle Stage-2 exterior dual environment matching the exact contract of
compiled `p1bStep3_p181_slot_split_surfaceDualSpheres` (`UniDual_P181_02B1`). -/
structure P1BStep3Step3HandleDualEnv
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (Ω_h : Set M) where
  b₂' : FramedDiskBoundary M OG.obstacleWExt
  S₂' : SmoothModelSurfaceStage4D b₂'
  j' : Fin S₂'.toThickened.genus
  S_B : SmoothModelSurfaceStage4D (S₂'.toThickened.basisB j')
  ε_ext : ℝ
  α_ext : ℝ
  ρ_ext : ℝ
  Λ_c : ℝ
  δ_B : ℝ
  δ_B' : ℝ
  ρ_tor : ℝ
  lam_tor : ℝ
  hε0 : 0 < ε_ext
  hρext0 : 0 < ρ_ext
  hρext32 : ρ_ext ≤ 1 / 32
  hΛc0 : 0 < Λ_c
  hδB8 : δ_B ≤ 1 / 8
  hδB'4 : δ_B' ≤ δ_B / 4
  hlam0 : 0 < lam_tor
  hlam1 : lam_tor ≤ 1
  b_ext : FramedDiskBoundary M OG.obstacleWExt
  D_ext : SmoothCap4D b_ext
  hDext_R3 : ∀ y ∈ range D_ext.disc.framing,
    y ∈ T6.Φ '' (dec.r₃ i₁ i₂).surface.image → y ∈ S_B.toThickened.coreSurface
  hDext_formula : ∀ p : StandardHandle,
    D_ext.disc.framing p =
      S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext (extAffMerid (handleToEuc4 p)))
  hDext_hits : ∀ s : ℝ, (hs : |s| ≤ 1 / 8) →
    let u_hit : Euc2 := extMeridHitPt ε_ext Λ_c ρ_ext s
    let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], mem_closedBall_zero_iff.mpr (by
      have hsq : ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ^ 2 = s ^ 2 := by
        rw [euc2_norm_sq_expand]; simp
      have hs1 : s ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![0, s] : Euc2)])⟩
    1 - δ_B' < ‖u_hit‖ ∧ ‖u_hit‖ < 1 ∧
    D_ext.disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) =
      S_B.baseMap (euc2ProdToEuc4 (u_hit, 0)) ∧
    (∀ (x : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface →
      D_ext.disc.framing (x, v_s) = y →
      x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_hit, 0))) ∧
    IsManifoldTransverseAt 4
      (fun x : Euc2 => S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
        (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
      (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_hit
  hSB_collar_r3 : ∀ u : Euc2, (hu_lo : 1 - δ_B / 4 ≤ ‖u‖) → ‖u‖ ≤ 1 →
    have hu_pos : 0 < ‖u‖ := by linarith only [hu_lo, hδB8]
    have hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
    let z_u : ℂ := (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
      (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
        ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
    z_u ∈ (dec.r₃ i₁ i₂).surface.sites.puncturedDisk ∧
    (‖u‖ < 1 → z_u ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2)) ∧
    S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
      T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization ((dec.r₃ i₁ i₂).surface.sites.planeInclusion z_u))
  huInv_open : ∀ U : Set Euc2, IsOpen U → (∀ u ∈ U, 1 - δ_B / 4 < ‖u‖ ∧ ‖u‖ < 1) →
    IsOpen ((fun u : Euc2 =>
      if hu : ‖u‖ = 0 then (0 : ℂ) else
      let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)),
          inv_mul_cancel₀ hu]
      (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val) '' U)
  hOff_core : ∀ (u_p v_p : Euc2), 1 - δ_B' < ‖u_p‖ → ‖u_p‖ < 1 → ‖v_p‖ ≤ 1 → v_p ≠ 0 →
    S_B.baseMap (euc2ProdToEuc4 (u_p, v_p)) ∉ T6.Φ '' (dec.r₃ i₁ i₂).surface.image

/-- One concrete live height-2 dual slot `(T_slot, D_slot)` inside `env`. -/
structure P1BStep3Step3HandleSlot
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {Ω_h : Set M}
    (env : P1BStep3Step3HandleDualEnv T6 dec i₁ i₂ Ω_h) where
  α_slot : ℝ
  ρ_slot : ℝ
  hα_slot : |α_slot| ≤ 1 / 16
  hρ_slot0 : 0 < ρ_slot
  hρ_slot32 : ρ_slot ≤ 1 / 32
  b_slot : FramedDiskBoundary M OG.obstacleWExt
  T_slot : SmoothModelGrope4D b_slot 2
  D_slot : SmoothCap4D b_slot
  hDslot_inj : Function.Injective D_slot.disc.framing
  hDslot_rng_ext : range D_slot.disc.framing ⊆ range env.D_ext.disc.framing
  hDslot_fr : ∀ p : StandardHandle,
    D_slot.disc.framing p = (env.D_ext.subCap hα_slot hρ_slot0 hρ_slot32).disc.framing p
  hDslot_open_disj_T :
    Disjoint (D_slot.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) T_slot.carrier
  hTslot_open_disj_D : Disjoint T_slot.openCapsCarrier (range D_slot.disc.framing)
  hTslot_sub : T_slot.carrier ⊆ Ω_h \ T6.Φ '' (dec.r₃ i₁ i₂).surface.image
  hDslot_sub : range D_slot.disc.framing ⊆ Ω_h
  hSlot_disj_h3_axis : ∀ i₃ : (dec.r₃ i₁ i₂).Outlet,
    Disjoint (T_slot.carrier ∪ range D_slot.disc.framing)
      (T6.Φ '' ((dec.h₃ i₁ i₂ i₃).support ∪
        (dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.axisCircles))

def P1BStep3Step3HandleSlot.closedCarrier
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet} {Ω_h : Set M}
    {env : P1BStep3Step3HandleDualEnv T6 dec i₁ i₂ Ω_h}
    (S : P1BStep3Step3HandleSlot env) : Set M :=
  S.T_slot.carrier ∪ range S.D_slot.disc.framing

lemma P1BStep3Step3HandleSlot.isCompact_closedCarrier
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet} {Ω_h : Set M}
    {env : P1BStep3Step3HandleDualEnv T6 dec i₁ i₂ Ω_h}
    (S : P1BStep3Step3HandleSlot env) : IsCompact S.closedCarrier :=
  ((SmoothModelGrope4D.isCompact_bodyCarrier S.T_slot).union
    (SmoothModelGrope4D.isCompact_capsCarrier S.T_slot)).union
    (isCompact_range S.D_slot.disc.framing.continuous)

lemma P1BStep3Step3HandleSlot.closedCarrier_sub_room
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet} {Ω_h : Set M}
    {env : P1BStep3Step3HandleDualEnv T6 dec i₁ i₂ Ω_h}
    (S : P1BStep3Step3HandleSlot env) : S.closedCarrier ⊆ Ω_h :=
  union_subset (S.hTslot_sub.trans sdiff_subset) S.hDslot_sub

end Step3SlotAndNegFamily

/-! ## Section 3 — The `k = 3` Named Pieces for Prop. 18.1 Step 3 -/

section Step3NamedPieces

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- **Piece 1 Output (`P1BStep3Step3PrepData`)**: Boundary-shrunk `(+)`-side height-2 gropes
`G7_pos_sh`, global general-position `(-)`-side family `F₀` at `(12, 40)`, and globally
pairwise-disjoint private open handle rooms `Ω_h` at `(3, 10)` containing each handle's core
and `G7_pos_sh` while avoiding `OG.obstacleWExt`, foreign `baseCarrier`, other `(-)`-side Stage-2
subtrees, and ALL `range (F₀.cap a).core`. -/
structure P1BStep3Step3PrepData (P2 : P1BStep3Prop181Step2Data D H5) where
  G7_pos_sh : ∀ p : P1BStep3Step3PosIdx P2,
    P1BStep3OutletHeight2Grope P.orient OG.obstacleWExt
      ((P2.T6₂ p.1).tower.terminalBoundary p.2.1) (P2.T6₂ p.1).Φ
  G7_pos_sh_pw : Pairwise fun p₁ p₂ : P1BStep3Step3PosIdx P2 =>
    Disjoint (G7_pos_sh p₁).grope.carrier (G7_pos_sh p₂).grope.carrier
  G7_pos_sh_open_own : ∀ p : P1BStep3Step3PosIdx P2,
    Disjoint ((G7_pos_sh p).grope.carrier \ range (G7_pos_sh p).b.map) (P2.T6₂ p.1).baseCarrier
  F₀ : P1BStep3Step3NegFamily P2 12 40
  Ω_h : P1BStep3Step3HandleIdx P2 → Set M
  Ω_h_open : ∀ h, IsOpen (Ω_h h)
  Ω_h_core : ∀ h, p1bStep3_uniDual_dualCoreCompact P2 h ⊆ Ω_h h
  Ω_h_pos : ∀ p : P1BStep3Step3PosIdx P2,
    (G7_pos_sh p).grope.carrier ⊆ Ω_h (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 p.1 p.2)
  Ω_h_mixed : ∀ h, Ω_h h ⊆ p1bStep3_step3_mixedBall (P2.T6₂ h.1) 3 10
  Ω_h_obs : ∀ h, Disjoint (Ω_h h) OG.obstacleWExt
  Ω_h_foreign_base : ∀ h m, h.1 ≠ m → Disjoint (Ω_h h) (P2.T6₂ m).baseCarrier
  Ω_h_otherMinusH2 : ∀ h, Disjoint (Ω_h h) (p1bStep3_step3_otherMinusH2 P2 h)
  Ω_h_disj_F0 : ∀ h a, Disjoint (Ω_h h) (range (F₀.cap a).disc.disc.core)
  Ω_h_pw : Pairwise fun h₁ h₂ => Disjoint (Ω_h h₁) (Ω_h h₂)

/-- **Piece 2 Output (`P1BStep3Step3Half2SlotsData`)**: Final balanced `(+)`-side caps `F7_pos`
at `(3, 10)` plus `M_h h` pairwise-disjoint live height-2 dual slots per handle inside `Ω_h h`,
all mutually disjoint and disjoint from `F7_pos` and `F₀`. -/
structure P1BStep3Step3Half2SlotsData
    (P2 : P1BStep3Prop181Step2Data D H5)
    (Prep : P1BStep3Step3PrepData P2)
    (M_h : P1BStep3Step3HandleIdx P2 → ℕ) where
  F7_pos : ∀ p : P1BStep3Step3PosIdx P2,
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ p.1).tower.terminalBoundary p.2.1) (P2.T6₂ p.1).Φ
      ((P2.T6₂ p.1).D_o p.2.1) ((P2.T6₂ p.1).U_mod p.2.1)
  F7_pos_open_own : ∀ (p : P1BStep3Step3PosIdx P2) (u : Euc2), ‖u‖ < 1 →
    (F7_pos p).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ p.1).baseCarrier
  F7_pos_foreign_base : ∀ (p : P1BStep3Step3PosIdx P2) (l : OG.κ), l ≠ p.1 →
    Disjoint (range (F7_pos p).disc.disc.core) (P2.T6₂ l).baseCarrier
  F7_pos_obs : ∀ p : P1BStep3Step3PosIdx P2,
    Disjoint (range (F7_pos p).disc.disc.core) OG.obstacleWExt
  F7_pos_pw : Pairwise fun p₁ p₂ : P1BStep3Step3PosIdx P2 =>
    Disjoint (range (F7_pos p₁).disc.disc.core) (range (F7_pos p₂).disc.disc.core)
  F7_pos_mixed : ∀ p : P1BStep3Step3PosIdx P2,
    range (F7_pos p).disc.disc.core ⊆ p1bStep3_step3_mixedBall (P2.T6₂ p.1) 3 10
  F7_pos_disj_F0 : ∀ (p : P1BStep3Step3PosIdx P2) (a : P1BStep3Step3NegIdx P2),
    Disjoint (range (F7_pos p).disc.disc.core) (range (Prep.F₀.cap a).disc.disc.core)
  env : ∀ h : P1BStep3Step3HandleIdx P2,
    P1BStep3Step3HandleDualEnv (P2.T6₂ h.1) (P2.dec₂ h.1) h.2.1 h.2.2.1 (Prep.Ω_h h)
  slots : ∀ h : P1BStep3Step3HandleIdx P2, Fin (M_h h) → P1BStep3Step3HandleSlot (env h)
  slots_pw_same : ∀ h, Pairwise fun q₁ q₂ : Fin (M_h h) =>
    Disjoint (slots h q₁).closedCarrier (slots h q₂).closedCarrier
  slots_disj_F7_pos : ∀ h (q : Fin (M_h h)) (p : P1BStep3Step3PosIdx P2),
    Disjoint (slots h q).closedCarrier (range (F7_pos p).disc.disc.core)
  slots_disj_F0 : ∀ h (q : Fin (M_h h)) (a : P1BStep3Step3NegIdx P2),
    Disjoint (slots h q).closedCarrier (range (Prep.F₀.cap a).disc.disc.core)

end Step3NamedPieces

/-- **Named Piece `P₁` (`P1BStep3Step3_P1_NegGenPosAndHandleRooms`)**:
Builds global general-position `(-)`-side caps `F₀` at `(12, 40)` and globally pairwise-disjoint
private open handle rooms `Ω_h` at `(3, 10)` from `P2 : P1BStep3Prop181Step2Data`. -/
def P1BStep3Step3_P1_NegGenPosAndHandleRooms : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (P2 : P1BStep3Prop181Step2Data D H5),
    Nonempty (P1BStep3Step3PrepData P2)

/-- **Named Piece `P₂` (`P1BStep3Step3_P2_Half2FPlusAndHandleSlots`)**:
Simultaneously contracts `P2.G7_pos₂ → F7_pos` at `(3, 10)` and supplies `M_h h` pairwise-disjoint
concrete height-2 dual slots per handle inside `Prep.Ω_h h`. -/
def P1BStep3Step3_P2_Half2FPlusAndHandleSlots : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (P2 : P1BStep3Prop181Step2Data D H5)
    (Prep : P1BStep3Step3PrepData P2)
    (M_h : P1BStep3Step3HandleIdx P2 → ℕ),
    Nonempty (P1BStep3Step3Half2SlotsData P2 Prep M_h)

/-- **Named Piece `P₃` (`P1BStep3Step3_P3_SinglePairSlotClear`)**:
Clears one colliding `(-)`-side pair `(a, b)` (`a ≠ b`) inside `Ω_room ⊇ range G.core ∪ H5.U b.1 ∪ Ω_h h`
using ONE live slot `S_use` on `h := negHandleOf P2 b`, while protecting closed `K_prot`,
preserving `O_X ⊇ X_keep` pointwise + germ-wise, and shrinking all remaining live slots `S_oth`
on handle `h` in place off `range C'.core`. -/
def P1BStep3Step3_P3_SinglePairSlotClear : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (P2 : P1BStep3Prop181Step2Data D H5)
    {a b : P1BStep3Step3NegIdx P2} (_hab : a ≠ b)
    (C : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ a.1).tower.terminalBoundary a.2.1) (P2.T6₂ a.1).Φ
      ((P2.T6₂ a.1).D_o a.2.1) ((P2.T6₂ a.1).U_mod a.2.1))
    (_hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.disc.core p.1 = C.disc.disc.core p.2}.Finite)
    (_hC_open_own : ∀ u : Euc2, ‖u‖ < 1 →
      C.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ a.1).baseCarrier)
    (_hC_foreign : ∀ m, m ≠ a.1 → Disjoint (range C.disc.disc.core) (P2.T6₂ m).baseCarrier)
    (_hC_obs : Disjoint (range C.disc.disc.core) OG.obstacleWExt)
    (G : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ b.1).tower.terminalBoundary b.2.1) (P2.T6₂ b.1).Φ
      ((P2.T6₂ b.1).D_o b.2.1) ((P2.T6₂ b.1).U_mod b.2.1))
    (_hG_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ G.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite)
    (_hG_open_own : ∀ u : Euc2, ‖u‖ < 1 →
      G.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ b.1).baseCarrier)
    (_hG_foreign : ∀ m, m ≠ b.1 → Disjoint (range G.disc.disc.core) (P2.T6₂ m).baseCarrier)
    (_hG_obs : Disjoint (range G.disc.disc.core) OG.obstacleWExt)
    (_hCG_fin : {p : ClosedD2 × ClosedD2 | C.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite)
    (_hCG_transv : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
      manifoldTransverseSign4D P.orient
        (discCoreMap4D C.disc.disc) (discCoreMap4D G.disc.disc) x.1 y.1 ≠ 0)
    (_hCG_simple_C : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ∀ v : ClosedD2, C.disc.disc.core v = C.disc.disc.core x → v = x)
    (_hCG_simple_G : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ∀ w : ClosedD2, G.disc.disc.core w = G.disc.disc.core y → w = y)
    {Ω_room Ω_h K_prot X_keep : Set M}
    (_hΩ_open : IsOpen Ω_room)
    (_hΩh_open : IsOpen Ω_h)
    (_hΩh_obs : Disjoint Ω_h OG.obstacleWExt)
    (_hG_Ω : range G.disc.disc.core ⊆ Ω_room)
    (_hU_Ω : H5.U b.1 ⊆ Ω_room)
    (_hΩh_Ω : Ω_h ⊆ Ω_room)
    (env : P1BStep3Step3HandleDualEnv (P2.T6₂ b.1) (P2.dec₂ b.1)
      ((P2.dec₂ b.1).terminalToSigma b.2.1).1.1
      ((P2.dec₂ b.1).terminalToSigma b.2.1).1.2.1 Ω_h)
    (S_use : P1BStep3Step3HandleSlot env)
    {M_oth : ℕ}
    (S_oth : Fin M_oth → P1BStep3Step3HandleSlot env)
    (_hS_use_oth : ∀ q, Disjoint S_use.closedCarrier (S_oth q).closedCarrier)
    (_hS_oth_pw : Pairwise fun q₁ q₂ => Disjoint (S_oth q₁).closedCarrier (S_oth q₂).closedCarrier)
    (_hS_use_CG : Disjoint S_use.closedCarrier (range C.disc.disc.core ∪ range G.disc.disc.core))
    (_hS_oth_CG : ∀ q, Disjoint (S_oth q).closedCarrier (range C.disc.disc.core ∪ range G.disc.disc.core))
    (_hK_cl : IsClosed K_prot)
    (_hK_slots : Disjoint K_prot (S_use.closedCarrier ∪ ⋃ q, (S_oth q).closedCarrier))
    (_hK_base : Disjoint K_prot
      (((P2.T6₂ b.1).Φ '' (((P2.dec₂ b.1).h₃
            ((P2.dec₂ b.1).terminalToSigma b.2.1).1.1
            ((P2.dec₂ b.1).terminalToSigma b.2.1).1.2.1
            ((P2.dec₂ b.1).terminalToSigma b.2.1).1.2.2.1).support ∪
          ((P2.dec₂ b.1).r₃
            ((P2.dec₂ b.1).terminalToSigma b.2.1).1.1
            ((P2.dec₂ b.1).terminalToSigma b.2.1).1.2.1).surface.image)) \
        ((P2.T6₂ b.1).Φ '' (⋃ (u : (P2.T6₂ b.1).tower.Terminal) (_ : u ≠ b.2.1),
          ((P2.T6₂ b.1).tower.terminalBoundary u).support))))
    (_hK_G_fin : {u : ClosedD2 | G.disc.disc.core u ∈ K_prot}.Finite)
    (_hK_disj_CG : Disjoint (range C.disc.disc.core ∩ range G.disc.disc.core) K_prot)
    (_hX_fin : X_keep.Finite)
    (_hX_disj_G : Disjoint X_keep (range G.disc.disc.core))
    (_hX_disj_base : Disjoint X_keep (P2.T6₂ b.1).baseCarrier),
    ∃ (C' : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ a.1).tower.terminalBoundary a.2.1) (P2.T6₂ a.1).Φ
        ((P2.T6₂ a.1).D_o a.2.1) ((P2.T6₂ a.1).U_mod a.2.1))
      (S_oth' : Fin M_oth → P1BStep3Step3HandleSlot env)
      (O_X : Set M),
      Disjoint (range C'.disc.disc.core) (range G.disc.disc.core) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.disc.core p.1 = C'.disc.disc.core p.2}.Finite ∧
      (∀ u : Euc2, ‖u‖ < 1 → C'.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ a.1).baseCarrier) ∧
      (∀ m, m ≠ a.1 → Disjoint (range C'.disc.disc.core) (P2.T6₂ m).baseCarrier) ∧
      Disjoint (range C'.disc.disc.core) OG.obstacleWExt ∧
      range C'.disc.disc.core ⊆ range C.disc.disc.core ∪ (Ω_room \ (K_prot ∪ OG.obstacleWExt)) ∧
      range C'.disc.disc.core ∩ K_prot = range C.disc.disc.core ∩ K_prot ∧
      (∀ u : ClosedD2, C'.disc.disc.core u ∈ K_prot → C'.disc.disc.core u = C.disc.disc.core u) ∧
      IsOpen O_X ∧ X_keep ⊆ O_X ∧
      (∀ u : ClosedD2, C.disc.disc.core u ∈ O_X →
        discCoreMap4D C'.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc.disc) ∧
      (∀ q, (S_oth' q).closedCarrier ⊆ (S_oth q).closedCarrier) ∧
      (∀ q, Disjoint (range C'.disc.disc.core) (S_oth' q).closedCarrier)

/-! ## Section 4 — Global Countable Locally-Finite Separation Driver & Assembly Theorem -/

section Step3GlobalSeparationDriver

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Single-cap replacement in `P1BStep3Step3NegFamily P2 36 120`: updates ONLY `a`, preserves
ALL global general-position invariants, clears `(a, b)`, and preserves exact intersections with
every `c ≠ a, b` plus disjointness from `K_extra` (such as `F7_pos` and other-handle slots). -/
private theorem p1bStep3_step3_replace_single
    {P2 : P1BStep3Prop181Step2Data D H5}
    (F : P1BStep3Step3NegFamily P2 36 120)
    {a b : P1BStep3Step3NegIdx P2} (hab : a ≠ b)
    {K_extra : Set M}
    (hExtra_disj_a : Disjoint (range (F.cap a).disc.disc.core) K_extra)
    (C' : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ a.1).tower.terminalBoundary a.2.1) (P2.T6₂ a.1).Φ
      ((P2.T6₂ a.1).D_o a.2.1) ((P2.T6₂ a.1).U_mod a.2.1))
    {O_X : Set M}
    (hMixed_a : range C'.disc.disc.core ⊆ p1bStep3_step3_mixedBall (P2.T6₂ a.1) 36 120)
    (hDisj_b : Disjoint (range C'.disc.disc.core) (range (F.cap b).disc.disc.core))
    (hFin_a : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.disc.core p.1 = C'.disc.disc.core p.2}.Finite)
    (hOpen_a : ∀ u : Euc2, ‖u‖ < 1 → C'.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ a.1).baseCarrier)
    (hFor_a : ∀ m, m ≠ a.1 → Disjoint (range C'.disc.disc.core) (P2.T6₂ m).baseCarrier)
    (hObs_a : Disjoint (range C'.disc.disc.core) OG.obstacleWExt)
    (hKprot_inter : range C'.disc.disc.core ∩
        ((⋃ c : {c : P1BStep3Step3NegIdx P2 // c ≠ a ∧ c ≠ b}, range (F.cap c.1).disc.disc.core) ∪ K_extra) =
      range (F.cap a).disc.disc.core ∩
        ((⋃ c : {c : P1BStep3Step3NegIdx P2 // c ≠ a ∧ c ≠ b}, range (F.cap c.1).disc.disc.core) ∪ K_extra))
    (hKprot_pt : ∀ u : ClosedD2,
      C'.disc.disc.core u ∈
        ((⋃ c : {c : P1BStep3Step3NegIdx P2 // c ≠ a ∧ c ≠ b}, range (F.cap c.1).disc.disc.core) ∪ K_extra) →
      C'.disc.disc.core u = (F.cap a).disc.disc.core u)
    (hX_sub : range (F.cap a).disc.disc.core ∩
        ((⋃ c : {c : P1BStep3Step3NegIdx P2 // c ≠ a ∧ c ≠ b}, range (F.cap c.1).disc.disc.core) ∪ K_extra) ⊆ O_X)
    (hGerm_OX : ∀ u : ClosedD2, (F.cap a).disc.disc.core u ∈ O_X →
      discCoreMap4D C'.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D (F.cap a).disc.disc) :
    ∃ F' : P1BStep3Step3NegFamily P2 36 120,
      F'.cap a = C' ∧
      (∀ c, c ≠ a → F'.cap c = F.cap c) ∧
      Disjoint (range (F'.cap a).disc.disc.core) (range (F'.cap b).disc.disc.core) ∧
      Disjoint (range (F'.cap a).disc.disc.core) K_extra ∧
      (∀ c, c ≠ a → c ≠ b →
        range (F'.cap a).disc.disc.core ∩ range (F'.cap c).disc.disc.core =
          range (F.cap a).disc.disc.core ∩ range (F.cap c).disc.disc.core) := by
  classical
  let K_neg : Set M := ⋃ c : {c : P1BStep3Step3NegIdx P2 // c ≠ a ∧ c ≠ b}, range (F.cap c.1).disc.disc.core
  let K_tot : Set M := K_neg ∪ K_extra
  have hExtra_disj_C' : Disjoint (range C'.disc.disc.core) K_extra := by
    rw [Set.disjoint_left]
    intro z hzC' hzE
    have hmem : z ∈ range C'.disc.disc.core ∩ K_tot := ⟨hzC', Or.inr hzE⟩
    rw [hKprot_inter] at hmem
    exact Set.disjoint_left.mp hExtra_disj_a hmem.1 hzE
  have hcross_eq : ∀ (c : P1BStep3Step3NegIdx P2), c ≠ a → ∀ x y : ClosedD2,
      C'.disc.disc.core x = (F.cap c).disc.disc.core y →
      c ≠ b ∧ (F.cap a).disc.disc.core x = (F.cap c).disc.disc.core y ∧
        (F.cap a).disc.disc.core x ∈ O_X := by
    intro c hca x y hEq
    have hcb : c ≠ b := by
      rintro rfl
      exact Set.disjoint_left.mp hDisj_b ⟨x, rfl⟩ ⟨y, hEq.symm⟩
    have hmemK : C'.disc.disc.core x ∈ K_tot :=
      Or.inl (mem_iUnion.mpr ⟨⟨c, hca, hcb⟩, ⟨y, hEq.symm⟩⟩)
    have hpt : C'.disc.disc.core x = (F.cap a).disc.disc.core x := hKprot_pt x hmemK
    have hold : (F.cap a).disc.disc.core x = (F.cap c).disc.disc.core y := hpt.symm.trans hEq
    have hX : (F.cap a).disc.disc.core x ∈ O_X := hX_sub ⟨⟨x, rfl⟩, hpt ▸ hmemK⟩
    exact ⟨hcb, hold, hX⟩
  let cap' : ∀ c : P1BStep3Step3NegIdx P2,
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ c.1).tower.terminalBoundary c.2.1) (P2.T6₂ c.1).Φ
        ((P2.T6₂ c.1).D_o c.2.1) ((P2.T6₂ c.1).U_mod c.2.1) :=
    fun c => if h : c = a then h ▸ C' else F.cap c
  have hcap_a : cap' a = C' := by dsimp only [cap']; rw [dite_eq_left rfl]
  have hcap_ne : ∀ c, c ≠ a → cap' c = F.cap c := fun c hne => by dsimp only [cap']; rw [dite_eq_right hne]
  let F' : P1BStep3Step3NegFamily P2 36 120 := {
    cap := cap'
    open_own := fun c u hu => by
      by_cases h : c = a
      · subst h; rw [hcap_a]; exact hOpen_a u hu
      · rw [hcap_ne c h]; exact F.open_own c u hu
    foreign_base := fun c l hlc => by
      by_cases h : c = a
      · subst h; rw [hcap_a]; exact hFor_a l hlc
      · rw [hcap_ne c h]; exact F.foreign_base c l hlc
    obs_clear := fun c => by
      by_cases h : c = a
      · subst h; rw [hcap_a]; exact hObs_a
      · rw [hcap_ne c h]; exact F.obs_clear c
    mixed := fun c => by
      by_cases h : c = a
      · subst h; rw [hcap_a]; exact hMixed_a
      · rw [hcap_ne c h]; exact F.mixed c
    transv := fun c₁ c₂ x y hne hEq => by
      rcases eq_or_ne c₁ a with rfl | h1
      · rcases eq_or_ne c₂ c₁ with rfl | h2
        · rw [hcap_a] at hEq ⊢
          have hxy : x.1 ≠ y.1 := fun h => hne (by rw [Subtype.ext h])
          have hEq' : discCoreMap4D C'.disc.disc x.1 = discCoreMap4D C'.disc.disc y.1 := by
            rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
          have hdp := C'.dp_open x.1 x.2 y.1 y.2 hxy hEq'
          have htr := C'.transverse x.1 x.2 y.1 y.2 hxy hEq'
          exact ⟨hdp.1, hdp.2, (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq').mpr htr, htr⟩
        · rw [hcap_a, hcap_ne c₂ h2] at hEq ⊢
          obtain ⟨_, hOldEq, hX⟩ := hcross_eq c₂ h2 x y hEq
          have htr := F.transv c₁ c₂ x y hne hOldEq
          have hg := hGerm_OX x hX
          refine ⟨htr.1, htr.2.1, ?_, ?_⟩
          · rw [p1bStep3_sub1BC_manifoldTransverseSign4D_congr_nhds P.orient hg EventuallyEq.rfl]
            exact htr.2.2.1
          · exact p1bStep3_sub1BC_isManifoldTransverseAt_congr_nhds hg.symm EventuallyEq.rfl htr.2.2.2
      · rcases eq_or_ne c₂ a with rfl | h2
        · rw [hcap_ne c₁ h1, hcap_a] at hEq ⊢
          obtain ⟨_, hOldEq, hX⟩ := hcross_eq c₁ h1 y x hEq.symm
          have htr := F.transv c₁ c₂ x y hne hOldEq.symm
          have hg := hGerm_OX y hX
          refine ⟨htr.1, htr.2.1, ?_, ?_⟩
          · rw [p1bStep3_sub1BC_manifoldTransverseSign4D_congr_nhds P.orient EventuallyEq.rfl hg]
            exact htr.2.2.1
          · exact p1bStep3_sub1BC_isManifoldTransverseAt_congr_nhds EventuallyEq.rfl hg.symm htr.2.2.2
        · rw [hcap_ne c₁ h1, hcap_ne c₂ h2] at hEq ⊢
          exact F.transv c₁ c₂ x y hne hEq
    fin_dp := fun c₁ c₂ => by
      rcases eq_or_ne c₁ a with rfl | h1
      · rcases eq_or_ne c₂ c₁ with rfl | h2
        · rw [hcap_a]
          exact hFin_a.subset fun p ⟨hne, hEq⟩ => ⟨fun h => hne (by rw [h]), hEq⟩
        · rw [hcap_a, hcap_ne c₂ h2]
          exact (F.fin_dp c₁ c₂).subset fun p ⟨hne, hEq⟩ =>
            ⟨hne, (hcross_eq c₂ h2 p.1 p.2 hEq).2.1⟩
      · rcases eq_or_ne c₂ a with rfl | h2
        · rw [hcap_ne c₁ h1, hcap_a]
          exact (F.fin_dp c₁ c₂).subset fun p ⟨hne, hEq⟩ =>
            ⟨hne, (hcross_eq c₁ h1 p.2 p.1 hEq.symm).2.1.symm⟩
        · rw [hcap_ne c₁ h1, hcap_ne c₂ h2]
          exact F.fin_dp c₁ c₂
    no_triple := fun c₁ c₂ c₃ x y z h12 h13 h23 hEq12 hEq13 => by
      by_cases ha1 : c₁ = a
      · by_cases ha2 : c₂ = a
        · by_cases ha3 : c₃ = a
          · rw [ha1, ha2, hcap_a] at hEq12; rw [ha1, ha3, hcap_a] at hEq13
            have h12' : discCoreMap4D C'.disc.disc x.1 = discCoreMap4D C'.disc.disc y.1 := by
              rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq12
            have h13' : discCoreMap4D C'.disc.disc x.1 = discCoreMap4D C'.disc.disc z.1 := by
              rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq13
            rcases C'.no_triple x.1 x.2 y.1 y.2 z.1 z.2 h12' h13' with h | h | h
            · exact h12 (Prod.ext (ha1.trans ha2.symm) (Subtype.ext h))
            · exact h13 (Prod.ext (ha1.trans ha3.symm) (Subtype.ext h))
            · exact h23 (Prod.ext (ha2.trans ha3.symm) (Subtype.ext h))
          · rw [ha1, ha2, hcap_a] at hEq12; rw [ha1, hcap_a, hcap_ne c₃ ha3] at hEq13
            have hxz := (hcross_eq c₃ ha3 x z hEq13).2.1
            have hyz := (hcross_eq c₃ ha3 y z (hEq12.symm.trans hEq13)).2.1
            exact F.no_triple c₁ c₂ c₃ x y z h12 h13 h23
              (by rw [ha1, ha2]; exact hxz.trans hyz.symm) (by rw [ha1]; exact hxz)
        · by_cases ha3 : c₃ = a
          · rw [ha1, hcap_a, hcap_ne c₂ ha2] at hEq12; rw [ha1, ha3, hcap_a] at hEq13
            have hxy := (hcross_eq c₂ ha2 x y hEq12).2.1
            have hzy := (hcross_eq c₂ ha2 z y (hEq13.symm.trans hEq12)).2.1
            exact F.no_triple c₁ c₂ c₃ x y z h12 h13 h23
              (by rw [ha1]; exact hxy) (by rw [ha1, ha3]; exact hxy.trans hzy.symm)
          · rw [ha1, hcap_a, hcap_ne c₂ ha2] at hEq12; rw [ha1, hcap_a, hcap_ne c₃ ha3] at hEq13
            have hxy := (hcross_eq c₂ ha2 x y hEq12).2.1
            have hxz := (hcross_eq c₃ ha3 x z hEq13).2.1
            exact F.no_triple c₁ c₂ c₃ x y z h12 h13 h23
              (by rw [ha1]; exact hxy) (by rw [ha1]; exact hxz)
      · by_cases ha2 : c₂ = a
        · by_cases ha3 : c₃ = a
          · rw [hcap_ne c₁ ha1, ha2, hcap_a] at hEq12; rw [hcap_ne c₁ ha1, ha3, hcap_a] at hEq13
            have hyx := (hcross_eq c₁ ha1 y x hEq12.symm).2.1
            have hzx := (hcross_eq c₁ ha1 z x hEq13.symm).2.1
            exact F.no_triple c₁ c₂ c₃ x y z h12 h13 h23
              (by rw [ha2]; exact hyx.symm) (by rw [ha3]; exact hzx.symm)
          · rw [hcap_ne c₁ ha1, ha2, hcap_a] at hEq12; rw [hcap_ne c₁ ha1, hcap_ne c₃ ha3] at hEq13
            have hyx := (hcross_eq c₁ ha1 y x hEq12.symm).2.1
            exact F.no_triple c₁ c₂ c₃ x y z h12 h13 h23
              (by rw [ha2]; exact hyx.symm) hEq13
        · by_cases ha3 : c₃ = a
          · rw [hcap_ne c₁ ha1, hcap_ne c₂ ha2] at hEq12; rw [hcap_ne c₁ ha1, ha3, hcap_a] at hEq13
            have hzx := (hcross_eq c₁ ha1 z x hEq13.symm).2.1
            exact F.no_triple c₁ c₂ c₃ x y z h12 h13 h23
              hEq12 (by rw [ha3]; exact hzx.symm)
          · rw [hcap_ne c₁ ha1, hcap_ne c₂ ha2] at hEq12; rw [hcap_ne c₁ ha1, hcap_ne c₃ ha3] at hEq13
            exact F.no_triple c₁ c₂ c₃ x y z h12 h13 h23 hEq12 hEq13
  }
  refine ⟨F', hcap_a, hcap_ne, ?_, ?_, fun c hca hcb => ?_⟩
  · change Disjoint (range (cap' a).disc.disc.core) (range (cap' b).disc.disc.core)
    rw [hcap_a, hcap_ne b hab.symm]; exact hDisj_b
  · change Disjoint (range (cap' a).disc.disc.core) K_extra
    rw [hcap_a]; exact hExtra_disj_C'
  · change range (cap' a).disc.disc.core ∩ range (cap' c).disc.disc.core = _
    rw [hcap_a, hcap_ne c hca]
    ext z; constructor
    · rintro ⟨⟨x, rfl⟩, ⟨y, hyEq⟩⟩
      exact ⟨⟨x, (hcross_eq c hca x y hyEq.symm).2.1.trans hyEq⟩, ⟨y, hyEq⟩⟩
    · rintro ⟨hzA, hzC⟩
      have hmem : z ∈ range (F.cap a).disc.disc.core ∩ K_tot :=
        ⟨hzA, Or.inl (mem_iUnion.mpr ⟨⟨c, hca, hcb⟩, hzC⟩)⟩
      rw [← hKprot_inter] at hmem
      exact ⟨hmem.1, hzC⟩

private lemma p1bStep3_step3_Kprot_disj_h3_axis
    {P2 : P1BStep3Prop181Step2Data D H5}
    {Prep : P1BStep3Step3PrepData P2}
    {M_h : P1BStep3Step3HandleIdx P2 → ℕ}
    (H2 : P1BStep3Step3Half2SlotsData P2 Prep M_h)
    (F : P1BStep3Step3NegFamily P2 36 120)
    (sl : ∀ h : P1BStep3Step3HandleIdx P2, Fin (M_h h) → P1BStep3Step3HandleSlot (H2.env h))
    (Alive : ∀ h : P1BStep3Step3HandleIdx P2, Fin (M_h h) → Prop)
    (a b : P1BStep3Step3NegIdx P2) :
    let h_b := p1bStep3_step3_negHandleOf P2 b
    let K_neg : Set M :=
      ⋃ c : {c : P1BStep3Step3NegIdx P2 // c ≠ a ∧ c ≠ b}, range (F.cap c.1).disc.disc.core
    let K_Fpos : Set M := ⋃ p : P1BStep3Step3PosIdx P2, range (H2.F7_pos p).disc.disc.core
    let K_othSl : Set M :=
      ⋃ h' : {h' : P1BStep3Step3HandleIdx P2 // h' ≠ h_b},
        ⋃ q' : {q' : Fin (M_h h'.1) // Alive h'.1 q'}, (sl h'.1 q'.1).closedCarrier
    Disjoint (K_neg ∪ (K_Fpos ∪ K_othSl))
      (((P2.T6₂ b.1).Φ '' (((P2.dec₂ b.1).h₃
            ((P2.dec₂ b.1).terminalToSigma b.2.1).1.1
            ((P2.dec₂ b.1).terminalToSigma b.2.1).1.2.1
            ((P2.dec₂ b.1).terminalToSigma b.2.1).1.2.2.1).support ∪
          ((P2.dec₂ b.1).r₃
            ((P2.dec₂ b.1).terminalToSigma b.2.1).1.1
            ((P2.dec₂ b.1).terminalToSigma b.2.1).1.2.1).surface.image)) \
        ((P2.T6₂ b.1).Φ '' (⋃ (u : (P2.T6₂ b.1).tower.Terminal) (_ : u ≠ b.2.1),
          ((P2.T6₂ b.1).tower.terminalBoundary u).support))) := by
  intro h_b K_neg K_Fpos K_othSl
  let decB := P2.dec₂ b.1
  let σ_b := decB.terminalToSigma b.2.1
  have hTarg_sub_h2 : (decB.h₃ σ_b.1.1 σ_b.1.2.1 σ_b.1.2.2.1).support ∪
      (decB.r₃ σ_b.1.1 σ_b.1.2.1).surface.image ⊆
      (decB.h₂ σ_b.1.1 σ_b.1.2.1).support := by
    have h3 : (decB.h₃ σ_b.1.1 σ_b.1.2.1 σ_b.1.2.2.1).support ⊆ (decB.h₂ σ_b.1.1 σ_b.1.2.1).support :=
      congrArg Tower.support (decB.eq₃ σ_b.1.1 σ_b.1.2.1) ▸ Tower.child_subset _ _
    have hr3 : (decB.r₃ σ_b.1.1 σ_b.1.2.1).surface.image ⊆ (decB.h₂ σ_b.1.1 σ_b.1.2.1).support :=
      congrArg Tower.support (decB.eq₃ σ_b.1.1 σ_b.1.2.1) ▸
        ((decB.r₃ σ_b.1.1 σ_b.1.2.1).body.trans (Tower.stage _))
    exact union_subset h3 hr3
  have hTarg_sub_base : (P2.T6₂ b.1).Φ '' ((decB.h₃ σ_b.1.1 σ_b.1.2.1 σ_b.1.2.2.1).support ∪
      (decB.r₃ σ_b.1.1 σ_b.1.2.1).surface.image) ⊆ (P2.T6₂ b.1).baseCarrier := by
    have h1 : (decB.h₁ σ_b.1.1).support ⊆ (P2.T6₂ b.1).tower.support :=
      congrArg Tower.support decB.eq₁ ▸ Tower.child_subset _ _
    have h2 : (decB.h₂ σ_b.1.1 σ_b.1.2.1).support ⊆ (decB.h₁ σ_b.1.1).support :=
      congrArg Tower.support (decB.eq₂ σ_b.1.1) ▸ Tower.child_subset _ _
    exact (image_mono ((hTarg_sub_h2.trans h2).trans h1)).trans
      ((image_mono subset_union_left).trans subset_union_left)
  refine Disjoint.union_left ?_ (Disjoint.union_left ?_ ?_)
  · rw [Set.disjoint_left]; intro z hz ⟨hzTarg, hzNbdy⟩
    rcases mem_iUnion.mp hz with ⟨⟨c, _, hcb⟩, ⟨u, rfl⟩⟩
    by_cases hck : c.1 = b.1
    · rcases c with ⟨ck, ⟨ct, hct⟩⟩; dsimp only at hck; subst hck
      have htb : ct ≠ b.2.1 := fun h => hcb (Sigma.ext rfl (by subst h; rfl))
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : (F.cap ⟨b.1, ⟨ct, hct⟩⟩).disc.disc.core u =
            (F.cap ⟨b.1, ⟨ct, hct⟩⟩).disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          ((F.cap ⟨b.1, ⟨ct, hct⟩⟩).disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact F.open_own ⟨b.1, ⟨ct, hct⟩⟩ u.1 hu (hcore ▸ hTarg_sub_base hzTarg)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        have hmem : (F.cap ⟨b.1, ⟨ct, hct⟩⟩).disc.disc.core u ∈
            (P2.T6₂ b.1).Φ '' ((P2.T6₂ b.1).tower.terminalBoundary ct).support := by
          rw [← p1bStep3_step3_outlet_bdyCore_eq (P2.T6₂ b.1) ct (F.cap ⟨b.1, ⟨ct, hct⟩⟩)]
          exact ⟨u, hu1, rfl⟩
        rcases hmem with ⟨w, hw, hEq⟩
        exact hzNbdy ⟨w, mem_iUnion₂.mpr ⟨ct, htb, hw⟩, hEq⟩
    · exact Set.disjoint_left.mp (F.foreign_base c b.1 (Ne.symm hck)) ⟨u, rfl⟩ (hTarg_sub_base hzTarg)
  · rw [Set.disjoint_left]; intro z hz ⟨hzTarg, hzNbdy⟩
    rcases mem_iUnion.mp hz with ⟨p, ⟨u, rfl⟩⟩
    by_cases hpk : p.1 = b.1
    · rcases p with ⟨pk, ⟨pt, hpt⟩⟩; dsimp only at hpk; subst hpk
      have htb : pt ≠ b.2.1 := fun h => by
        have h1 := hpt; rw [h, b.2.2] at h1; cases h1
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : (H2.F7_pos ⟨b.1, ⟨pt, hpt⟩⟩).disc.disc.core u =
            (H2.F7_pos ⟨b.1, ⟨pt, hpt⟩⟩).disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          ((H2.F7_pos ⟨b.1, ⟨pt, hpt⟩⟩).disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact H2.F7_pos_open_own ⟨b.1, ⟨pt, hpt⟩⟩ u.1 hu (hcore ▸ hTarg_sub_base hzTarg)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        have hmem : (H2.F7_pos ⟨b.1, ⟨pt, hpt⟩⟩).disc.disc.core u ∈
            (P2.T6₂ b.1).Φ '' ((P2.T6₂ b.1).tower.terminalBoundary pt).support := by
          rw [← p1bStep3_step3_outlet_bdyCore_eq (P2.T6₂ b.1) pt (H2.F7_pos ⟨b.1, ⟨pt, hpt⟩⟩)]
          exact ⟨u, hu1, rfl⟩
        rcases hmem with ⟨w, hw, hEq⟩
        exact hzNbdy ⟨w, mem_iUnion₂.mpr ⟨pt, htb, hw⟩, hEq⟩
    · exact Set.disjoint_left.mp (H2.F7_pos_foreign_base p b.1 (Ne.symm hpk)) ⟨u, rfl⟩ (hTarg_sub_base hzTarg)
  · rw [Set.disjoint_left]; intro z hz ⟨hzTarg, _⟩
    rcases mem_iUnion.mp hz with ⟨⟨h', hh'ne⟩, hz1⟩
    rcases mem_iUnion.mp hz1 with ⟨q', hzq'⟩
    have hzΩ : z ∈ Prep.Ω_h h' := (sl h' q'.1).closedCarrier_sub_room hzq'
    by_cases hhk : h'.1 = b.1
    · rcases h' with ⟨hk', hi1', hi2'⟩; dsimp only at hhk; subst hhk
      have hne_pair : (⟨σ_b.1.1, ⟨σ_b.1.2.1, b.2.2⟩⟩ :
          Σ i₁', {i₂' : ((P2.dec₂ b.1).r₂ i₁').Outlet // (P2.dec₂ b.1).isPlus2 i₂' = false}) ≠
          ⟨hi1', hi2'⟩ := fun hEq => hh'ne (by
            change (⟨b.1, hi1', hi2'⟩ : P1BStep3Step3HandleIdx P2) = ⟨b.1, σ_b.1.1, ⟨σ_b.1.2.1, b.2.2⟩⟩
            exact Sigma.ext rfl (heq_of_eq hEq.symm))
      have hzOth : z ∈ p1bStep3_step3_otherMinusH2 P2 ⟨b.1, hi1', hi2'⟩ := by
        refine mem_iUnion.mpr ⟨σ_b.1.1, mem_iUnion.mpr ⟨⟨σ_b.1.2.1, b.2.2⟩, mem_iUnion.mpr ⟨hne_pair, ?_⟩⟩⟩
        exact image_mono hTarg_sub_h2 hzTarg
      exact Set.disjoint_left.mp (Prep.Ω_h_otherMinusH2 ⟨b.1, hi1', hi2'⟩) hzΩ hzOth
    · exact Set.disjoint_left.mp (Prep.Ω_h_foreign_base h' b.1 hhk) hzΩ (hTarg_sub_base hzTarg)

private def p1bStep3_step3_updateSlots
    {P2 : P1BStep3Prop181Step2Data D H5}
    {Prep : P1BStep3Step3PrepData P2}
    {M_h : P1BStep3Step3HandleIdx P2 → ℕ}
    {H2 : P1BStep3Step3Half2SlotsData P2 Prep M_h}
    (sl : ∀ h : P1BStep3Step3HandleIdx P2, Fin (M_h h) → P1BStep3Step3HandleSlot (H2.env h))
    (h_b : P1BStep3Step3HandleIdx P2)
    (RemFin : Finset (Fin (M_h h_b)))
    (eRem : {q : Fin (M_h h_b) // q ∈ RemFin} ≃ Fin RemFin.card)
    (S_oth' : Fin RemFin.card → P1BStep3Step3HandleSlot (H2.env h_b)) :
    ∀ h : P1BStep3Step3HandleIdx P2, Fin (M_h h) → P1BStep3Step3HandleSlot (H2.env h) :=
  fun h q => by
    classical
    by_cases hh : h = h_b
    · subst hh
      exact if hq : q ∈ RemFin then S_oth' (eRem ⟨q, hq⟩) else sl h q
    · exact sl h q

private lemma p1bStep3_step3_updateSlots_eq_rem
    {P2 : P1BStep3Prop181Step2Data D H5}
    {Prep : P1BStep3Step3PrepData P2}
    {M_h : P1BStep3Step3HandleIdx P2 → ℕ}
    {H2 : P1BStep3Step3Half2SlotsData P2 Prep M_h}
    (sl : ∀ h : P1BStep3Step3HandleIdx P2, Fin (M_h h) → P1BStep3Step3HandleSlot (H2.env h))
    (h_b : P1BStep3Step3HandleIdx P2)
    (RemFin : Finset (Fin (M_h h_b)))
    (eRem : {q : Fin (M_h h_b) // q ∈ RemFin} ≃ Fin RemFin.card)
    (S_oth' : Fin RemFin.card → P1BStep3Step3HandleSlot (H2.env h_b))
    {q : Fin (M_h h_b)} (hq : q ∈ RemFin) :
    p1bStep3_step3_updateSlots sl h_b RemFin eRem S_oth' h_b q = S_oth' (eRem ⟨q, hq⟩) := by
  classical
  simp [p1bStep3_step3_updateSlots, hq]

private lemma p1bStep3_step3_updateSlots_sub
    {P2 : P1BStep3Prop181Step2Data D H5}
    {Prep : P1BStep3Step3PrepData P2}
    {M_h : P1BStep3Step3HandleIdx P2 → ℕ}
    {H2 : P1BStep3Step3Half2SlotsData P2 Prep M_h}
    (sl : ∀ h : P1BStep3Step3HandleIdx P2, Fin (M_h h) → P1BStep3Step3HandleSlot (H2.env h))
    (h_b : P1BStep3Step3HandleIdx P2)
    (RemFin : Finset (Fin (M_h h_b)))
    (eRem : {q : Fin (M_h h_b) // q ∈ RemFin} ≃ Fin RemFin.card)
    (S_oth' : Fin RemFin.card → P1BStep3Step3HandleSlot (H2.env h_b))
    (hSub : ∀ i : Fin RemFin.card, (S_oth' i).closedCarrier ⊆ (sl h_b (eRem.symm i).1).closedCarrier)
    (h : P1BStep3Step3HandleIdx P2) (q : Fin (M_h h)) :
    (p1bStep3_step3_updateSlots sl h_b RemFin eRem S_oth' h q).closedCarrier ⊆ (sl h q).closedCarrier := by
  classical
  dsimp only [p1bStep3_step3_updateSlots]
  by_cases hh : h = h_b
  · subst hh
    by_cases hq : q ∈ RemFin
    · simp only [↓reduceDIte, hq]
      have h1 := hSub (eRem ⟨q, hq⟩)
      simpa using h1
    · simp only [↓reduceDIte, hq]
      exact Subset.rfl
  · simp [hh]

set_option maxHeartbeats 800000 in
private theorem p1bStep3_step3_clear_one_pair
    (hP3 : P1BStep3Step3_P3_SinglePairSlotClear)
    {P2 : P1BStep3Prop181Step2Data D H5}
    {Prep : P1BStep3Step3PrepData P2}
    {M_h : P1BStep3Step3HandleIdx P2 → ℕ}
    (H2 : P1BStep3Step3Half2SlotsData P2 Prep M_h)
    (hKFpos_cl : IsClosed (⋃ p : P1BStep3Step3PosIdx P2, range (H2.F7_pos p).disc.disc.core))
    (hΩ_lf : LocallyFinite Prep.Ω_h)
    (F : P1BStep3Step3NegFamily P2 36 120)
    (sl : ∀ h : P1BStep3Step3HandleIdx P2, Fin (M_h h) → P1BStep3Step3HandleSlot (H2.env h))
    (hSlSub : ∀ h q, (sl h q).closedCarrier ⊆ (H2.slots h q).closedCarrier)
    (hFpos_all : ∀ c : P1BStep3Step3NegIdx P2,
      Disjoint (range (F.cap c).disc.disc.core) (⋃ p : P1BStep3Step3PosIdx P2, range (H2.F7_pos p).disc.disc.core))
    (AliveOld AliveNew : ∀ h : P1BStep3Step3HandleIdx P2, Fin (M_h h) → Prop)
    (hAl_mono : ∀ h q, AliveNew h q → AliveOld h q)
    (hSlDisj : ∀ h q, AliveOld h q → ∀ c : P1BStep3Step3NegIdx P2,
      Disjoint (range (F.cap c).disc.disc.core) (sl h q).closedCarrier)
    {a b : P1BStep3Step3NegIdx P2} (hab : a ≠ b)
    (hb_unt : F.cap b = Prep.F₀.cap b)
    (hHit0 : (range (Prep.F₀.cap a).disc.disc.core ∩ range (Prep.F₀.cap b).disc.disc.core).Nonempty)
    (q_use : Fin (M_h (p1bStep3_step3_negHandleOf P2 b)))
    (hquse_old : AliveOld (p1bStep3_step3_negHandleOf P2 b) q_use)
    (hquse_dead : ¬ AliveNew (p1bStep3_step3_negHandleOf P2 b) q_use) :
    ∃ (F' : P1BStep3Step3NegFamily P2 36 120)
      (sl' : ∀ h : P1BStep3Step3HandleIdx P2, Fin (M_h h) → P1BStep3Step3HandleSlot (H2.env h)),
      (∀ c, c ≠ a → F'.cap c = F.cap c) ∧
      Disjoint (range (F'.cap a).disc.disc.core) (range (F'.cap b).disc.disc.core) ∧
      (∀ c, c ≠ a → c ≠ b →
        range (F'.cap a).disc.disc.core ∩ range (F'.cap c).disc.disc.core =
          range (F.cap a).disc.disc.core ∩ range (F.cap c).disc.disc.core) ∧
      Disjoint (range (F'.cap a).disc.disc.core)
        (⋃ p : P1BStep3Step3PosIdx P2, range (H2.F7_pos p).disc.disc.core) ∧
      (∀ h q, (sl' h q).closedCarrier ⊆ (sl h q).closedCarrier) ∧
      (∀ h q, AliveNew h q → ∀ c : P1BStep3Step3NegIdx P2,
        Disjoint (range (F'.cap c).disc.disc.core) (sl' h q).closedCarrier) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let h_b := p1bStep3_step3_negHandleOf P2 b
  let K_Fpos : Set M := ⋃ p : P1BStep3Step3PosIdx P2, range (H2.F7_pos p).disc.disc.core
  let RemFin : Finset (Fin (M_h h_b)) := Finset.univ.filter fun q => AliveNew h_b q
  have hRem_old : ∀ q ∈ RemFin, AliveOld h_b q := fun q hq => hAl_mono h_b q (Finset.mem_filter.mp hq).2
  have hquse_notRem : q_use ∉ RemFin := fun hm => hquse_dead (Finset.mem_filter.mp hm).2
  let M_oth : ℕ := RemFin.card
  let eRem : {q : Fin (M_h h_b) // q ∈ RemFin} ≃ Fin M_oth := RemFin.equivFin
  let S_use : P1BStep3Step3HandleSlot (H2.env h_b) := sl h_b q_use
  let S_oth : Fin M_oth → P1BStep3Step3HandleSlot (H2.env h_b) := fun i => sl h_b (eRem.symm i).1
  let K_othSl : Set M :=
    ⋃ h' : {h' : P1BStep3Step3HandleIdx P2 // h' ≠ h_b},
      ⋃ q' : {q' : Fin (M_h h'.1) // AliveNew h'.1 q'}, (sl h'.1 q'.1).closedCarrier
  have hKothSl_cl : IsClosed K_othSl := by
    have hlf : LocallyFinite (fun h' : {h' : P1BStep3Step3HandleIdx P2 // h' ≠ h_b} =>
        ⋃ q' : {q' : Fin (M_h h'.1) // AliveNew h'.1 q'}, (sl h'.1 q'.1).closedCarrier) :=
      (hΩ_lf.comp_injective Subtype.val_injective).subset fun h' _ hx => by
        rcases mem_iUnion.mp hx with ⟨q', hxq'⟩
        exact (sl h'.1 q'.1).closedCarrier_sub_room hxq'
    exact hlf.isClosed_iUnion fun h' => by
      have : Finite {q' : Fin (M_h h'.1) // AliveNew h'.1 q'} := Subtype.finite
      have hcl : ∀ q' : {q' : Fin (M_h h'.1) // AliveNew h'.1 q'}, IsClosed (sl h'.1 q'.1).closedCarrier :=
        fun q' => (sl h'.1 q'.1).isCompact_closedCarrier.isClosed
      exact isClosed_iUnion_of_finite hcl
  let K_extra : Set M := K_Fpos ∪ K_othSl
  let K_neg : Set M :=
    ⋃ c : {c : P1BStep3Step3NegIdx P2 // c ≠ a ∧ c ≠ b}, range (F.cap c.1).disc.disc.core
  have hF_lf : LocallyFinite (fun c : P1BStep3Step3NegIdx P2 => range (F.cap c).disc.disc.core) :=
    F.locallyFinite (by norm_num) (by norm_num)
  have hKneg_cl : IsClosed K_neg :=
    (hF_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun c =>
      (isCompact_range (F.cap c.1).disc.disc.core.continuous).isClosed
  let K_prot : Set M := K_neg ∪ K_extra
  have hKprot_cl : IsClosed K_prot := hKneg_cl.union (hKFpos_cl.union hKothSl_cl)
  have hKextra_disj_all : ∀ c : P1BStep3Step3NegIdx P2, Disjoint (range (F.cap c).disc.disc.core) K_extra := by
    intro c
    refine Disjoint.union_right (hFpos_all c) ?_
    rw [Set.disjoint_right]; intro z hz
    rcases mem_iUnion.mp hz with ⟨h', hz1⟩
    rcases mem_iUnion.mp hz1 with ⟨q', hzq'⟩
    exact Set.disjoint_right.mp (hSlDisj h'.1 q'.1 (hAl_mono h'.1 q'.1 q'.2) c) hzq'
  let Ω_room : Set M := p1bStep3_step3_mixedBall (P2.T6₂ b.1) 12 40
  have hΩ_open : IsOpen Ω_room := p1bStep3_step3_mixedBall_isOpen (P2.T6₂ b.1) (Or.inl (by decide))
  have hG_Ω : range (F.cap b).disc.disc.core ⊆ Ω_room := by rw [hb_unt]; exact Prep.F₀.mixed b
  have hU_Ω : H5.U b.1 ⊆ Ω_room := p1bStep3_step3_H5U_sub_mixedBall (P2.T6₂ b.1) (by decide)
  have hΩh_Ω : Prep.Ω_h h_b ⊆ Ω_room :=
    (Prep.Ω_h_mixed h_b).trans (p1bStep3_step3_mixedBall_mono (P2.T6₂ b.1) (by decide) (by decide))
  have hS_use_oth : ∀ i : Fin M_oth, Disjoint S_use.closedCarrier (S_oth i).closedCarrier := fun i => by
    have hne_q : q_use ≠ (eRem.symm i).1 := fun h => hquse_notRem (h ▸ (eRem.symm i).2)
    exact (H2.slots_pw_same h_b hne_q).mono (hSlSub h_b q_use) (hSlSub h_b _)
  have hS_oth_pw : Pairwise fun i₁ i₂ : Fin M_oth =>
      Disjoint (S_oth i₁).closedCarrier (S_oth i₂).closedCarrier := fun i₁ i₂ hne => by
    have hne_q : (eRem.symm i₁).1 ≠ (eRem.symm i₂).1 :=
      fun h => hne (eRem.symm.injective (Subtype.ext h))
    exact (H2.slots_pw_same h_b hne_q).mono (hSlSub h_b _) (hSlSub h_b _)
  have hS_use_CG : Disjoint S_use.closedCarrier
      (range (F.cap a).disc.disc.core ∪ range (F.cap b).disc.disc.core) :=
    Disjoint.union_right (hSlDisj h_b q_use hquse_old a).symm (hSlDisj h_b q_use hquse_old b).symm
  have hS_oth_CG : ∀ i : Fin M_oth, Disjoint (S_oth i).closedCarrier
      (range (F.cap a).disc.disc.core ∪ range (F.cap b).disc.disc.core) := fun i =>
    Disjoint.union_right (hSlDisj h_b _ (hRem_old _ (eRem.symm i).2) a).symm
      (hSlDisj h_b _ (hRem_old _ (eRem.symm i).2) b).symm
  have hK_slots : Disjoint K_prot (S_use.closedCarrier ∪ ⋃ i : Fin M_oth, (S_oth i).closedCarrier) := by
    have hSub_slot : ∀ (q : Fin (M_h h_b)), AliveOld h_b q → Disjoint K_prot (sl h_b q).closedCarrier := by
      intro q hqAl
      refine Disjoint.union_left ?_ (Disjoint.union_left ?_ ?_)
      · rw [Set.disjoint_left]; intro z hz
        rcases mem_iUnion.mp hz with ⟨c, hzc⟩
        exact Set.disjoint_left.mp (hSlDisj h_b q hqAl c.1) hzc
      · rw [Set.disjoint_left]; intro z hz
        rcases mem_iUnion.mp hz with ⟨p, hzp⟩
        exact Set.disjoint_right.mp ((H2.slots_disj_F7_pos h_b q p).mono_left (hSlSub h_b q)) hzp
      · rw [Set.disjoint_left]; intro z hz hzS
        rcases mem_iUnion.mp hz with ⟨h', hz1⟩
        rcases mem_iUnion.mp hz1 with ⟨q', hzq'⟩
        exact Set.disjoint_left.mp (Prep.Ω_h_pw h'.2)
          ((sl h'.1 q'.1).closedCarrier_sub_room hzq') ((sl h_b q).closedCarrier_sub_room hzS)
    refine Disjoint.union_right (hSub_slot q_use hquse_old) ?_
    rw [Set.disjoint_right]; intro z hz
    rcases mem_iUnion.mp hz with ⟨i, hzi⟩
    exact Set.disjoint_right.mp (hSub_slot (eRem.symm i).1 (hRem_old _ (eRem.symm i).2)) hzi
  have hK_base := p1bStep3_step3_Kprot_disj_h3_axis H2 F sl AliveNew a b
  have hK_G_fin : {u : ClosedD2 | (F.cap b).disc.disc.core u ∈ K_prot}.Finite := by
    have hS_fin : {c : P1BStep3Step3NegIdx P2 |
        (range (F.cap c).disc.disc.core ∩ range (F.cap b).disc.disc.core).Nonempty}.Finite :=
      p1bStep3_sub1BC_lf_inter_compact hF_lf (isCompact_range (F.cap b).disc.disc.core.continuous)
    refine (hS_fin.biUnion fun c _ => (F.fin_dp b c).image Prod.fst).subset ?_
    intro u hu
    rcases hu with hneg | hextra
    · rcases mem_iUnion.mp hneg with ⟨⟨c, _, hcb⟩, ⟨v, hvEq⟩⟩
      refine mem_biUnion ⟨(F.cap b).disc.disc.core u, ⟨v, hvEq⟩, ⟨u, rfl⟩⟩ ?_
      exact ⟨(u, v), ⟨fun h => hcb.symm (congrArg Prod.fst h), hvEq.symm⟩, rfl⟩
    · exact (Set.disjoint_left.mp (hKextra_disj_all b) ⟨u, rfl⟩ hextra).elim
  have hK_disj_CG : Disjoint (range (F.cap a).disc.disc.core ∩ range (F.cap b).disc.disc.core) K_prot := by
    rw [Set.disjoint_left]
    rintro z ⟨⟨x, hxa⟩, ⟨y, hyb⟩⟩ hK
    rcases hK with hneg | hextra
    · rcases mem_iUnion.mp hneg with ⟨⟨c, hca, hcb⟩, ⟨w, hwc⟩⟩
      exact F.no_triple a b c x y w
        (fun h => hab (congrArg Prod.fst h))
        (fun h => hca.symm (congrArg Prod.fst h))
        (fun h => hcb.symm (congrArg Prod.fst h))
        (hxa.trans hyb.symm) (hxa.trans hwc.symm)
    · exact Set.disjoint_left.mp (hKextra_disj_all a) ⟨x, hxa⟩ hextra
  let X_keep : Set M := range (F.cap a).disc.disc.core ∩ K_prot
  have hX_fin : X_keep.Finite := by
    have hS_fin : {c : P1BStep3Step3NegIdx P2 |
        (range (F.cap c).disc.disc.core ∩ range (F.cap a).disc.disc.core).Nonempty}.Finite :=
      p1bStep3_sub1BC_lf_inter_compact hF_lf (isCompact_range (F.cap a).disc.disc.core.continuous)
    refine (hS_fin.biUnion fun c _ =>
      ((F.fin_dp a c).image (fun p => (F.cap a).disc.disc.core p.1))).subset ?_
    rintro z ⟨⟨x, rfl⟩, hK⟩
    rcases hK with hneg | hextra
    · rcases mem_iUnion.mp hneg with ⟨⟨c, hca, _⟩, ⟨v, hvEq⟩⟩
      refine mem_biUnion ⟨(F.cap a).disc.disc.core x, ⟨v, hvEq⟩, ⟨x, rfl⟩⟩ ?_
      exact ⟨(x, v), ⟨fun h => hca.symm (congrArg Prod.fst h), hvEq.symm⟩, rfl⟩
    · exact (Set.disjoint_left.mp (hKextra_disj_all a) ⟨x, rfl⟩ hextra).elim
  have hX_disj_G : Disjoint X_keep (range (F.cap b).disc.disc.core) := by
    rw [Set.disjoint_left]; rintro z ⟨hzA, hzK⟩ hzB
    exact Set.disjoint_left.mp hK_disj_CG ⟨hzA, hzB⟩ hzK
  have hX_disj_base : Disjoint X_keep (P2.T6₂ b.1).baseCarrier := by
    rw [Set.disjoint_left]; rintro z ⟨⟨x, rfl⟩, hK⟩ hzB
    rcases hK with hneg | hextra
    · rcases mem_iUnion.mp hneg with ⟨⟨c, hca, _⟩, ⟨v, hvEq⟩⟩
      have htr := F.transv a c x v (fun h => hca.symm (congrArg Prod.fst h)) hvEq.symm
      by_cases hak : a.1 = b.1
      · have hcore : (F.cap a).disc.disc.core x = (F.cap a).disc.disc.extMap (euc2ProdToEuc4 (x.1, 0)) :=
          ((F.cap a).disc.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        rw [← hak, hcore] at hzB
        exact F.open_own a x.1 htr.1 hzB
      · exact Set.disjoint_left.mp (F.foreign_base a b.1 (Ne.symm hak)) ⟨x, rfl⟩ hzB
    · exact Set.disjoint_left.mp (hKextra_disj_all a) ⟨x, rfl⟩ hextra
  have hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (F.cap a).disc.disc.core p.1 = (F.cap a).disc.disc.core p.2}.Finite :=
    (F.fin_dp a a).subset fun p ⟨hne, hEq⟩ => ⟨fun h => hne (congrArg Prod.snd h), hEq⟩
  have hG_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (F.cap b).disc.disc.core p.1 = (F.cap b).disc.disc.core p.2}.Finite :=
    (F.fin_dp b b).subset fun p ⟨hne, hEq⟩ => ⟨fun h => hne (congrArg Prod.snd h), hEq⟩
  have hCG_fin : {p : ClosedD2 × ClosedD2 | (F.cap a).disc.disc.core p.1 = (F.cap b).disc.disc.core p.2}.Finite :=
    (F.fin_dp a b).subset fun p hEq => ⟨fun h => hab (congrArg Prod.fst h), hEq⟩
  have hCG_tr : ∀ x y : ClosedD2, (F.cap a).disc.disc.core x = (F.cap b).disc.disc.core y →
      ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (F.cap a).disc.disc) (discCoreMap4D (F.cap b).disc.disc) x.1 y.1 ≠ 0 := by
    intro x y hEq
    have h := F.transv a b x y (fun h => hab (congrArg Prod.fst h)) hEq
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hCG_sC : ∀ x y : ClosedD2, (F.cap a).disc.disc.core x = (F.cap b).disc.disc.core y →
      ∀ v : ClosedD2, (F.cap a).disc.disc.core v = (F.cap a).disc.disc.core x → v = x := by
    intro x y hEq v hv; by_contra hne
    exact F.no_triple a b a x y v (fun h => hab (congrArg Prod.fst h))
      (fun h => hne (congrArg Prod.snd h).symm) (fun h => hab (congrArg Prod.fst h).symm)
      hEq hv.symm
  have hCG_sG : ∀ x y : ClosedD2, (F.cap a).disc.disc.core x = (F.cap b).disc.disc.core y →
      ∀ w : ClosedD2, (F.cap b).disc.disc.core w = (F.cap b).disc.disc.core y → w = y := by
    intro x y hEq w hw; by_contra hne
    exact F.no_triple a b b x y w (fun h => hab (congrArg Prod.fst h))
      (fun h => hab (congrArg Prod.fst h)) (fun h => hne (congrArg Prod.snd h).symm)
      hEq (hEq.trans hw.symm)
  obtain ⟨C', S_oth', O_X, hC'_disj_G, hC'_fin, hC'_open, hC'_for, hC'_obs, hC'_sub,
      hC'_Kinter, hC'_Kpt, _, hX_OX, hC'_germ, hSoth'_sub, hC'_disj_Soth'⟩ :=
    hP3 ε P OG D H5 P2 hab
      (F.cap a) hC_fin (F.open_own a) (F.foreign_base a) (F.obs_clear a)
      (F.cap b) hG_fin (F.open_own b) (F.foreign_base b) (F.obs_clear b)
      hCG_fin hCG_tr hCG_sC hCG_sG
      hΩ_open (Prep.Ω_h_open h_b) (Prep.Ω_h_obs h_b) hG_Ω hU_Ω hΩh_Ω
      (H2.env h_b) S_use S_oth hS_use_oth hS_oth_pw hS_use_CG hS_oth_CG
      hKprot_cl hK_slots hK_base hK_G_fin hK_disj_CG hX_fin hX_disj_G hX_disj_base
  have hC'_mixed : range C'.disc.disc.core ⊆ p1bStep3_step3_mixedBall (P2.T6₂ a.1) 36 120 :=
    p1bStep3_step3_mixedJump_update (P2.T6₂ a.1) (P2.T6₂ b.1)
      (Prep.F₀.mixed a) (Prep.F₀.mixed b) (F.mixed a) hHit0
      (hC'_sub.trans (union_subset_union Subset.rfl sdiff_subset))
  obtain ⟨F', hF'_a, hF'_ne', hF'_disj_b, hF'_disj_extra, hF'_keep⟩ :=
    p1bStep3_step3_replace_single F hab (hKextra_disj_all a) C'
      hC'_mixed hC'_disj_G hC'_fin hC'_open hC'_for hC'_obs
      hC'_Kinter hC'_Kpt hX_OX hC'_germ
  let sl' := p1bStep3_step3_updateSlots sl h_b RemFin eRem S_oth'
  have hsl'_sub : ∀ h q, (sl' h q).closedCarrier ⊆ (sl h q).closedCarrier :=
    p1bStep3_step3_updateSlots_sub sl h_b RemFin eRem S_oth' hSoth'_sub
  refine ⟨F', sl', hF'_ne', hF'_disj_b, hF'_keep, hF'_disj_extra.mono_right subset_union_left, hsl'_sub, ?_⟩
  intro h q hqAl c
  by_cases hca : c = a
  · subst hca
    by_cases hh : h = h_b
    · subst hh
      have hqRem : q ∈ RemFin := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqAl⟩
      have hsl'_eq : sl' h_b q = S_oth' (eRem ⟨q, hqRem⟩) :=
        p1bStep3_step3_updateSlots_eq_rem sl h_b RemFin eRem S_oth' hqRem
      rw [hF'_a, hsl'_eq]
      exact hC'_disj_Soth' (eRem ⟨q, hqRem⟩)
    · have hsub_ext : (sl' h q).closedCarrier ⊆ K_extra := by
        refine (hsl'_sub h q).trans ?_
        intro z hz
        exact Or.inr (mem_iUnion.mpr ⟨⟨h, hh⟩, mem_iUnion.mpr ⟨⟨q, hqAl⟩, hz⟩⟩)
      exact hF'_disj_extra.mono_right hsub_ext
  · rw [hF'_ne' c hca]
    exact (hSlDisj h q (hAl_mono h q hqAl) c).mono_right (hsl'_sub h q)

set_option maxHeartbeats 800000 in
/-- **BKKPR Prop. 18.1 Step 3 Assembly Theorem (`step3_prop181_step3_of_pieces`, `k = 3`)**:
Executes the complete countable locally-finite global `(-)`-side separation loop (`Nat.rec` +
inner `Finset.induction` + immediate `enum c + 1` stabilization + zero-blowup `(36, 120) ≤ (48, 499)`
mixed-chain budget) and packages literal **`P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate`**
from the three named pieces `P₁`, `P₂`, `P₃`. -/
theorem step3_prop181_step3_of_pieces
    (hP1 : P1BStep3Step3_P1_NegGenPosAndHandleRooms)
    (hP2 : P1BStep3Step3_P2_Half2FPlusAndHandleSlots)
    (hP3 : P1BStep3Step3_P3_SinglePairSlotClear) :
    P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 P2
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨Prep⟩ := hP1 ε P OG D H5 P2
  let NegIdx := P1BStep3Step3NegIdx P2
  let PosIdx := P1BStep3Step3PosIdx P2
  let HIdx := P1BStep3Step3HandleIdx P2
  have : Countable NegIdx := p1bStep3_step3_negIdx_countable P2
  obtain ⟨enum, henum_inj⟩ := Countable.exists_injective_nat NegIdx
  have hF0_lf : LocallyFinite (fun a : NegIdx => range (Prep.F₀.cap a).disc.disc.core) :=
    Prep.F₀.locallyFinite (by norm_num) (by norm_num)
  let PairOn (h : HIdx) : Set (NegIdx × NegIdx) :=
    {p | enum p.1 < enum p.2 ∧ p1bStep3_step3_negHandleOf P2 p.2 = h ∧
      (range (Prep.F₀.cap p.1).disc.disc.core ∩ range (Prep.F₀.cap p.2).disc.disc.core).Nonempty}
  have hPairOn_fin : ∀ h : HIdx, (PairOn h).Finite := fun h => by
    let B_h : Set NegIdx := {b : NegIdx | p1bStep3_step3_negHandleOf P2 b = h}
    have hBh_fin : B_h.Finite := by
      let f : {t : (P2.T6₂ h.1).tower.Terminal // (P2.dec₂ h.1).isPlusTerminal t = false} → NegIdx :=
        fun t => ⟨h.1, t⟩
      have : Finite (P2.T6₂ h.1).tower.Terminal := inferInstance
      refine (Set.finite_range f).subset ?_
      rintro ⟨k, t⟩ hbh
      have hk : k = h.1 := by
        simpa [B_h, p1bStep3_step3_negHandleOf] using congrArg Sigma.fst hbh
      subst hk; exact ⟨t, rfl⟩
    refine (hBh_fin.biUnion fun b _ =>
      ((p1bStep3_sub1BC_lf_inter_compact hF0_lf
        (isCompact_range (Prep.F₀.cap b).disc.disc.core.continuous)).image (fun a => (a, b)))).subset ?_
    rintro ⟨a, b⟩ ⟨_, hbh, hne⟩
    exact mem_biUnion hbh ⟨a, hne, rfl⟩
  let M_h (h : HIdx) : ℕ := (hPairOn_fin h).toFinset.card
  let eSlot (h : HIdx) : {p : NegIdx × NegIdx // p ∈ PairOn h} ≃ Fin (M_h h) :=
    (Equiv.subtypeEquivRight fun p => ((hPairOn_fin h).mem_toFinset).symm).trans
      ((hPairOn_fin h).toFinset.equivFin)
  obtain ⟨H2⟩ := hP2 ε P OG D H5 P2 Prep M_h
  have hFpos_lf : LocallyFinite (fun p : PosIdx => range (H2.F7_pos p).disc.disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂
      (I := fun k => {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true})
      (by norm_num) (by norm_num)
      (fun k t => range (H2.F7_pos ⟨k, t⟩).disc.disc.core)
      (fun k t _ hx => H2.F7_pos_mixed ⟨k, t⟩ hx)
  let K_Fpos : Set M := ⋃ p : PosIdx, range (H2.F7_pos p).disc.disc.core
  have hKFpos_cl : IsClosed K_Fpos :=
    hFpos_lf.isClosed_iUnion fun p => (isCompact_range (H2.F7_pos p).disc.disc.core.continuous).isClosed
  have hΩ_lf : LocallyFinite Prep.Ω_h := by
    let I (k : OG.κ) := Σ i₁ : (P2.dec₂ k).r₁.Outlet,
      {i₂ : ((P2.dec₂ k).r₂ i₁).Outlet // (P2.dec₂ k).isPlus2 i₂ = false}
    have : ∀ k, Finite (I k) := fun k => by
      have : Finite (P2.dec₂ k).r₁.Outlet := inferInstance
      have : ∀ i₁, Finite ((P2.dec₂ k).r₂ i₁).Outlet := fun _ => inferInstance
      infer_instance
    exact p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (I := I)
      (by norm_num) (by norm_num) (fun k j => Prep.Ω_h ⟨k, j.1, j.2⟩)
      (fun k j _ hx => Prep.Ω_h_mixed ⟨k, j.1, j.2⟩ hx)
  let SlotMap := ∀ h : HIdx, Fin (M_h h) → P1BStep3Step3HandleSlot (H2.env h)
  let AliveAt (n : ℕ) (h : HIdx) (q : Fin (M_h h)) : Prop :=
    n ≤ enum ((eSlot h).symm q).1.1
  let Inv (n : ℕ) (st : P1BStep3Step3NegFamily P2 36 120 × SlotMap) : Prop :=
    let F := st.1
    let sl := st.2
    (∀ c : NegIdx, n ≤ enum c → F.cap c = Prep.F₀.cap c) ∧
    (∀ a b : NegIdx, enum a < n → enum a < enum b →
      Disjoint (range (F.cap a).disc.disc.core) (range (F.cap b).disc.disc.core)) ∧
    (∀ a : NegIdx, Disjoint (range (F.cap a).disc.disc.core) K_Fpos) ∧
    (∀ h q, (sl h q).closedCarrier ⊆ (H2.slots h q).closedCarrier) ∧
    (∀ h q, AliveAt n h q → ∀ c : NegIdx,
      Disjoint (range (F.cap c).disc.disc.core) (sl h q).closedCarrier)
  let F_init : P1BStep3Step3NegFamily P2 36 120 := Prep.F₀.mono (by decide) (by decide)
  have hInv0 : Inv 0 (F_init, H2.slots) := by
    refine ⟨fun _ _ => rfl, fun _ _ h _ => (Nat.not_lt_zero _ h).elim, fun a => ?_,
      fun _ _ => Subset.rfl, fun h q _ c => (H2.slots_disj_F0 h q c).symm⟩
    rw [Set.disjoint_right]
    rintro z hzF
    rcases mem_iUnion.mp hzF with ⟨p, hzp⟩
    exact Set.disjoint_left.mp (H2.F7_pos_disj_F0 p a) hzp
  have hStep : ∀ n (st : P1BStep3Step3NegFamily P2 36 120 × SlotMap), Inv n st →
      ∃ st' : P1BStep3Step3NegFamily P2 36 120 × SlotMap,
        Inv (n + 1) st' ∧
        (∀ c : NegIdx, enum c ≠ n → st'.1.cap c = st.1.cap c) := by
    intro n ⟨F_start, sl_start⟩ ⟨hUnt, hClrDone, hDisjFpos, hSlSub, hSlDisj⟩
    by_cases hex : ∃ a : NegIdx, enum a = n
    · obtain ⟨a, haEnum⟩ := hex
      have ha_unt : F_start.cap a = Prep.F₀.cap a := hUnt a haEnum.symm.le
      let hitSet : Set NegIdx :=
        {b : NegIdx | enum a < enum b ∧
          (range (Prep.F₀.cap a).disc.disc.core ∩ range (Prep.F₀.cap b).disc.disc.core).Nonempty}
      have hhit_fin : hitSet.Finite :=
        (p1bStep3_sub1BC_lf_inter_compact hF0_lf
          (isCompact_range (Prep.F₀.cap a).disc.disc.core.continuous)).subset fun b hb => by
            obtain ⟨z, hza, hzb⟩ := hb.2; exact ⟨z, hzb, hza⟩
      let S_all : Finset NegIdx := hhit_fin.toFinset
      let AliveInner (T : Finset NegIdx) (h : HIdx) (q : Fin (M_h h)) : Prop :=
        n < enum ((eSlot h).symm q).1.1 ∨
        (((eSlot h).symm q).1.1 = a ∧ ((eSlot h).symm q).1.2 ∈ S_all \ T)
      let InnerInv (T : Finset NegIdx) (st : P1BStep3Step3NegFamily P2 36 120 × SlotMap) : Prop :=
        let F := st.1
        let sl := st.2
        (∀ c : NegIdx, c ≠ a → F.cap c = F_start.cap c) ∧
        (∀ b ∈ T, Disjoint (range (F.cap a).disc.disc.core) (range (F.cap b).disc.disc.core)) ∧
        (∀ c : NegIdx, c ≠ a → c ∉ T →
          range (F.cap a).disc.disc.core ∩ range (F.cap c).disc.disc.core =
            range (F_start.cap a).disc.disc.core ∩ range (F_start.cap c).disc.disc.core) ∧
        Disjoint (range (F.cap a).disc.disc.core) K_Fpos ∧
        (∀ h q, (sl h q).closedCarrier ⊆ (H2.slots h q).closedCarrier) ∧
        (∀ h q, AliveInner T h q → ∀ c : NegIdx,
          Disjoint (range (F.cap c).disc.disc.core) (sl h q).closedCarrier)
      have hInner0 : InnerInv ∅ (F_start, sl_start) := by
        refine ⟨fun _ _ => rfl, fun _ hb => (Finset.notMem_empty _ hb).elim,
          fun _ _ _ => rfl, hDisjFpos a, hSlSub, fun h q hal c => hSlDisj h q ?_ c⟩
        change n ≤ enum ((eSlot h).symm q).1.1
        rcases hal with hlt | ⟨heq, _⟩
        · exact hlt.le
        · rw [heq, haEnum]
      have hInner_rec : ∀ T : Finset NegIdx, T ⊆ S_all →
          ∃ st : P1BStep3Step3NegFamily P2 36 120 × SlotMap, InnerInv T st := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; exact ⟨(F_start, sl_start), hInner0⟩
        | @insert b T hbT ih =>
          intro hSub
          obtain ⟨⟨F, sl⟩, hF_ne, hF_disjT, hF_keepT, hF_Fpos, hF_slSub, hF_slDisj⟩ :=
            ih ((Finset.subset_insert b T).trans hSub)
          have hb_Sall : b ∈ S_all := hSub (Finset.mem_insert_self b T)
          have hb_hit : enum a < enum b ∧
              (range (Prep.F₀.cap a).disc.disc.core ∩ range (Prep.F₀.cap b).disc.disc.core).Nonempty :=
            hhit_fin.mem_toFinset.mp hb_Sall
          have hab : a ≠ b := fun h => by subst h; exact Nat.lt_irrefl _ hb_hit.1
          have hb_unt : F.cap b = Prep.F₀.cap b :=
            (hF_ne b hab.symm).trans (hUnt b (le_of_lt (haEnum ▸ hb_hit.1)))
          let h_b : HIdx := p1bStep3_step3_negHandleOf P2 b
          let q_use : Fin (M_h h_b) := eSlot h_b ⟨(a, b), ⟨hb_hit.1, rfl, hb_hit.2⟩⟩
          have hquse_symm : ((eSlot h_b).symm q_use).1 = (a, b) := by
            dsimp only [q_use]; rw [(eSlot h_b).symm_apply_apply]
          have hquse_alive : AliveInner T h_b q_use :=
            Or.inr ⟨by rw [hquse_symm], by rw [hquse_symm]; exact Finset.mem_sdiff.mpr ⟨hb_Sall, hbT⟩⟩
          have hquse_dead : ¬ AliveInner (insert b T) h_b q_use := by
            rintro (hlt | ⟨_, hsd⟩)
            · rw [hquse_symm] at hlt; dsimp only at hlt; exact Nat.lt_irrefl n (haEnum ▸ hlt)
            · rw [hquse_symm] at hsd; exact (Finset.mem_sdiff.mp hsd).2 (Finset.mem_insert_self b T)
          have hAl_mono : ∀ h q, AliveInner (insert b T) h q → AliveInner T h q := fun h q hq => by
            rcases hq with hlt | ⟨heq, hmem⟩
            · exact Or.inl hlt
            · exact Or.inr ⟨heq, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hmem).1,
                fun hT => (Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_of_mem hT)⟩⟩
          have hFpos_all : ∀ c : NegIdx, Disjoint (range (F.cap c).disc.disc.core) K_Fpos := fun c => by
            by_cases hca : c = a
            · subst hca; exact hF_Fpos
            · rw [hF_ne c hca]; exact hDisjFpos c
          obtain ⟨F', sl', hF'_ne', hF'_disj_b, hF'_keep, hF'_Fpos, hsl'_sub, hF'_slDisj⟩ :=
            p1bStep3_step3_clear_one_pair hP3 H2 hKFpos_cl hΩ_lf F sl hF_slSub hFpos_all
              (AliveInner T) (AliveInner (insert b T)) hAl_mono hF_slDisj
              hab hb_unt hb_hit.2 q_use hquse_alive hquse_dead
          refine ⟨(F', sl'), ?_, ?_, ?_, hF'_Fpos, fun h q => (hsl'_sub h q).trans (hF_slSub h q), hF'_slDisj⟩
          · intro c hca; rw [hF'_ne' c hca, hF_ne c hca]
          · intro b' hb'
            rcases Finset.mem_insert.mp hb' with rfl | hb'T
            · exact hF'_disj_b
            · have hb'a : b' ≠ a := fun h => by
                subst h; have h1 := hhit_fin.mem_toFinset.mp (hSub (Finset.mem_insert_of_mem hb'T))
                exact Nat.lt_irrefl _ h1.1
              have hb'b : b' ≠ b := fun h => hbT (h ▸ hb'T)
              rw [Set.disjoint_iff_inter_eq_empty, hF'_keep b' hb'a hb'b]
              exact Set.disjoint_iff_inter_eq_empty.mp (hF_disjT b' hb'T)
          · intro c hca hc_not
            have hcb : c ≠ b := fun h => hc_not (h ▸ Finset.mem_insert_self b T)
            have hcT : c ∉ T := fun h => hc_not (Finset.mem_insert_of_mem h)
            exact (hF'_keep c hca hcb).trans (hF_keepT c hca hcT)
      obtain ⟨⟨F_end, sl_end⟩, hF_ne, hF_disjS, hF_keepS, hF_Fpos, hF_slSub, hF_slDisj⟩ :=
        hInner_rec S_all Subset.rfl
      have hFend_eq_non_a : ∀ c : NegIdx, enum c ≠ n → F_end.cap c = F_start.cap c :=
        fun c hcn => hF_ne c fun h => hcn (h.symm ▸ haEnum)
      refine ⟨(F_end, sl_end), ⟨?_, ?_, ?_, hF_slSub, ?_⟩, hFend_eq_non_a⟩
      · intro c hc
        have hca : c ≠ a := fun h => by subst h; omega
        rw [hF_ne c hca]; exact hUnt c (by omega)
      · intro x y hxlt hxy
        by_cases hxa : x = a
        · subst hxa
          by_cases hyS : y ∈ S_all
          · exact hF_disjS y hyS
          · have hya : y ≠ x := fun h => by subst h; exact Nat.lt_irrefl _ hxy
            have hy_unt : F_start.cap y = Prep.F₀.cap y := hUnt y (by omega)
            have hEmpty : range (F_start.cap x).disc.disc.core ∩ range (F_start.cap y).disc.disc.core = ∅ := by
              rw [ha_unt, hy_unt]
              by_contra hne
              exact hyS (hhit_fin.mem_toFinset.mpr ⟨hxy, Set.nonempty_iff_ne_empty.mpr hne⟩)
            rw [Set.disjoint_iff_inter_eq_empty, hF_keepS y hya hyS, hEmpty]
        · have hxn : enum x ≠ n := fun h => hxa (henum_inj (h.trans haEnum.symm))
          have hOld := hClrDone x y (by omega) hxy
          by_cases hya : y = a
          · subst hya
            have hx_notS : x ∉ S_all := fun hxS => by
              have hlt := (hhit_fin.mem_toFinset.mp hxS).1; omega
            rw [hF_ne x hxa, Set.disjoint_iff_inter_eq_empty, Set.inter_comm]
            have hk := hF_keepS x hxa hx_notS
            rw [hF_ne x hxa] at hk
            rw [hk, Set.inter_comm]
            exact Set.disjoint_iff_inter_eq_empty.mp hOld
          · rw [hF_ne x hxa, hF_ne y hya]; exact hOld
      · intro c
        by_cases hca : c = a
        · subst hca; exact hF_Fpos
        · rw [hF_ne c hca]; exact hDisjFpos c
      · intro h q hqAl c
        exact hF_slDisj h q (Or.inl (by exact Nat.lt_of_succ_le hqAl)) c
    · refine ⟨(F_start, sl_start), ⟨?_, ?_, hDisjFpos, hSlSub, ?_⟩, fun _ _ => rfl⟩
      · intro c hc; exact hUnt c (by omega)
      · intro x y hxlt hxy
        have hxn : enum x ≠ n := fun h => hex ⟨x, h⟩
        exact hClrDone x y (by omega) hxy
      · intro h q hqAl c
        exact hSlDisj h q (by omega) c
  -- Step 6: Deterministic `Nat.rec` sequence + immediate `enum c + 1` stabilization!
  let seq : ∀ n : ℕ, {st : P1BStep3Step3NegFamily P2 36 120 × SlotMap // Inv n st} :=
    Nat.rec ⟨(F_init, H2.slots), hInv0⟩ fun n prev =>
      ⟨(hStep n prev.1 prev.2).choose, (hStep n prev.1 prev.2).choose_spec.1⟩
  have hseq_step : ∀ n (c : NegIdx), enum c ≠ n →
      (seq (n + 1)).1.1.cap c = (seq n).1.1.cap c := fun n c hcn =>
    (hStep n (seq n).1 (seq n).2).choose_spec.2 c hcn
  have hseq_stab : ∀ (c : NegIdx) (n : ℕ), enum c < n →
      (seq n).1.1.cap c = (seq (enum c + 1)).1.1.cap c := by
    intro c n hlt
    induction n with
    | zero => exact (Nat.not_lt_zero _ hlt).elim
    | succ k ih =>
      by_cases hEq : enum c = k
      · subst hEq; rfl
      · exact (hseq_step k c hEq).trans (ih (by omega))
  let F7_neg : ∀ a : NegIdx,
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ a.1).tower.terminalBoundary a.2.1) (P2.T6₂ a.1).Φ
        ((P2.T6₂ a.1).D_o a.2.1) ((P2.T6₂ a.1).U_mod a.2.1) :=
    fun a => (seq (enum a + 1)).1.1.cap a
  have hF7neg_eq : ∀ (a : NegIdx) (n : ℕ), enum a < n → F7_neg a = (seq n).1.1.cap a :=
    fun a n hlt => (hseq_stab a n hlt).symm
  have hF7neg_pw : Pairwise fun a b : NegIdx =>
      Disjoint (range (F7_neg a).disc.disc.core) (range (F7_neg b).disc.disc.core) := by
    intro a b hab
    let N := max (enum a) (enum b) + 1
    rw [hF7neg_eq a N (by omega), hF7neg_eq b N (by omega)]
    have hne : enum a ≠ enum b := fun h => hab (henum_inj h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (seq N).2.2.1 a b (by omega) hlt
    · exact ((seq N).2.2.1 b a (by omega) hgt).symm
  have hF7neg_disj_pos : ∀ (a : NegIdx) (p : PosIdx),
      Disjoint (range (F7_neg a).disc.disc.core) (range (H2.F7_pos p).disc.disc.core) := fun a p =>
    ((seq (enum a + 1)).2.2.2.1 a).mono_right (subset_iUnion (fun q : PosIdx => range (H2.F7_pos q).disc.disc.core) p)
  -- Step 7: Combine `H2.F7_pos` (`isPlusTerminal = true`, at `(3, 10)`) and `F7_neg` (`isPlusTerminal = false`, at `(36, 120)`)
  -- into literal `P1BStep3Prop181Step3Data D H5`!
  let F7 : ∀ k (t : (P2.T6₂ k).tower.Terminal),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ k).tower.terminalBoundary t) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t) ((P2.T6₂ k).U_mod t) :=
    fun k t =>
      if h : (P2.dec₂ k).isPlusTerminal t = true then H2.F7_pos ⟨k, ⟨t, h⟩⟩
      else F7_neg ⟨k, ⟨t, Bool.eq_false_iff.mpr h⟩⟩
  have hF7_pos_eq : ∀ k t (h : (P2.dec₂ k).isPlusTerminal t = true), F7 k t = H2.F7_pos ⟨k, ⟨t, h⟩⟩ :=
    fun k t h => by dsimp only [F7]; rw [dite_eq_left h]
  have hF7_neg_eq : ∀ k t (h : ¬ (P2.dec₂ k).isPlusTerminal t = true),
      F7 k t = F7_neg ⟨k, ⟨t, Bool.eq_false_iff.mpr h⟩⟩ :=
    fun k t h => by dsimp only [F7]; rw [dite_eq_right h]
  refine ⟨{
    T6' := P2.T6₂
    F7 := F7
    open_own := fun k t u hu => by
      by_cases h : (P2.dec₂ k).isPlusTerminal t = true
      · rw [hF7_pos_eq k t h]; exact H2.F7_pos_open_own ⟨k, ⟨t, h⟩⟩ u hu
      · rw [hF7_neg_eq k t h]
        exact (seq (enum ⟨k, ⟨t, Bool.eq_false_iff.mpr h⟩⟩ + 1)).1.1.open_own
          ⟨k, ⟨t, Bool.eq_false_iff.mpr h⟩⟩ u hu
    foreign_base := fun k t l hkl => by
      by_cases h : (P2.dec₂ k).isPlusTerminal t = true
      · rw [hF7_pos_eq k t h]; exact H2.F7_pos_foreign_base ⟨k, ⟨t, h⟩⟩ l hkl.symm
      · rw [hF7_neg_eq k t h]
        exact (seq (enum ⟨k, ⟨t, Bool.eq_false_iff.mpr h⟩⟩ + 1)).1.1.foreign_base
          ⟨k, ⟨t, Bool.eq_false_iff.mpr h⟩⟩ l hkl.symm
    obs_clear := fun k t => by
      by_cases h : (P2.dec₂ k).isPlusTerminal t = true
      · rw [hF7_pos_eq k t h]; exact H2.F7_pos_obs ⟨k, ⟨t, h⟩⟩
      · rw [hF7_neg_eq k t h]
        exact (seq (enum ⟨k, ⟨t, Bool.eq_false_iff.mpr h⟩⟩ + 1)).1.1.obs_clear
          ⟨k, ⟨t, Bool.eq_false_iff.mpr h⟩⟩
    pair_same := fun k t₁ t₂ hne => by
      dsimp only
      by_cases h1 : (P2.dec₂ k).isPlusTerminal t₁ = true <;>
        by_cases h2 : (P2.dec₂ k).isPlusTerminal t₂ = true
      · rw [hF7_pos_eq k t₁ h1, hF7_pos_eq k t₂ h2]
        exact H2.F7_pos_pw (fun hEq => hne (by
          have : (⟨t₁, h1⟩ : {t // (P2.dec₂ k).isPlusTerminal t = true}) = ⟨t₂, h2⟩ :=
            eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
          exact congrArg Subtype.val this))
      · rw [hF7_pos_eq k t₁ h1, hF7_neg_eq k t₂ h2]
        exact (hF7neg_disj_pos _ _).symm
      · rw [hF7_neg_eq k t₁ h1, hF7_pos_eq k t₂ h2]
        exact hF7neg_disj_pos _ _
      · rw [hF7_neg_eq k t₁ h1, hF7_neg_eq k t₂ h2]
        exact hF7neg_pw (fun hEq => hne (by
          have : (⟨t₁, Bool.eq_false_iff.mpr h1⟩ : {t // (P2.dec₂ k).isPlusTerminal t = false}) =
              ⟨t₂, Bool.eq_false_iff.mpr h2⟩ := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
          exact congrArg Subtype.val this))
    pair_cross := fun k l hkl t₁ t₂ => by
      by_cases h1 : (P2.dec₂ k).isPlusTerminal t₁ = true <;>
        by_cases h2 : (P2.dec₂ l).isPlusTerminal t₂ = true
      · rw [hF7_pos_eq k t₁ h1, hF7_pos_eq l t₂ h2]
        exact H2.F7_pos_pw (fun hEq => hkl (congrArg Sigma.fst hEq))
      · rw [hF7_pos_eq k t₁ h1, hF7_neg_eq l t₂ h2]
        exact (hF7neg_disj_pos _ _).symm
      · rw [hF7_neg_eq k t₁ h1, hF7_pos_eq l t₂ h2]
        exact hF7neg_disj_pos _ _
      · rw [hF7_neg_eq k t₁ h1, hF7_neg_eq l t₂ h2]
        exact hF7neg_pw (fun hEq => hkl (congrArg Sigma.fst hEq))
    m_eps := 36
    m_del := 120
    hm_eps := by decide
    hm_del := by decide
    F7_mixed := fun k t x hx => by
      by_cases h : (P2.dec₂ k).isPlusTerminal t = true
      · rw [hF7_pos_eq k t h] at hx
        exact p1bStep3_mixedChain_mono (by decide) (by decide) (H2.F7_pos_mixed ⟨k, ⟨t, h⟩⟩ hx)
      · rw [hF7_neg_eq k t h] at hx
        exact (seq (enum ⟨k, ⟨t, Bool.eq_false_iff.mpr h⟩⟩ + 1)).1.1.mixed
          ⟨k, ⟨t, Bool.eq_false_iff.mpr h⟩⟩ hx
  }⟩

end Step3GlobalSeparationDriver

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.step3_prop181_step3_of_pieces
