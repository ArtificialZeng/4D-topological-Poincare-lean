import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_21_RichCapRooms4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_08_Step1P2CapThin4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}

/-- The handle-index family is locally finite, even if the outer tower index is infinite. -/
theorem cdxS2P2_rich_handle_rooms_lf
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) :
    LocallyFinite P1.W_h := by
  classical
  exact p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1)
    (by omega) (by omega) (fun k h => P1.W_h ⟨k,h⟩)
    (fun k h x hx => p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ k) (P1.hWh_sub_H5U ⟨k,h⟩ hx))

/-- Compact protected exterior data are globally closed and miss every original cap core. -/
theorem cdxS2P2_rich_protection
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) :
    let Z := ⋃ h, closure (P1.U_A1 h) ∪ range (P1.D_pos3 h).disc.core
    IsClosed Z ∧
    (∀ k t, Disjoint (range (P1.cap7_pos k t).disc.disc.core) Z) := by
  intro Z
  have hsub (h : P181S3PlusHdl P1.T6₁ P1.dec₁) :
      closure (P1.U_A1 h) ∪ range (P1.D_pos3 h).disc.core ⊆ P1.W_h h :=
    union_subset ((P1.hUA1_cl_sub h).trans sdiff_subset)
      ((P1.D_pos3 h).disc.range_core_subset.trans ((P1.hDpos3_sub_Vext h).trans (P1.hVext_sub_W h)))
  refine ⟨(cdxS2P2_rich_handle_rooms_lf P1 |>.subset hsub).isClosed_iUnion (fun h =>
    ((P1.hUA1_cpt h).union (isCompact_range (P1.D_pos3 h).disc.core.continuous)).isClosed), ?_⟩
  intro k t
  exact disjoint_iUnion_right.mpr fun h => ((P1.hWh_disj_cap7 h k t).mono_left (hsub h)).symm

set_option maxHeartbeats 3000000 in
/-- Rich cap preparation with a further arbitrary closed obstacle.
The extra set may consist of all protected exterior dual cores and handle rooms. -/
theorem cdxS2P2_rich_embedded_caps_avoid
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet),
      P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    (hScap : ∀ k i₁ l t, Disjoint (S_clean k i₁).closedCarrier (range (P1.cap7_pos l t).disc.disc.core))
    (hSmix : ∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt))
    (Z_extra : Set M) (hZextra : IsClosed Z_extra)
    (hCapExtra : ∀ k t, Disjoint (range (P1.cap7_pos k t).disc.disc.core) Z_extra) :
    let A := Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
    ∃ (b' : A → FramedDiskBoundary M OG.obstacleWExt) (C' : ∀ a, SmoothCap4D (b' a))
      (scale rs : A → ℝ),
      (∀ a, 0 < scale a ∧ scale a ≤ 1 / 32) ∧
      (∀ a, 1 / 2 ≤ rs a ∧ rs a < 1) ∧
      (∀ a, Injective (C' a).disc.framing) ∧
      Pairwise (fun a c => Disjoint (range (C' a).disc.framing) (range (C' c).disc.framing)) ∧
      LocallyFinite (fun a => range (C' a).disc.framing) ∧
      (∀ a, Disjoint (range (C' a).disc.framing) Z_extra) ∧
      (∀ a l i₁, Disjoint (range (C' a).disc.framing) (S_clean l i₁).closedCarrier) ∧
      (∀ a l, a.1 ≠ l → Disjoint (range (b' a).map) (P1.T6₁ l).baseCarrier) ∧
      (∀ a x, x ∈ range (C' a).disc.framing →
        P1BStep3MixedChain r ε 3 3 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) ∧
      (∀ a (h0 : 0 < scale a) (h32 : scale a ≤ 1 / 32),
        b' a = (P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) h0 h32) ∧
      (∀ a (p : StandardHandle), rs a ≤ ‖(p.1 : Euc2)‖ →
        (C' a).disc.framing p = (P1.cap7_pos a.1 a.2).disc.disc.extMap
          (euc2ProdToEuc4 (p.1.1, scale a • p.2.1))) := by
  classical
  intro A
  let B := Σ k, (P1.dec₁ k).r₁.Outlet
  let Z : Set M := (⋃ a : B, (S_clean a.1 a.2).closedCarrier) ∪ Z_extra
  let b (a : A) := (P1.cap7_pos a.1 a.2).b
  let C (a : A) : SmoothCap4D (b a) := (P1.cap7_pos a.1 a.2).disc
  let e (a : A) : Σ k, (C1.T6 k).tower.Terminal := ⟨a.1, (P1.ePlusTerm a.1 a.2).1⟩
  have he : Injective e := by
    rintro ⟨k,t⟩ ⟨l,s⟩ h
    have hkl := (Sigma.mk.inj h).1
    change k = l at hkl
    subst l
    have hts : (P1.ePlusTerm k t).1 = (P1.ePlusTerm k s).1 := eq_of_heq (Sigma.mk.inj h).2
    exact congrArg (Sigma.mk k) ((P1.ePlusTerm k).injective (Subtype.ext hts))
  have hCore (a : A) (u : ClosedD2) : (C a).disc.core u = (S0.cap7_gp (e a).1 (e a).2).disc.disc.core u :=
    P1.hcap7_pos_core a.1 a.2 u
  have hNe {a c : A} {u v : ClosedD2} (h : (a,u) ≠ (c,v)) : (e a,u) ≠ (e c,v) :=
    fun heq => h (Prod.ext (he (Prod.mk.inj heq).1) (Prod.mk.inj heq).2)
  have hDisj (a c : A) (hne : a ≠ c) :
      Disjoint (range (C a).disc.core) ((C c).disc.core '' {u : ClosedD2 | ‖u.1‖ = 1}) := by
    rw [disjoint_left]
    rintro _ ⟨u,rfl⟩ ⟨v,hv,hEq⟩
    have hEq' : (S0.cap7_gp (e a).1 (e a).2).disc.disc.core u = (S0.cap7_gp (e c).1 (e c).2).disc.disc.core v := by
      rw [← hCore, ← hCore]; exact hEq.symm
    have hlt := (S0.cap7_transv (e a) (e c) u v (hNe (fun h => hne (congrArg Prod.fst h))) hEq').2.1
    exact (ne_of_lt hlt) hv
  obtain ⟨V₀, hV₀o, hV₀lf, hCV₀, hV₀K, hV₀S, hV₀F, hV₀Mix⟩ :=
    cdxUltra3A_rich_cap_core_rooms P1 S_clean hScap hSmix
  let V (a : A) := V₀ a \ Z_extra
  have hVsub (a : A) : V a ⊆ V₀ a := sdiff_subset
  have hVo (a : A) : IsOpen (V a) := (hV₀o a).sdiff hZextra
  have hVlf : LocallyFinite V := hV₀lf.subset hVsub
  have hCV (a : A) : range (C a).disc.core ⊆ V a :=
    fun x hx => ⟨hCV₀ a hx, fun hz => disjoint_left.mp (hCapExtra a.1 a.2) hx hz⟩
  have hVK (a : A) : Disjoint (V a) OG.obstacleWExt := (hV₀K a).mono_left (hVsub a)
  have hVS (a : A) (l : OG.κ) (i₁ : (P1.dec₁ l).r₁.Outlet) :
      Disjoint (V a) (S_clean l i₁).closedCarrier := (hV₀S a l i₁).mono_left (hVsub a)
  have hVF (a : A) (l : OG.κ) (hne : a.1 ≠ l) : Disjoint (V a) (P1.T6₁ l).baseCarrier :=
    (hV₀F a l hne).mono_left (hVsub a)
  have hVMix (a : A) (x : M) (hx : x ∈ V a) :
      P1BStep3MixedChain r ε 1 1 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt) :=
    hV₀Mix a x (hVsub a hx)
  obtain ⟨ρ, bt, Ct, hρ, hext, hc, _, hVt, hBdy⟩ :=
    cdxS2P2_shrink_family_boundary_clear b C V hVo hVlf hCV hDisj
  have hVZ (a : A) : Disjoint (V a) Z :=
    by
      change Disjoint (V a) ((⋃ c : B, (S_clean c.1 c.2).closedCarrier) ∪ Z_extra)
      exact Disjoint.union_right
        (disjoint_iUnion_right.mpr fun c : B => hVS a c.1 c.2)
        (disjoint_left.mpr fun _ hx hz => hx.2 hz)
  have hSelfFin (a : A) : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Ct a).disc.core p.1 = (Ct a).disc.core p.2}.Finite := by
    refine (S0.cap7_fin (e a) (e a)).subset ?_
    rintro q ⟨hn,hEq⟩
    exact ⟨hNe (fun h => hn (congrArg Prod.snd h)), by rwa [← hCore, ← hCore, ← hc, ← hc]⟩
  have hPairFin (a c : A) (hn : a ≠ c) : {p : ClosedD2 × ClosedD2 | (Ct a).disc.core p.1 = (Ct c).disc.core p.2}.Finite := by
    refine (S0.cap7_fin (e a) (e c)).subset ?_
    intro q hEq
    exact ⟨hNe (fun h => hn (congrArg Prod.fst h)), by rwa [← hCore, ← hCore, ← hc, ← hc]⟩
  have hNT (a c d : A) (x y z : ClosedD2)
      (hxy : (a,x) ≠ (c,y)) (hxz : (a,x) ≠ (d,z)) (hyz : (c,y) ≠ (d,z))
      (hEq : (Ct a).disc.core x = (Ct c).disc.core y) :
      (Ct a).disc.core x ≠ (Ct d).disc.core z := by
    rw [hc, hc] at hEq
    rw [hc, hc, hCore, hCore]
    exact S0.cap7_nt (e a) (e c) (e d) x y z (hNe hxy) (hNe hxz) (hNe hyz)
      (by rwa [← hCore, ← hCore])
  obtain ⟨η, hη0, hη32, Cu, hInj, hPw, hSub, hAnn, hZ, hLf⟩ :=
    fplus_countable_unembed_caps_with_outerAnnulus bt Ct V Z hVo hVt hVlf hVK hVZ hBdy hSelfFin hPairFin hNT
  choose rs hLo hHi hAnn' using hAnn
  refine ⟨_, Cu, fun a => ρ a * η a, rs, ?_, fun a => ⟨hLo a, hHi a⟩,
    hInj, hPw, hLf, fun a => (hZ a).mono_right subset_union_right, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact ⟨mul_pos (hρ a).1 (hη0 a),
      (mul_le_mul_of_nonneg_right (hρ a).2 (hη0 a).le).trans (by simpa using hη32 a)⟩
  · intro a l i₁
    exact (hZ a).mono_right ((subset_iUnion (fun q : B => (S_clean q.1 q.2).closedCarrier) ⟨l,i₁⟩).trans subset_union_left)
  · intro a l hne
    refine (hVF a l hne).mono_left ?_
    have h1 : range ((bt a).subDisc (α := 0) (by norm_num) (hη0 a) (hη32 a)).map ⊆ range (bt a).map :=
      by
        rintro _ ⟨p, rfl⟩
        exact ⟨subDiscAttachingCoord (α := 0) (by norm_num) (hη0 a) (hη32 a) p, rfl⟩
    refine h1.trans ((show range (bt a).map ⊆ range (Ct a).disc.framing from ?_).trans (hVt a))
    rintro _ ⟨p,rfl⟩
    exact ⟨p.1, (Ct a).disc.agrees_boundary p⟩
  · intro a x hx
    rcases hSub a hx with h | h
    · exact p1bStep3_mixedChain_mono (by omega) (by omega) (hVMix a x (hVt a h))
    · rcases mem_iUnion.mp h with ⟨c,hc'⟩
      rcases mem_iUnion.mp hc' with ⟨hHit,hxc⟩
      obtain ⟨y, hyA, hyC⟩ := hHit
      exact p1bStep3_mixedChain_jump (hVMix a y (hVt a hyA)) (hVMix c y hyC) (hVMix c x hxc)
  · intro a h0 h32
    let b_fin := (bt a).subDisc (α := 0) (by norm_num) (hη0 a) (hη32 a)
    let b_tar := (b a).subDisc (α := 0) (by norm_num) h0 h32
    change b_fin = b_tar
    have hm : b_fin.map = b_tar.map := by
      funext p
      have hp : rs a ≤ ‖(p.1.1 : Euc2)‖ := by
        rw [mem_sphere_zero_iff_norm.mp p.2]; exact (hHi a).le
      change b_fin.map p = _
      rw [← (Cu a).disc.agrees_boundary p, hAnn' a p.1 hp, hext,
        euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
      let q := subDiscAttachingCoord (α := 0) (by norm_num) h0 h32 p
      change (C a).disc.extMap _ = (b a).map q
      rw [← (C a).disc.agrees_boundary q, ← (C a).disc.extMap_eq]
      congr 1
      unfold handleToEuc4 q subDiscAttachingCoord
      congr 1
      exact Prod.ext rfl (by ext i; fin_cases i <;> simp)
    have hExt : ∀ p q : FramedDiskBoundary M OG.obstacleWExt, p.map = q.map → p = q := by
      intro p q hEq
      cases p; cases q; congr
    exact hExt b_fin b_tar hm
  · intro a p hp
    rw [hAnn' a p hp, hext, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_rich_handle_rooms_lf
#print axioms Poincare4DModern.Core.cdxS2P2_rich_protection
#print axioms Poincare4DModern.Core.cdxS2P2_rich_embedded_caps_avoid
