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

set_option maxHeartbeats 1000000 in
/-- Step 1 P2: straighten all retagged plus caps into embedded,
pairwise framing-disjoint caps with their exact rescaled outer annuli,
preserving avoidance of the complete clean-sphere family. -/
theorem cdxUltra3A_rich_embedded_caps
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet),
      P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    (hScap : ∀ k i₁ l t, Disjoint (S_clean k i₁).closedCarrier (range (P1.cap7_pos l t).disc.disc.core))
    (hSmix : ∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) :
    let A := Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
    ∃ (b' : A → FramedDiskBoundary M OG.obstacleWExt) (C' : ∀ a, SmoothCap4D (b' a))
      (scale rs : A → ℝ),
      (∀ a, 0 < scale a ∧ scale a ≤ 1 / 32) ∧
      (∀ a, 1 / 2 ≤ rs a ∧ rs a < 1) ∧
      (∀ a, Injective (C' a).disc.framing) ∧
      Pairwise (fun a c => Disjoint (range (C' a).disc.framing) (range (C' c).disc.framing)) ∧
      LocallyFinite (fun a => range (C' a).disc.framing) ∧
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
  let Z : Set M := ⋃ a : B, (S_clean a.1 a.2).closedCarrier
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
  obtain ⟨V, hVo, hVlf, hCV, hVK, hVS, hVF, hVMix⟩ :=
    cdxUltra3A_rich_cap_core_rooms P1 S_clean hScap hSmix
  obtain ⟨ρ, bt, Ct, hρ, hext, hc, _, hVt, hBdy⟩ :=
    cdxS2P2_shrink_family_boundary_clear b C V hVo hVlf hCV hDisj
  have hVZ (a : A) : Disjoint (V a) Z :=
    disjoint_iUnion_right.mpr fun c => hVS a c.1 c.2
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
    hInj, hPw, hLf, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact ⟨mul_pos (hρ a).1 (hη0 a),
      (mul_le_mul_of_nonneg_right (hρ a).2 (hη0 a).le).trans (by simpa using hη32 a)⟩
  · intro a l i₁
    exact (hZ a).mono_right (subset_iUnion (fun q : B => (S_clean q.1 q.2).closedCarrier) ⟨l,i₁⟩)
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
#print axioms Poincare4DModern.Core.cdxUltra3A_rich_embedded_caps
