import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_32_PreparedCapsTubeClose4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04B2A_RichCapAndPatchPrep4D
import Batteries.Tactic.OpenPrivate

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
open private fplus06c1_subCap_zero_framing from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C1_UnembedAndPatchNecks4D

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}

set_option maxHeartbeats 1400000 in
/-- After the inner cap is glued, shrink its entire normal framing
one last time, preserving all core hits. This ensures the exact original
outer annulus has full-frame open-base clearance, and that its closed
annulus misses every prepared patch core, including at radius one. -/
theorem cdxS2P2_final_rich_collar_shrink
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    (HP : M2RichHandlePrep P1 S_clean) :
    let H := P181S3PlusHdl P1.T6₁ P1.dec₁
    let A := Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
    let B := ⋃ k, (P1.T6₁ k).baseCarrier
    ∀ (a : A) (b : FramedDiskBoundary M OG.obstacleWExt) (G : SmoothCap4D b)
      (η rs : ℝ),
      0 < η → η ≤ 1 / 32 → 1 / 2 ≤ rs → rs < 1 →
      Injective G.disc.framing →
      (∀ p : StandardHandle, rs ≤ ‖(p.1 : Euc2)‖ → G.disc.framing p =
        (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1,η • p.2.1))) →
      (∀ h : H, Disjoint (G.disc.core '' {u : ClosedD2 | rs ≤ ‖u.1‖}) (range (HP.F_patch' h).core)) →
      ((G.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ rs}) ∩ B ⊆ ⋃ h : H, range (HP.F_patch' h).core) →
      ∃ (η' : ℝ) (hη'0 : 0 < η') (hη'32 : η' ≤ 1 / 32)
        (G' : SmoothCap4D ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) hη'0 hη'32)),
        η' ≤ η ∧
        Injective G'.disc.framing ∧
        range G'.disc.framing ⊆ range G.disc.framing ∧
        range ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) hη'0 hη'32).map ⊆ range b.map ∧
        (∀ u : ClosedD2, G'.disc.core u = G.disc.core u) ∧
        discCoreMap4D G'.disc = discCoreMap4D G.disc ∧
        (∀ p : StandardHandle, rs ≤ ‖(p.1 : Euc2)‖ → G'.disc.framing p =
          (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1,η' • p.2.1))) ∧
        (∀ h : H, Disjoint (G'.disc.framing '' {p : StandardHandle | rs ≤ ‖(p.1 : Euc2)‖}) (range (HP.F_patch' h).core)) ∧
        ((G'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∩ B ⊆ ⋃ h : H, range (HP.F_patch' h).core) := by
  classical
  intro H A B a b G η rs hη0 hη32 hrs0 hrs1 hInj hAnn hSep hInner
  let C := (P1.cap7_pos a.1 a.2).disc
  let Z := ⋃ h : H, range (HP.F_patch' h).core
  have hWlf := cdxS2P2_rich_handle_rooms_lf P1
  have hZcl : IsClosed Z :=
    (hWlf.subset fun h => ((HP.F_patch' h).range_core_subset.trans (HP.hF'_sub_OF' h)).trans
      ((HP.hOF'_sub h).trans (P1.hOF_sub_W h))).isClosed_iUnion
      (fun h => (isCompact_range (HP.F_patch' h).core.continuous).isClosed)
  have hSepZ : Disjoint (G.disc.core '' {u : ClosedD2 | rs ≤ ‖u.1‖}) Z :=
    disjoint_iUnion_right.mpr hSep
  let A₀ := euc2ProdToEuc4 '' ((({u : Euc2 | u ∈ ClosedD2 ∧ rs ≤ ‖u‖}) : Set Euc2) ×ˢ {(0 : Euc2)})
  have hAc : IsCompact A₀ :=
    (((isCompact_closedBall (0 : Euc2) 1).inter_right (isClosed_le continuous_const continuous_norm)).prod
      isCompact_singleton).image continuous_euc2ProdToEuc4
  have hAV : A₀ ⊆ G.disc.extMap ⁻¹' Zᶜ := by
    rintro _ ⟨⟨u,v⟩,⟨⟨hu,hn⟩,hv⟩,rfl⟩ hZ
    have hv0 : v = 0 := hv
    subst v
    exact disjoint_left.mp hSepZ ⟨⟨u,hu⟩,hn,(discCoreMap4D_eq_core G.disc ⟨u,hu⟩).symm⟩ hZ
  obtain ⟨δ,hδ0,hδ⟩ := hAc.exists_thickening_subset_open
    (hZcl.isOpen_compl.preimage G.disc.contMDiff_extMap.continuous) hAV
  obtain ⟨μ,hμ0,hμ32,hμ⟩ := close3A_rich_cap7_openCollar_clear P1 hCol a.1 a.2
  let ρ := min 1 (min (δ / 2) (μ / η))
  have hρ0 : 0 < ρ := lt_min zero_lt_one (lt_min (half_pos hδ0) (div_pos hμ0 hη0))
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρδ : ρ < δ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ0)
  let η' := η * ρ
  have hη'0 : 0 < η' := mul_pos hη0 hρ0
  have hη'η : η' ≤ η := by
    dsimp [η']; exact (mul_le_mul_of_nonneg_left hρ1 hη0.le).trans_eq (mul_one _)
  have hη'μ : η' ≤ μ := by
    dsimp [η']; rw [mul_comm]; exact (le_div_iff₀ hη0).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hη'32 : η' ≤ 1 / 32 := hη'η.trans hη32
  obtain ⟨b',G',hExt,hFr,hCore,hSub⟩ := sub1BC05A_shrink_normal_smoothCap G hρ0 hρ1
  let sc (p : StandardHandle) : StandardHandle := (p.1,⟨ρ • p.2.1,mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_of_nonneg hρ0.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) hρ0.le).trans (by rw [mul_one]; exact hρ1))⟩)
  have hsc (p : StandardHandle) : G'.disc.framing p = G.disc.framing (sc p) := by rw [hFr,← G.disc.extMap_eq]; rfl
  have hG'inj : Injective G'.disc.framing := by
    intro p q he
    rw [hsc,hsc] at he
    have hh := hInj he
    have hp : (sc p).1 = (sc q).1 := congrArg Prod.fst hh
    exact Prod.ext hp (Subtype.ext (smul_right_injective Euc2 hρ0.ne' (congrArg (fun z : StandardHandle => z.2.1) hh)))
  have hAnn' (p : StandardHandle) (hp : rs ≤ ‖(p.1 : Euc2)‖) : G'.disc.framing p =
      C.disc.extMap (euc2ProdToEuc4 (p.1.1,η' • p.2.1)) := by
    rw [hsc,hAnn (sc p) hp]
    change C.disc.extMap (euc2ProdToEuc4 (p.1.1,η • (ρ • p.2.1))) = _
    rw [smul_smul]
  let b₀ := (P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) hη'0 hη'32
  have hEq : b' = b₀ := by
    have hm : ∀ p : attachingRegion, b'.map p = b₀.map p := by
      intro p
      rw [← G'.disc.agrees_boundary p,hAnn' p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; exact hrs1.le)]
      change _ = ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) hη'0 hη'32).map p
      rw [← (C.subCap (α := 0) (by norm_num) hη'0 hη'32).disc.agrees_boundary p,
        fplus06c1_subCap_zero_framing C hη'0 hη'32]
    have hh : ∀ b₁ b₂ : FramedDiskBoundary M OG.obstacleWExt, b₁.map = b₂.map → b₁ = b₂ := by
      rintro ⟨_,_,_⟩ ⟨_,_,_⟩ he; cases he; rfl
    exact hh _ _ (funext hm)
  let G₀ : SmoothCap4D b₀ := hEq ▸ G'
  have hG₀fr : G₀.disc.framing = G'.disc.framing := by
    have hh : ∀ b₁ b₂ : FramedDiskBoundary M OG.obstacleWExt, ∀ he : b₁ = b₂, ∀ C : SmoothCap4D b₁,
        (he ▸ C : SmoothCap4D b₂).disc.framing = C.disc.framing := by rintro _ _ rfl _; rfl
    exact hh _ _ hEq G'
  have hG₀map : discCoreMap4D G₀.disc = discCoreMap4D G'.disc := by
    have hh : ∀ b₁ b₂ : FramedDiskBoundary M OG.obstacleWExt, ∀ he : b₁ = b₂, ∀ C : SmoothCap4D b₁,
        discCoreMap4D (he ▸ C : SmoothCap4D b₂).disc = discCoreMap4D C.disc := by rintro _ _ rfl _; rfl
    exact hh _ _ hEq G'
  have hCore₀ (u : ClosedD2) : G₀.disc.core u = G.disc.core u :=
    (discCoreMap4D_eq_core _ u).symm.trans ((congrFun hG₀map u.1).trans ((discCoreMap4D_eq_core _ u).trans (hCore u)))
  refine ⟨η',hη'0,hη'32,G₀,hη'η,by rwa [hG₀fr],by rwa [hG₀fr],?_,hCore₀,?_,fun p hp => by rw [hG₀fr]; exact hAnn' p hp,?_,?_⟩
  · rintro x ⟨p,rfl⟩
    change b₀.map p ∈ range b.map
    rw [← G₀.disc.agrees_boundary p,hG₀fr,hsc]
    let p' : attachingRegion := ⟨sc p.1,p.2⟩
    exact ⟨p',(G.disc.agrees_boundary p').symm⟩
  · rw [hG₀map]
    funext u
    unfold discCoreMap4D
    rw [hExt]; simp
  · intro h
    rw [hG₀fr,disjoint_left]
    rintro _ ⟨p,hp,rfl⟩ hF
    have hZmem : G'.disc.framing p ∈ Z := mem_iUnion.mpr ⟨h,hF⟩
    rw [hFr] at hZmem
    apply hδ _ hZmem
    refine mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1,0),⟨(p.1.1,0),⟨⟨p.1.2,hp⟩,rfl⟩,rfl⟩,?_⟩
    rw [dist_eq_norm]
    have hn := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ • p.2.1) p.1.1 0
    rw [sub_self,norm_zero,zero_add,sub_zero,norm_smul,Real.norm_of_nonneg hρ0.le] at hn
    exact (hn.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) hρ0.le)).trans_lt hρδ
  · intro x ⟨⟨p,hp,hx⟩,hB⟩
    by_cases hr : ‖(p.1 : Euc2)‖ ≤ rs
    · exact hInner ⟨⟨sc p,hr,(hsc p).symm.trans ((congrArg (fun f => f p) hG₀fr).symm.trans hx)⟩,hB⟩
    · have hAnn₀ := hAnn' p (le_of_lt (not_le.mp hr))
      rw [hG₀fr,hAnn₀] at hx
      let q : StandardHandle := (p.1,⟨(η' / μ) • p.2.1,mem_closedBall_zero_iff.mpr (by
        rw [norm_smul,Real.norm_of_nonneg (div_nonneg hη'0.le hμ0.le)]
        have hle : η' / μ ≤ 1 := (div_le_iff₀ hμ0).mpr (by simpa using hη'μ)
        exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) (div_nonneg hη'0.le hμ0.le)).trans
          (by rw [mul_one]; exact hle))⟩)
      have hq : (C.subCap (α := 0) (by norm_num) hμ0 hμ32).disc.framing q = x := by
        rw [fplus06c1_subCap_zero_framing C hμ0 hμ32]
        change C.disc.extMap (euc2ProdToEuc4 (p.1.1,μ • ((η' / μ) • p.2.1))) = x
        rw [smul_smul]
        have he : μ * (η' / μ) = η' := by field_simp
        rw [he]
        exact hx
      obtain ⟨k,hk⟩ := mem_iUnion.mp hB
      exact (disjoint_left.mp (hμ k) ⟨q,hp,hq⟩ hk).elim

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_final_rich_collar_shrink
