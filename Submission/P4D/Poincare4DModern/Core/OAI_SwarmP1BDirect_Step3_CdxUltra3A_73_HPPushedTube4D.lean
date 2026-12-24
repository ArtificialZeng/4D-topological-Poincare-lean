import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_71_HPStaticProtection4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_33_HPInnerFrameClear4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_35_GluedCoreHits4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_36_FinalRichCollarShrink4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_39_InnerSeamProtection4D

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

variable (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
variable (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
variable (HP : M2RichHandlePrep P1 S_clean)

set_option maxHeartbeats 8000000 in
/-- The actual final assembly following the HP inner push. All required
normal shrink, exact collar gluing, transverse hit transfer and tubing
are applied. The additional premises are solely the geometric output of
the fitted cut-family and global push stages. -/
theorem cdxUltra3A_HP_pushed_tube
    (hCol : P1BStep3CollarAndLShrunk C1)
    (hSfor : ∀ k i l, k ≠ l → Disjoint (S_clean k i).closedCarrier (P1.T6₁ l).baseCarrier)
    (hSA1 : ∀ k i h, Disjoint (S_clean k i).closedCarrier (closure (P1.U_A1 h)))
    (hSmix : ∀ k i x, x ∈ (S_clean k i).closedCarrier →
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) :
    let A := CdxUltra3APlusTerm P1
    let H := CdxUltra3ARichHdl P1
    ∀ (b₀ bᵢ : A → FramedDiskBoundary M OG.obstacleWExt)
      (C : ∀ a, SmoothCap4D (b₀ a)) (I J : ∀ a, SmoothCap4D (bᵢ a))
      (η τ s κ : A → ℝ),
      (∀ a, 0 < η a ∧ η a ≤ 1/32) →
      (∀ a, 1/2 ≤ τ a ∧ τ a < 1) →
      (∀ a, 0 < s a ∧ s a < 1) →
      (∀ a, 0 < κ a ∧ κ a ≤ 1) →
      (∀ a, Injective (C a).disc.framing) →
      Pairwise (fun a c => Disjoint (range (C a).disc.framing) (range (C c).disc.framing)) →
      (∀ a p, τ a ≤ ‖p.1.1‖ → (C a).disc.framing p =
        (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1,η a • p.2.1))) →
      (∀ a k, a.1 ≠ k → Disjoint (range (b₀ a).map) (P1.T6₁ k).baseCarrier) →
      (∀ a, Disjoint (range (C a).disc.framing) (cdxUltra3A_HPcapProtect P1 S_clean HP)) →
      (∀ a k i, Disjoint (range (C a).disc.framing) (S_clean k i).closedCarrier) →
      (∀ a x, x ∈ range (C a).disc.framing → P1BStep3MixedChain r ε 3 3 x
        ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) →
      (∀ a p, (I a).disc.framing p =
        (C a).disc.extMap (euc2ProdToEuc4 (τ a • p.1.1,κ a • p.2.1))) →
      (∀ a, Injective (J a).disc.framing) →
      Pairwise (fun a c => Disjoint (range (J a).disc.framing) (range (J c).disc.framing)) →
      (∀ a p, s a ≤ ‖p.1.1‖ → (J a).disc.framing p = (I a).disc.framing p) →
      (∀ a c x, x ∈ (C c).disc.core '' {u : ClosedD2 | τ c ≤ ‖u.1‖} →
        x ∈ range (J a).disc.framing → x ∈ range (I a).disc.framing) →
      (∀ a, Disjoint (range (J a).disc.framing) (cdxUltra3A_HPcapProtect P1 S_clean HP)) →
      (∀ a k i, Disjoint (range (J a).disc.framing) (S_clean k i).closedCarrier) →
      (∀ a, range (J a).disc.core ∩ (⋃ k, (P1.T6₁ k).baseCarrier) ⊆
        ⋃ h : H, (HP.F_patch' h).core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) →
      (∀ a h x, (J a).disc.core x ∈ range (HP.F_patch' h).core →
        ∃ u ∈ OpenD2, discCoreMap4D (HP.F_patch' h) u = (J a).disc.core x) →
      (∀ a h (x : ClosedD2) u, u ∈ OpenD2 →
        IsManifoldTransverseAt 4 (discCoreMap4D (J a).disc) (discCoreMap4D (HP.F_patch' h)) x.1 u) →
      (∀ h, {p : A × ClosedD2 | (J p.1).disc.core p.2 ∈ range (HP.F_patch' h).core}.Finite) →
      (∀ a x, x ∈ range (J a).disc.framing → P1BStep3MixedChain r ε 3 4 x
        ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) →
      ∃ (b_pos : ∀ k (_ : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}),
        FramedDiskBoundary M OG.obstacleWExt)
        (G4_pos : ∀ k t, SmoothModelGrope4D (b_pos k t) 4),
        (∀ k t, ((P1.T6₁ k).Φ ∘ ((P1.T6₁ k).tower.terminalBoundary t.1).chart) =ᶠ[𝓝ˢ attachingCircle]
          ((G4_pos k t).stage.baseMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Pairwise (fun a₁ a₂ : A => Disjoint (G4_pos a₁.1 a₁.2).carrier (G4_pos a₂.1 a₂.2).carrier) ∧
        (∀ k t, Disjoint ((G4_pos k t).carrier \ range (b_pos k t).map) (P1.T6₁ k).baseCarrier) ∧
        (∀ k t l, k ≠ l → Disjoint (G4_pos k t).carrier (P1.T6₁ l).baseCarrier) ∧
        (∀ k t l i, Disjoint (G4_pos k t).carrier (S_clean l i).closedCarrier) ∧
        (∀ k t x, x ∈ (G4_pos k t).carrier →
          P1BStep3MixedChain r ε 3 10 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
  classical
  intro A H b₀ bᵢ C I J η τ s κ hη hτ hs hκ hCi hCp hCAnn hCBdy hCclear hCS hCmix
    hInit hJi hJpw hJAnn hJKeep hJclear hJS hJCore hJHit hJTr hJFin hJmix
  have hτ0 (a : A) : 0 < τ a := lt_of_lt_of_le (by norm_num) (hτ a).1
  obtain ⟨hOwn,hOther⟩ := cdxS2P2_inner_seam_protection C I J hCi hCp hJi τ s κ
    hτ0 (fun a => (hτ a).2) (fun a => (hs a).2) (fun a => (hκ a).1) (fun a => (hκ a).2)
      hInit hJAnn hJKeep
  obtain ⟨ρ,bJ',J',hρ,hJExt,hJFr,hJCore',hJMap,hJSub,hJInj,hJBase⟩ :=
    cdxS2P2_HP_inner_frame_clear P1 hCol S_clean HP bᵢ J hJi hJCore
  let sh (a : A) (p : StandardHandle) : StandardHandle := (p.1,⟨ρ a • p.2.1,mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (hρ a).1.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) (hρ a).1.le).trans
      (by rw [mul_one]; exact (hρ a).2))⟩)
  have hsh (a : A) (p : StandardHandle) : (J' a).disc.framing p = (J a).disc.framing (sh a p) := by
    rw [hJFr,← (J a).disc.extMap_eq]; rfl
  let κ' (a : A) := κ a * ρ a
  have hκ'0 (a : A) : 0 < κ' a := mul_pos (hκ a).1 (hρ a).1
  have hκ'1 (a : A) : κ' a ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hρ a).2 (hκ a).1.le).trans (by simpa using (hκ a).2)
  have hJAnn' (a : A) (p : StandardHandle) (hp : s a ≤ ‖p.1.1‖) : (J' a).disc.framing p =
      (C a).disc.extMap (euc2ProdToEuc4 (τ a • p.1.1,κ' a • p.2.1)) := by
    rw [hsh,hJAnn a (sh a p) hp,hInit]
    change _ = (C a).disc.extMap (euc2ProdToEuc4 (τ a • p.1.1,(κ a * ρ a) • p.2.1))
    rw [smul_smul]
  have hOwn' (a : A) : Disjoint ((J' a).disc.framing '' {p : StandardHandle | ‖p.1.1‖ ≤ s a})
      ((C a).disc.core '' {u : ClosedD2 | τ a ≤ ‖u.1‖}) := by
    apply (hOwn a).mono_left
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨sh a p,hp,(hsh a p).symm⟩
  have hJLf : LocallyFinite (fun a : A => range (J a).disc.framing) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 3) (m_del := 4) (by omega) (by omega) _ (fun k a => hJmix ⟨k,a⟩)
  obtain ⟨bG,G,ξ,hξ,hGi,hGp,hGSub,hGOut,hGIn,hGb⟩ :=
    cdxS2P2_glue_scaled_inner_family b₀ bJ' C J' hCi hCp hJInj
      (fun _ _ hn => (hJpw hn).mono (hJSub _) (hJSub _)) (hJLf.subset hJSub)
      τ s κ' hτ0 (fun a => (hτ a).2) (fun a => (hs a).1) (fun a => (hs a).2)
      hκ'0 hκ'1 hJAnn' hOwn' (fun a c hn => (hOther a c hn).mono_left (hJSub a))
  let μ (a : A) := η a * (κ' a * ξ a)
  have hμ0 (a : A) : 0 < μ a := mul_pos (hη a).1 (mul_pos (hκ'0 a) (hξ a).1)
  have hκξ1 (a : A) : κ' a * ξ a ≤ 1 := by
    calc
      κ' a * ξ a ≤ κ' a * 1 := mul_le_mul_of_nonneg_left
        ((hξ a).2.trans (by norm_num : (1/32 : ℝ) ≤ 1)) (hκ'0 a).le
      _ = κ' a := mul_one _
      _ ≤ 1 := hκ'1 a
  have hμ32 (a : A) : μ a ≤ 1/32 :=
    (mul_le_mul_of_nonneg_left (hκξ1 a) (hη a).1.le).trans (by simpa using (hη a).2)
  let qOut (a : A) (p : StandardHandle) : StandardHandle :=
    (p.1,⟨(κ' a * ξ a) • p.2.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (mul_pos (hκ'0 a) (hξ a).1).le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2)
        (mul_pos (hκ'0 a) (hξ a).1).le).trans (by rw [mul_one]; exact hκξ1 a))⟩)
  have hGAnn (a : A) (p : StandardHandle) (hp : τ a ≤ ‖p.1.1‖) :
      (G a).disc.framing p = (P1.cap7_pos a.1 a.2).disc.disc.extMap
        (euc2ProdToEuc4 (p.1.1,μ a • p.2.1)) := by
    rw [hGOut a p hp]
    rw [show (C a).disc.extMap (euc2ProdToEuc4 (p.1.1,(κ' a * ξ a) • p.2.1)) =
      (C a).disc.framing (qOut a p) by rw [← (C a).disc.extMap_eq]; rfl,
      hCAnn a (qOut a p) hp]
    change _ = (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1,(η a * (κ' a * ξ a)) • p.2.1))
    rw [smul_smul]
  have hGOuterCore (a : A) (x : ClosedD2) (hx : τ a ≤ ‖x.1‖) :
      (G a).disc.core x = (C a).disc.core x := by
    change (G a).disc.framing (x,⟨0,mem_closedBall_self zero_le_one⟩) = _
    rw [hGOut a (x,⟨0,mem_closedBall_self zero_le_one⟩) hx]
    simp only [smul_zero]
    exact discCoreMap4D_eq_core (C a).disc x
  have hGInnerCore (a : A) (x : ClosedD2) (hx : ‖x.1‖ ≤ τ a) :
      (G a).disc.core x = (J' a).disc.core ⟨(τ a)⁻¹ • x.1,mem_closedBall_zero_iff.mpr (by
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hτ0 a).le),inv_mul_le_iff₀ (hτ0 a),mul_one]; exact hx)⟩ := by
    change (G a).disc.framing (x,⟨0,mem_closedBall_self zero_le_one⟩) = _
    rw [hGIn a (x,⟨0,mem_closedBall_self zero_le_one⟩) hx]
    simp only [smul_zero]
    change discCoreMap4D (J' a).disc ((τ a)⁻¹ • x.1) = _
    exact discCoreMap4D_eq_core (J' a).disc ⟨(τ a)⁻¹ • x.1,mem_closedBall_zero_iff.mpr (by
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hτ0 a).le),inv_mul_le_iff₀ (hτ0 a),mul_one]; exact hx)⟩
  have hF_W (h : H) : range (HP.F_patch' h).core ⊆ P1.W_h h :=
    (HP.F_patch' h).range_core_subset.trans ((HP.hF'_sub_OF' h).trans ((HP.hOF'_sub h).trans (P1.hOF_sub_W h)))
  have hCOuterSep (a : A) (h : H) :
      Disjoint ((C a).disc.core '' {u : ClosedD2 | τ a ≤ ‖u.1‖}) (range (HP.F_patch' h).core) := by
    apply ((P1.hWh_disj_cap7 h a.1 a.2).symm.mono_right (hF_W h)).mono_left
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨u,?_⟩
    change _ = (C a).disc.framing (u,⟨0,mem_closedBall_self zero_le_one⟩)
    rw [hCAnn a (u,⟨0,mem_closedBall_self zero_le_one⟩) hu,smul_zero]
    exact (discCoreMap4D_eq_core (P1.cap7_pos a.1 a.2).disc.disc u).symm
  obtain ⟨hGHit,hGTr,hGFin⟩ := cdxS2P2_glued_core_hits C J' G HP.F_patch' τ hτ0
    (fun a => (hτ a).2) hGOuterCore hGInnerCore hCOuterSep
    (fun a h x hx => by rw [hJCore' a x] at hx ⊢; exact hJHit a h x hx)
    (fun a h x u hu => by rw [hJMap a]; exact hJTr a h x u hu)
    (fun h => by simp only [hJCore']; exact hJFin h)
  have hGOuterSep (a : A) (h : H) :
      Disjoint ((G a).disc.core '' {u : ClosedD2 | τ a ≤ ‖u.1‖}) (range (HP.F_patch' h).core) :=
    (hCOuterSep a h).mono_left (by rintro _ ⟨x,hx,rfl⟩; exact ⟨x,hx,(hGOuterCore a x hx).symm⟩)
  have hGInnerBase (a : A) :
      ((G a).disc.framing '' {p : StandardHandle | ‖p.1.1‖ ≤ τ a}) ∩ (⋃ k, (P1.T6₁ k).baseCarrier) ⊆
        ⋃ h : H, range (HP.F_patch' h).core := by
    intro x hx
    apply hJBase a
    refine ⟨?_,hx.2⟩
    rcases hx.1 with ⟨p,hp,rfl⟩
    let q : StandardHandle :=
      (⟨(τ a)⁻¹ • p.1.1,mem_closedBall_zero_iff.mpr (by
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hτ0 a).le),inv_mul_le_iff₀ (hτ0 a),mul_one]; exact hp)⟩,
       ⟨ξ a • p.2.1,mem_closedBall_zero_iff.mpr (by
         rw [norm_smul,Real.norm_of_nonneg (hξ a).1.le]
         exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) (hξ a).1.le).trans
           (by rw [mul_one]; exact (hξ a).2.trans (by norm_num)))⟩)
    exact ⟨q,by rw [hGIn a p hp,← (J' a).disc.extMap_eq]; rfl⟩
  have hGbdy (a : A) : range (bG a).map ⊆ range (b₀ a).map := by
    rintro x ⟨p,rfl⟩
    let q : attachingRegion := ⟨qOut a p.1,p.2⟩
    refine ⟨q,?_⟩
    rw [← (G a).disc.agrees_boundary p,hGOut a p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; exact (hτ a).2.le),
      ← (C a).disc.agrees_boundary q,← (C a).disc.extMap_eq]
    rfl
  have hGSub' (a : A) : range (G a).disc.framing ⊆ range (J a).disc.framing ∪ range (C a).disc.framing :=
    (hGSub a).trans (union_subset_union (hJSub a) (image_subset_range _ _))
  have hGSC (a : A) (k : OG.κ) (i : (P1.dec₁ k).r₁.Outlet) :
      Disjoint (range (G a).disc.framing) (S_clean k i).closedCarrier :=
    ((hJS a k i).union_left (hCS a k i)).mono_left (hGSub' a)
  have hGC (a : A) :
      Disjoint (range (G a).disc.framing) (cdxUltra3A_HPcapProtect P1 S_clean HP) :=
    ((hJclear a).union_left (hCclear a)).mono_left (hGSub' a)
  have hGM (a : A) (x : M) (hx : x ∈ range (G a).disc.framing) :
      P1BStep3MixedChain r ε 3 8 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt) := by
    rcases hGSub' a hx with h | h
    · exact p1bStep3_mixedChain_mono le_rfl (by omega) (hJmix a x h)
    · exact p1bStep3_mixedChain_mono le_rfl (by omega) (hCmix a x h)
  have hFinal (a : A) := cdxS2P2_final_rich_collar_shrink P1 hCol S_clean HP a (bG a) (G a)
    (μ a) (τ a) (hμ0 a) (hμ32 a) (hτ a).1 (hτ a).2 (hGi a) (hGAnn a) (hGOuterSep a)
    (hGInnerBase a)
  choose η' hη'0 hη'32 G' hη'le hG'i hG'sub hG'bdy hG'core hG'map hG'ann hG'outer hG'base using hFinal
  exact cdxS2P2_rich_tube_from_M2_prepared P1 hCol S_clean hSfor hSA1 hSmix HP η' τ hη'0 hη'32 G'
    (fun a => (hτ a).1) (fun a => (hτ a).2) hG'ann hG'i
    (fun a c hn => (hGp hn).mono (hG'sub a) (hG'sub c))
    (fun a k hn => (hCBdy a k hn).mono_left ((hG'bdy a).trans (hGbdy a)))
    (fun a k i => (hGSC a k i).mono_left (hG'sub a))
    (fun a h => ((hGC a).mono_left (hG'sub a)).mono_right (fun _ hx => Or.inl (Or.inr
      (mem_iUnion.mpr ⟨h,subset_closure hx⟩))))
    (fun a h => ((hGC a).mono_left (hG'sub a)).mono_right (fun _ hx => Or.inr
      (mem_iUnion.mpr ⟨h,Or.inl hx⟩)))
    hG'outer hG'base
    (fun a h x hx => by rw [hG'core a x] at hx ⊢; exact hGHit a h x hx)
    (fun a h x u hu => by
      change IsManifoldTransverseAt 4 (discCoreMap4D (G' a).disc)
        (discCoreMap4D (HP.F_patch' h)) x.1 u
      rw [hG'map a]; exact hGTr a h x u hu)
    (fun h => by simp only [hG'core]; exact hGFin h)
    (fun a x hx => hGM a x (hG'sub a hx))

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxUltra3A_HP_pushed_tube
