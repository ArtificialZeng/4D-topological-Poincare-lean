import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T5_ObstacleClearWallStretch4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFPatch_01A2_RealWallKobsClear4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T3_FullFibersFromPrescribedGerms4D

/-! Apply an obstacle-relative full wall stretch to an immersed framed cap. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type} {δ : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius δ) K ι}

omit [SecondCountableTopology M] in
private theorem thin_at
    {Kobs : Set M} {bd : FramedDiskBoundary M Kobs} (C : SmoothCap4D bd) (c : Euc 2)
    {η a : ℝ} (hη : 0 < η) (hb : ‖c‖ + 6*η < 1) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ T : SmoothCap4D bd, range T.disc.framing ⊆ range C.disc.framing ∧
      (∀ u v : Euc 2, ‖u-c‖ ≤ η → T.disc.extMap (euc2ProdToEuc4 (u,v)) =
        C.disc.extMap (euc2ProdToEuc4 (u,a • v))) ∧
      ∀ u v : Euc 2, 6*η ≤ ‖u-c‖ → T.disc.extMap (euc2ProdToEuc4 (u,v)) =
        C.disc.extMap (euc2ProdToEuc4 (u,v)) := by
  obtain ⟨T,scaleF,_,hScale,hOut,hIn,htext,_,hfr,_,hbij⟩ :=
    swarmW13_thin_disc_in_balls C.disc C.bij_fderiv (fun _ : Fin 1 => c) (fun _ => 6*η)
      (fun _ => a) (fun _ => by positivity) (fun _ y hy => by
        apply mem_ball_zero_iff.mpr; rw [mem_ball_iff_norm] at hy; linarith [norm_le_norm_sub_add y c])
      (fun i j hij => (hij (Subsingleton.elim i j)).elim) (fun _ => ha) (fun _ => ha1)
  have hTopen (p : StandardHandle) (hp : (p.1 : Euc 2) ∈ OpenD2) : T.framing p ∉ range bd.map := by
    let u := (p.1 : Euc 2)
    let v := (p.2 : Euc 2)
    have hv : ‖scaleF u • v‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (hScale u).1.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) (hScale u).1.le).trans (by simpa using (hScale u).2)
    let p' : StandardHandle := (p.1,⟨scaleF u • v,mem_closedBall_zero_iff.mpr hv⟩)
    have heq : T.framing p = C.disc.framing p' := by
      have h₁ : euc4FstCLM (handleToEuc4 p) = u := by ext k; fin_cases k <;> rfl
      have h₂ : euc4SndCLM (handleToEuc4 p) = v := by ext k; fin_cases k <;> rfl
      rw [← T.extMap_eq, htext, ← C.disc.extMap_eq, h₁, h₂]
      rfl
    rw [heq]
    exact disjoint_left.mp C.open_disj_bdy ⟨p', hp, rfl⟩
  let Tcap : SmoothCap4D bd := ⟨T,hbij,disjoint_left.mpr (by
    rintro _ ⟨p,hp,rfl⟩
    exact hTopen p hp)⟩
  have heq (u v : Euc 2) : T.extMap (euc2ProdToEuc4 (u,v)) =
      C.disc.extMap (euc2ProdToEuc4 (u,scaleF u • v)) := by
    have h₁ : euc4FstCLM (euc2ProdToEuc4 (u,v)) = u := by ext j; fin_cases j <;> rfl
    have h₂ : euc4SndCLM (euc2ProdToEuc4 (u,v)) = v := by ext j; fin_cases j <;> rfl
    rw [htext,h₁,h₂]
  refine ⟨Tcap,hfr,fun u v hu => ?_,fun u v hu => ?_⟩
  · exact (heq u v).trans (by rw [hIn 0 u (by linarith)])
  · exact (heq u v).trans (by rw [hOut u (fun _ => hu),one_smul])

/-- An ambient stretch through a chart with protected boundary extends to the
whole framed cap. Normal thinning is confined to the radius-6η source disk. -/
theorem cdxAstraV3B_stretch_on_framed_cap
    (Qv : P1APreparedStage3Output_v5 δ P) (l : Qv.Q.S.κ)
    {Kobs : Set M} {bd : FramedDiskBoundary M Kobs} (C : SmoothCap4D bd)
    (c : Euc 2) (hc : ‖c‖ < 1) {ρ : ℝ} (hρ : 0 < ρ)
    {θ θ₀ e₀ e R L η₀ : ℝ} (he₀ : 0 < e₀) (he : 0 < e) (hη₀ : 0 < η₀)
    (σ : Bool) (Z : Set M) (hK : Kobs ⊆ Z) (hb : range bd.map ⊆ Z)
    (hC : ∀ (u : Euc 2) (v : ClosedD2), ‖u‖ ≤ ρ →
      C.disc.extMap (euc2ProdToEuc4 (c + u,v.1)) =
        swCaseAAltRealWallChart Qv l θ θ₀ e₀
          (WithLp.toLp 2 ![1 + (if σ then -(u 0) else u 0),u 1,v.1 0,v.1 1]))
    (hMake : ∀ η : ℝ, 0 < η → η ≤ η₀ →
      let wall := swCaseAAltRealWallChart Qv l θ θ₀ e
      let B := {z:Euc4 | z 0 ∈ Ioo (1-2*η) (1+2*η) ∧ |z 1| < L ∧ |z 2| < 2*η ∧ |z 3| < 2*η}
      ∃ Φ : SmoothDiffeo4D M, Disjoint (wall '' B) Z ∧ (∀ y ∈ Z, Φ y = y) ∧
        (∀ y ∉ wall '' B, Φ y = y) ∧ MapsTo Φ (wall '' B) (wall '' B) ∧
        ∀ (u n : Euc 2), ‖u‖ ≤ 1 → ‖n‖ ≤ η →
          let pt := Φ (wall (WithLp.toLp 2 ![1+η*u 0,η*u 1,n 0,n 1]))
          pt = wall (WithLp.toLp 2 ![1+η*u 0,R*u 1,n 0,n 1]) ∧
          (pt ∈ v6StepDKbB Qv ↔ u 0 = 0 ∧ (R*u 1)^2 + Real.sin θ^2 ≤ 1) ∧
          (1 < R*‖u‖ → pt ∉ v6StepDKbB Qv)) :
    ∃ (C' : SmoothCap4D bd) (η f : ℝ) (Φ : SmoothDiffeo4D M) (U : Set M),
      0 < η ∧ η ≤ ρ ∧ 0 < f ∧ f ≤ e₀ ∧ Disjoint U Z ∧ (∀ y ∉ U, Φ y = y) ∧
      MapsTo Φ U U ∧ range C'.disc.framing ⊆ range C.disc.framing ∪ U ∧
      (∀ (u v : Euc 2), 6*η ≤ ‖u-c‖ →
        C'.disc.extMap (euc2ProdToEuc4 (u,v)) = Φ (C.disc.extMap (euc2ProdToEuc4 (u,v)))) ∧
      ∀ (u : Euc 2) (v : ClosedD2), ‖u‖ ≤ 1 →
        let pt := C'.disc.extMap (euc2ProdToEuc4 (c+η • u,v.1))
        pt = swCaseAAltRealWallChart Qv l θ θ₀ f
          (WithLp.toLp 2 ![1+η*(if σ then -(u 0) else u 0),R*u 1,v.1 0,v.1 1]) ∧
        (pt ∈ v6StepDKbB Qv ↔ u 0 = 0 ∧ (R*u 1)^2+Real.sin θ^2 ≤ 1) ∧
        (1 < R*‖u‖ → pt ∉ v6StepDKbB Qv) := by
  let η := min (min ρ η₀) ((1-‖c‖)/12)
  have hη : 0 < η := lt_min (lt_min hρ hη₀) (div_pos (sub_pos.mpr hc) (by norm_num))
  have hηρ : η ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨Φ,hDis,hFix,hOut,hMap,hAct⟩ :=
    hMake η hη ((min_le_left _ _).trans (min_le_right _ _))
  let a := min 1 (e*η/e₀)
  have ha : 0 < a := lt_min zero_lt_one (div_pos (mul_pos he hη) he₀)
  have ha1 : a ≤ 1 := min_le_left _ _
  have hctrl : a * e₀ ≤ e*η := (le_div_iff₀ he₀).mp (min_le_right _ _)
  let t := (a*e₀)/e
  have ht : 0 < t := div_pos (mul_pos ha he₀) he
  have htη : t ≤ η := (div_le_iff₀ he).mpr (by linarith)
  obtain ⟨T,hRange,hInner,hOuter⟩ := thin_at C c hη
    (by have hh := min_le_right (min ρ η₀) ((1-‖c‖)/12); change η ≤ _ at hh; linarith) ha ha1
  have hK' : Disjoint (Φ '' range T.disc.framing) Kobs := by
    apply disjoint_left.mpr
    rintro _ ⟨y,hy,rfl⟩ h'
    have hEq : Φ y = y := by
      apply Φ.injective
      exact hFix _ (hK h')
    exact disjoint_left.mp T.disc.disjoint_K hy (hEq ▸ h')
  let C' := T.mapDiffeoRel Φ hK' (fun q => hFix _ (hb ⟨q,rfl⟩))
  refine ⟨C',η,e*t,Φ,_,hη,hηρ,mul_pos he ht,?_,hDis,hOut,hMap,?_,?_,?_⟩
  · dsimp only [t]; field_simp; nlinarith
  · rintro _ ⟨q,rfl⟩
    change Φ (T.disc.framing q) ∈ _
    by_cases h : T.disc.framing q ∈ swCaseAAltRealWallChart Qv l θ θ₀ e ''
        {z:Euc4 | z 0 ∈ Ioo (1-2*η) (1+2*η) ∧ |z 1| < L ∧ |z 2| < 2*η ∧ |z 3| < 2*η}
    · exact Or.inr (hMap h)
    · rw [hOut _ h]
      exact Or.inl (hRange ⟨q,rfl⟩)
  · intro u v h
    exact congrArg Φ (hOuter u v h)
  · intro u v hu pt
    let A := tgReflX2D (!σ) u
    have hA₀ : A 0 = if σ then -(u 0) else u 0 := by cases σ <;> rfl
    have hA₁ : A 1 = u 1 := by cases σ <;> rfl
    have hAn : ‖A‖ = ‖u‖ := tgReflX2D_norm _ _
    have hn : ‖t • v.1‖ ≤ η := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      exact (mul_le_of_le_one_right ht.le (mem_closedBall_zero_iff.mp v.2)).trans htη
    have hv : ‖a • v.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg ha.le]
      exact (mul_le_of_le_one_right ha.le (mem_closedBall_zero_iff.mp v.2)).trans ha1
    have hu' : ‖η • u‖ ≤ η := by
      rw [norm_smul,Real.norm_of_nonneg hη.le]; exact mul_le_of_le_one_right hη.le hu
    obtain ⟨hHit,hW,hClo⟩ := hAct A (t • v.1) (hAn ▸ hu) hn
    have hPt : pt = Φ (swCaseAAltRealWallChart Qv l θ θ₀ e
        (WithLp.toLp 2 ![1+η*A 0,η*A 1,(t • v.1) 0,(t • v.1) 1])) := by
      change Φ (T.disc.extMap _) = _
      apply congrArg Φ
      rw [hInner (c + η • u) v.1 (by rw [add_sub_cancel_left]; linarith)]
      rw [hC (η • u) ⟨a • v.1,mem_closedBall_zero_iff.mpr hv⟩ (hu'.trans hηρ)]
      simp only [PiLp.smul_apply,smul_eq_mul,hA₀,hA₁]
      rw [swFPatch_realWallChart_scale_e Qv l θ θ₀ e₀ a,
          swFPatch_realWallChart_scale_e Qv l θ θ₀ e t]
      have hm : e*t = e₀*a := by dsimp [t]; field_simp
      rw [hm]
      cases σ <;> simp
    rw [hPt]
    refine ⟨?_,?_,?_⟩
    · rw [hHit]; simp only [hA₀,hA₁,PiLp.smul_apply,smul_eq_mul,
        swFPatch_realWallChart_scale_e]
    · rw [hW,hA₀,hA₁]; cases σ <;> simp
    · simpa only [hAn] using hClo

#print axioms cdxAstraV3B_stretch_on_framed_cap
end Poincare4DModern.Core
