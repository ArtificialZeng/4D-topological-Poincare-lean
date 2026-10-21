import NativeCancelPushTarget

/-! DS-186: actual canonical chart pushes on the original native capped
cobordism.  The quantitative support geometry is the already compiled DS-185
target; the reference model supplies the canonical p/q bump smoothness,
support and inner-ball nonzero theorems.  This file proves the literal
`nativeCancelPushTarget` and asserts nothing about the middle region.
Original proof draft: DeepSeek DS186. Codex completes compiler/API and
pullback repairs in this new exclusive recovery scope; original bytes retained. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelPushTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open Poincare4D.NativeRelativeCriticalSwap.NormalChartInterior
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

private lemma pSupportRegion_eq_model (δ τ : ℝ) (e₁ : Fin 5→ℝ) (rhoB : ℝ) :
    NativeCancelSupportTargets.pSupportRegion δ τ e₁ rhoB =
      CancelModel.pSupportRegion (n := 5) δ τ e₁ rhoB := by
  ext y
  simp only [NativeCancelSupportTargets.pSupportRegion, CancelModel.pSupportRegion,
    NativeCancelSupportTargets.supportAxial, CancelModel.axial, CancelModel.dot,
    NativeCancelSupportTargets.supportPerpSq, CancelModel.perpSq]

private lemma qSupportRegion_eq_model {k : ℕ} (hk : k ≤ 5) (hk1 : k = 1)
    (δ τ σ uB : ℝ) :
    NativeCancelSupportTargets.qSupportRegion hk hk1 δ τ σ uB =
      CancelModel.qSupportRegion (n := 5) hk hk1 δ τ σ uB := by
  ext y
  simp only [NativeCancelSupportTargets.qSupportRegion, CancelModel.qSupportRegion,
    NativeCancelSupportTargets.supportUq, CancelModel.uq]

theorem nativeCancelPushTarget_proof :
    nativeCancelPushTarget (P := P) (U := U) (g := g) (a := a) (b := b) := by
  intro p q D F hg hp hq hkp hkq ε hε hcst hlt
  dsimp only
  intro δ τ σ e₁ hδ h4δ hτ hτ2 he₁ hσ
  let rp := (D.chart p hp).r₀
  let rq := (D.chart q hq).r₀
  let eps1 := (rp ^ 2 / 2 + ε) / 2
  let eps2 := (rq ^ 2 / 2 + ε) / 2
  let eta := min (eps1 - rp ^ 2 / 2) (eps2 - rq ^ 2 / 2) / 2
  let mprime := 3 / rp + 3 / rq + 1
  let rhoA := Real.sqrt (2 * eps1 - eta / 2)
  let rhoB := Real.sqrt (2 * eps1 + eta / 2)
  let uA := Real.sqrt (2 * eps2 - eta / 2)
  let uB := Real.sqrt (2 * eps2 + eta / 2)
  let Yp := CancelModel.pPerturbationField mprime δ τ rhoA rhoB e₁
  let Yq := CancelModel.qPerturbationField (D.chart q hq).hk hkq δ τ σ mprime uA uB
  let Pp := (D.chart p hp).push Yp
  let Qq := (D.chart q hq).push Yq
  let Kp := NativeCancelSupportTargets.pSupportRegion δ τ e₁ rhoB
  let Kq := NativeCancelSupportTargets.qSupportRegion (D.chart q hq).hk hkq δ τ σ uB
  let K := (D.chart p hp).χ '' Kp ∪ (D.chart q hq).χ '' Kq
  let Vpq := fun x => D.V x + Pp x + Qq x
  obtain ⟨hm1, hm2, hmpos, htheta_p, htheta_q, hlo12, hlo2hi1, hhi12,
    ⟨hrhoApos, hrp_lt_rhoA, hrhoA_lt_rhoB, hrhoB_sq_lt, hrhoB_lt_rm, hrhoB_le_R⟩,
    ⟨huApos, hrq_lt_uA, huA_lt_uB, huB_sq_lt, huB_lt_rm, huB_le_R⟩,
    hrhoA_sq, hrhoB_sq, huA_sq, huB_sq, hpannulus, hqannulus,
    hsupp⟩ :=
    NativeCancelSupportTargets.nativeCancelSupportTarget_proof
      (P := P) (U := U) (g := g) (a := a) (b := b)
      D F hg hp hq hkp hkq hε hcst hlt
  obtain ⟨hKpc, hKqc, hKpnorm, hKqnorm, hKpball, hKqball, hKpsrc, hKqsrc,
    hKpimgc, hKqimgc, hKpint, hKqint, hdisj⟩ :=
    hsupp δ τ σ e₁ hδ h4δ hτ hτ2 he₁ hσ
  have hrp : 0 < rp := (D.chart p hp).hr₀
  have hrq : 0 < rq := (D.chart q hq).hr₀
  have hpq : p ≠ q := by
    intro hpq
    subst hpq
    have hchart : D.chart p hp = D.chart p hq := by
      rw [Subsingleton.elim hp hq]
    rw [hchart, hkq] at hkp
    exact Nat.zero_ne_one hkp.symm
  have hKpmodel : Kp = CancelModel.pSupportRegion (n := 5) δ τ e₁ rhoB := by
    dsimp only [Kp]
    exact pSupportRegion_eq_model δ τ e₁ rhoB
  have hKqmodel : Kq = CancelModel.qSupportRegion (n := 5) (D.chart q hq).hk hkq
      δ τ σ uB := by
    dsimp only [Kq]
    exact qSupportRegion_eq_model (D.chart q hq).hk hkq δ τ σ uB
  have hzeroKp : ∀ y ∉ Kp, Yp y = 0 := by
    intro y hy
    apply CancelModel.pPerturbationField_eq_zero_of_notMem (n := 5) hδ hrhoApos.le
      hrhoA_lt_rhoB
    rwa [hKpmodel] at hy
  have hzeroKq : ∀ y ∉ Kq, Yq y = 0 := by
    intro y hy
    apply CancelModel.qPerturbationField_eq_zero_of_notMem (n := 5)
      (D.chart q hq).hk hkq hδ huApos.le huA_lt_uB
    rwa [hKqmodel] at hy
  have hPp_smooth : ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ, Fin 5→ℝ)) ∞
      (fun x => (⟨x, Pp x⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))) := by
    dsimp only [Pp]
    exact (D.chart p hp).contMDiff_push
      (CancelModel.contDiff_pPerturbationField (n := 5) (e₁ := e₁) mprime δ τ rhoA rhoB)
      hKpc hKpball hzeroKp
  have hQq_smooth : ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ, Fin 5→ℝ)) ∞
      (fun x => (⟨x, Qq x⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))) := by
    dsimp only [Qq]
    exact (D.chart q hq).contMDiff_push
      (CancelModel.contDiff_qPerturbationField (n := 5) (D.chart q hq).hk hkq
        δ τ σ mprime uA uB) hKqc hKqball hzeroKq
  have hV_smooth : ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ, Fin 5→ℝ)) ∞
      (fun x => (⟨x, Vpq x⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))) := by
    have h1 : ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ, Fin 5→ℝ)) ∞
        (fun x => (⟨x, (D.V + Pp) x⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))) :=
      ContMDiff.add_section (I := fiveModel) (F := Fin 5→ℝ) (V := TangentSpace fiveModel)
        D.smooth hPp_smooth
    have h2 : ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ, Fin 5→ℝ)) ∞
        (fun x => (⟨x, ((D.V + Pp) + Qq) x⟩ :
          TangentBundle fiveModel (CappedCylinder (U:Set P)))) :=
      ContMDiff.add_section (I := fiveModel) (F := Fin 5→ℝ) (V := TangentSpace fiveModel)
        h1 hQq_smooth
    simpa only [Pi.add_apply, Vpq] using h2
  have hPp_tsupp : tsupport Pp ⊆ (D.chart p hp).χ '' Kp := by
    refine (closure_mono ?_).trans_eq hKpimgc.isClosed.closure_eq
    intro x hx
    dsimp only [Pp] at hx
    exact (D.chart p hp).support_push_subset hzeroKp hx
  have hQq_tsupp : tsupport Qq ⊆ (D.chart q hq).χ '' Kq := by
    refine (closure_mono ?_).trans_eq hKqimgc.isClosed.closure_eq
    intro x hx
    dsimp only [Qq] at hx
    exact (D.chart q hq).support_push_subset hzeroKq hx
  have hPp_compact : IsCompact (tsupport Pp) :=
    hKpimgc.of_isClosed_subset (isClosed_tsupport _) hPp_tsupp
  have hQq_compact : IsCompact (tsupport Qq) :=
    hKqimgc.of_isClosed_subset (isClosed_tsupport _) hQq_tsupp
  have hV_tsupp : tsupport Vpq ⊆
      (tsupport D.V ∪ tsupport Pp) ∪ tsupport Qq := by
    calc tsupport Vpq = tsupport (fun x => (D.V + Pp) x + Qq x) := rfl
      _ ⊆ tsupport (D.V + Pp) ∪ tsupport Qq := tsupport_add _ _
      _ ⊆ (tsupport D.V ∪ tsupport Pp) ∪ tsupport Qq :=
        union_subset_union_left _ (tsupport_add _ _)
  have hV_compact : IsCompact (tsupport Vpq) :=
    ((D.compact.union hPp_compact).union hQq_compact).of_isClosed_subset
      (isClosed_tsupport _) hV_tsupp
  have hK_compact : IsCompact K := by
    dsimp only [K]
    exact hKpimgc.union hKqimgc
  have hK_interior : ∀ x∈K, nativeModel.IsInteriorPoint x := by
    intro x hx
    rcases hx with hx | hx
    · exact hKpint x hx
    · exact hKqint x hx
  have hK_outside : ∀ x∉K, Pp x=0 ∧ Qq x=0 ∧ Vpq x=D.V x := by
    intro x hx
    have hxP : x ∉ (D.chart p hp).χ '' Kp := fun h => hx (Or.inl h)
    have hxQ : x ∉ (D.chart q hq).χ '' Kq := fun h => hx (Or.inr h)
    have hP0 : Pp x = 0 := by
      dsimp only [Pp]
      exact (D.chart p hp).push_eq_zero_of_notMem_image hzeroKp hxP
    have hQ0 : Qq x = 0 := by
      dsimp only [Qq]
      exact (D.chart q hq).push_eq_zero_of_notMem_image hzeroKq hxQ
    refine ⟨hP0, hQ0, ?_⟩
    dsimp only [Vpq]
    rw [hP0, hQ0, add_zero, add_zero]
  have hEnds : ∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)),
      Pp x = 0 ∧ Qq x = 0 := by
    intro x hx
    have hxbd : nativeModel.IsBoundaryPoint x := by
      have hmem : x ∈ nativeModel.boundary (CappedCylinder (U:Set P)) := by
        change x ∈ ((𝓘(ℝ, Euclidean4)).prod (𝓡∂ 1)).boundary
          (CappedCylinder (U:Set P))
        rw [CappedBoundary.boundary_eq_ends]
        exact hx
      exact hmem
    have hxnotint : ¬ nativeModel.IsInteriorPoint x := by
      intro hint
      exact ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (I := nativeModel) x).mp
        hint) hxbd
    have hxP : x ∉ (D.chart p hp).χ '' Kp := fun h => hxnotint (hKpint x h)
    have hxQ : x ∉ (D.chart q hq).χ '' Kq := fun h => hxnotint (hKqint x h)
    exact ⟨(D.chart p hp).push_eq_zero_of_notMem_image hzeroKp hxP,
      (D.chart q hq).push_eq_zero_of_notMem_image hzeroKq hxQ⟩
  have hInnerP : ∀ y : Fin 5→ℝ, morseNorm 5 y ≤ rhoA →
      Vpq ((D.chart p hp).χ y) ≠ 0 := by
    intro y hy h0
    have hyball : y ∈ Metric.ball 0 (D.chart p hp).R' :=
      (D.chart p hp).mem_ball_of_le (hy.trans (hrhoA_lt_rhoB.le.trans hrhoB_le_R))
    have hyrm : morseNorm 5 y < D.rm p hp :=
      hy.trans_lt (hrhoA_lt_rhoB.trans hrhoB_lt_rm)
    have hxPball : (D.chart p hp).χ y ∈
        (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' := ⟨y, hyball, rfl⟩
    have hxnotQ : (D.chart p hp).χ y ∉ (D.chart q hq).χ '' Kq := by
      intro hxQ
      obtain ⟨z, hzKq, hzx⟩ := hxQ
      have hzball : z ∈ Metric.ball 0 (D.chart q hq).R' := hKqball hzKq
      have hxQball : (D.chart p hp).χ y ∈
          (D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' := ⟨z, hzball, hzx⟩
      exact (Set.disjoint_left.mp (D.disjoint p hp q hq hpq)) hxPball hxQball
    have hQ0 : Qq ((D.chart p hp).χ y) = 0 := by
      dsimp only [Qq]
      exact (D.chart q hq).push_eq_zero_of_notMem_image hzeroKq hxnotQ
    change D.V ((D.chart p hp).χ y)+Pp ((D.chart p hp).χ y)+Qq ((D.chart p hp).χ y)=0 at h0
    have hder := congrArg
      (mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart p hp).χ.symm ((D.chart p hp).χ y)) h0
    simp only [map_add, map_zero] at hder
    rw [D.model p hp y hyrm, hkp,
      (D.chart p hp).pullback_push Yp hyball, hQ0, map_zero, add_zero] at hder
    exact (CancelModel.pPerturbationField_add_model_ne_zero_of_le (n := 5) (m := mprime)
      (δ := δ) (τ := τ) (ρa := rhoA) (ρb := rhoB) (e₁ := e₁) (r₀ := rp)
      hrp he₁ hδ hrhoApos.le hrhoA_lt_rhoB htheta_p hy) hder
  have hInnerQ : ∀ y : Fin 5→ℝ, morseNorm 5 y ≤ uA →
      Vpq ((D.chart q hq).χ y) ≠ 0 := by
    intro y hy h0
    have hyball : y ∈ Metric.ball 0 (D.chart q hq).R' :=
      (D.chart q hq).mem_ball_of_le (hy.trans (huA_lt_uB.le.trans huB_le_R))
    have hyrm : morseNorm 5 y < D.rm q hq :=
      hy.trans_lt (huA_lt_uB.trans huB_lt_rm)
    have hxQball : (D.chart q hq).χ y ∈
        (D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' := ⟨y, hyball, rfl⟩
    have hxnotP : (D.chart q hq).χ y ∉ (D.chart p hp).χ '' Kp := by
      intro hxP
      obtain ⟨z, hzKp, hzx⟩ := hxP
      have hzball : z ∈ Metric.ball 0 (D.chart p hp).R' := hKpball hzKp
      have hxPball : (D.chart q hq).χ y ∈
          (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' := ⟨z, hzball, hzx⟩
      exact (Set.disjoint_left.mp (D.disjoint q hq p hp hpq.symm)) hxQball hxPball
    have hP0 : Pp ((D.chart q hq).χ y) = 0 := by
      dsimp only [Pp]
      exact (D.chart p hp).push_eq_zero_of_notMem_image hzeroKp hxnotP
    change D.V ((D.chart q hq).χ y)+Pp ((D.chart q hq).χ y)+Qq ((D.chart q hq).χ y)=0 at h0
    have hder := congrArg
      (mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart q hq).χ.symm ((D.chart q hq).χ y)) h0
    simp only [map_add, map_zero] at hder
    rw [D.model q hq y hyrm,
      (D.chart q hq).pullback_push Yq hyball, hP0, map_zero] at hder
    change ModelField.modelField (D.chart q hq).k rq y+0+Yq y=0 at hder
    simp only [add_zero] at hder
    have hψ : CancelModel.ψq (n := 5) (D.chart q hq).hk hkq uA uB y = 1 := by
      apply CancelModel.ψq_eq_one (n := 5) (D.chart q hq).hk hkq (hua := huApos.le)
        (hab := huA_lt_uB)
      have h1 : CancelModel.uq (n := 5) (D.chart q hq).hk hkq y ^ 2 ≤ morseNorm 5 y ^ 2 := by
        rw [CancelModel.morseNorm_sq_eq_uq (n := 5) (D.chart q hq).hk hkq]
        nlinarith [sq_nonneg (‖posPart (D.chart q hq).hk y‖)]
      have h2 : morseNorm 5 y ^ 2 ≤ uA ^ 2 :=
        pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) hy 2
      exact h1.trans h2
    exact (CancelModel.qPerturbationField_add_model_ne_zero (n := 5)
      (D.chart q hq).hk hkq (δ := δ) (τ := τ) (σ := σ) (m := mprime)
      (ua := uA) (ub := uB) (r₀ := rq) hrq hσ hδ huApos.le huA_lt_uB htheta_q
      (Or.inr (Or.inr hψ))) hder
  exact ⟨hPp_smooth, hQq_smooth, hV_smooth, hPp_compact, hQq_compact, hV_compact,
    hPp_tsupp, hQq_tsupp, hK_compact, hK_interior, hK_outside, hEnds, hInnerP, hInnerQ⟩

end Poincare4D.NativeRelativeCriticalSwap.NativeCancelPushTargets
