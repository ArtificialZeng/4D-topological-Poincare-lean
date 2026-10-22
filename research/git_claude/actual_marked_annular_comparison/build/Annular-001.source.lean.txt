import AnnularTarget
import Correction
import Collar

/-!
# CL-ACTUAL-MARKED-ANNULAR-COMPARISON: proofs

1. **Generic** (`annularComparisonTarget_holds`). It makes ONE call of the generic N4d.3 producer, so the SAME
   N4d.1/N4d.3 package. Under the explicit N5 premise, N4d.3 gives the overlap radii `e₂, e₃` and its exact overlap
   `iff`. N4d.4a `nativeRadiusTransportTarget_holds` is called ONCE for the belt tube (`κ₂ → e₂`) and ONCE for the
   attaching tube (`κ₃ → e₃`). Then:

   `A t = (B₂ t)⁻¹ ∘ J t ∘ Ψ t ∘ B₃ t`.

   For an old `(z, m)` and an old `(N, y)`, apply the bijection `B₂ 1`. `A 1 (Ts(z, m)) = T₂(N, y)` becomes
   `J 1 Ψ 1 (B₃ 1 Ts(z, m)) = B₂ 1 T₂(N, y)`. By the two radial endpoint laws on the WHOLE closed old tubes, this is
   `J 1 Ψ 1 Ts((e₃/κ₃) z, m) = T₂((e₂/κ₂) N, y)`. That is EXACTLY the N4d.3 overlap `iff` at the small parameters.
   The two radial transports are used ONLY through their own endpoint laws, on their own tube parameters, so no
   compatibility on their overlap is needed or claimed.
2. **Raw**. The SAME N3/N4a witnesses and ONE call of the generic producer. Every retained N4d.1/N4d.3 conjunct is
   re-derived as in N4d.3. The comparison is read on the ORIGINAL faces: `Θ₃` points through `H₂ ∘ L⁻¹`, `Θ₂` points
   through `cellCopy`. Then N4d.4c `collarIsotopyExtensionTarget_holds` is applied through the SAME-`B₃`
   `flowCollar`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff Classical NNReal

namespace Poincare4D.ActualMarkedAnnularComparison
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  normalBallOpen)
open ActualSupportedMeridianStraightening ActualMarkedTubeGerm ActualRelativeMarkedNormalCorrection
open ActualRegularCollarIsotopyExtension ActualMarkedTubeRadiusTransport
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open Poincare4D.NormalTubeParallelTransversality Poincare4D.TransverseSphereIntersections

/-! ## The generic whole comparison -/

theorem annularComparisonTarget_holds : annularComparisonTarget := by
  intro X _ _ _ _ r₂ r₃ O₂ T₂ Os Ts h0 h03 hσ y₀ m₀ h₀ κ₂ κ₃ hκ₂ hκ₃ hκ₂r hκ₃r ht
  -- ONE call of the generic N4d.3 producer: the SAME N4d.1/N4d.3 package
  obtain ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, hlaws, hgerm, hcorr⟩ :=
    normalCorrectionTarget_holds O₂ T₂ Os Ts h0 h03 hσ y₀ m₀ h₀ κ₂ κ₃ hκ₂ hκ₃ ht
  refine ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, hlaws, hgerm, ?_⟩
  intro W₀ hW₀ hxW₀
  obtain ⟨J, P, V, r₁, ρ, η, H, hVW, hcl, hN5⟩ := hcorr W₀ hW₀ hxW₀
  refine ⟨J, P, V, r₁, ρ, η, H, hVW, hcl, fun hU => ?_⟩
  -- N5 is USED here as the explicit premise; nothing below produces it
  obtain ⟨e₂, e₃, hov⟩ := hN5 hU
  refine ⟨e₂, e₃, hov, ?_⟩
  obtain ⟨he₂, _, he₂κ, _, he₃, _, he₃κ, _, hall⟩ := id hov
  -- the two single-tube radial transports, EACH its own N4d.4a construction
  obtain ⟨Rr₂, Φ₂, B₂, K₂, hrad₂, hnat₂⟩ := nativeRadiusTransportTarget_holds O₂ T₂ e₂ κ₂ he₂ he₂κ hκ₂r
  obtain ⟨Rr₃, Φ₃, B₃, K₃, hrad₃, hnat₃⟩ := nativeRadiusTransportTarget_holds Os Ts e₃ κ₃ he₃ he₃κ hκ₃r
  obtain ⟨hB₂0, hB₂s, hB₂is, hK₂c, _, _, hK₂fix, _, _, _, _, _, hend₂, _, _⟩ := id hnat₂
  obtain ⟨hB₃0, hB₃s, hB₃is, hK₃c, _, _, hK₃fix, _, _, _, _, _, hend₃, _, _⟩ := id hnat₃
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hy₀ξ, hξ0, _, _, _, _, _, _, hΨ0, hΨs, hΨis, hQc, _, _, hQfix, _, _, _,
    _, _, _⟩ := id hlaws
  obtain ⟨_, _, _, _, _, _, _, _, _, hPc, _, hJ0, hJs, hJis, hPfix, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _⟩ := id hcl
  have hξs0 : ξ.symm 0 = y₀ := by rw [← hξ0]; exact ξ.left_inv hy₀ξ
  -- the ONE comparison isotopy
  let A : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X) := fun t => (((B₃ t).trans (Ψ t)).trans (J t)).trans (B₂ t).symm
  have hAf : ∀ (t : ℝ) (x : X), A t x = (B₂ t).symm (J t (Ψ t (B₃ t x))) := fun _ _ => rfl
  have hAi : ∀ (t : ℝ) (x : X), (A t).symm x = (B₃ t).symm ((Ψ t).symm ((J t).symm (B₂ t x))) :=
    fun _ _ => rfl
  have hA0 : A 0 = Diffeomorph.refl (𝓡∂ 4) X ∞ := by
    refine Diffeomorph.ext fun x => ?_
    rw [hAf, hB₃0, hΨ0, hJ0, hB₂0]; rfl
  have hAs : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun q : ℝ × X => A q.1 q.2) :=
    hB₂is.comp (contMDiff_fst.prodMk (hJs.comp (contMDiff_fst.prodMk (hΨs.comp (contMDiff_fst.prodMk hB₃s)))))
  have hAis : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun q : ℝ × X => (A q.1).symm q.2) :=
    hB₃is.comp (contMDiff_fst.prodMk (hΨis.comp (contMDiff_fst.prodMk (hJis.comp (contMDiff_fst.prodMk hB₂s)))))
  have hSc : IsCompact (((K₂ ∪ Q) ∪ P) ∪ K₃) := ((hK₂c.union hQc).union hPc).union hK₃c
  have hSfix : ∀ (t : ℝ) (x : X), x ∉ ((K₂ ∪ Q) ∪ P) ∪ K₃ → A t x = x ∧ (A t).symm x = x := by
    intro t x hx
    have h₂ : x ∉ K₂ := fun h => hx (Or.inl (Or.inl (Or.inl h)))
    have hq : x ∉ Q := fun h => hx (Or.inl (Or.inl (Or.inr h)))
    have hp : x ∉ P := fun h => hx (Or.inl (Or.inr h))
    have h₃ : x ∉ K₃ := fun h => hx (Or.inr h)
    refine ⟨?_, ?_⟩
    · rw [hAf, (hK₃fix t x h₃).1, (hQfix t x hq).1, (hPfix t x hp).1, (hK₂fix t x h₂).2]
    · rw [hAi, (hK₂fix t x h₂).1, (hPfix t x hp).2, (hQfix t x hq).2, (hK₃fix t x h₃).2]
  -- the WHOLE comparison of the two old closed tubes
  have hcomp : ∀ (z : E2) (hz : ‖z‖ < r₃) (m : CellBoundary 3) (N : E2) (hN : ‖N‖ < r₂) (y : CellBoundary 3),
      ‖z‖ ≤ κ₃ → ‖N‖ ≤ κ₂ →
      ((e₂ / κ₂) • N, (e₃ / κ₃) • z) ∈ H.target ∧ H.symm ((e₂ / κ₂) • N, (e₃ / κ₃) • z) ∈ H.source ∧
      (H.symm ((e₂ / κ₂) • N, (e₃ / κ₃) • z)).2 = (e₃ / κ₃) • z ∧
      (H.symm ((e₂ / κ₂) • N, (e₃ / κ₃) • z)).1 ∈ R.target ∧ normalBlock Γ 0 ((e₃ / κ₃) • z) ∈ ξ.target ∧
      (A 1 (Ts (⟨z, hz⟩, m)).val = (T₂ (⟨N, hN⟩, y)).val ↔
        y = ξ.symm (normalBlock Γ 0 ((e₃ / κ₃) • z)) ∧
        m = (R.symm (H.symm ((e₂ / κ₂) • N, (e₃ / κ₃) • z)).1).val) := by
    intro z hz m N hN y hzκ hNκ
    have hz'e : ‖(e₃ / κ₃) • z‖ ≤ e₃ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos he₃ hκ₃)]
      calc e₃ / κ₃ * ‖z‖ ≤ e₃ / κ₃ * κ₃ := mul_le_mul_of_nonneg_left hzκ (div_pos he₃ hκ₃).le
        _ = e₃ := div_mul_cancel₀ _ hκ₃.ne'
    have hN'e : ‖(e₂ / κ₂) • N‖ ≤ e₂ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos he₂ hκ₂)]
      calc e₂ / κ₂ * ‖N‖ ≤ e₂ / κ₂ * κ₂ := mul_le_mul_of_nonneg_left hNκ (div_pos he₂ hκ₂).le
        _ = e₂ := div_mul_cancel₀ _ hκ₂.ne'
    obtain ⟨hN'r, hz'r, hwt, hps, hp2, _, hpR, hξt, hiff⟩ := hall _ _ hN'e hz'e
    obtain ⟨h3, hB3e, _⟩ := hend₃ z hz m hzκ
    obtain ⟨h2, hB2e, _⟩ := hend₂ N hN y hNκ
    refine ⟨hwt, hps, hp2, hpR, hξt, ?_⟩
    rw [hAf, hB3e]
    constructor
    · intro h
      have h' : J 1 (Ψ 1 (Ts (⟨(e₃ / κ₃) • z, h3⟩, m)).val) = (T₂ (⟨(e₂ / κ₂) • N, h2⟩, y)).val := by
        rw [← hB2e, ← h, Diffeomorph.apply_symm_apply]
      exact (hiff y m).mp h'.symm
    · intro hc
      have h' : J 1 (Ψ 1 (Ts (⟨(e₃ / κ₃) • z, h3⟩, m)).val) = (T₂ (⟨(e₂ / κ₂) • N, h2⟩, y)).val :=
        ((hiff y m).mpr hc).symm
      rw [h', ← hB2e, Diffeomorph.symm_apply_apply]
  refine ⟨Rr₂, Φ₂, B₂, K₂, Rr₃, Φ₃, B₃, K₃, A, ((K₂ ∪ Q) ∪ P) ∪ K₃, hrad₂, hnat₂, hrad₃, hnat₃, hAf, hAi, hA0,
    hAs, hAis, rfl, hSc, hSfix, fun Z hZ t x hx => hSfix t x (fun hxS => hZ.ne_of_mem hx hxS rfl), hcomp, ?_⟩
  -- the attaching sphere meets the WHOLE old belt tube in EXACTLY the meridian disk
  intro m N hN y hNκ
  have h := (hcomp 0 h03 m N hN y (by rw [norm_zero]; exact hκ₃.le) hNκ).2.2.2.2.2
  rw [smul_zero, map_zero, hξs0] at h
  exact h

/-! ## The raw consumer on the SAME original N3/N4a witnesses, and its SAME-`W` corollary -/

section Raw
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary ActualRegularMiddleLevelSmooth ActualCommonLevelPair RelativeMarkedTrace
open ActualTubeCorrection FiniteCommonCriticalAttachments ActualPointwiseMarkedCrossing
open ActualIndexThreeIncomingMarking ActualTwoCriticalComposition FramedSphereTransport ActualMeridianLocalNormalForm
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open Poincare4D.ActualSmoothMorseNormalProducts (beltTubeOpen actualIndexTwoBeltTubeDiffeomorph
  actualIndexTwoBeltTubeDiffeomorph_apply_val)
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

set_option maxHeartbeats 8000000 in
/-- **The raw consumer, PROVED.** -/
theorem annularComparisonRawTarget_holds :
    annularComparisonRawTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) := by
  intro A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂, _, C₃, _, _, _, _, _, _, H₂, lo₃, hi₃, R₃, B₃, ε₃, L, _, Θ₂, Θ₃, _, _, hsl, _, _, _, _, _, _, _,
    _, hε₃, hlo₃, hshi₃, _, _, _, _, _, _, _, _, _, _, _, hmark1, hΘ3f, _, hmark2, _⟩ :=
    twoCriticalMarkedCompositionTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  have hδ₃ := C₃.scales.cut_eq
  have hsl' : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 < c₃ - C₃.scales.cut.δ := by
    rw [hδ₃]; exact hsl
  have hτ : c₃ - C₃.scales.cut.δ ∈ Icc lo₃ hi₃ := ⟨by linarith, hshi₃.le⟩
  have hs : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 ∈ Icc lo₃ hi₃ := ⟨by linarith, by linarith⟩
  have hχ := toIndexThree_χ (F.interior.D p₃.val) hk3 p₃.property
  have hRad := toIndexThree_handleRadius (F.interior.D p₃.val) hk3 p₃.property
  have hHt := toIndexThree_handleHeight (F.interior.D p₃.val) hk3 p₃.property
  have hR0 := beltNormalRadius_pos (F.interior.D p₃.val)
  have hsle := (C₃.scales.cut.d (.inl p₃)).s_le
  have hspos := (C₃.scales.cut.d (.inl p₃)).s_pos
  have hκ : handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s <
      9/8 * handleRadius (indexThreeChart F p₃ hk3) := by
    show _ < 9/8 * handleRadius (toIndexThree (F.interior.D p₃.val) hk3 p₃.property)
    rw [hRad]; nlinarith
  have hδpos : 0 < C₃.scales.cut.δ := C₃.scales.cut.δ_pos
  have hδE : C₃.scales.cut.δ < handleHeight (indexThreeChart F p₃ hk3) / 2 := by
    have h1 := (C₃.scales.cut.d (.inl p₃)).δ_small
    rw [C₃.scales.cut.δ_eq (.inl p₃), C₃.scales.cut.E_eq (.inl p₃)] at h1
    show _ < handleHeight (toIndexThree (F.interior.D p₃.val) hk3 p₃.property) / 2
    rw [hHt]; exact h1
  have hint : ∀ y ∈ (indexThreeChart F p₃ hk3).χ.source,
      nativeModel.IsInteriorPoint ((indexThreeChart F p₃ hk3).χ y) := by
    intro y hy
    have hy' : y ∈ (F.interior.D p₃.val).χ.source := by
      have : (indexThreeChart F p₃ hk3).χ = (F.interior.D p₃.val).χ := hχ
      rw [this] at hy; exact hy
    have : (indexThreeChart F p₃ hk3).χ y = (F.interior.D p₃.val).χ y := by
      show (toIndexThree (F.interior.D p₃.val) hk3 p₃.property).χ y = _
      rw [hχ]
    rw [this]
    exact F.interior.interior p₃.val _ ((F.interior.D p₃.val).χ.map_source hy')
  -- the SAME generic N4a producer: the SAME `Ts`
  obtain ⟨-, Oτ, Tτ, Os, Ts, hTf, -, -, -, hTsmap, hTsflow, hTsinv, -, hTint, hTends⟩ :=
    cutLevelTubeTarget_holds A₀.smooth (indexThreeChart F p₃ hk3) C₃.scales.cut.δ hδpos hδE hint R₃ B₃ hτ _ hs
  let _ := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) :=
    actualFullLevel_isManifold U g A₀.smooth _ (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs)
      (bandTopRegular R₃ _ hs)
  have h0 : ‖(0 : E2)‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3) := by
    have := beltNormalRadius_pos (indexThreeChart F p₃ hk3); rw [norm_zero]; positivity
  have h02 : ‖(0 : E2)‖ < handleRadius (indexTwoChart F p₂ hk2) := by
    rw [norm_zero]; exact beltNormalRadius_pos _
  have hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) :=
    (contMDiff_subtype_val (I := 𝓡∂ 4) (U := Os)).comp (Ts.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  have hflow : ∀ z : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)), (Ts z).val.val =
      B₃.dynamics.flow ((F.interior.D p₃.val).χ (attachingModelPoint ActualSmoothMorseNormalProducts.three_le_five
        (Real.sqrt (2*C₃.scales.cut.δ)) z.1.val z.2))
        (c₃ - C₃.scales.cut.δ - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) := by
    intro z
    rw [hTsflow z]
    show B₃.dynamics.flow ((toIndexThree (F.interior.D p₃.val) hk3 p₃.property).χ _) _ = _
    rw [hχ]
  -- the FULL N3 incoming marking, every closed original parameter
  have hlower : ∀ (m : CellBoundary 3) (z : E2) (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)),
      C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet := by
    intro m z hz
    obtain ⟨-, hgv, -⟩ := hmark2 (Θ₃.symm (m, ⟨z, hz⟩))
    show g (C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩) ≤ c₃ - C₃.scales.cut.δ
    rw [hgv, hδ₃]
    exact le_rfl
  have hread : ∀ (m : CellBoundary 3) (z : E2) (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
        (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
      (hzr : ‖z‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3))
      (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
      (H₂ (L.symm ⟨_, h⟩)).val = (Ts (⟨z, hzr⟩, m)).val.val := by
    intro m z hz hzr h
    obtain ⟨hpt, -, hrest⟩ := hmark2 (Θ₃.symm (m, ⟨z, hz⟩))
    rw [Homeomorph.apply_symm_apply] at hpt
    obtain ⟨-, hH, -, -⟩ := hrest h
    rw [hH, hflow, hpt]
    congr 2
    simp only [attachingModelPoint]
    rw [Real.sq_sqrt (by positivity), hδ₃, show 2 * (C₃.scales.b / 4) = C₃.scales.b / 2 by ring, add_comm]
  -- the N1 outgoing marking of the SAME belt tube
  have hbeltΘ : ∀ (n : E2) (y : CellBoundary 3)
      (hκ₂ : n ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)))
      (hn : ‖n‖ < handleRadius (indexTwoChart F p₂ hk2)),
      (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨n, hκ₂⟩, y)).val⟩)).val =
        (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
          (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
          (⟨n, hn⟩, y)).val.val := by
    intro n y hκ₂ hn
    have h := (hmark1 (Θ₂.symm (⟨n, hκ₂⟩, y)) (⟨n, hn⟩, y) (by rw [Homeomorph.apply_symm_apply])
      (by rw [Homeomorph.apply_symm_apply])).1
    rw [h]
    exact congrArg Subtype.val (actualIndexTwoBeltTubeDiffeomorph_apply_val U g A₀.smooth (indexTwoChart F p₂ hk2)
      (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs) (⟨n, hn⟩, y)).symm
  have hOsends : ∀ y : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2), y ∈ Os →
      y.val ∉ range (bottom (U:Set P)) ∧ y.val ∉ range (top (U:Set P)) := by
    intro y hy
    have hyz : (Ts (Ts.symm ⟨y, hy⟩)).val = y := congrArg Subtype.val (Ts.apply_symm_apply ⟨y, hy⟩)
    obtain ⟨-, hb, ht⟩ := hTint (Ts.symm ⟨y, hy⟩)
    obtain ⟨heb, het⟩ := hTends (Ts.symm ⟨y, hy⟩)
    rw [← hyz]
    exact ⟨fun h => hb (heb.mp h), fun h => ht (het.mp h)⟩
  -- the collar data from the SAME flow of `B₃` (N4d.4c), and the belt region avoiding the ends
  have hκ₃0 : 0 < handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s := mul_pos hR0 hspos
  have hκ₂r := ActualMarkedTubeRadiusTransport.kappa_two_lt_handleRadius F C₂ p₂ hk2
  have hκ₂0 : 0 < Real.sqrt (3*C₂.scales.b/4) := Real.sqrt_pos.2 (by have := C₂.scales.positive; positivity)
  have hbeltends : ∀ y : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
      y ∈ beltTubeOpen U g (indexTwoChart F p₂ hk2) →
      y.val ∉ range (bottom (U:Set P)) ∧ y.val ∉ range (top (U:Set P)) := by
    intro y hy
    have hyz := congrArg Subtype.val ((actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
      (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)).apply_symm_apply ⟨y, hy⟩)
    have h := ActualMarkedTubeRadiusTransport.beltTube_avoids_ends A₀ F p₂ hk2 R₃ hs ((actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth
      (indexTwoChart F p₂ hk2) (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs)
      (bandTopRegular R₃ _ hs)).symm ⟨y, hy⟩)
    rw [hyz] at h
    exact h
  have hα : lo₃ < c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃ := hlo₃
  have hαs : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃ < c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 := by
    linarith
  -- the collar through the middle level, from the SAME flow of `B₃`
  let Fc := flowCollar B₃ (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
    (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃) (c₃ - C₃.scales.cut.δ) hα.le hshi₃.le
  have hFcg : ∀ p : collarInterval (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃) (c₃ - C₃.scales.cut.δ) ×
      FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2), g (Fc p).val = p.1.val := fun p =>
    flowCollar_height B₃ hs hα.le hshi₃.le _ p.1.property p.2
  have hFc0 : ∀ x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
      (Fc (⟨c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2, hαs, hsl'⟩, x)).val = x.val := by
    intro x
    show B₃.dynamics.flow x.val (_ - _) = x.val
    rw [sub_self, B₃.dynamics.zero]
  have hsupp_ends : ∀ (Kx : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))),
      (∀ x ∈ Kx, x.val ∉ range (bottom (U:Set P)) ∧ x.val ∉ range (top (U:Set P))) →
      ∀ (sm sp : ℝ), ∀ y ∈ collarSupport (collarOpen A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃)
        (c₃ - C₃.scales.cut.δ)) Fc sm sp Kx, y ∉ range (bottom (U:Set P)) ∧ y ∉ range (top (U:Set P)) := by
    rintro Kx hKx sm sp y ⟨p, -, hp2, rfl⟩
    have he := hKx p.2 hp2
    have hflowends := B₃.dynamics.ends p.2.val (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - p.1.val)
    exact ⟨fun h => he.1 (hflowends.1.mp h), fun h => he.2 (hflowends.2.mp h)⟩
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, hσ, hflow, hκ, hlower, hread, hbeltΘ,
    hOsends, ?_⟩
  intro y₀ m₀ h₀ ht
  -- ONE call of the generic annular producer (ONE N4d.1/N4d.3 package inside)
  obtain ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, hlaws, hgerm, hcorr⟩ :=
    annularComparisonTarget_holds (beltTubeOpen U g (indexTwoChart F p₂ hk2))
      (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
        (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
      Os Ts h02 h0 hσ y₀ m₀ h₀ _ _ hκ₂0 hκ₃0 hκ₂r hκ ht
  refine ⟨hv₀, R, ξ, a, b, Ψ, Q, c, Γ, a₁, δ, ε, hlaws, hgerm, ?_, ?_, ?_⟩
  · -- RETAINED: `Ψ` fixes both physical ends
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hQOs, hQfix, _⟩ := hlaws
    intro t x hx
    apply hQfix
    intro hxQ
    have he := hOsends x (hQOs hxQ)
    rcases hx with h | h
    · exact he.1 h
    · exact he.2 h
  · -- RETAINED: BOTH original markings through `Γ`
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, haκ, _⟩ := hlaws
    obtain ⟨_, _, _, _, hδκ, hδr, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htrack, _, _, _, _, hseven⟩ := hgerm
    intro n z hn hz
    have hz3 : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
        (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) :=
      mem_closedBall_zero_iff.mpr (hz.trans hδκ.le)
    have hlow := hlower ((R.symm n).val) z hz3
    obtain ⟨hzr, hN, e1, e2⟩ := hseven n z hn hz
    obtain ⟨hzr', hA, -, -, hNa, -, -, -, hΓnz⟩ := htrack n z 1 hn hz ⟨zero_le_one, le_rfl⟩
    have hκN : (Γ (n, z)).1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) := by
      rw [hΓnz, mem_closedBall_zero_iff]
      exact hNa.trans haκ.le
    refine ⟨hz3, hzr, hlow, hκN, hN, hread _ z hz3 hzr hlow, e1, e2, ?_⟩
    rw [e1]
    exact (hbeltΘ _ _ hκN hN).symm
  · -- N4d.3 for EVERY prescribed open room, and the whole annular comparison in its N5 branch
    intro W₀ hW₀ hxW₀
    obtain ⟨J, P', V, r₁, ρ, η, H, hVW, hcl, hN5⟩ := hcorr W₀ hW₀ hxW₀
    obtain ⟨_, _, _, _, _, _, _, _, hVOs, _, hPV, _, _, _, hPfix, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hend, _⟩ := id hcl
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hQOs, _, _⟩ := id hlaws
    refine ⟨J, P', V, r₁, ρ, η, H, hVW, hcl, ?_, ?_, ?_⟩
    · -- `J` fixes both physical ends: its support lies in `V ⊆ Os`
      intro t x hx
      apply hPfix
      intro hxP
      have he := hOsends x (hVOs (hPV hxP))
      rcases hx with h | h
      · exact he.1 h
      · exact he.2 h
    · -- the LOCAL corrected original marks
      intro n z hn hz
      obtain ⟨hzr, hN, hzκ, hκN, -, -, -, hJ1, -⟩ := hend n z hn hz
      have hz3 : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
          (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) :=
        mem_closedBall_zero_iff.mpr hzκ.le
      have hlow := hlower ((R.symm n).val) z hz3
      have hκ : (Γ (n, z)).1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) :=
        mem_closedBall_zero_iff.mpr hκN.le
      have hrd := hread _ z hz3 hzr hlow
      have hlev : g (H₂ (L.symm ⟨_, hlow⟩)).val = c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 := by
        rw [hrd]; exact (Ts (⟨z, hzr⟩, (R.symm n).val)).val.property
      refine ⟨hz3, hlow, hκ, hlev, ?_⟩
      have hlift : (⟨(H₂ (L.symm ⟨_, hlow⟩)).val, hlev⟩ :
          FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) = (Ts (⟨z, hzr⟩, (R.symm n).val)).val :=
        Subtype.ext hrd
      rw [hlift, hJ1]
      exact (hbeltΘ _ _ hκ hN).symm
    · -- N5, visibly separate: USED as the explicit premise, never produced
      intro hU
      obtain ⟨e₂, e₃, hov, Rr₂, Φ₂, B₂, K₂, Rr₃, Φ₃, B₃', K₃, A, S, hann⟩ := hN5 hU
      obtain ⟨_, hnat₂, _, hnat₃, _, _, hA0, hAs, hAis, hSdef, hSc, hSfix, _, hcomp, _⟩ := id hann
      obtain ⟨_, _, _, _, hK₂O, _⟩ := id hnat₂
      obtain ⟨_, _, _, _, hK₃O, _⟩ := id hnat₃
      have hSends : ∀ x ∈ S, x.val ∉ range (bottom (U:Set P)) ∧ x.val ∉ range (top (U:Set P)) := by
        intro x hx
        rw [hSdef] at hx
        rcases hx with ((hx | hx) | hx) | hx
        · exact hbeltends x (hK₂O hx)
        · exact hOsends x (hQOs hx)
        · exact hOsends x (hVOs (hPV hx))
        · exact hOsends x (hK₃O hx)
      refine ⟨e₂, e₃, hov, ?_, Rr₂, Φ₂, B₂, K₂, Rr₃, Φ₃, B₃', K₃, A, S, hann, ?_, ?_, ?_⟩
      · -- RETAINED N4d.3: the ORIGINAL marks at every small `(N, z)`
        obtain ⟨_, _, he₂κ, _, _, _, he₃κ, _, hall⟩ := hov
        intro N' z hN' hz
        obtain ⟨hNr, hzr, -, -, -, -, -, -, hiff⟩ := hall N' z hN' hz
        have hz3 : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
            (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) :=
          mem_closedBall_zero_iff.mpr (hz.trans he₃κ.le)
        have hlow := hlower ((R.symm (H.symm (N', z)).1).val) z hz3
        have hκ : N' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) :=
          mem_closedBall_zero_iff.mpr (hN'.trans he₂κ.le)
        have hrd := hread _ z hz3 hzr hlow
        have hlev : g (H₂ (L.symm ⟨_, hlow⟩)).val = c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 := by
          rw [hrd]; exact (Ts (⟨z, hzr⟩, (R.symm (H.symm (N', z)).1).val)).val.property
        refine ⟨hz3, hlow, hκ, hlev, ?_⟩
        have hlift : (⟨(H₂ (L.symm ⟨_, hlow⟩)).val, hlev⟩ :
            FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) =
              (Ts (⟨z, hzr⟩, (R.symm (H.symm (N', z)).1).val)).val :=
          Subtype.ext hrd
        have hov' := ((hiff (ξ.symm (normalBlock Γ 0 z)) ((R.symm (H.symm (N', z)).1).val)).mpr ⟨rfl, rfl⟩).symm
        rw [hlift, hov']
        exact (hbeltΘ _ _ hκ hNr).symm
      · -- `A` fixes both physical ends: its support lies in the belt region and `Os`
        intro t x hx
        apply hSfix
        intro hxS
        rcases hx with h | h
        · exact (hSends x hxS).1 h
        · exact (hSends x hxS).2 h
      · -- EVERY closed ORIGINAL `Θ₃` point against EVERY closed ORIGINAL `Θ₂` point, on the level
        intro m z hz h N' y hκ'
        have hzr : ‖z‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3) :=
          lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) hκ
        have hNr : ‖N'‖ < handleRadius (indexTwoChart F p₂ hk2) :=
          lt_of_le_of_lt (mem_closedBall_zero_iff.mp hκ') hκ₂r
        have hrd := hread m z hz hzr h
        have hbΘ := hbeltΘ N' y hκ' hNr
        have hlev : g (H₂ (L.symm ⟨_, h⟩)).val = (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) := by
          rw [hrd]; exact (Ts (⟨z, hzr⟩, m)).val.property
        have hbelt : g (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨N', hκ'⟩, y)).val⟩)).val = (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) := by
          rw [hbΘ]
          exact ((actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
              (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) (⟨N', hNr⟩, y)).val.property
        refine ⟨hlev, hbelt, ?_⟩
        have hA : (⟨(H₂ (L.symm ⟨_, h⟩)).val, hlev⟩ : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) = (Ts (⟨z, hzr⟩, m)).val := Subtype.ext hrd
        have hB : (⟨(H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨N', hκ'⟩, y)).val⟩)).val, hbelt⟩ : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) =
            ((actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
              (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) (⟨N', hNr⟩, y)).val := Subtype.ext hbΘ
        rw [hA, hB]
        exact (hcomp z hzr m N' hNr y (mem_closedBall_zero_iff.mp hz) (mem_closedBall_zero_iff.mp hκ')).2.2.2.2.2
      · -- the SAME-`W` corollary through the SAME-`B₃` collar
        refine ⟨_, _, collarOpen A₀.smooth _ _, Fc, hα, hαs, hsl', hshi₃, fun y => Iff.rfl,
          fun p => ⟨rfl, hFcg p⟩, ?_⟩
        obtain ⟨sM, sP, χ, Hc, hcol⟩ := collarIsotopyExtensionTarget_holds _ Fc _ ⟨hαs, hsl'⟩ S hSc A hA0 hAs hAis
          hSfix
        obtain ⟨_, _, _, _, _, _, _, ⟨ιm, ιp, _, hιm, hιp, _, hone⟩, _, _, _, hform, hforminv, hcentral, _, hSO,
          hSfixW, _, _, _⟩ := id hcol
        have hχs : χ (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) = 1 := hone _ ⟨hιm.le, hιp.le⟩
        have hSendsW := hsupp_ends S hSends sM sP
        have hlevel : ∀ (t : ℝ) (x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)), Hc t x.val = (A t x).val ∧ (Hc t).symm x.val = ((A t).symm x).val := by
          intro t x
          have e1 := hcentral t (⟨_, hαs, hsl'⟩, x) hχs
          have e2 := hforminv t (⟨_, hαs, hsl'⟩, x)
          rw [hFc0] at e1 e2
          refine ⟨e1.trans (hFc0 _), ?_⟩
          rw [e2]
          show (Fc (_, (A (t * χ _)).symm x)).val = _
          rw [hχs, mul_one, hFc0]
        refine ⟨sM, sP, χ, Hc, hcol, ?_, ?_, hlevel, ?_⟩
        · -- the original `g` is preserved globally
          intro t y
          by_cases hy : y ∈ collarOpen A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃)
              (c₃ - C₃.scales.cut.δ)
          · have hyz : (Fc (Fc.symm ⟨y, hy⟩)).val = y := congrArg Subtype.val (Fc.apply_symm_apply ⟨y, hy⟩)
            rw [← hyz, hform, hFcg, hFcg]
          · rw [(hSfixW t y (fun h => hy (hSO h))).1]
        · -- both physical ends are fixed
          intro t y hy
          apply hSfixW
          intro hyS
          rcases hy with h | h
          · exact (hSendsW y hyS).1 h
          · exact (hSendsW y hyS).2 h
        · -- the WHOLE ORIGINAL marked comparison, literally in `W`
          intro m z hz h N' y hκ'
          have hzr : ‖z‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3) :=
            lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) hκ
          have hNr : ‖N'‖ < handleRadius (indexTwoChart F p₂ hk2) :=
            lt_of_le_of_lt (mem_closedBall_zero_iff.mp hκ') hκ₂r
          rw [hread m z hz hzr h, hbeltΘ N' y hκ' hNr, (hlevel 1 _).1]
          exact Subtype.ext_iff.symm.trans
            (hcomp z hzr m N' hNr y (mem_closedBall_zero_iff.mp hz) (mem_closedBall_zero_iff.mp hκ')).2.2.2.2.2
end Raw

end Poincare4D.ActualMarkedAnnularComparison

#print axioms Poincare4D.ActualMarkedAnnularComparison.annularComparisonTarget_holds
#print axioms Poincare4D.ActualMarkedAnnularComparison.annularComparisonRawTarget_holds
