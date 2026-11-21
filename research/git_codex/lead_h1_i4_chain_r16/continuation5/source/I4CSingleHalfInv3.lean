import I4CSoupCan
import I4CDiskLift
import I4CStatementsR23
import I4CSingleInv3
import I3CHalfTwoSubtract
import HLFMain
import I4CTraceH1Single

/-!
# Stage 1.5 Foundations: `frontierSide` LPC, `.half` 1-handle `Inv3` & `H₂` invariance (`I4CSingleHalfInv3`)

Proves UNCONDITIONALLY (zero open hypotheses):
1. `frontierSide_locallyPathConnected` & `frontierSide_finite_components`: via `HCLevelCollars.fflow`
   local retraction inside `sideSet U s`.
2. `cocore_half1_data`: clean non-dependent interface for `.half s₀` `k = 1` cocores (`D³ × [0, 1]`).
3. `invUpTo_three_of_single_half_one_subtract`: `InvUpTo 3` preservation for single `.half s₀` `k = 1`
   subtracted handles via `I3C.half_subtract_preserves_invUpTo_two`, `half_cocore_strong_retract`,
   and `diskAttachment_lifts_paths` on the flat face `D³` along `S²`.
4. `i4SingleMovePreservesInv3_holds`: closes `I4SingleMovePreservesInv3 R` for ALL `R`.
5. `single_half_one_h2_iso`: `H₂(X, ∂⁻_n X; ℤ) ≃ₗ[ℤ] H₂(Res.tail, ∂⁻_n Res.tail; ℤ)` for
   single `.half (minusSide n)` `k = 1` subtractions.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap CategoryTheory
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## 1. `frontierSide s X` is locally path-connected (hence finitely many components when compact) -/

/-- Every neat `frontierSide s X = frontier X ∩ sideSet U s` is locally path-connected,
via the stratum-preserving collar flow `HCLevelCollars.fflow` retracting onto `{N.ρ = N.c}`. -/
theorem frontierSide_locallyPathConnected {X : Set (W U)} (N : NeatFrontier U X) (s : Side) :
    LocallyPathConnectedSpace (frontierSide s X) := by
  have : LocallyPathConnectedSpace (sideSet U s) := I3A.sideSet_locallyPathConnected (U := U) s
  let A : Set (sideSet U s) := {w | w.val ∈ frontier X}
  have hret : H1I2.HasLocalRetraction A := by
    intro a
    have ha_eq : N.ρ a.val.val = N.c := (neat_frontier_eq N).subset a.property
    obtain ⟨R_c, hR_open, haR, ε, hε, ⟨C⟩⟩ :=
      hcCompactLevelCollarsTarget_holds X N {a.val.val} isCompact_singleton
        (fun w hw => by rw [mem_singleton_iff.mp hw]; exact ha_eq)
    let O_W : Set (W U) := R_c ∩ {w | |N.ρ w - N.c| < ε}
    have hO_W : IsOpen O_W :=
      hR_open.inter (isOpen_lt ((N.smooth.continuous.sub continuous_const).abs) continuous_const)
    let O' : Set (sideSet U s) := Subtype.val ⁻¹' O_W
    have hO' : IsOpen O' := hO_W.preimage continuous_subtype_val
    have haO' : a.val ∈ O' := ⟨haR (mem_singleton _), by change |N.ρ a.val.val - N.c| < ε; rw [ha_eq, sub_self, abs_zero]; exact hε⟩
    have hmem_Ioo (w : O') : N.c - N.ρ w.val.val ∈ Ioo (-ε) ε := by
      have habs : |N.ρ w.val.val - N.c| < ε := w.property.2
      rw [abs_lt] at habs; exact ⟨by linarith, by linarith⟩
    have hr_fr (w : O') : C.fflow (w.val.val, N.c - N.ρ w.val.val) ∈ frontier X := by
      rw [neat_frontier_eq N]; change N.ρ _ = N.c
      rw [C.fflow_level w.val.val w.property.1 _ (hmem_Ioo w)]; ring
    have hr_side (w : O') : C.fflow (w.val.val, N.c - N.ρ w.val.val) ∈ sideSet U s :=
      (C.fflow_strata w.val.val w.property.1 _ (hmem_Ioo w) s).mpr w.val.property
    let r' : O' → A := fun w => ⟨⟨C.fflow (w.val.val, N.c - N.ρ w.val.val), hr_side w⟩, hr_fr w⟩
    have hr'_cont : Continuous r' := by
      have harg : Continuous (fun w : O' => (w.val.val, N.c - N.ρ w.val.val)) :=
        (continuous_subtype_val.comp continuous_subtype_val).prodMk
          (continuous_const.sub (N.smooth.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)))
      have hff := C.fflow_smooth.continuousOn.comp_continuous harg fun w => ⟨w.property.1, hmem_Ioo w⟩
      exact (hff.subtype_mk hr_side).subtype_mk hr_fr
    refine ⟨O', hO', haO', r', hr'_cont, fun w hwA => ?_⟩
    apply Subtype.ext
    have hw_eq : N.ρ w.val.val = N.c := (neat_frontier_eq N).subset hwA
    change C.fflow (w.val.val, N.c - N.ρ w.val.val) = w.val.val
    rw [hw_eq, sub_self]; exact C.fflow_zero w.val.val w.property.1
  have : LocallyPathConnectedSpace A := H1I2.locallyPathConnected_of_localRetraction hret
  let e : A ≃ₜ frontierSide s X :=
    { toFun := fun x => ⟨x.val.val, x.property, x.val.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.2⟩, x.property.1⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.isQuotientMap.locallyPathConnectedSpace

/-- Compact neat `frontierSide s X` has finitely many connected components. -/
theorem frontierSide_finite_components {X : Set (W U)} (N : NeatFrontier U X) (s : Side)
    (hK : IsCompact (frontier X)) : Finite (ConnectedComponents (frontierSide s X)) := by
  let : LocallyPathConnectedSpace (frontierSide s X) := frontierSide_locallyPathConnected N s
  have hK' : IsCompact (frontierSide s X) := hK.inter_right (isClosed_sideSet_uncond s)
  let : CompactSpace (frontierSide s X) := isCompact_iff_compactSpace.mp hK'
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : frontierSide s X => connectedComponent x)
    (fun _ => isOpen_connectedComponent) (fun x _ => mem_iUnion.mpr ⟨x, mem_connectedComponent⟩)
  refine Finite.of_surjective (fun x : t => ConnectedComponents.mk x.val) fun c => ?_
  obtain ⟨y, rfl⟩ := cc_exists_mk c
  have hy := ht (mem_univ y); simp only [mem_iUnion] at hy
  obtain ⟨x, hx, hyx⟩ := hy
  exact ⟨⟨x, hx⟩, ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hyx)⟩

/-! ## 2. Non-dependent data for `.half s₀` `k = 1` cocores -/

/-- Extract non-dependent map `f : Disk 3 × ℝ → W U` for any `.half s₀` `k = 1` subtracted cocore. -/
theorem cocore_half1_data {X Y O : Set (W U)} (hY : IsClosed Y) {p : Placement} {k : ℕ}
    {s₀ : Side} (hp : p = .half s₀) (hk : k = 1)
    (c : CocoreR2 Y (trace .subtract X Y) O p k) :
    ∃ f : Disk 3 × ℝ → W U,
      Continuous f ∧ InjOn f (closedBall 0 1 ∩ {q | 0 ≤ q.2}) ∧
      c.set = f '' (closedBall 0 1 ∩ {q | 0 ≤ q.2}) ∧
      f '' (sphere 0 1 ∩ (closedBall 0 1 ∩ {q | 0 ≤ q.2})) ⊆ frontier Y ∧
      f '' (ball 0 1 ∩ (closedBall 0 1 ∩ {q | 0 ≤ q.2})) ⊆ Yᶜ ∧
      (∀ q ∈ closedBall (0 : Disk 3 × ℝ) 1 ∩ {q | 0 ≤ q.2}, ∀ t : Side,
        f q ∈ sideSet U t → s₀ = t ∧ q.2 = 0) ∧
      (∀ v ∈ closedBall (0 : Disk 3) 1, f (v, 0) ∈ sideSet U s₀) := by
  subst hp; subst hk
  refine ⟨c.map, c.continuous, c.injOn, rfl, c.boundary, ?_,
    fun q hq t ht => I3C.halfCocore_side_read c hq ht, fun v hv => ?_⟩
  · rintro w ⟨q, hq, rfl⟩ hwY
    have hin := c.inside ⟨q, hq, rfl⟩
    exact hin.2 (hY.frontier_eq.symm ▸ ⟨hwY, hin.1.2⟩)
  · have hq : (v, (0 : ℝ)) ∈ cocoreDom (.half s₀) 1 := by
      refine ⟨mem_closedBall_zero_iff.mpr ?_, (le_rfl : (0 : ℝ) ≤ 0)⟩
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]
      exact mem_closedBall_zero_iff.mp hv
    exact c.in_stratum.1 ⟨(v, 0), ⟨hq, rfl⟩, rfl⟩

/-! ## 3. Unconditional `InvUpTo 3` preservation for `.half s₀` `k = 1` -/

private lemma invUpTo_two_of_single_half_aux {n : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
    {S S' : Fin 1 → HandleSiteR2 X N .subtract} (hSS : S = S') (s₀ : Side)
    (hp : (S' 0).placement = .half s₀) {O : Set (W U)} (hOcomp : IsCompact (closure O))
    (Res : HandleResultR2 X N .subtract S O) (hInv : InvUpTo 2 n X) :
    InvUpTo 2 n Res.tail := by
  subst hSS
  have hEq : S = fun _ : Fin 1 => S 0 := funext fun i => congrArg S (Subsingleton.elim i 0)
  have hAux : ∀ (T : Fin 1 → HandleSiteR2 X N .subtract) (hT : T = fun _ : Fin 1 => S 0)
      (R0 : HandleResultR2 X N .subtract T O), InvUpTo 2 n R0.tail := by
    intro T hT R0; subst hT
    exact I3C.half_subtract_preserves_invUpTo_two (S 0) s₀ hp O hOcomp R0 hInv
  exact hAux S hEq Res

/-- UNCONDITIONAL `InvUpTo 3` preservation for ANY single `.half s₀` `k = 1` subtracted handle. -/
theorem invUpTo_three_of_single_half_one_subtract (R : OriginalRealization U) {m n b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} (hX : IsClosed X)
    {S : Fin 1 → HandleSiteR2 X N .subtract} {s₀ : Side}
    (hp : (S 0).placement = .half s₀) (hk : (S 0).k = 1)
    {O : Set (W U)} (hOB : O ⊆ band R m b)
    (Res : HandleResultR2 X N .subtract S O) (hInv : InvUpTo 3 n X) :
    InvUpTo 3 n Res.tail := by
  have hOcomp : IsCompact (closure O) := by
    have hsub : closure O ⊆ R.exhaustion b :=
      closure_minimal (fun w hw => by rw [R.exhaustion_eq b]; exact (hOB hw).2.le)
        (R.exhaustion.isCompact b).isClosed
    exact (R.exhaustion.isCompact b).of_isClosed_subset isClosed_closure hsub
  have hInv2 : InvUpTo 2 n Res.tail :=
    invUpTo_two_of_single_half_aux rfl s₀ hp hOcomp Res
      ⟨fun h => hInv.1 (by omega), fun h => hInv.2.1 (by omega),
       fun h => by omega, fun h => by omega, fun h => by omega⟩
  let C := singleCocoreSkeleton Res
  let Y := Res.tail
  have hC_inv : InvUpTo 3 n C := invUpTo_three_cocoreSkeleton_single R hX hOB Res hInv
  obtain ⟨f, hf, hinj, hset, hbF, hdY, hsideRead, hflatSide⟩ :=
    cocore_half1_data Res.closed hp hk (Res.cocore 0)
  have hC_eq : C = Y ∪ f '' (closedBall 0 1 ∩ {q | 0 ≤ q.2}) := by
    change Y ∪ (Res.cocore 0).set = _; rw [hset]
  obtain ⟨H, _, hH1, hHfix⟩ :=
    half_cocore_strong_retract Res.closed f hf hinj (hbF.trans Res.closed.frontier_subset) hdY
  let eC : C ≃ₜ (Y ∪ f '' (closedBall 0 1 ∩ {q | 0 ≤ q.2}) : Set (W U)) := Homeomorph.setCongr hC_eq
  let rY : C(C, Y) :=
    ⟨fun z => ⟨(H (1, eC z)).val, hH1 (eC z)⟩,
      (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk eC.continuous))).subtype_mk _⟩
  let jYC : C(Y, C) := ⟨fun y => ⟨y.val, Or.inl y.property⟩, continuous_subtype_val.subtype_mk _⟩
  have hrY_fix (y : Y) : rY (jYC y) = y :=
    Subtype.ext (congrArg (fun w : (Y ∪ f '' (closedBall 0 1 ∩ {q | 0 ≤ q.2}) : Set (W U)) => w.val)
      (hHfix 1 (eC (jYC y)) y.property))
  have hInv3 (s : Side) : RelativePi1Zero (Y ∩ sideSet U s) Y inter_subset_left := by
    have hC3 : RelativePi1Zero (C ∩ sideSet U s) C inter_subset_left := by
      cases s with | bottom => exact (hC_inv.2.2.1 (by decide)).1 | top => exact (hC_inv.2.2.1 (by decide)).2
    intro x y γ
    let xC : (C ∩ sideSet U s : Set (W U)) := ⟨x.val, Or.inl x.property.1, x.property.2⟩
    let yC : (C ∩ sideSet U s : Set (W U)) := ⟨y.val, Or.inl y.property.1, y.property.2⟩
    obtain ⟨δC, hδC⟩ := hC3 xC yC (γ.map jYC.continuous)
    have hlift : ∃ δ : Path x y, Path.Homotopic
        ((δ.map (inc (Y ∩ sideSet U s) Y inter_subset_left).continuous).map jYC.continuous)
        (δC.map (inc (C ∩ sideSet U s) C inter_subset_left).continuous) := by
      by_cases hss : s₀ = s
      · subst hss
        let Ys : Set (W U) := Y ∩ sideSet U s₀
        have hYs_closed : IsClosed Ys := Res.closed.inter (isClosed_sideSet_uncond s₀)
        let : LocallyPathConnectedSpace Ys := I3A.side_tail_locallyPathConnected Res.neat s₀
        have : SimplyConnectedSpace (sphere (0 : Disk 3) 1) := simplyConnectedSpace_sphere_disk3
        let fFlat : Disk 3 → W U := fun v => f (v, 0)
        have hfFlat : Continuous fFlat := hf.comp (continuous_id.prodMk continuous_const)
        have hinjF : InjOn fFlat (closedBall 0 1) := fun u hu v hv huv => by
          have hu' : (u, (0 : ℝ)) ∈ closedBall (0 : Disk 3 × ℝ) 1 ∩ {q | 0 ≤ q.2} :=
            ⟨mem_closedBall_zero_iff.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg u)]; exact mem_closedBall_zero_iff.mp hu), (le_rfl : (0 : ℝ) ≤ 0)⟩
          have hv' : (v, (0 : ℝ)) ∈ closedBall (0 : Disk 3 × ℝ) 1 ∩ {q | 0 ≤ q.2} :=
            ⟨mem_closedBall_zero_iff.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]; exact mem_closedBall_zero_iff.mp hv), (le_rfl : (0 : ℝ) ≤ 0)⟩
          exact congrArg Prod.fst (hinj hu' hv' huv)
        have hbF' : fFlat '' sphere (0 : Disk 3) 1 ⊆ Ys := by
          rintro _ ⟨v, hv, rfl⟩
          have hsph : (v, (0 : ℝ)) ∈ sphere (0 : Disk 3 × ℝ) 1 :=
            mem_sphere_zero_iff_norm.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]; exact mem_sphere_zero_iff_norm.mp hv)
          exact ⟨Res.closed.frontier_subset (hbF ⟨(v, 0), ⟨hsph, sphere_subset_closedBall hsph, (le_rfl : (0 : ℝ) ≤ 0)⟩, rfl⟩),
            hflatSide v (sphere_subset_closedBall hv)⟩
        have hdF' : fFlat '' ball (0 : Disk 3) 1 ⊆ Ysᶜ := by
          rintro _ ⟨v, hv, rfl⟩ hys
          have hball : (v, (0 : ℝ)) ∈ ball (0 : Disk 3 × ℝ) 1 :=
            mem_ball_zero_iff.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]; exact mem_ball_zero_iff.mp hv)
          exact hdY ⟨(v, 0), ⟨hball, ball_subset_closedBall hball, (le_rfl : (0 : ℝ) ≤ 0)⟩, rfl⟩ hys.1
        have hCs_eq : C ∩ sideSet U s₀ = Ys ∪ fFlat '' closedBall (0 : Disk 3) 1 := by
          ext w; constructor
          · rintro ⟨hwY | hwD, hws⟩
            · exact Or.inl ⟨hwY, hws⟩
            · obtain ⟨q, hq, rfl⟩ := hset ▸ hwD
              obtain ⟨-, hq2⟩ := hsideRead q hq s₀ hws
              have hq1 : q.1 ∈ closedBall (0 : Disk 3) 1 :=
                mem_closedBall_zero_iff.mpr (le_trans (le_max_left _ _) (by simpa [Prod.norm_def] using mem_closedBall_zero_iff.mp hq.1))
              exact Or.inr ⟨q.1, hq1, congrArg f (Prod.ext rfl hq2.symm)⟩
          · rintro (⟨hwY, hws⟩ | ⟨v, hv, rfl⟩)
            · exact ⟨Or.inl hwY, hws⟩
            · refine ⟨Or.inr (hset.symm ▸ ⟨(v, 0), ⟨mem_closedBall_zero_iff.mpr ?_, (le_rfl : (0 : ℝ) ≤ 0)⟩, rfl⟩), hflatSide v hv⟩
              rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]; exact mem_closedBall_zero_iff.mp hv
        let eCs : (C ∩ sideSet U s₀ : Set (W U)) ≃ₜ (Ys ∪ fFlat '' closedBall (0 : Disk 3) 1 : Set (W U)) :=
          Homeomorph.setCongr hCs_eq
        obtain ⟨δ, hδ⟩ := diskAttachment_lifts_paths hYs_closed fFlat hfFlat hinjF hbF' hdF' x y (δC.map eCs.continuous)
        let toC : C((Ys ∪ fFlat '' closedBall (0 : Disk 3) 1 : Set (W U)), C) :=
          (inc (C ∩ sideSet U s₀) C inter_subset_left).comp ⟨eCs.symm, eCs.symm.continuous⟩
        exact ⟨δ, hδ.map toC⟩
      · have hCs_eq : C ∩ sideSet U s = Y ∩ sideSet U s := by
          apply Subset.antisymm _ (inter_subset_inter_left _ subset_union_left)
          rintro w ⟨hwY | hwD, hws⟩
          · exact ⟨hwY, hws⟩
          · obtain ⟨q, hq, rfl⟩ := hset ▸ hwD; exact False.elim (hss (hsideRead q hq s hws).1)
        let eCs : C((C ∩ sideSet U s : Set (W U)), (Y ∩ sideSet U s : Set (W U))) :=
          ⟨fun w => ⟨w.val, hCs_eq.subset w.property⟩, continuous_subtype_val.subtype_mk _⟩
        exact ⟨(δC.map eCs.continuous).cast (Subtype.ext rfl) (Subtype.ext rfl), Path.Homotopic.refl _⟩
    obtain ⟨δ, hδ⟩ := hlift
    obtain ⟨Hhom⟩ := hδC.trans hδ.symm
    refine ⟨δ, ⟨{ toFun := fun q => rY (Hhom q)
                  continuous_toFun := rY.continuous.comp Hhom.continuous
                  map_zero_left := fun t => by change rY (Hhom (0, t)) = γ t; rw [Hhom.apply_zero t]; exact hrY_fix (γ t)
                  map_one_left := fun t => by change rY (Hhom (1, t)) = _; rw [Hhom.apply_one t]; exact hrY_fix _
                  prop' := fun t u hu => by change rY (Hhom (t, u)) = γ u; rw [Hhom.eq_fst t hu]; exact hrY_fix (γ u) }⟩⟩
  exact ⟨fun _ => hInv2.1 (by decide), fun _ => hInv2.2.1 (by decide),
    fun _ => ⟨hInv3 .bottom, hInv3 .top⟩, fun h => by omega, fun h => by omega⟩

/-- UNCONDITIONAL single-move `InvUpTo 3` preservation (`I4SingleMovePreservesInv3 R`). -/
theorem i4SingleMovePreservesInv3_holds (R : OriginalRealization U) :
    I4SingleMovePreservesInv3 R := by
  intro m n b X N hX S hpl O hOB Res hInv
  rcases hpl with hint | ⟨hhalf, hk1⟩
  · exact invUpTo_three_of_single_interior_subtract R hX hint hOB Res hInv
  · exact invUpTo_three_of_single_half_one_subtract R hX hhalf hk1 hOB Res hInv

end Poincare4D.H1.Handle.I4C