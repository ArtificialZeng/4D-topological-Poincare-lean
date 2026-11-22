import I4TTruthCore
import I4CH2ToFrontierH1
import I4SDiskClass

/-!
# LEAD-R17-H1-I4S2 (Continuation 2): `∂ = 0` on every arch-free tail (`I4TArchConnecting`)

Proves UNCONDITIONALLY (zero open hypotheses):
* `frontier_to_minusBoundary_surjective_of_archFree`: on EVERY closed neat compact-complement
  arch-free tail `X` of EVERY `R : OriginalRealization U`, `H₂(X, Fr X) → H₂(X, ∂⁻_n X)` is
  SURJECTIVE! (Does NOT even require `InvUpTo 3` or `PathConnectedSpace`.)
* `minusConnecting_eq_zero_of_archFree` & `minusConnecting_eq_zero_of_stage2_state`:
  `minusConnecting n X = 0` on every arch-free tail (and every `Stage2BandState` tail).
  Hence `∂ ≠ 0` is IMPOSSIBLE on any tail satisfying the R16 residue's hypotheses, and
  Session 1's `I4TConnecting.not_controlled_step_of_connecting_ne_zero` is VACUOUS.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap CategoryTheory
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.H1.Handle.I4T
open Poincare4D.H1 Poincare4D.H1.Handle I4C I4S
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem integralSingularHomologyMap_congr {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (k : ℕ) {f g : C(A, B)} (h : f = g) :
    integralSingularHomologyMap k f = integralSingularHomologyMap k g := by
  subst h; rfl

private theorem frontierSide_lpc' {X : Set (W U)} (N : NeatFrontier U X) (s : Side) :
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
    let O' : Set (sideSet U s) := Subtype.val ⁻¹' O_W
    have hO' : IsOpen O' :=
      (hR_open.inter (isOpen_lt ((N.smooth.continuous.sub continuous_const).abs) continuous_const)).preimage
        continuous_subtype_val
    have haO' : a.val ∈ O' := ⟨haR (mem_singleton _), by
      change |N.ρ a.val.val - N.c| < ε; rw [ha_eq, sub_self, abs_zero]; exact hε⟩
    have hmem (w : O') : N.c - N.ρ w.val.val ∈ Ioo (-ε) ε := by
      have habs : |N.ρ w.val.val - N.c| < ε := w.property.2
      rw [abs_lt] at habs; exact ⟨by linarith, by linarith⟩
    have hr_fr (w : O') : C.fflow (w.val.val, N.c - N.ρ w.val.val) ∈ frontier X := by
      rw [neat_frontier_eq N]; change N.ρ _ = N.c
      rw [C.fflow_level w.val.val w.property.1 _ (hmem w)]; ring
    have hr_side (w : O') : C.fflow (w.val.val, N.c - N.ρ w.val.val) ∈ sideSet U s :=
      (C.fflow_strata w.val.val w.property.1 _ (hmem w) s).mpr w.val.property
    let r' : O' → A := fun w => ⟨⟨C.fflow (w.val.val, N.c - N.ρ w.val.val), hr_side w⟩, hr_fr w⟩
    have hr'_cont : Continuous r' := by
      have harg : Continuous (fun w : O' => (w.val.val, N.c - N.ρ w.val.val)) :=
        (continuous_subtype_val.comp continuous_subtype_val).prodMk
          (continuous_const.sub (N.smooth.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)))
      exact ((C.fflow_smooth.continuousOn.comp_continuous harg fun w => ⟨w.property.1, hmem w⟩).subtype_mk hr_side).subtype_mk hr_fr
    refine ⟨O', hO', haO', r', hr'_cont, fun w hwA => Subtype.ext ?_⟩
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

private theorem frontierSide_fin' {X : Set (W U)} (N : NeatFrontier U X) (s : Side)
    (hK : IsCompact (frontier X)) : Finite (ConnectedComponents (frontierSide s X)) := by
  let : LocallyPathConnectedSpace (frontierSide s X) := frontierSide_lpc' N s
  let : CompactSpace (frontierSide s X) := isCompact_iff_compactSpace.mp (hK.inter_right (isClosed_sideSet_uncond s))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : frontierSide s X => connectedComponent x)
    (fun _ => isOpen_connectedComponent) (fun x _ => mem_iUnion.mpr ⟨x, mem_connectedComponent⟩)
  exact Finite.of_surjective (fun x : t => ConnectedComponents.mk x.val) fun c => by
    obtain ⟨x, rfl⟩ := cc_exists_mk c
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact ⟨⟨y, hy⟩, ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hxy)⟩

/-- Under `I4ArchFree`, `H₁(frontier X) → H₁(∂⁻_n X, X ∩ V_s)` is surjective. -/
theorem h1_frontier_to_minusRelSide_surjective (n : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
    (hfr : IsCompact (frontier X)) (hAF : I4ArchFree (minusSide n) X) :
    let MB := minusBoundary n X
    let S_MB : Set MB := subOfSubset (tailMinusSide n X) MB
    let iFMB : C(frontier X, MB) :=
      ⟨fun x => ⟨⟨x.val, (neat_isClosed N).frontier_subset x.property⟩, Or.inl x.property⟩,
        (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
    Surjective ((integralAbsoluteToRelative 1 S_MB).comp (integralSingularHomologyMap 1 iFMB)) := by
  intro MB S_MB iFMB
  let s := minusSide n
  -- Step 1: Collar excision `H₁(frontier X, frontierSideSub s X) ≃ H₁(MB, S_MB)` via `iFMB`
  obtain ⟨B⟩ := exists_frontierCollarBuffer X N hfr
  let U1 : Set MB := {z : MB | z.val.val ∈ B.U_buf}
  have hcov : interior U1 ∪ interior S_MB = univ := by
    apply eq_univ_of_forall; intro z
    by_cases hzi : z.val.val ∈ interior X
    · right
      have hsub_i : {w : MB | w.val.val ∈ interior X} ⊆ S_MB := fun w hwi =>
        w.property.elim (fun hfr => False.elim (hfr.2 hwi)) (fun h => h.2)
      exact interior_maximal hsub_i
        (isOpen_interior.preimage (continuous_subtype_val.comp continuous_subtype_val)) hzi
    · left
      exact interior_maximal Subset.rfl (B.isOpen_buf.preimage (continuous_subtype_val.comp continuous_subtype_val))
        (B.compl_subset_buf (by rw [closure_compl]; exact hzi))
  have hexc := integralRelativeHomologyMap_bijective_of_interior_cover U1 S_MB hcov 1
  have hH_MB (t : unitInterval) (z : U1) : B.H (t, z.val.val.val) ∈ frontier X ∪ (X ∩ sideSet U s) := by
    rcases z.val.property with hfr' | ⟨hx, hs⟩
    · left; rw [B.H_fix_compl t _ (by rw [closure_compl]; exact hfr'.2)]; exact hfr'
    · right; exact ⟨B.H_preserves_tail t _ hx, (B.H_strata t _ s).mpr hs⟩
  let HU1 : C(unitInterval × U1, U1) :=
    ⟨fun p => ⟨⟨⟨B.H (p.1, p.2.val.val.val), B.H_preserves_tail p.1 _ p.2.val.val.property⟩, hH_MB p.1 p.2⟩,
      B.H_preserves_buf p.1 _ p.2.property⟩,
      (((B.H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd))))).subtype_mk _).subtype_mk _).subtype_mk _⟩
  let FU1 : Set U1 := {z : U1 | z.val.val.val ∈ frontier X}
  let FSU1 : Set U1 := {z : U1 | z.val.val.val ∈ frontier X ∧ z.val.val.val ∈ sideSet U s}
  let U2U1 : Set U1 := {z : U1 | z.val ∈ S_MB}
  obtain ⟨e1, he1⟩ := homotopyEquiv_of_global_homotopy (subset_univ FU1) HU1
    (fun z => Subtype.ext (Subtype.ext (Subtype.ext (B.H_zero _))))
    (fun t z hfr' => by change B.H (t, _) ∈ frontier X; rw [B.H_fix_compl t _ (by rw [closure_compl]; exact hfr'.2)]; exact hfr')
    (fun _ _ _ => trivial) (fun z _ => B.H_one_tail_buf _ ⟨z.val.val.property, z.property⟩)
  obtain ⟨e2, he2⟩ := homotopyEquiv_of_global_homotopy (show FSU1 ⊆ U2U1 from fun _ hz => hz.2) HU1
    (fun z => Subtype.ext (Subtype.ext (Subtype.ext (B.H_zero _))))
    (fun t z ⟨hfr', hs⟩ => ⟨by change B.H (t, _) ∈ frontier X; rw [B.H_fix_compl t _ (by rw [closure_compl]; exact hfr'.2)]; exact hfr',
      (B.H_strata t _ s).mpr hs⟩)
    (fun t z hs => (B.H_strata t _ s).mpr hs)
    (fun z hs => ⟨B.H_one_tail_buf _ ⟨z.val.val.property, z.property⟩, (B.H_strata 1 _ s).mpr hs⟩)
  let eFU : frontier X ≃ₜ FU1 :=
    { toFun := fun x => ⟨⟨⟨⟨x.val, (neat_isClosed N).frontier_subset x.property⟩, Or.inl x.property⟩,
        B.compl_subset_buf (by rw [closure_compl]; exact x.property.2)⟩, x.property⟩
      invFun := fun z => ⟨z.val.val.val.val, z.property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _ }
  let eSubF : frontierSideSub s X ≃ₜ FSU1 :=
    { toFun := fun x => ⟨(eFU x.val).val, x.val.property, x.property⟩
      invFun := fun z => ⟨⟨z.val.val.val.val, z.property.1⟩, z.property.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp (eFU.continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _).subtype_mk _ }
  let fFU1 : C(frontier X, U1) := (singularSubspaceInclusion FU1).comp ⟨eFU, eFU.continuous⟩
  have hbij1 := integralRelativeHomologyMap_bijective_of_homotopyEquiv fFU1 (A := frontierSideSub s X)
    (B := U2U1) (fun _ hx => hx)
    ⟨eFU.toHomotopyEquiv.trans (e1.trans (Homeomorph.Set.univ U1).toHomotopyEquiv),
      ContinuousMap.ext fun w => by change (e1.toFun (eFU w)).val = _; rw [he1]; rfl⟩
    ⟨eSubF.toHomotopyEquiv.trans e2,
      ContinuousMap.ext fun w => by apply Subtype.ext; change (e2.toFun (eSubF w)).val = _; rw [he2]; rfl⟩ 1
  have hmFMB : MapsTo iFMB (frontierSideSub s X) S_MB := fun _ hx => hx
  let hmU1 : MapsTo (singularSubspaceInclusion U1) {z : U1 | z.val ∈ S_MB} S_MB := fun _ hz => hz
  let hmFU1 : MapsTo fFU1 (frontierSideSub s X) U2U1 := fun _ hx => hx
  have hFMB_bij : Bijective (integralRelativeHomologyMap 1 iFMB hmFMB) := by
    have hcomp : integralRelativeHomologyMap 1 iFMB hmFMB =
        (integralRelativeHomologyMap 1 (singularSubspaceInclusion U1) hmU1).comp
          (integralRelativeHomologyMap 1 fFU1 hmFU1) := by
      rw [← integralRelativeHomologyMap_comp]
      exact integralRelativeHomologyMap_congr 1 _ _ (ContinuousMap.ext fun _ => rfl)
    rw [hcomp]; exact hexc.comp hbij1
  -- Step 2: `H₁(frontier X) ↠ H₁(frontier X, frontierSideSub s X)` by `I4ArchFree`
  let : LocallyPathConnectedSpace (frontier X) := frontier_locallyPathConnected N
  let : LocallyPathConnectedSpace (frontierSide s X) := frontierSide_lpc' N s
  have : Finite (ConnectedComponents (frontierSide s X)) := frontierSide_fin' N s hfr
  let eFS : frontierSideSub s X ≃ₜ frontierSide s X :=
    { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let : LocallyPathConnectedSpace (frontierSideSub s X) := eFS.symm.isQuotientMap.locallyPathConnectedSpace
  let eCC : ConnectedComponents (frontierSideSub s X) ≃ ConnectedComponents (frontierSide s X) :=
    { toFun := ccMap ⟨eFS, eFS.continuous⟩
      invFun := ccMap ⟨eFS.symm, eFS.symm.continuous⟩
      left_inv := fun c => by obtain ⟨x, rfl⟩ := cc_exists_mk c; simp [ccMap_mk]
      right_inv := fun c => by obtain ⟨x, rfl⟩ := cc_exists_mk c; simp [ccMap_mk] }
  have : Finite (ConnectedComponents (frontierSideSub s X)) := Finite.of_equiv _ eCC.symm
  have hcc_inj : Injective (ccMap (singularSubspaceInclusion (frontierSideSub s X))) := fun c1 c2 h => by
    have hcomp : ccMap (inclFrontierSide s X) ∘ eCC =
        ccMap (singularSubspaceInclusion (frontierSideSub s X)) := by
      funext c; obtain ⟨x, rfl⟩ := cc_exists_mk c; rfl
    exact eCC.injective (hAF (by rw [← Function.comp_apply (f := ccMap _), hcomp, h, ← hcomp]; rfl))
  have h0_inj := h0_injective_of_ccMap_injective _ le_rfl (singularSubspaceInclusion (frontierSideSub s X)) hcc_inj
  have hsurj : Surjective (integralAbsoluteToRelative 1 (frontierSideSub s X)) := fun y => by
    have hδ : integralRelativeConnecting 0 (frontierSideSub s X) y = 0 := by
      apply h0_inj; rw [map_zero]; exact (integralRelative_exact_subspace 0 _ _).mpr ⟨y, rfl⟩
    exact (integralRelative_exact_relative 0 (frontierSideSub s X) y).mp hδ
  rw [integralAbsoluteToRelative_natural 1 iFMB hmFMB]
  exact hFMB_bij.2.comp hsurj

/-- HEADLINE: On EVERY closed neat compact-complement arch-free tail `X` of EVERY
`OriginalRealization U`, `H₂(X, Fr X) → H₂(X, ∂⁻_n X)` is SURJECTIVE! -/
theorem frontier_to_minusBoundary_surjective_of_archFree (R : OriginalRealization U) (n : ℕ)
    {X : Set (W U)} (N : NeatFrontier U X) (hK : IsCompact (compactCompl X))
    (hAF : I4ArchFree (minusSide n) X) :
    Surjective (integralRelativeHomologyMap 2 (ContinuousMap.id X)
      (frontierIn_subset_minusBoundary n X)) := by
  let s := minusSide n
  let MB := minusBoundary n X
  let S_MB : Set MB := subOfSubset (tailMinusSide n X) MB
  let iFMB : C(frontier X, MB) :=
    ⟨fun x => ⟨⟨x.val, (neat_isClosed N).frontier_subset x.property⟩, Or.inl x.property⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  have hfr : IsCompact (frontier X) := isCompact_frontier_of_compactCompl hK
  have hFsurj := h1_frontier_to_minusRelSide_surjective n N hfr hAF
  have hCsurj := h1_corner_surj_side R n N hfr
  let XV : Set (sideSet U s : Set (W U)) := {v | v.val ∈ X}
  let CV : Set XV := {v | v.val.val ∈ frontier X}
  let eSV : S_MB ≃ₜ XV :=
    { toFun := fun z => ⟨⟨z.val.val.val, z.property⟩, z.val.val.property⟩
      invFun := fun v => ⟨⟨⟨v.val.val, v.property⟩, Or.inr ⟨v.property, v.val.property⟩⟩, v.val.property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
      continuous_invFun := (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _).subtype_mk _ }
  let jCF : C(CV, frontier X) := ⟨fun v => ⟨v.val.val.val, v.property⟩,
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  let eFF : frontier X ≃ₜ frontierIn X :=
    { toFun := fun x => ⟨⟨x.val, (neat_isClosed N).frontier_subset x.property⟩, x.property⟩
      invFun := fun x => ⟨x.val.val, x.property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  intro a
  let y := integralRelativeConnecting 1 MB a
  obtain ⟨z, hz⟩ := hFsurj (integralAbsoluteToRelative 1 S_MB y)
  have hsub0 : integralAbsoluteToRelative 1 S_MB (y - integralSingularHomologyMap 1 iFMB z) = 0 := by
    rw [map_sub, sub_eq_zero]; exact hz.symm
  obtain ⟨w, hw⟩ := (integralRelative_exact_absolute 1 S_MB _).mp hsub0
  obtain ⟨u, hu⟩ := hCsurj (integralSingularHomologyMap 1 ⟨eSV, eSV.continuous⟩ w)
  have hwu : integralSingularHomologyMap 1 (singularSubspaceInclusion S_MB) w =
      integralSingularHomologyMap 1 iFMB (integralSingularHomologyMap 1 jCF u) := by
    let eSVc : C(S_MB, XV) := ⟨eSV, eSV.continuous⟩
    let eSVic : C(XV, S_MB) := ⟨eSV.symm, eSV.symm.continuous⟩
    have hw' : w = integralSingularHomologyMap 1 eSVic (integralSingularHomologyMap 1 (singularSubspaceInclusion CV) u) := by
      have hid : eSVic.comp eSVc = ContinuousMap.id S_MB :=
        ContinuousMap.ext fun x => eSV.symm_apply_apply x
      rw [hu, ← LinearMap.comp_apply, ← integralSingularHomologyMap_comp,
        integralSingularHomologyMap_congr 1 hid, integralSingularHomologyMap_id]; rfl
    rw [hw', ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← integralSingularHomologyMap_comp, ← integralSingularHomologyMap_comp, ← integralSingularHomologyMap_comp]
    exact LinearMap.congr_fun (integralSingularHomologyMap_congr 1 (ContinuousMap.ext fun _ => rfl)) u
  have hyF : y = integralSingularHomologyMap 1 iFMB (z + integralSingularHomologyMap 1 jCF u) := by
    rw [map_add, ← hwu, hw, add_sub_cancel]
  let z' := integralSingularHomologyMap 1 ⟨eFF, eFF.continuous⟩ (z + integralSingularHomologyMap 1 jCF u)
  have hyF' : y = integralSingularHomologyMap 1
      (singularPairRestriction (ContinuousMap.id X) (frontierIn_subset_minusBoundary n X)) z' := by
    dsimp only [z']; rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp]
    rw [hyF]; exact LinearMap.congr_fun (integralSingularHomologyMap_congr 1 (ContinuousMap.ext fun _ => rfl)) _
  have hkerX : integralSingularHomologyMap 1 (singularSubspaceInclusion (frontierIn X)) z' = 0 := by
    have hcomp : singularSubspaceInclusion (frontierIn X) =
        (singularSubspaceInclusion MB).comp
          (singularPairRestriction (ContinuousMap.id X) (frontierIn_subset_minusBoundary n X)) :=
      ContinuousMap.ext fun _ => rfl
    rw [hcomp, integralSingularHomologyMap_comp, LinearMap.comp_apply, ← hyF']
    exact (integralRelative_exact_subspace 1 MB y).mpr ⟨a, rfl⟩
  obtain ⟨b, hb⟩ := (integralRelative_exact_subspace 1 (frontierIn X) z').mp hkerX
  refine ⟨b, minusBoundary_connecting_injective R n N hK ?_⟩
  have hnat := LinearMap.congr_fun (integralRelativeConnecting_natural 1 (ContinuousMap.id X)
    (frontierIn_subset_minusBoundary n X)) b
  simp only [LinearMap.comp_apply] at hnat
  rw [← hnat, hb, ← hyF']

/-- HEADLINE: `minusConnecting n X = 0` on EVERY closed neat compact-complement arch-free tail
of EVERY `OriginalRealization U`. Hence `∂ ≠ 0` is IMPOSSIBLE! -/
theorem minusConnecting_eq_zero_of_archFree (R : OriginalRealization U) (n : ℕ)
    {X : Set (W U)} (N : NeatFrontier U X) (hK : IsCompact (compactCompl X))
    (hAF : I4ArchFree (minusSide n) X) :
    minusConnecting n X = 0 := by
  apply LinearMap.ker_eq_top.mp
  rw [← range_frontier_eq_ker n X]
  exact LinearMap.range_eq_top.mpr (frontier_to_minusBoundary_surjective_of_archFree R n N hK hAF)

/-- Directly under `Stage2BandState`: `minusConnecting n X = 0` (so Session 1's
`not_controlled_step_of_connecting_ne_zero` is VACUOUS on every admissible tail). -/
theorem minusConnecting_eq_zero_of_stage2_state (R : OriginalRealization U) {m n b₂ : ℕ}
    {X : Set (W U)} (N : NeatFrontier U X) (hState : Stage2BandState R m n b₂ X) :
    minusConnecting n X = 0 := by
  obtain ⟨b₁, -, -, hdeep, hAF, -⟩ := hState
  exact minusConnecting_eq_zero_of_archFree R n N (isCompact_compactCompl_of_deep R hdeep) hAF

end Poincare4D.H1.Handle.I4T
