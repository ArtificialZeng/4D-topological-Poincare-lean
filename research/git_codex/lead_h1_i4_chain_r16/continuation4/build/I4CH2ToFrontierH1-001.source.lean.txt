import I4CH0Injective
import I4CStatementsR23
import I4CSingleInv3
import I3CHalfTwoSubtract
import HLFMain

/-!
# T3 Step 1 (UNCONDITIONAL, ZERO DEGREE-2 HUREWICZ): `H₁(frontier Y) ↠ H₂(Y, ∂⁻_n Y)` (`I4CH2ToFrontierH1`)

Proves with ZERO open hypotheses and ZERO degree-2 relative Hurewicz:
1. `h2_minusBoundary_equiv_h1_frontier_rel_side`: `H₂(Y, ∂⁻_n Y; ℤ) ≃ₗ[ℤ] H₁(frontier Y, frontierSide s Y; ℤ)`.
2. `h1_frontier_surj_h2_of_archFree`: under `I4ArchFree (minusSide n) Y`, there is a canonical
   SURJECTION `Φ : H₁(frontier Y; ℤ) ↠ H₂(Y, ∂⁻_n Y; ℤ)`!
3. `exists_loop_rep_h2_of_connected_frontier`: when `frontier Y` is connected and meets `sideSet U (minusSide n)`,
   EVERY class `α ∈ H₂(Y, ∂⁻_n Y; ℤ)` is represented by ONE SINGLE LOOP `γ : Path x₀ x₀` in `frontier Y`
   (using ONLY degree-1 Hurewicz `hurewiczOne_surjective`)!
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap CategoryTheory
open scoped Manifold ContDiff unitInterval Classical

namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open Poincare4D.CircleHomologyWinding.HurewiczCompat

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- UNCONDITIONAL ISOMORPHISM `H₂(Y, ∂⁻_n Y; ℤ) ≃ₗ[ℤ] H₁(frontier Y, frontierSide s Y; ℤ)` (ZERO degree-2 Hurewicz!). -/
theorem h2_minusBoundary_equiv_h1_frontier_rel_side (R : OriginalRealization U) (n : ℕ)
    {Y : Set (W U)} (NY : NeatFrontier U Y) (hK : IsCompact (compactCompl Y))
    [PathConnectedSpace Y] (hInv : InvUpTo 3 n Y) :
    Nonempty (integralRelativeHomology 2 (minusBoundary n Y) ≃ₗ[ℤ]
      integralRelativeHomology 1 (frontierSideSub (minusSide n) Y)) := by
  let s := minusSide n
  have hsub : tailMinusSide n Y ⊆ minusBoundary n Y := fun y hy => Or.inr ⟨y.property, hy⟩
  have hzero := h2_side_to_minusBoundary_eq_zero R n NY hK
  have h1sub := h1_side_tail_subsingleton n hInv
  let sc := integralTripleShortComplex_shortExact (tailMinusSide n Y) (minusBoundary n Y) hsub
  have hδ_bij : Bijective (integralTripleConnecting (tailMinusSide n Y) (minusBoundary n Y) hsub 1) := by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
      obtain ⟨w, hw⟩ := (integralTriple_exact_right (tailMinusSide n Y) (minusBoundary n Y) hsub 1 a).mp ha
      rw [hzero] at hw; exact hw.symm
    · intro b
      have hex1 : Exact (integralTripleConnecting (tailMinusSide n Y) (minusBoundary n Y) hsub 1)
          (integralRelativeHomologyMap 1 (singularSubspaceInclusion (minusBoundary n Y)) (mapsTo_subOfSubset _ _)) :=
        (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (sc.homology_exact₁ 2 1 (by simp))
      exact (hex1 b).mp (h1sub.allEq _ 0)
  let eTriple := LinearEquiv.ofBijective _ hδ_bij
  obtain ⟨B⟩ := exists_frontierCollarBuffer Y NY (isCompact_frontier_of_compactCompl hK)
  let MB := minusBoundary n Y
  let U1 : Set MB := {z : MB | z.val.val ∈ B.U_buf}
  let U2 : Set MB := subOfSubset (tailMinusSide n Y) (minusBoundary n Y)
  have hcov : interior U1 ∪ interior U2 = univ := by
    apply eq_univ_of_forall; intro z
    by_cases hzi : z.val.val ∈ interior Y
    · right
      have hsub_i : {w : MB | w.val.val ∈ interior Y} ⊆ U2 := fun w hwi => by
        rcases w.property with hfr | ⟨-, hws⟩
        · exact False.elim (hfr.2 hwi)
        · exact hws
      exact interior_maximal hsub_i
        (isOpen_interior.preimage (continuous_subtype_val.comp continuous_subtype_val)) hzi
    · left
      exact interior_maximal Subset.rfl (B.isOpen_buf.preimage (continuous_subtype_val.comp continuous_subtype_val))
        (B.compl_subset_buf (by rw [closure_compl]; exact hzi))
  have hexc := integralRelativeHomologyMap_bijective_of_interior_cover U1 U2 hcov 1
  have hH_MB (t : unitInterval) (z : U1) : B.H (t, z.val.val.val) ∈ frontier Y ∪ (Y ∩ sideSet U s) := by
    rcases z.val.property with hfr | ⟨hy, hs⟩
    · left; rw [B.H_fix_compl t _ (by rw [closure_compl]; exact hfr.2)]; exact hfr
    · right; exact ⟨B.H_preserves_tail t _ hy, (B.H_strata t _ s).mpr hs⟩
  let HU1 : C(unitInterval × U1, U1) :=
    ⟨fun p => ⟨⟨⟨B.H (p.1, p.2.val.val.val), B.H_preserves_tail p.1 _ p.2.val.val.property⟩, hH_MB p.1 p.2⟩,
      B.H_preserves_buf p.1 _ p.2.property⟩,
      (((B.H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd))))).subtype_mk _).subtype_mk _).subtype_mk _⟩
  let FU1 : Set U1 := {z : U1 | z.val.val.val ∈ frontier Y}
  let FSU1 : Set U1 := {z : U1 | z.val.val.val ∈ frontier Y ∧ z.val.val.val ∈ sideSet U s}
  let U2U1 : Set U1 := {z : U1 | z.val ∈ U2}
  have hFS_sub : FSU1 ⊆ U2U1 := fun _ hz => hz.2
  obtain ⟨e1, he1⟩ := homotopyEquiv_of_global_homotopy (subset_univ FU1) HU1
    (fun z => Subtype.ext (Subtype.ext (Subtype.ext (B.H_zero _))))
    (fun t z hfr => by change B.H (t, _) ∈ frontier Y; rw [B.H_fix_compl t _ (by rw [closure_compl]; exact hfr.2)]; exact hfr)
    (fun _ _ _ => trivial) (fun z _ => B.H_one_tail_buf _ ⟨z.val.val.property, z.property⟩)
  obtain ⟨e2, he2⟩ := homotopyEquiv_of_global_homotopy hFS_sub HU1
    (fun z => Subtype.ext (Subtype.ext (Subtype.ext (B.H_zero _))))
    (fun t z ⟨hfr, hs⟩ => ⟨by change B.H (t, _) ∈ frontier Y; rw [B.H_fix_compl t _ (by rw [closure_compl]; exact hfr.2)]; exact hfr,
      (B.H_strata t _ s).mpr hs⟩)
    (fun t z hs => (B.H_strata t _ s).mpr hs)
    (fun z hs => ⟨B.H_one_tail_buf _ ⟨z.val.val.property, z.property⟩, (B.H_strata 1 _ s).mpr hs⟩)
  let eFU : frontier Y ≃ₜ FU1 :=
    { toFun := fun x => ⟨⟨⟨⟨x.val, (neat_isClosed NY).frontier_subset x.property⟩, Or.inl x.property⟩,
        B.compl_subset_buf (by rw [closure_compl]; exact x.property.2)⟩, x.property⟩
      invFun := fun z => ⟨z.val.val.val.val, z.property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _ }
  let eSubF : frontierSideSub s Y ≃ₜ FSU1 :=
    { toFun := fun x => ⟨(eFU x.val).val, x.val.property, x.property⟩
      invFun := fun z => ⟨⟨z.val.val.val.val, z.property.1⟩, z.property.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp (eFU.continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _).subtype_mk _ }
  let fFU1 : C(frontier Y, U1) := (singularSubspaceInclusion FU1).comp ⟨eFU, eFU.continuous⟩
  have hbij1 := integralRelativeHomologyMap_bijective_of_homotopyEquiv fFU1 (A := frontierSideSub s Y)
    (B := U2U1) (fun _ hx => hx)
    ⟨eFU.toHomotopyEquiv.trans (e1.trans (Homeomorph.Set.univ U1).toHomotopyEquiv),
      ContinuousMap.ext fun w => by change (e1.toFun (eFU w)).val = _; rw [he1]; rfl⟩
    ⟨eSubF.toHomotopyEquiv.trans e2,
      ContinuousMap.ext fun w => by apply Subtype.ext; change (e2.toFun (eSubF w)).val = _; rw [he2]; rfl⟩ 1
  exact ⟨eTriple.trans ((LinearEquiv.ofBijective _ hexc).symm.trans (LinearEquiv.ofBijective _ hbij1).symm)⟩

private theorem frontierSide_lpc {X : Set (W U)} (N : NeatFrontier U X) (s : Side) :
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
      exact ((C.fflow_smooth.continuousOn.comp_continuous harg fun w => ⟨w.property.1, hmem_Ioo w⟩).subtype_mk hr_side).subtype_mk hr_fr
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

private theorem frontierSide_fin {X : Set (W U)} (N : NeatFrontier U X) (s : Side)
    (hK : IsCompact (frontier X)) : Finite (ConnectedComponents (frontierSide s X)) := by
  let : LocallyPathConnectedSpace (frontierSide s X) := frontierSide_lpc N s
  let : CompactSpace (frontierSide s X) := isCompact_iff_compactSpace.mp (hK.inter_right (isClosed_sideSet_uncond s))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : frontierSide s X => connectedComponent x)
    (fun _ => isOpen_connectedComponent) (fun x _ => mem_iUnion.mpr ⟨x, mem_connectedComponent⟩)
  exact Finite.of_surjective (fun x : t => ConnectedComponents.mk x.val) fun c => by
    obtain ⟨x, rfl⟩ := cc_exists_mk c
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact ⟨⟨y, hy⟩, ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hxy)⟩

/-- T3 STEP 1 HEADLINE (ZERO DEGREE-2 HUREWICZ!): Under `I4ArchFree (minusSide n) Y`, there is a
canonical SURJECTION `H₁(frontier Y; ℤ) ↠ H₂(Y, ∂⁻_n Y; ℤ)`! -/
theorem h1_frontier_surj_h2_of_archFree (R : OriginalRealization U) (n : ℕ)
    {Y : Set (W U)} (NY : NeatFrontier U Y) (hK : IsCompact (compactCompl Y))
    [PathConnectedSpace Y] (hInv : InvUpTo 3 n Y) (hAF : I4ArchFree (minusSide n) Y) :
    ∃ Φ : integralSingularHomology 1 (frontier Y) →ₗ[ℤ] integralRelativeHomology 2 (minusBoundary n Y),
      Surjective Φ := by
  let s := minusSide n
  obtain ⟨eH2⟩ := h2_minusBoundary_equiv_h1_frontier_rel_side R n NY hK hInv
  let : LocallyPathConnectedSpace (frontier Y) := frontier_locallyPathConnected NY
  let : LocallyPathConnectedSpace (frontierSide s Y) := frontierSide_lpc NY s
  have : Finite (ConnectedComponents (frontierSide s Y)) :=
    frontierSide_fin NY s (isCompact_frontier_of_compactCompl hK)
  let eFS : frontierSideSub s Y ≃ₜ frontierSide s Y :=
    { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let : LocallyPathConnectedSpace (frontierSideSub s Y) := eFS.symm.isQuotientMap.locallyPathConnectedSpace
  let eCC : ConnectedComponents (frontierSideSub s Y) ≃ ConnectedComponents (frontierSide s Y) :=
    { toFun := ccMap ⟨eFS, eFS.continuous⟩
      invFun := ccMap ⟨eFS.symm, eFS.symm.continuous⟩
      left_inv := fun c => by obtain ⟨x, rfl⟩ := cc_exists_mk c; simp [ccMap_mk]
      right_inv := fun c => by obtain ⟨x, rfl⟩ := cc_exists_mk c; simp [ccMap_mk] }
  have : Finite (ConnectedComponents (frontierSideSub s Y)) := Finite.of_equiv _ eCC.symm
  have hcc_inj : Injective (ccMap (singularSubspaceInclusion (frontierSideSub s Y))) := fun c1 c2 h => by
    have hcomp : ccMap (inclFrontierSide s Y) ∘ eCC =
        ccMap (singularSubspaceInclusion (frontierSideSub s Y)) := by
      funext c; obtain ⟨x, rfl⟩ := cc_exists_mk c; rfl
    exact eCC.injective (hAF (by rw [← Function.comp_apply (f := ccMap _), hcomp, h, ← hcomp]; rfl))
  have h0_inj := h0_injective_of_ccMap_injective _ le_rfl (singularSubspaceInclusion (frontierSideSub s Y)) hcc_inj
  have hsurj : Surjective (integralAbsoluteToRelative 1 (frontierSideSub s Y)) := fun y => by
    have hδ : integralRelativeConnecting 0 (frontierSideSub s Y) y = 0 := by
      apply h0_inj; rw [map_zero]; exact (integralRelative_exact_subspace 0 _ _).mpr ⟨y, rfl⟩
    exact (integralRelative_exact_relative 0 (frontierSideSub s Y) y).mp hδ
  exact ⟨eH2.symm.toLinearMap.comp (integralAbsoluteToRelative 1 (frontierSideSub s Y)),
    eH2.symm.surjective.comp hsurj⟩

/-- On a connected arch-free frontier with basepoint `x₀ ∈ frontierSide (minusSide n) Y`, EVERY class
in `H₂(Y, ∂⁻_n Y; ℤ)` is represented by ONE SINGLE LOOP `γ : Path x₀ x₀` in `frontier Y`
(via degree-1 Hurewicz `hurewiczOne_surjective` ONLY!). -/
theorem exists_loop_rep_h2_of_connected_frontier (R : OriginalRealization U) (n : ℕ)
    {Y : Set (W U)} (NY : NeatFrontier U Y) (hK : IsCompact (compactCompl Y))
    [PathConnectedSpace Y] (hInv : InvUpTo 3 n Y) (hAF : I4ArchFree (minusSide n) Y)
    (hFconn : Subsingleton (ConnectedComponents (frontier Y)))
    (x₀ : frontier Y) :
    ∃ Φ : integralSingularHomology 1 (frontier Y) →ₗ[ℤ] integralRelativeHomology 2 (minusBoundary n Y),
      ∀ α : integralRelativeHomology 2 (minusBoundary n Y),
        ∃ γ : Path x₀ x₀, Φ (integralLoopHomologyClass γ) = α := by
  obtain ⟨Φ, hΦ⟩ := h1_frontier_surj_h2_of_archFree R n NY hK hInv hAF
  let : LocallyPathConnectedSpace (frontier Y) := frontier_locallyPathConnected NY
  have : PathConnectedSpace (frontier Y) :=
    ⟨⟨x₀⟩, fun a b => (connectedComponent_eq_iff_joined a b).mp
      (ConnectedComponents.coe_eq_coe.mp (hFconn.allEq _ _))⟩
  refine ⟨Φ, fun α => ?_⟩
  obtain ⟨z, rfl⟩ := hΦ α
  obtain ⟨g, hg⟩ := hurewiczOne_surjective x₀ (Multiplicative.ofAdd z)
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep g.toPath
  have hz : z = integralLoopHomologyClass γ := by
    have h1 := congrArg Multiplicative.toAdd hg.symm
    rw [show g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) from
      congrArg FundamentalGroup.fromPath hγ.symm, hurewiczOne_apply] at h1
    exact h1
  exact ⟨γ, hz ▸ rfl⟩

end Poincare4D.H1.Handle.I4C