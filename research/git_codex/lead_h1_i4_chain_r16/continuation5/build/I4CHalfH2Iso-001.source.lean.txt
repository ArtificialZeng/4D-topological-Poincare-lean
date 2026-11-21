import I4CSingleHalfInv3
import I4CDiskH1
import I4CCompactSideH0

/-!
# `H₂` generator-bound tracking under Stage 1 / Stage 1.5 single 1-handle moves (`I4CHalfH2Iso`)

Proves UNCONDITIONALLY (zero open hypotheses):
1. `single_half_one_h2_iso`: subtracting a single `.half (minusSide n)` `k = 1` handle leaves
   `H₂(X, ∂⁻_n X; ℤ) ≃ₗ[ℤ] H₂(Res.tail, ∂⁻_n Res.tail; ℤ)` ISOMORPHIC, so `H2GenBound n r` is
   preserved with the exact same `r`.
2. `h2GenBound_of_single_interior_one`: subtracting a single `.interior` `k = 1` handle increases
   `H2GenBound` by at most `2` (`H2GenBound n r X → H2GenBound n (r + 2) Res.tail`).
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

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Subtracting a single `.half (minusSide n)` `k = 1` handle leaves `H₂(X, ∂⁻_n X; ℤ)` ISOMORPHIC. -/
theorem single_half_one_h2_iso (n : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
    {S : Fin 1 → HandleSiteR2 X N .subtract}
    (hp : (S 0).placement = .half (minusSide n)) (hk : (S 0).k = 1)
    {O : Set (W U)} (Res : HandleResultR2 X N .subtract S O)
    (hfrY : IsCompact (frontier Res.tail)) :
    Nonempty (integralRelativeHomology 2 (minusBoundary n X) ≃ₗ[ℤ]
      integralRelativeHomology 2 (minusBoundary n Res.tail)) := by
  let s := minusSide n
  let Y := Res.tail
  let T : Set (W U) := trace .subtract X Y
  let P_side : Set (W U) := X ∩ sideSet U s
  let M : Set (W U) := frontier X ∪ P_side
  obtain ⟨B⟩ := exists_frontierCollarBuffer Y Res.neat hfrY
  have hH_X (t : unitInterval) (w : W U) (hw : w ∈ X) : B.H (t, w) ∈ X := by
    by_cases hwY : w ∈ Y
    · exact Res.nested (B.H_preserves_tail t w hwY)
    · rw [B.H_fix_compl t w (subset_closure hwY)]; exact hw
  have hTrace_sub (k : ℕ) : Subsingleton (integralRelativeHomology k (traceMinusSub n X Y)) := by
    let TM : Set X := traceMinus n X Y
    let U1 : Set TM := {z : TM | z.val.val ∈ T ∪ B.U_buf}
    let U2 : Set TM := traceMinusSub n X Y
    have hcov : interior U1 ∪ interior U2 = univ := by
      apply eq_univ_of_forall; intro z
      by_cases hzi : z.val.val ∈ interior Y
      · right
        have hsub_i : {w : TM | w.val.val ∈ interior Y} ⊆ U2 := fun w hwi => by
          rcases w.property with ⟨-, hni⟩ | hp'
          · exact False.elim (hni hwi)
          · exact Or.inr hp'
        exact interior_maximal hsub_i
          (isOpen_interior.preimage (continuous_subtype_val.comp continuous_subtype_val)) hzi
      · left
        have hsub_b : {w : TM | w.val.val ∈ B.U_buf} ⊆ U1 := fun _ hw => Or.inr hw
        exact interior_maximal hsub_b
          (B.isOpen_buf.preimage (continuous_subtype_val.comp continuous_subtype_val))
          (B.compl_subset_buf (by rw [closure_compl]; exact hzi))
    have hexc := integralRelativeHomologyMap_bijective_of_interior_cover U1 U2 hcov k
    have hH_TM (t : unitInterval) (z : U1) : B.H (t, z.val.val.val) ∈ T ∪ P_side := by
      rcases z.val.property with ⟨hx, hni⟩ | ⟨hx, hs⟩
      · left; rw [B.H_fix_compl t z.val.val.val (by rw [closure_compl]; exact hni)]; exact ⟨hx, hni⟩
      · right; exact ⟨hH_X t _ hx, (B.H_strata t _ s).mpr hs⟩
    have hH_U1 (t : unitInterval) (z : U1) : B.H (t, z.val.val.val) ∈ T ∪ B.U_buf := by
      rcases z.property with ⟨hx, hni⟩ | hb
      · left; rw [B.H_fix_compl t _ (by rw [closure_compl]; exact hni)]; exact ⟨hx, hni⟩
      · right; exact B.H_preserves_buf t _ hb
    let TU1 : Set U1 := {z : U1 | z.val.val.val ∈ T}
    let HU1 : C(unitInterval × U1, U1) :=
      ⟨fun p => ⟨⟨⟨B.H (p.1, p.2.val.val.val), hH_X p.1 _ p.2.val.val.property⟩, hH_TM p.1 p.2⟩, hH_U1 p.1 p.2⟩,
        (((B.H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp (continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_snd))))).subtype_mk _).subtype_mk _).subtype_mk _⟩
    have hB_one_T (z : U1) : B.H (1, z.val.val.val) ∈ T := by
      rcases z.property with ⟨hx, hni⟩ | hb
      · rw [B.H_fix_compl 1 _ (by rw [closure_compl]; exact hni)]; exact ⟨hx, hni⟩
      · exact ⟨hH_X 1 _ z.val.val.property, by have hc := B.H_one_buf _ hb; rwa [closure_compl] at hc⟩
    let TMU1 : Set U1 := {z : U1 | z.val.val.val ∈ T ∧ z.val.val.val ∈ M}
    let U2U1 : Set U1 := {z : U1 | z.val ∈ U2}
    obtain ⟨e1, he1⟩ := homotopyEquiv_of_global_homotopy (subset_univ TU1) HU1
      (fun z => Subtype.ext (Subtype.ext (Subtype.ext (B.H_zero _))))
      (fun t z hz => by change B.H (t, _) ∈ T; rw [B.H_fix_compl t _ (by rw [closure_compl]; exact hz.2)]; exact hz)
      (fun _ _ _ => trivial) (fun z _ => hB_one_T z)
    obtain ⟨e2, he2⟩ := homotopyEquiv_of_global_homotopy (show TMU1 ⊆ U2U1 from fun _ hz => hz.2) HU1
      (fun z => Subtype.ext (Subtype.ext (Subtype.ext (B.H_zero _))))
      (fun t z ⟨hzT, hzM⟩ => by
        have hf := B.H_fix_compl t z.val.val.val (by rw [closure_compl]; exact hzT.2)
        exact ⟨by change B.H (t, _) ∈ T; rw [hf]; exact hzT, by change B.H (t, _) ∈ M; rw [hf]; exact hzM⟩)
      (fun t z hzU2 => by
        change B.H (t, _) ∈ M
        rcases hzU2 with hfr | ⟨hx, hs⟩
        · left; rw [B.H_fix_compl t _ (by rw [closure_compl]; exact fun hi => hfr.2 (interior_mono Res.nested hi))]; exact hfr
        · right; exact ⟨hH_X t _ hx, (B.H_strata t _ s).mpr hs⟩)
      (fun z hzU2 => ⟨hB_one_T z, by
        change B.H (1, _) ∈ M
        rcases hzU2 with hfr | ⟨hx, hs⟩
        · left; rw [B.H_fix_compl 1 _ (by rw [closure_compl]; exact fun hi => hfr.2 (interior_mono Res.nested hi))]; exact hfr
        · right; exact ⟨hH_X 1 _ hx, (B.H_strata 1 _ s).mpr hs⟩⟩)
    have hdisk_sub_M : (S 0).disk ⊆ M := by
      have hstr : (S 0).disk ⊆ sideSet U s := by
        have h := (S 0).in_stratum; unfold HandleSiteR2.disk; rw [hp] at h ⊢; exact h
      have hsubX : (S 0).disk ⊆ X := by
        rintro _ ⟨v, hv, rfl⟩
        by_cases ha : v ∈ attachArc (S 0).placement (S 0).k
        · exact (neat_isClosed N).frontier_subset ((S 0).attaching ⟨v, ha, rfl⟩)
        · exact interior_subset ((S 0).side ⟨v, ⟨hv, ha⟩, rfl⟩)
      exact fun w hw => Or.inr ⟨hsubX hw, hstr hw⟩
    obtain ⟨hsubC, Hc, hc0, hcT, hc1, hcfix, hcbot, hctop⟩ := Res.retract_core
    have huS : (⋃ i : Fin 1, (S i).disk) = (S 0).disk := by
      ext w; simp only [mem_iUnion]; exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩
    rw [huS] at hsubC hc1 hcfix
    have hHc_side (t : unitInterval) (w : T) (hs : w.val ∈ sideSet U s) : Hc (t, w) ∈ sideSet U s := by
      cases hs_eq : s
      · rw [hs_eq] at hs; exact hcbot t w hs
      · rw [hs_eq] at hs; exact hctop t w hs
    obtain ⟨eT0, heT0⟩ := homotopyEquiv_of_global_homotopy (subset_univ ({w : T | w.val ∈ M} : Set T))
      ⟨fun p => ⟨Hc p, hcT p.1 p.2⟩, Hc.continuous.subtype_mk _⟩
      (fun w => Subtype.ext (hc0 w))
      (fun t w hwM => by
        rcases hwM with hfr | ⟨_, hs⟩
        · left; change Hc (t, w) ∈ frontier X; rw [hcfix t w (Or.inl hfr)]; exact hfr
        · right; exact ⟨(hcT t w).1, hHc_side t w hs⟩)
      (fun _ _ _ => trivial)
      (fun w _ => (hc1 w).elim Or.inl (fun hd => hdisk_sub_M hd))
    have hT_he : ∃ e : ({w : T | w.val ∈ M} : Set T) ≃ₕ T, e.toFun = singularSubspaceInclusion _ :=
      ⟨eT0.trans (Homeomorph.Set.univ T).toHomotopyEquiv, ContinuousMap.ext fun w => by
        change (eT0.toFun w).val = w.val; rw [heT0]; rfl⟩
    have hSub_T : Subsingleton (integralRelativeHomology k ({w : T | w.val ∈ M} : Set T)) :=
      integralRelativeHomology_subsingleton_of_homotopyEquiv _ hT_he k
    let eTU : T ≃ₜ TU1 :=
      { toFun := fun w => ⟨⟨⟨⟨w.val, w.property.1⟩, Or.inl w.property⟩, Or.inl w.property⟩, w.property⟩
        invFun := fun z => ⟨z.val.val.val.val, z.property⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl
        continuous_toFun := (((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _ }
    let fTU1 : C(T, U1) := (singularSubspaceInclusion TU1).comp ⟨eTU, eTU.continuous⟩
    have hmTU1 : MapsTo fTU1 {w : T | w.val ∈ M} U2U1 := fun _ hw => hw
    let eSubT : ({w : T | w.val ∈ M} : Set T) ≃ₜ TMU1 :=
      { toFun := fun w => ⟨(eTU w.val).val, w.val.property, w.property⟩
        invFun := fun z => ⟨⟨z.val.val.val.val, z.property.1⟩, z.property.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl
        continuous_toFun := ((continuous_subtype_val.comp (eTU.continuous.comp continuous_subtype_val))).subtype_mk _
        continuous_invFun := ((continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _).subtype_mk _ }
    have hbij1 : Bijective (integralRelativeHomologyMap k fTU1 hmTU1) :=
      integralRelativeHomologyMap_bijective_of_homotopyEquiv fTU1 hmTU1
        ⟨eTU.toHomotopyEquiv.trans (e1.trans (Homeomorph.Set.univ U1).toHomotopyEquiv),
          ContinuousMap.ext fun w => by change (e1.toFun (eTU w)).val = _; rw [he1]; rfl⟩
        ⟨eSubT.toHomotopyEquiv.trans e2, ContinuousMap.ext fun w => by
          apply Subtype.ext; change (e2.toFun (eSubT w)).val = _; rw [he2]; rfl⟩ k
    exact (hexc.2.comp hbij1.2).subsingleton
  have h1 := hTrace_sub 1
  have h2 := hTrace_sub 2
  let sc := integralTripleShortComplex_shortExact (minusBoundary n X) (traceMinus n X Y)
    (subset_minusBoundary_traceMinus n Res.nested)
  have hbij_tr : Bijective (integralRelativeHomologyMap 2 (ContinuousMap.id X)
      (subset_minusBoundary_traceMinus n Res.nested)) := by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
      have hex2 : Function.Exact (integralRelativeHomologyMap 2
          (singularSubspaceInclusion (traceMinus n X Y)) (mapsTo_subOfSubset _ _))
          (integralRelativeHomologyMap 2 (ContinuousMap.id X) (subset_minusBoundary_traceMinus n Res.nested)) :=
        (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (sc.homology_exact₂ 2)
      obtain ⟨w, hw⟩ := (hex2 a).mp ha
      have hw0 : w = 0 := h2.allEq w 0
      rw [hw0, map_zero] at hw; exact hw.symm
    · intro y
      exact (integralTriple_exact_right (minusBoundary n X) (traceMinus n X Y)
        (subset_minusBoundary_traceMinus n Res.nested) 1 y).mp (h1.allEq _ 0)
  let e1 := LinearEquiv.ofBijective _ hbij_tr
  let e2 := LinearEquiv.ofBijective _ (i4SubtractionExcision_holds n 2 X Y N Res.neat Res.nested hfrY)
  exact ⟨e1.trans e2.symm⟩

/-- `H2GenBound n r` is preserved with the exact same `r` by any single `.half (minusSide n)` `k = 1` subtraction. -/
theorem h2GenBound_of_single_half_one (n r : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
    {S : Fin 1 → HandleSiteR2 X N .subtract}
    (hp : (S 0).placement = .half (minusSide n)) (hk : (S 0).k = 1)
    {O : Set (W U)} (Res : HandleResultR2 X N .subtract S O)
    (hfrY : IsCompact (frontier Res.tail)) (hB : H2GenBound n r X) :
    H2GenBound n r Res.tail := by
  obtain ⟨e⟩ := single_half_one_h2_iso n N hp hk Res hfrY
  obtain ⟨s, hcard, hspan⟩ := hB
  refine ⟨s.image e, le_trans Finset.card_image_le hcard, ?_⟩
  rw [Finset.coe_image, show (e '' (s : Set _)) = e.toLinearMap '' (s : Set _) from rfl,
    ← Submodule.map_span, hspan, Submodule.map_top, LinearMap.range_eq_top]
  exact e.surjective

/-- Every submodule of `ℤ × ℤ` is generated by at most `2` elements. -/
lemma submodule_int_prod_two_gen (M : Submodule ℤ (ℤ × ℤ)) :
    ∃ s : Finset M, s.card ≤ 2 ∧ Submodule.span ℤ (s : Set M) = ⊤ := by
  let I1 : Ideal ℤ := M.map (LinearMap.fst ℤ ℤ ℤ)
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I1).principal
  have h1 : ∃ x₁ : M, x₁.val.1 = a := by
    have : a ∈ I1 := by rw [ha]; exact Ideal.subset_span (mem_singleton a)
    obtain ⟨v, hv, hvf⟩ := Submodule.mem_map.mp this
    exact ⟨⟨v, hv⟩, hvf⟩
  obtain ⟨x₁, hx₁⟩ := h1
  let K : Submodule ℤ (ℤ × ℤ) := M ⊓ LinearMap.ker (LinearMap.fst ℤ ℤ ℤ)
  let I2 : Ideal ℤ := K.map (LinearMap.snd ℤ ℤ ℤ)
  obtain ⟨b, hb⟩ := (IsPrincipalIdealRing.principal I2).principal
  have h2 : ∃ x₂ : M, x₂.val.1 = 0 ∧ x₂.val.2 = b := by
    have : b ∈ I2 := by rw [hb]; exact Ideal.subset_span (mem_singleton b)
    obtain ⟨v, ⟨hvM, hvK⟩, hvs⟩ := Submodule.mem_map.mp this
    exact ⟨⟨v, hvM⟩, hvK, hvs⟩
  obtain ⟨x₂, hx₂1, hx₂2⟩ := h2
  refine ⟨({x₁, x₂} : Finset M), Finset.card_le_two, top_unique fun y _ => ?_⟩
  have hy1 : y.val.1 ∈ I1 := Submodule.mem_map.mpr ⟨y.val, y.property, rfl⟩
  rw [ha, Ideal.mem_span_singleton] at hy1
  obtain ⟨c, hc⟩ := hy1
  let z : M := y - c • x₁
  have hz1 : z.val.1 = 0 := by change y.val.1 - c * x₁.val.1 = 0; rw [hx₁, hc, mul_comm, sub_self]
  have hz2 : z.val.2 ∈ I2 := Submodule.mem_map.mpr ⟨z.val, ⟨z.property, hz1⟩, rfl⟩
  rw [hb, Ideal.mem_span_singleton] at hz2
  obtain ⟨d, hd⟩ := hz2
  have hy_eq : y = c • x₁ + d • x₂ := by
    apply Subtype.ext; apply Prod.ext
    · change y.val.1 = c * x₁.val.1 + d * x₂.val.1; rw [hx₁, hx₂1, mul_zero, add_zero, hc, mul_comm]
    · change y.val.2 = c * x₁.val.2 + d * x₂.val.2
      have : y.val.2 - c * x₁.val.2 = b * d := hd
      rw [hx₂2]; linarith
  rw [hy_eq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ c (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ d (Submodule.subset_span (by simp)))

/-- Generator-bound extension lemma for exact sequences `M → N → P` over `ℤ`. -/
lemma genBound_of_exact {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (f : M →ₗ[ℤ] N) (g : N →ₗ[ℤ] P) (hex : Exact f g) {r k : ℕ}
    (hM : ∃ s : Finset M, s.card ≤ r ∧ Submodule.span ℤ (s : Set M) = ⊤)
    (hR : ∃ t : Finset (LinearMap.range g), t.card ≤ k ∧ Submodule.span ℤ (t : Set (LinearMap.range g)) = ⊤) :
    ∃ u : Finset N, u.card ≤ r + k ∧ Submodule.span ℤ (u : Set N) = ⊤ := by
  obtain ⟨s, hsc, hss⟩ := hM
  obtain ⟨t, htc, hts⟩ := hR
  let lift (w : LinearMap.range g) : N := w.property.choose
  have hlift (w : LinearMap.range g) : g (lift w) = w.val := w.property.choose_spec
  refine ⟨s.image f ∪ t.image lift, le_trans (Finset.card_union_le _ _)
    (Nat.add_le_add (le_trans Finset.card_image_le hsc) (le_trans Finset.card_image_le htc)),
    top_unique fun x _ => ?_⟩
  have hgx : (⟨g x, ⟨x, rfl⟩⟩ : LinearMap.range g) ∈ Submodule.span ℤ (t : Set (LinearMap.range g)) := by
    rw [hts]; trivial
  have hsub_t : ∃ y ∈ Submodule.span ℤ ((t.image lift : Finset N) : Set N), g y = g x := by
    refine Submodule.span_induction (p := fun w _ => ∃ y ∈ Submodule.span ℤ ((t.image lift : Finset N) : Set N), g y = w.val)
      (fun w hw => ⟨lift w, Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hw)), hlift w⟩)
      ⟨0, Submodule.zero_mem _, map_zero g⟩
      (fun _ _ _ _ ⟨y1, hy1, hg1⟩ ⟨y2, hy2, hg2⟩ => ⟨y1 + y2, Submodule.add_mem _ hy1 hy2, by rw [map_add, hg1, hg2]; rfl⟩)
      (fun c _ _ ⟨y1, hy1, hg1⟩ => ⟨c • y1, Submodule.smul_mem _ c hy1, by rw [map_smul, hg1]; rfl⟩) hgx
  obtain ⟨y, hy, hgy⟩ := hsub_t
  obtain ⟨m, hm⟩ := (hex (x - y)).mp (by rw [map_sub, hgy, sub_self])
  have hm_span : m ∈ Submodule.span ℤ (s : Set M) := by rw [hss]; trivial
  have hfm : f m ∈ Submodule.span ℤ ((s.image f : Finset N) : Set N) := by
    rw [Finset.coe_image, ← Submodule.map_span]; exact Submodule.mem_map_of_mem hm_span
  have hx_eq : x = f m + y := by rw [hm, sub_add_cancel]
  rw [hx_eq]
  exact Submodule.add_mem _ (Submodule.span_mono (by simp) hfm) (Submodule.span_mono (by simp) hy)

end Poincare4D.H1.Handle.I4C