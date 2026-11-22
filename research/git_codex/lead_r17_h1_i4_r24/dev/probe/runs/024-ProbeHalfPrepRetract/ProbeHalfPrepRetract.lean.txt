import I4UInteriorDiskPush
import I4UPairedSquareClass

/-!
# Soup-Can Retraction of Core-Supported Disks to Frontier-Only Disks (`I4UHalfPrepRetract`)

Proves UNCONDITIONALLY (zero open hypotheses, standard axioms only):
1. `traceMinus_connecting_injective`: `integralRelativeConnecting 1 (traceMinus n X Y)` is
   injective for every closed neat compact-complement tail `X` and `Y ⊆ X`.
2. `half_retract_disk_to_interior_frontier`: given ANY single `.half (minusSide n)` `k = 1`
   subtracted handle `(S, O)` with `closure O ⊆ B₂`, and ANY continuous 2-disk `f₀ : C(UnitDisk, X)`
   staying inside `B₂` whose boundary `f₀(S¹)` lies in `frontier X ∪ (S 0).disk`, for EVERY
   `Res : HandleResultR2 X N .subtract S O` (with compact `compactCompl Res.tail`), retracting `f₀`
   off the subtracted 1-handle via `Res.retract_cocore` + `half_cocore_strong_retract` and pushing
   into `interiorStratum U` via `frontier_disk_push_into_interiorStratum` produces a FRONTIER-ONLY
   2-disk `f' : C(UnitDisk, Res.tail)` staying inside `B₂ ∩ interiorStratum U` whose class in
   `H₂(Res.tail, ∂⁻_n Res.tail; ℤ)` equals `halfSubtractH2Equiv n N hhalf Res hfrY (f₀_* c)`!
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical unitInterval

namespace Poincare4D.H1.Handle.I4U
open Poincare4D.H1 Poincare4D.H1.Handle I4C I4S I4T I5X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The connecting map `H₂(X, traceMinus n X Y) → H₁(traceMinus n X Y)` is injective on every
closed neat compact-complement tail `X`. -/
theorem traceMinus_connecting_injective (R : OriginalRealization U) (n : ℕ)
    {X Y : Set (W U)} (N : NeatFrontier U X) (hK : IsCompact (compactCompl X)) (hYX : Y ⊆ X) :
    Injective (integralRelativeConnecting 1 (traceMinus n X Y)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  obtain ⟨a, ha⟩ := (integralRelative_exact_relative 1 (traceMinus n X Y) u).mp hu
  have ha0 : integralAbsoluteToRelative 2 (minusBoundary n X) a = 0 :=
    minusBoundary_connecting_injective R n N hK (by
      rw [map_zero]
      exact (integralRelative_exact_relative 1 (minusBoundary n X) _).mpr ⟨a, rfl⟩)
  have hnat := LinearMap.congr_fun
    (integralAbsoluteToRelative_natural 2 (ContinuousMap.id X) (subset_minusBoundary_traceMinus n hYX)) a
  simp only [LinearMap.comp_apply, integralSingularHomologyMap_id, LinearMap.id_apply] at hnat
  rw [← ha]; change integralAbsoluteToRelative 2 (traceMinus n X Y) a = 0
  rw [hnat, ha0, map_zero]

/-- **T4b HEADLINE**: retracting a `B₂`-confined disk `f₀` whose boundary lies in
`frontier X ∪ (S 0).disk` across ANY single `.half (minusSide n)` 1-handle produces, for EVERY
`Res`, a frontier-only 2-disk `f'` in `B₂ ∩ interiorStratum U` representing
`halfSubtractH2Equiv ... (f₀_* c)`! -/
theorem half_retract_disk_to_interior_frontier (R : OriginalRealization U) (n : ℕ)
    {X B₂ : Set (W U)} (N : NeatFrontier U X) (hK : IsCompact (compactCompl X))
    (hB₂ : IsOpen B₂) (hfrX : frontier X ⊆ B₂)
    {S : Fin 1 → HandleSiteR2 X N .subtract}
    (hhalf : ∀ i, (S i).placement = .half (minusSide n)) (hk : (S 0).k = 1)
    {O : Set (W U)} (hO_cl : closure O ⊆ B₂)
    (Res : HandleResultR2 X N .subtract S O) (hKY : IsCompact (compactCompl Res.tail))
    (f₀ : C(UnitDisk, X)) (hf₀B : ∀ z, (f₀ z).val ∈ B₂)
    (hf₀bdry : ∀ z : UnitDisk, z.val ∈ sphere (0 : Disk 2) 1 → (f₀ z).val ∈ frontier X ∪ (S 0).disk)
    (c : integralRelativeHomology 2 unitDiskBoundary) :
    have hf₀M : MapsTo f₀ unitDiskBoundary (minusBoundary n X) := fun z hz => by
      rcases hf₀bdry z hz with hfr | hdisk
      · exact Or.inl hfr
      · have hstr : (S 0).disk ⊆ sideSet U (minusSide n) := by
          have h := (S 0).in_stratum; unfold HandleSiteR2.disk; rw [hhalf 0] at h ⊢; exact h
        exact Or.inr ⟨(f₀ z).property, hstr hdisk⟩
    ∃ (f' : C(UnitDisk, Res.tail))
      (hfF' : ∀ z : UnitDisk, z.val ∈ sphere (0 : Disk 2) 1 → (f' z).val ∈ frontier Res.tail),
      (∀ z, (f' z).val ∈ B₂ ∩ interiorStratum U) ∧
      integralRelativeHomologyMap 2 f'
          (show MapsTo f' unitDiskBoundary (minusBoundary n Res.tail) from fun z hz => Or.inl (hfF' z hz)) c =
        halfSubtractH2Equiv n N hhalf Res (isCompact_frontier_of_compactCompl hKY)
          (integralRelativeHomologyMap 2 f₀ hf₀M c) := by
  intro hf₀M
  let s := minusSide n
  let T := trace .subtract X Res.tail
  have hT_sub : T ⊆ B₂ := trace_subset_of_closure_subset N hfrX hO_cl Res
  have hfrY_sub : frontier Res.tail ⊆ B₂ := fun w hw =>
    hT_sub ⟨Res.nested (Res.closed.frontier_subset hw), hw.2⟩
  have huC : (⋃ i : Fin 1, (Res.cocore i).set) = (Res.cocore 0).set := by
    ext z; simp only [mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩
  obtain ⟨_, Hc, hc0, hTc, hc1, hcfix, _, _⟩ := Res.retract_cocore
  rw [huC] at hc1 hcfix
  obtain ⟨fc, hfc, hinj, hset, hbF, hdY, _, _⟩ :=
    cocore_half1_data Res.closed (hhalf 0) hk (Res.cocore 0)
  let D : Set (Disk 3 × ℝ) := closedBall 0 1 ∩ {q | 0 ≤ q.2}
  let Dset : Set (W U) := fc '' D
  have hD_eq_coc : Dset = (Res.cocore 0).set := hset.symm
  have hD_sub_B₂ : Dset ⊆ B₂ := fun w hw => by
    have hw' : w ∈ (Res.cocore 0).set := hD_eq_coc ▸ hw
    exact hO_cl (subset_closure ((Res.cocore 0).in_support hw'))
  have hD_sub_T : Dset ⊆ T := fun w hw =>
    Res.retract_cocore.1 (Or.inr (mem_iUnion.mpr ⟨0, hD_eq_coc ▸ hw⟩))
  have hDcomp : IsCompact Dset :=
    ((isCompact_closedBall (0 : Disk 3 × ℝ) 1).inter_right (isClosed_le continuous_const continuous_snd)).image hfc
  obtain ⟨Hsc, hHsc0, hHsc1, hHscfix⟩ :=
    half_cocore_strong_retract isClosed_frontier fc hfc hinj hbF
      (hdY.trans fun _ hw hf' => hw (Res.closed.frontier_subset hf'))
  -- Retraction homotopies `H1` (`X ∩ B₂ → CB`) and `H2` (`CB → Res.tail ∩ B₂`)
  let XB := (X ∩ B₂ : Set (W U))
  let CB : Set (W U) := (Res.tail ∪ Dset) ∩ B₂
  let H1_raw (p : unitInterval × XB) : W U :=
    if hw : p.2.val ∈ T then Hc (p.1, ⟨p.2.val, hw⟩) else p.2.val
  have hH1_Y (t : unitInterval) (w : XB) (hy : w.val ∈ Res.tail) : H1_raw (t, w) = w.val := by
    dsimp only [H1_raw]; split_ifs with ht
    · exact hcfix t ⟨w.val, ht⟩ (Or.inl (Res.closed.frontier_eq.symm ▸ ⟨hy, ht.2⟩))
    · rfl
  have hH1_cont : Continuous H1_raw := by
    let E1 : Set (unitInterval × XB) := {p | p.2.val ∈ T}
    let E2 : Set (unitInterval × XB) := {p | p.2.val ∈ Res.tail}
    refine continuousOn_univ.mp ((eq_univ_of_forall fun p =>
      if hy : p.2.val ∈ Res.tail then Or.inr hy
      else Or.inl ⟨p.2.property.1, fun hi => hy (interior_subset hi)⟩ : E1 ∪ E2 = univ) ▸
      ContinuousOn.union_of_isClosed ?_ ((continuous_subtype_val.comp continuous_snd).continuousOn.congr
        fun p hp => hH1_Y p.1 p.2 hp)
        (((neat_isClosed N).sdiff isOpen_interior).preimage (continuous_subtype_val.comp continuous_snd))
        (Res.closed.preimage (continuous_subtype_val.comp continuous_snd)))
    rw [continuousOn_iff_continuous_domRestrict]
    exact (Hc.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))).congr fun p => by
        change Hc (p.val.1, ⟨p.val.2.val, p.property⟩) = H1_raw p.val
        dsimp only [H1_raw]; rw [dite_eq_left (show p.val.2.val ∈ T from p.property)]
  have hH1_end (w : XB) : H1_raw (1, w) ∈ CB := by
    dsimp only [H1_raw]; split_ifs with ht
    · refine ⟨?_, hT_sub (hTc 1 ⟨w.val, ht⟩)⟩
      rcases hc1 ⟨w.val, ht⟩ with hfr | hcoc
      · exact Or.inl (Res.closed.frontier_subset hfr)
      · exact Or.inr (hD_eq_coc.symm ▸ hcoc)
    · exact ⟨Or.inl (by by_contra hn; exact ht ⟨w.property.1, fun hi => hn (interior_subset hi)⟩), w.property.2⟩
  let H2_raw (p : unitInterval × CB) : W U :=
    if hD : p.2.val ∈ Dset then (Hsc (p.1, ⟨p.2.val, Or.inr hD⟩)).val else p.2.val
  have hH2_Y (t : unitInterval) (w : CB) (hy : w.val ∈ Res.tail) : H2_raw (t, w) = w.val := by
    dsimp only [H2_raw]; split_ifs with hD
    · have hfr : w.val ∈ frontier Res.tail := by
        obtain ⟨q, hq, hfq⟩ := hD
        rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hq.1) with h1 | hlt
        · exact hfq ▸ hbF ⟨q, ⟨mem_sphere_zero_iff_norm.mpr h1, hq⟩, rfl⟩
        · exact False.elim (hdY ⟨q, ⟨mem_ball_zero_iff.mpr hlt, hq⟩, hfq⟩ hy)
      exact congrArg (fun z : (frontier Res.tail ∪ Dset : Set (W U)) => z.val)
        (hHscfix t ⟨w.val, Or.inr hD⟩ hfr)
    · rfl
  have hH2_end (w : CB) : H2_raw (1, w) ∈ Res.tail ∩ B₂ := by
    dsimp only [H2_raw]; split_ifs with hD
    · exact ⟨Res.closed.frontier_subset (hHsc1 _), hfrY_sub (hHsc1 _)⟩
    · exact ⟨w.property.1.resolve_right hD, w.property.2⟩
  have hH2_cont : Continuous H2_raw := by
    let S1 : Set (unitInterval × CB) := {p | p.2.val ∈ Dset}
    let S2 : Set (unitInterval × CB) := {p | p.2.val ∈ Res.tail}
    refine continuousOn_univ.mp ((eq_univ_of_forall fun p => p.2.property.1.symm : S1 ∪ S2 = univ) ▸
      ContinuousOn.union_of_isClosed ?_ ((continuous_subtype_val.comp continuous_snd).continuousOn.congr
        fun p hp => hH2_Y p.1 p.2 hp)
        (hDcomp.isClosed.preimage (continuous_subtype_val.comp continuous_snd))
        (Res.closed.preimage (continuous_subtype_val.comp continuous_snd)))
    rw [continuousOn_iff_continuous_domRestrict]
    have harg : Continuous (fun p : S1 => (⟨p.val.2.val, Or.inr p.property⟩ :
        (frontier Res.tail ∪ fc '' (closedBall 0 1 ∩ {q | 0 ≤ q.2}) : Set (W U)))) :=
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    exact (continuous_subtype_val.comp (Hsc.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk harg))).congr fun p => by
      change (Hsc (p.val.1, ⟨p.val.2.val, Or.inr p.property⟩)).val = H2_raw p.val
      dsimp only [H2_raw]; rw [dite_eq_left (show p.val.2.val ∈ Dset from p.property)]
  -- Retracted disk `f₁ : C(UnitDisk, Res.tail)` in `B₂` with boundary in `frontier Res.tail`
  let rC_disk (z : UnitDisk) : CB := ⟨H1_raw (1, ⟨(f₀ z).val, (f₀ z).property, hf₀B z⟩), hH1_end _⟩
  have hrC_cont : Continuous rC_disk :=
    (hH1_cont.comp (continuous_const.prodMk ((continuous_subtype_val.comp f₀.continuous).subtype_mk _))).subtype_mk _
  let f₁ : C(UnitDisk, Res.tail) :=
    ⟨fun z => ⟨H2_raw (1, rC_disk z), (hH2_end (rC_disk z)).1⟩,
      (hH2_cont.comp (continuous_const.prodMk hrC_cont)).subtype_mk _⟩
  have hf₁B (z : UnitDisk) : (f₁ z).val ∈ B₂ := (hH2_end (rC_disk z)).2
  have hf₀_bdry_T (z : UnitDisk) (hz : z.val ∈ sphere (0 : Disk 2) 1) : (f₀ z).val ∈ T := by
    have hsub := Res.retract_core.1
    rcases hf₀bdry z hz with hfr | hdisk
    · exact hsub (Or.inl hfr)
    · exact hsub (Or.inr (mem_iUnion.mpr ⟨0, hdisk⟩))
  have hrC_bdry_FD (z : UnitDisk) (hz : z.val ∈ sphere (0 : Disk 2) 1) :
      (rC_disk z).val ∈ frontier Res.tail ∪ Dset := by
    change H1_raw (1, ⟨(f₀ z).val, (f₀ z).property, hf₀B z⟩) ∈ _
    dsimp only [H1_raw]; rw [dite_eq_left (hf₀_bdry_T z hz)]
    rcases hc1 ⟨(f₀ z).val, hf₀_bdry_T z hz⟩ with hfr | hcoc
    · exact Or.inl hfr
    · exact Or.inr (hD_eq_coc.symm ▸ hcoc)
  have hf₁F : ∀ z : UnitDisk, z.val ∈ sphere (0 : Disk 2) 1 → (f₁ z).val ∈ frontier Res.tail := by
    intro z hz
    change H2_raw (1, rC_disk z) ∈ frontier Res.tail
    dsimp only [H2_raw]; split_ifs with hD
    · exact hHsc1 _
    · exact (hrC_bdry_FD z hz).resolve_right hD
  -- Show `f₁_* c = halfSubtractH2Equiv ... (f₀_* c)` via boundary homotopy in `traceMinus`!
  let Tr := traceMinus n X Res.tail
  let jYX : C(Res.tail, X) := ⟨fun w => ⟨w.val, Res.nested w.property⟩, continuous_subtype_val.subtype_mk _⟩
  have hjYX_maps : MapsTo jYX (minusBoundary n Res.tail) Tr := fun w hw => by
    rcases hw with hfr | ⟨_, hs⟩
    · exact Or.inl ⟨Res.nested (Res.closed.frontier_subset hfr), hfr.2⟩
    · exact Or.inr ⟨Res.nested w.property, hs⟩
  have hf₁M : MapsTo f₁ unitDiskBoundary (minusBoundary n Res.tail) := fun z hz => Or.inl (hf₁F z hz)
  have hf₀Tr : MapsTo f₀ unitDiskBoundary Tr := fun z hz => Or.inl (hf₀_bdry_T z hz)
  have hjf₁Tr : MapsTo (jYX.comp f₁) unitDiskBoundary Tr := fun z hz => hjYX_maps (hf₁M hz)
  let rC_S1 : C(unitDiskBoundary, Tr) :=
    ⟨fun z => ⟨⟨(rC_disk z.val).val, (hrC_bdry_FD z.val z.property).elim
        (fun hfr => Res.nested (Res.closed.frontier_subset hfr)) (fun hD => (hD_sub_T hD).1)⟩,
      Or.inl ((hrC_bdry_FD z.val z.property).elim
        (fun hfr => ⟨Res.nested (Res.closed.frontier_subset hfr), hfr.2⟩) (fun hD => hD_sub_T hD))⟩,
      ((continuous_subtype_val.comp (hrC_cont.comp continuous_subtype_val)).subtype_mk _).subtype_mk _⟩
  have hhomA : (singularPairRestriction f₀ hf₀Tr).Homotopic rC_S1 :=
    ⟨{ toFun := fun p => ⟨⟨Hc (p.1, ⟨(f₀ p.2.val).val, hf₀_bdry_T p.2.val p.2.property⟩),
           (hTc p.1 _).1⟩, Or.inl (hTc p.1 _)⟩
       continuous_toFun := ((Hc.continuous.comp (continuous_fst.prodMk
         ((continuous_subtype_val.comp (f₀.continuous.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _))).subtype_mk _).subtype_mk _
       map_zero_left := fun z => Subtype.ext (Subtype.ext (hc0 _))
       map_one_left := fun z => Subtype.ext (Subtype.ext (by
         change Hc (1, ⟨(f₀ z.val).val, hf₀_bdry_T z.val z.property⟩) =
           H1_raw (1, ⟨(f₀ z.val).val, (f₀ z.val).property, hf₀B z.val⟩)
         dsimp only [H1_raw]; rw [dite_eq_left (hf₀_bdry_T z.val z.property)])) }⟩
  have hhomB : rC_S1.Homotopic (singularPairRestriction (jYX.comp f₁) hjf₁Tr) :=
    ⟨{ toFun := fun p =>
         ⟨⟨(Hsc (p.1, ⟨(rC_disk p.2.val).val, hrC_bdry_FD p.2.val p.2.property⟩)).val,
           (Hsc _).property.elim (fun hfr => Res.nested (Res.closed.frontier_subset hfr))
             (fun hD => (hD_sub_T hD).1)⟩,
          Or.inl ((Hsc _).property.elim (fun hfr => ⟨Res.nested (Res.closed.frontier_subset hfr), hfr.2⟩)
            (fun hD => hD_sub_T hD))⟩
       continuous_toFun := ((continuous_subtype_val.comp (Hsc.continuous.comp (continuous_fst.prodMk
         ((continuous_subtype_val.comp (hrC_cont.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _)))).subtype_mk _).subtype_mk _
       map_zero_left := fun z => Subtype.ext (Subtype.ext (by
         change (Hsc (0, ⟨(rC_disk z.val).val, hrC_bdry_FD z.val z.property⟩)).val = (rC_disk z.val).val
         exact congrArg Subtype.val (hHsc0 _)))
       map_one_left := fun z => Subtype.ext (Subtype.ext (by
         change (Hsc (1, ⟨(rC_disk z.val).val, hrC_bdry_FD z.val z.property⟩)).val = H2_raw (1, rC_disk z.val)
         dsimp only [H2_raw]; split_ifs with hD
         · rfl
         · exact congrArg Subtype.val (hHscfix 1 _ ((hrC_bdry_FD z.val z.property).resolve_right hD)))) }⟩
  have hTr_eq : integralRelativeHomologyMap 2 (jYX.comp f₁) hjf₁Tr c =
      integralRelativeHomologyMap 2 f₀ hf₀Tr c := by
    apply traceMinus_connecting_injective R n N hK Res.nested
    have h1 := LinearMap.congr_fun (integralRelativeConnecting_natural 1 (jYX.comp f₁) hjf₁Tr) c
    have h2 := LinearMap.congr_fun (integralRelativeConnecting_natural 1 f₀ hf₀Tr) c
    simp only [LinearMap.comp_apply] at h1 h2
    rw [← h1, ← h2, integralSingularHomologyMap_homotopic 1 (hhomA.trans hhomB)]
  have hfrY : IsCompact (frontier Res.tail) := isCompact_frontier_of_compactCompl hKY
  have hExc := i4SubtractionExcision_holds n 2 X Res.tail N Res.neat Res.nested hfrY
  let eExc := LinearEquiv.ofBijective _ hExc
  let eTr := LinearEquiv.ofBijective _ (half_subtract_trace_bijective n N hhalf Res hfrY)
  have hf₁_eq : integralRelativeHomologyMap 2 f₁ hf₁M c =
      halfSubtractH2Equiv n N hhalf Res hfrY (integralRelativeHomologyMap 2 f₀ hf₀M c) := by
    apply eExc.injective
    have hdef : halfSubtractH2Equiv n N hhalf Res hfrY (integralRelativeHomologyMap 2 f₀ hf₀M c) =
        eExc.symm (eTr (integralRelativeHomologyMap 2 f₀ hf₀M c)) := rfl
    rw [hdef, eExc.apply_symm_apply]
    change (integralRelativeHomologyMap 2 jYX hjYX_maps) (integralRelativeHomologyMap 2 f₁ hf₁M c) =
      (integralRelativeHomologyMap 2 (ContinuousMap.id X) (subset_minusBoundary_traceMinus n Res.nested))
        (integralRelativeHomologyMap 2 f₀ hf₀M c)
    rw [← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp,
      ← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp]
    have hL : integralRelativeHomologyMap 2 (jYX.comp f₁) (hjYX_maps.comp hf₁M) =
        integralRelativeHomologyMap 2 (jYX.comp f₁) hjf₁Tr :=
      integralRelativeHomologyMap_congr 2 _ _ rfl
    have hR : integralRelativeHomologyMap 2 ((ContinuousMap.id X).comp f₀)
          ((subset_minusBoundary_traceMinus n Res.nested).comp hf₀M) =
        integralRelativeHomologyMap 2 f₀ hf₀Tr :=
      integralRelativeHomologyMap_congr 2 _ _ (ContinuousMap.ext fun _ => rfl)
    rw [hL, hR]; exact hTr_eq
  -- Push `f₁` into `B₂ ∩ interiorStratum U`
  obtain ⟨f', hfF', hf'BI, hf'eq⟩ :=
    frontier_disk_push_into_interiorStratum R n Res.neat hKY hB₂ f₁ hf₁B hf₁F c
  exact ⟨f', hfF', hf'BI, hf'eq.trans hf₁_eq⟩

end Poincare4D.H1.Handle.I4U
