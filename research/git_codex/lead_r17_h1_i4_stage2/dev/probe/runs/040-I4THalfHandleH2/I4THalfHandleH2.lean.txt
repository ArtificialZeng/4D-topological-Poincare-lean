import I4TFiniteDiskSpan
import I4SStage2Reduction

/-!
# Exact `H₂` Invariance Under `.half (minusSide n)` Subtractions (`I4THalfHandleH2`)

Proves UNCONDITIONALLY:
1. `half_subtract_trace_relHomology_subsingleton`: for ANY closed neat tail `X`, ANY `j`, ANY
   subtraction batch `S : Fin j → HandleSiteR2 X N .subtract` whose sites ALL have
   `(S i).placement = .half (minusSide n)` (any `k ∈ {1, 2}`), and ANY `Res` with compact
   `frontier Res.tail`, `H_q(traceMinus n X Res.tail, minusBoundary n X; ℤ) = 0` for ALL `q : ℕ`.
2. `half_subtract_h2_bijective` & `halfSubtractH2Equiv`: the restriction/excision map
   `H₂(X, ∂⁻_n X) ≃ₗ[ℤ] H₂(Res.tail, ∂⁻_n Res.tail)` is a `ℤ`-linear isomorphism!
3. `half_subtract_kills_only_zero`: NO `.half (minusSide n)` subtraction batch (any `j`, any `k`)
   can kill any nonzero class of `H₂(X, ∂⁻_n X)` directly.
4. `h2GenBound_iff_of_half_subtract`: `H2GenBound n r Res.tail ↔ H2GenBound n r X` (zero rank
   inflation during Step 1 of the two-step `.half` 1-handle + `.interior` 2-handle route!).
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

/-- For any subtraction batch of `.half (minusSide n)` handles (any `j`, any `k`), the relative
homology `H_q(traceMinus n X Res.tail, minusBoundary n X)` vanishes in EVERY degree `q : ℕ`. -/
theorem half_subtract_trace_relHomology_subsingleton (n q : ℕ) {X : Set (W U)}
    (N : NeatFrontier U X) {j : ℕ} {S : Fin j → HandleSiteR2 X N .subtract}
    (hhalf : ∀ i, (S i).placement = .half (minusSide n))
    {O : Set (W U)} (Res : HandleResultR2 X N .subtract S O)
    (hfrY : IsCompact (frontier Res.tail)) :
    Subsingleton (integralRelativeHomology q
      (subOfSubset (minusBoundary n X) (traceMinus n X Res.tail))) := by
  let s := minusSide n
  let T : Set (W U) := trace .subtract X Res.tail
  let B : Set (W U) := X ∩ sideSet U s
  let Tr := traceMinus n X Res.tail
  let MB_Tr : Set Tr := subOfSubset (minusBoundary n X) Tr
  obtain ⟨Buf⟩ := exists_frontierCollarBuffer Res.tail Res.neat hfrY
  let V1 : Set Tr := {z | z.val.val ∈ Buf.U_buf}
  have hcov1 : interior V1 ∪ interior MB_Tr = univ := by
    apply eq_univ_of_forall; intro z
    by_cases hzi : z.val.val ∈ interior Res.tail
    · right
      have hsub : {w : Tr | w.val.val ∈ interior Res.tail} ⊆ MB_Tr := fun w hw =>
        Or.inr (w.property.resolve_left fun ht => ht.2 hw)
      exact interior_maximal hsub
        (isOpen_interior.preimage (continuous_subtype_val.comp continuous_subtype_val)) hzi
    · left
      exact interior_maximal Subset.rfl
        (Buf.isOpen_buf.preimage (continuous_subtype_val.comp continuous_subtype_val))
        (Buf.compl_subset_buf (by rw [closure_compl]; exact hzi))
  have hExc1 := integralRelativeHomologyMap_bijective_of_interior_cover V1 MB_Tr hcov1 q
  have hBufX (t : unitInterval) (w : W U) (hw : w ∈ X) : Buf.H (t, w) ∈ X := by
    by_cases hy : w ∈ Res.tail
    · exact Res.nested (Buf.H_preserves_tail t w hy)
    · rw [Buf.H_fix_compl t w (subset_closure hy)]; exact hw
  have hBufTr (t : unitInterval) (z : V1) : Buf.H (t, z.val.val.val) ∈ T ∪ B := by
    rcases z.val.property with ht | ⟨hx, hs⟩
    · left; rw [Buf.H_fix_compl t _ (by rw [closure_compl]; exact ht.2)]; exact ht
    · right; exact ⟨hBufX t _ hx, (Buf.H_strata t _ s).mpr hs⟩
  let HV1 : C(unitInterval × V1, V1) :=
    ⟨fun p => ⟨⟨⟨Buf.H (p.1, p.2.val.val.val), hBufX p.1 _ p.2.val.val.property⟩, hBufTr p.1 p.2⟩,
      Buf.H_preserves_buf p.1 _ p.2.property⟩,
      (((Buf.H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd))))).subtype_mk _).subtype_mk _).subtype_mk _⟩
  let TV1 : Set V1 := {z | z.val.val.val ∈ T}
  let TMB1 : Set V1 := {z | z.val.val.val ∈ T ∧ z.val ∈ MB_Tr}
  obtain ⟨eT1, heT1⟩ := homotopyEquiv_of_global_homotopy (subset_univ TV1) HV1
    (fun z => Subtype.ext (Subtype.ext (Subtype.ext (Buf.H_zero _))))
    (fun t z ht => by change Buf.H (t, _) ∈ T; rw [Buf.H_fix_compl t _ (by rw [closure_compl]; exact ht.2)]; exact ht)
    (fun _ _ _ => trivial)
    (fun z _ => ⟨hBufX 1 _ z.val.val.property, by have hc := Buf.H_one_buf _ z.property; rwa [closure_compl] at hc⟩)
  obtain ⟨eT2, heT2⟩ := homotopyEquiv_of_global_homotopy (show TMB1 ⊆ {z : V1 | z.val ∈ MB_Tr} from fun _ h => h.2) HV1
    (fun z => Subtype.ext (Subtype.ext (Subtype.ext (Buf.H_zero _))))
    (fun t z ⟨ht, hmb⟩ => ⟨by change Buf.H (t, _) ∈ T; rw [Buf.H_fix_compl t _ (by rw [closure_compl]; exact ht.2)]; exact ht,
      by
        rcases hmb with hf | ⟨hx, hs⟩
        · left; change Buf.H (t, _) ∈ frontier X; rw [Buf.H_fix_compl t _ (by rw [closure_compl]; exact ht.2)]; exact hf
        · right; exact ⟨hBufX t _ hx, (Buf.H_strata t _ s).mpr hs⟩⟩)
    (fun t z hmb => by
      rcases hmb with hf | ⟨hx, hs⟩
      · have hni : z.val.val.val ∉ interior Res.tail := fun hi => hf.2 (interior_mono Res.nested hi)
        left; change Buf.H (t, _) ∈ frontier X; rw [Buf.H_fix_compl t _ (by rw [closure_compl]; exact hni)]; exact hf
      · right; exact ⟨hBufX t _ hx, (Buf.H_strata t _ s).mpr hs⟩)
    (fun z hmb => ⟨⟨hBufX 1 _ z.val.val.property, by have hc := Buf.H_one_buf _ z.property; rwa [closure_compl] at hc⟩,
      by
        rcases hmb with hf | ⟨hx, hs⟩
        · have hni : z.val.val.val ∉ interior Res.tail := fun hi => hf.2 (interior_mono Res.nested hi)
          left; change Buf.H (1, _) ∈ frontier X; rw [Buf.H_fix_compl 1 _ (by rw [closure_compl]; exact hni)]; exact hf
        · right; exact ⟨hBufX 1 _ hx, (Buf.H_strata 1 _ s).mpr hs⟩⟩)
  let K : Set (W U) := frontier X ∪ ⋃ i, (S i).disk
  obtain ⟨hKT, Hc, hc0, hcT, hc1, hcfix, hcbot, hctop⟩ := Res.retract_core
  have hcside (t : unitInterval) (z : T) (hs : z.val ∈ sideSet U s) : Hc (t, z) ∈ sideSet U s := by
    cases h : s with | bottom => rw [h] at hs; exact hcbot t z hs | top => rw [h] at hs; exact hctop t z hs
  let HT : C(unitInterval × T, T) := ⟨fun p => ⟨Hc p, hcT p.1 p.2⟩, Hc.continuous.subtype_mk _⟩
  let KT : Set T := {z | z.val ∈ K}
  let MT : Set T := {z | z.val ∈ frontier X ∪ B}
  let KMT : Set T := {z | z.val ∈ K ∧ z.val ∈ frontier X ∪ B}
  obtain ⟨eK1, heK1⟩ := homotopyEquiv_of_global_homotopy (subset_univ KT) HT
    (fun z => Subtype.ext (hc0 z)) (fun t z hk => by change Hc (t, z) ∈ K; rw [hcfix t z hk]; exact hk)
    (fun _ _ _ => trivial) (fun z _ => hc1 z)
  obtain ⟨eK2, heK2⟩ := homotopyEquiv_of_global_homotopy (show KMT ⊆ MT from fun _ h => h.2) HT
    (fun z => Subtype.ext (hc0 z))
    (fun t z ⟨hk, hm⟩ => ⟨by change Hc (t, z) ∈ K; rw [hcfix t z hk]; exact hk,
      by change Hc (t, z) ∈ frontier X ∪ B; rw [hcfix t z hk]; exact hm⟩)
    (fun t z hm => by
      rcases hm with hf | ⟨_, hs⟩
      · left; change Hc (t, z) ∈ frontier X; rw [hcfix t z (Or.inl hf)]; exact hf
      · right; exact ⟨(hcT t z).1, hcside t z hs⟩)
    (fun z hm => ⟨hc1 z, by
      rcases hm with hf | ⟨_, hs⟩
      · left; change Hc (1, z) ∈ frontier X; rw [hcfix 1 z (Or.inl hf)]; exact hf
      · right; exact ⟨(hcT 1 z).1, hcside 1 z hs⟩⟩)
  let fTV1 : C(T, V1) := ⟨fun z => ⟨⟨⟨z.val, z.property.1⟩, Or.inl z.property⟩,
    Buf.compl_subset_buf (by rw [closure_compl]; exact z.property.2)⟩,
    (((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _)⟩
  let eTV : T ≃ₜ TV1 :=
    { toFun := fun z => ⟨fTV1 z, z.property⟩, invFun := fun z => ⟨z.val.val.val.val, z.property⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      continuous_toFun := fTV1.continuous.subtype_mk _,
      continuous_invFun := (continuous_subtype_val.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _ }
  let eTM : MT ≃ₜ TMB1 :=
    { toFun := fun z => ⟨fTV1 z.val, z.val.property, z.property⟩,
      invFun := fun z => ⟨⟨z.val.val.val.val, z.property.1⟩, z.property.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      continuous_toFun := (fTV1.continuous.comp continuous_subtype_val).subtype_mk _,
      continuous_invFun := ((continuous_subtype_val.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _).subtype_mk _ }
  let hmTV1 : MapsTo fTV1 MT {z : V1 | z.val ∈ MB_Tr} := fun _ h => h
  have hTV1_bij : Bijective (integralRelativeHomologyMap q fTV1 hmTV1) :=
    integralRelativeHomologyMap_bijective_of_homotopyEquiv fTV1 hmTV1
      ⟨eTV.toHomotopyEquiv.trans (eT1.trans (Homeomorph.Set.univ V1).toHomotopyEquiv),
        ContinuousMap.ext fun w => by change (eT1.toFun (eTV w)).val = _; rw [heT1]; rfl⟩
      ⟨eTM.toHomotopyEquiv.trans eT2,
        ContinuousMap.ext fun w => by apply Subtype.ext; change (eT2.toFun (eTM w)).val = _; rw [heT2]; rfl⟩ q
  let fKT : C(K, T) := ⟨fun z => ⟨z.val, hKT z.property⟩, continuous_subtype_val.subtype_mk _⟩
  let MK : Set K := {z | z.val ∈ frontier X ∪ B}
  let eKK : K ≃ₜ KT :=
    { toFun := fun z => ⟨fKT z, z.property⟩, invFun := fun z => ⟨z.val.val, z.property⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      continuous_toFun := fKT.continuous.subtype_mk _,
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let eKM : MK ≃ₜ KMT :=
    { toFun := fun z => ⟨fKT z.val, z.val.property, z.property⟩,
      invFun := fun z => ⟨⟨z.val.val, z.property.1⟩, z.property.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      continuous_toFun := (fKT.continuous.comp continuous_subtype_val).subtype_mk _,
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  let hmKT : MapsTo fKT MK MT := fun _ h => h
  have hKT_bij : Bijective (integralRelativeHomologyMap q fKT hmKT) :=
    integralRelativeHomologyMap_bijective_of_homotopyEquiv fKT hmKT
      ⟨eKK.toHomotopyEquiv.trans (eK1.trans (Homeomorph.Set.univ T).toHomotopyEquiv),
        ContinuousMap.ext fun w => by change (eK1.toFun (eKK w)).val = _; rw [heK1]; rfl⟩
      ⟨eKM.toHomotopyEquiv.trans eK2,
        ContinuousMap.ext fun w => by apply Subtype.ext; change (eK2.toFun (eKM w)).val = _; rw [heK2]; rfl⟩ q
  have hMK_univ : MK = univ := eq_univ_of_forall fun z => by
    rcases z.property with hf | hu
    · exact Or.inl hf
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hu
      exact Or.inr (site_half_disk_subset (S i) (hhalf i) hi)
  have hSubK : Subsingleton (integralRelativeHomology q MK) := by
    rw [hMK_univ]
    exact integralRelativeHomology_subsingleton_of_homotopyEquiv _
      ⟨(Homeomorph.Set.univ K).toHomotopyEquiv, rfl⟩ q
  have hSubT : Subsingleton (integralRelativeHomology q MT) :=
    ⟨fun a b => by obtain ⟨x, rfl⟩ := hKT_bij.2 a; obtain ⟨y, rfl⟩ := hKT_bij.2 b; rw [hSubK.allEq x y]⟩
  have hSubV1 : Subsingleton (integralRelativeHomology q {z : V1 | z.val ∈ MB_Tr}) :=
    ⟨fun a b => by obtain ⟨x, rfl⟩ := hTV1_bij.2 a; obtain ⟨y, rfl⟩ := hTV1_bij.2 b; rw [hSubT.allEq x y]⟩
  exact ⟨fun a b => by obtain ⟨x, rfl⟩ := hExc1.2 a; obtain ⟨y, rfl⟩ := hExc1.2 b; rw [hSubV1.allEq x y]⟩

/-- The trace-quotient map `H₂(X, ∂⁻_n X) → H₂(X, traceMinus n X Res.tail)` is BIJECTIVE for
every `.half (minusSide n)` subtraction batch (any `j`, any `k`). -/
theorem half_subtract_trace_bijective (n : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
    {j : ℕ} {S : Fin j → HandleSiteR2 X N .subtract}
    (hhalf : ∀ i, (S i).placement = .half (minusSide n))
    {O : Set (W U)} (Res : HandleResultR2 X N .subtract S O)
    (hfrY : IsCompact (frontier Res.tail)) :
    Bijective (integralRelativeHomologyMap 2 (ContinuousMap.id X)
      (subset_minusBoundary_traceMinus n Res.nested)) := by
  have h2 := half_subtract_trace_relHomology_subsingleton n 2 N hhalf Res hfrY
  have h1 := half_subtract_trace_relHomology_subsingleton n 1 N hhalf Res hfrY
  have hex2 : Function.Exact
      (integralRelativeHomologyMap 2 (singularSubspaceInclusion (traceMinus n X Res.tail))
        (mapsTo_subOfSubset (minusBoundary n X) (traceMinus n X Res.tail)))
      (integralRelativeHomologyMap 2 (ContinuousMap.id X)
        (subset_minusBoundary_traceMinus n Res.nested)) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((integralTripleShortComplex_shortExact (minusBoundary n X) (traceMinus n X Res.tail)
        (subset_minusBoundary_traceMinus n Res.nested)).homology_exact₂ 2)
  have hexR := integralTriple_exact_right (minusBoundary n X) (traceMinus n X Res.tail)
    (subset_minusBoundary_traceMinus n Res.nested) 1
  constructor
  · intro x y hxy
    have h0 : integralRelativeHomologyMap 2 (ContinuousMap.id X)
        (subset_minusBoundary_traceMinus n Res.nested) (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨u, hu⟩ := (hex2 (x - y)).mp h0
    rw [h2.allEq u 0, map_zero] at hu
    exact sub_eq_zero.mp hu.symm
  · intro z
    exact (hexR z).mp (h1.allEq _ 0)

/-- Explicit `ℤ`-linear isomorphism `H₂(X, ∂⁻_n X) ≃ₗ[ℤ] H₂(Res.tail, ∂⁻_n Res.tail)` for
every `.half (minusSide n)` subtraction batch. -/
def halfSubtractH2Equiv (n : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
    {j : ℕ} {S : Fin j → HandleSiteR2 X N .subtract}
    (hhalf : ∀ i, (S i).placement = .half (minusSide n))
    {O : Set (W U)} (Res : HandleResultR2 X N .subtract S O)
    (hfrY : IsCompact (frontier Res.tail)) :
    integralRelativeHomology 2 (minusBoundary n X) ≃ₗ[ℤ]
      integralRelativeHomology 2 (minusBoundary n Res.tail) :=
  (LinearEquiv.ofBijective _ (half_subtract_trace_bijective n N hhalf Res hfrY)).trans
    (LinearEquiv.ofBijective _
      (i4SubtractionExcision_holds n 2 X Res.tail N Res.neat Res.nested hfrY)).symm

/-- NO `.half (minusSide n)` subtraction batch can kill any nonzero class of `H₂(X, ∂⁻_n X)`. -/
theorem half_subtract_kills_only_zero (n : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
    {j : ℕ} {S : Fin j → HandleSiteR2 X N .subtract}
    (hhalf : ∀ i, (S i).placement = .half (minusSide n))
    {O : Set (W U)} (Res : HandleResultR2 X N .subtract S O)
    (hfrY : IsCompact (frontier Res.tail))
    {g : integralRelativeHomology 2 (minusBoundary n X)}
    (hkill : integralRelativeHomologyMap 2 (ContinuousMap.id X)
      (subset_minusBoundary_traceMinus n Res.nested) g = 0) : g = 0 :=
  (half_subtract_trace_bijective n N hhalf Res hfrY).1 (hkill.trans (map_zero _).symm)

/-- Exact rank invariance: every `.half (minusSide n)` subtraction batch preserves `H2GenBound n r`
exactly (zero rank inflation in Step 1 of the two-step route!). -/
theorem h2GenBound_iff_of_half_subtract (n r : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
    {j : ℕ} {S : Fin j → HandleSiteR2 X N .subtract}
    (hhalf : ∀ i, (S i).placement = .half (minusSide n))
    {O : Set (W U)} (Res : HandleResultR2 X N .subtract S O)
    (hfrY : IsCompact (frontier Res.tail)) :
    H2GenBound n r Res.tail ↔ H2GenBound n r X := by
  classical
  let e := halfSubtractH2Equiv n N hhalf Res hfrY
  have transfer : ∀ {A B : Type} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
      (f : A ≃ₗ[ℤ] B),
      (∃ s : Finset A, s.card ≤ r ∧ Submodule.span ℤ (s : Set A) = ⊤) →
      (∃ t : Finset B, t.card ≤ r ∧ Submodule.span ℤ (t : Set B) = ⊤) := by
    intro A B _ _ _ _ f ⟨s, hs, hspan⟩
    refine ⟨s.image f, Finset.card_image_le.trans hs, ?_⟩
    rw [Finset.coe_image]
    change Submodule.span ℤ (f.toLinearMap '' (s : Set A)) = ⊤
    rw [← Submodule.map_span, hspan]
    exact eq_top_iff.mpr fun b _ => ⟨f.symm b, Submodule.mem_top, f.apply_symm_apply b⟩
  exact ⟨transfer e.symm, transfer e⟩

end Poincare4D.H1.Handle.I4T
