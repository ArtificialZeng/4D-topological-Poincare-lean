import I4TFiniteDiskSpan

/-!
# Universal Single-Batch Kernel Obstruction for `HandleSiteR2` (`I4TBatchKernel`)

Proves UNCONDITIONALLY (`any_batch_kill_mem_nullFrontier`): for ANY closed neat tail `X`,
ANY `j : ℕ`, ANY pairwise-disjoint subtraction batch `S : Fin j → HandleSiteR2 X N .subtract`
(ANY `k`, ANY placement!), ANY `O`, and ANY `Res : HandleResultR2 X N .subtract S O` with
compact `frontier Res.tail`:
  `ker (H₂(X, ∂⁻_n X) → H₂(X, traceMinus n X Res.tail)) ≤ NullFrontierSubmodule n X`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap CategoryTheory
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.H1.Handle.I4T
open Poincare4D.H1 Poincare4D.H1.Handle I4C I4S I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- HEADLINE UNIVERSAL SINGLE-BATCH KERNEL THEOREM: for ANY closed neat tail `X`, ANY `j : ℕ`,
ANY pairwise-disjoint subtraction batch `S : Fin j → HandleSiteR2 X N .subtract` (ANY `k`,
ANY placement!), and ANY `Res : HandleResultR2 X N .subtract S O` with compact `frontier Res.tail`,
every killed class lies in `NullFrontierSubmodule n X`. -/
theorem any_batch_kill_mem_nullFrontier (n : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
    {j : ℕ} {S : Fin j → HandleSiteR2 X N .subtract}
    (hdisj : Pairwise fun i i' => Disjoint (S i).disk (S i').disk)
    {O : Set (W U)} (Res : HandleResultR2 X N .subtract S O)
    (hfrY : IsCompact (frontier Res.tail))
    {g : integralRelativeHomology 2 (minusBoundary n X)}
    (hkill : integralRelativeHomologyMap 2 (ContinuousMap.id X)
      (subset_minusBoundary_traceMinus n Res.nested) g = 0) :
    g ∈ NullFrontierSubmodule n X := by
  let s := minusSide n
  let T : Set (W U) := trace .subtract X Res.tail
  let B : Set (W U) := X ∩ sideSet U s
  let Tr := traceMinus n X Res.tail
  let MB_Tr : Set Tr := subOfSubset (minusBoundary n X) Tr
  have hex_mid : Function.Exact
      (integralRelativeHomologyMap 2 (singularSubspaceInclusion Tr)
        (mapsTo_subOfSubset (minusBoundary n X) Tr))
      (integralRelativeHomologyMap 2 (ContinuousMap.id X)
        (subset_minusBoundary_traceMinus n Res.nested)) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((integralTripleShortComplex_shortExact (minusBoundary n X) Tr
        (subset_minusBoundary_traceMinus n Res.nested)).homology_exact₂ 2)
  obtain ⟨u, hu⟩ := (hex_mid g).mp hkill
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
  have hExc1 := integralRelativeHomologyMap_bijective_of_interior_cover V1 MB_Tr hcov1 2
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
  let t_non : Finset (Fin j) := Finset.univ.filter fun i => (S i).placement ≠ .half s
  have ht_non : ∀ i ∈ t_non, (S i).placement ≠ .half s := fun i hi => (Finset.mem_filter.mp hi).2
  let D_non : Set (W U) := ⋃ i ∈ t_non, (S i).disk
  have hD_cl : IsClosed D_non := t_non.finite_toSet.isClosed_biUnion fun i hi => (site_non_half_disk_props (S i) (ht_non i hi)).2.2.2.1
  have hD_disj : Disjoint D_non B := disjoint_left.mpr fun _ hd hb => by
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.mp hd
    exact (site_non_half_disk_props (S i) (ht_non i hi)).2.2.1.le_bot ⟨hwi, hb⟩
  let A_non : Set (W U) := frontier X ∪ D_non
  let AK : Set K := {z | z.val ∈ A_non}
  let MK : Set K := {z | z.val ∈ frontier X ∪ B}
  have hcovK : interior AK ∪ interior MK = univ := by
    apply eq_univ_of_forall; intro z
    by_cases hzB : z.val ∈ B
    · right
      have hsub : {w : K | w.val ∉ D_non} ⊆ MK := fun w hw => by
        rcases w.property with hf | hu
        · exact Or.inl hf
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hu
          by_cases hp : (S i).placement = .half s
          · exact Or.inr (site_half_disk_subset (S i) hp hi)
          · exact False.elim (hw (mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩, hi⟩))
      exact interior_maximal hsub (hD_cl.isOpen_compl.preimage continuous_subtype_val)
        (fun hd => hD_disj.le_bot ⟨hd, hzB⟩)
    · left
      have hsub : {w : K | w.val ∉ B} ⊆ AK := fun w hw => by
        rcases w.property with hf | hu
        · exact Or.inl hf
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hu
          by_cases hp : (S i).placement = .half s
          · exact False.elim (hw (site_half_disk_subset (S i) hp hi))
          · exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩, hi⟩)
      exact interior_maximal hsub (((neat_isClosed N).inter (isClosed_sideSet_uncond s)).isOpen_compl.preimage
        continuous_subtype_val) hzB
  have hExcK := integralRelativeHomologyMap_bijective_of_interior_cover AK MK hcovK 2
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
  have hTV1_bij : Bijective (integralRelativeHomologyMap 2 fTV1 hmTV1) :=
    integralRelativeHomologyMap_bijective_of_homotopyEquiv fTV1 hmTV1
      ⟨eTV.toHomotopyEquiv.trans (eT1.trans (Homeomorph.Set.univ V1).toHomotopyEquiv),
        ContinuousMap.ext fun w => by change (eT1.toFun (eTV w)).val = _; rw [heT1]; rfl⟩
      ⟨eTM.toHomotopyEquiv.trans eT2,
        ContinuousMap.ext fun w => by apply Subtype.ext; change (eT2.toFun (eTM w)).val = _; rw [heT2]; rfl⟩ 2
  let fKT : C(K, T) := ⟨fun z => ⟨z.val, hKT z.property⟩, continuous_subtype_val.subtype_mk _⟩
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
  have hKT_bij : Bijective (integralRelativeHomologyMap 2 fKT hmKT) :=
    integralRelativeHomologyMap_bijective_of_homotopyEquiv fKT hmKT
      ⟨eKK.toHomotopyEquiv.trans (eK1.trans (Homeomorph.Set.univ T).toHomotopyEquiv),
        ContinuousMap.ext fun w => by change (eK1.toFun (eKK w)).val = _; rw [heK1]; rfl⟩
      ⟨eKM.toHomotopyEquiv.trans eK2,
        ContinuousMap.ext fun w => by apply Subtype.ext; change (eK2.toFun (eKM w)).val = _; rw [heK2]; rfl⟩ 2
  let eAK : A_non ≃ₜ AK :=
    { toFun := fun z => ⟨⟨z.val, z.property.elim Or.inl fun hu => Or.inr (by
        obtain ⟨i, _, hwi⟩ := mem_iUnion₂.mp hu; exact mem_iUnion.mpr ⟨i, hwi⟩)⟩, z.property⟩,
      invFun := fun z => ⟨z.val.val, z.property⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _,
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hFA_eq : ∀ z : A_non, eAK z ∈ ({w : AK | w.val ∈ MK} : Set AK) ↔ z.val ∈ frontier X := fun z =>
    ⟨fun h => h.elim id fun hb => z.property.elim id fun hd => False.elim (hD_disj.le_bot ⟨hd, hb⟩), Or.inl⟩
  let eFA : ({z : A_non | z.val ∈ frontier X} : Set A_non) ≃ₜ ({w : AK | w.val ∈ MK} : Set AK) :=
    { toFun := fun z => ⟨eAK z.val, (hFA_eq z.val).mpr z.property⟩,
      invFun := fun w => ⟨eAK.symm w.val, (hFA_eq (eAK.symm w.val)).mp (by simp [w.property])⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      continuous_toFun := (eAK.continuous.comp continuous_subtype_val).subtype_mk _,
      continuous_invFun := (eAK.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let fAK : C(A_non, AK) := ⟨eAK, eAK.continuous⟩
  let hmAK : MapsTo fAK {z : A_non | z.val ∈ frontier X} {w : AK | w.val ∈ MK} :=
    fun z hz => (hFA_eq z).mpr hz
  have hAK_bij := integralRelativeHomologyMap_bijective_of_homotopyEquiv fAK hmAK
    ⟨eAK.toHomotopyEquiv, ContinuousMap.ext fun _ => rfl⟩
    ⟨eFA.toHomotopyEquiv, ContinuousMap.ext fun _ => rfl⟩ 2
  obtain ⟨u1, hu1⟩ := hExc1.2 u
  obtain ⟨u2, hu2⟩ := hTV1_bij.2 u1
  obtain ⟨u3, hu3⟩ := hKT_bij.2 u2
  obtain ⟨u4, hu4⟩ := hExcK.2 u3
  obtain ⟨v, hv⟩ := hAK_bij.2 u4
  have hmem := finite_disk_union_mem_nullFrontier n N hdisj t_non ht_non v
  have hAX : A_non ⊆ X := union_subset (neat_isClosed N).frontier_subset
    (iUnion₂_subset fun i hi => (site_non_half_disk_props (S i) (ht_non i hi)).2.2.2.2)
  let jAX : C(A_non, X) := ⟨fun z => ⟨z.val, hAX z.property⟩, continuous_subtype_val.subtype_mk _⟩
  let hmA : MapsTo jAX {z : A_non | z.val ∈ frontier X} (minusBoundary n X) := fun _ hz => Or.inl hz
  let hmV1 : MapsTo (singularSubspaceInclusion V1) {z : V1 | z.val ∈ MB_Tr} MB_Tr := fun _ h => h
  let hmAK_K : MapsTo (singularSubspaceInclusion AK) {z : AK | z.val ∈ MK} MK := fun _ h => h
  have hcomp : integralRelativeHomologyMap 2 jAX hmA v = g := by
    have heq : integralRelativeHomologyMap 2 jAX hmA =
        (integralRelativeHomologyMap 2 (singularSubspaceInclusion Tr) (mapsTo_subOfSubset _ _)).comp
        ((integralRelativeHomologyMap 2 (singularSubspaceInclusion V1) hmV1).comp
        ((integralRelativeHomologyMap 2 fTV1 hmTV1).comp
        ((integralRelativeHomologyMap 2 fKT hmKT).comp
        ((integralRelativeHomologyMap 2 (singularSubspaceInclusion AK) hmAK_K).comp
          (integralRelativeHomologyMap 2 fAK hmAK))))) := by
      simp only [← integralRelativeHomologyMap_comp]
      exact integralRelativeHomologyMap_congr 2 _ _ (ContinuousMap.ext fun _ => rfl)
    rw [heq]; simp only [LinearMap.comp_apply]; rw [hv, hu4, hu3, hu2, hu1, hu]
  rwa [hcomp] at hmem

end Poincare4D.H1.Handle.I4T
