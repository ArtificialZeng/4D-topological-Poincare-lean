import H1I2R3LocalStrata
import H1I2CoreMap
import H1I2Noncompact
import I3AStatements

/-!
# H1 Improvement 3 — Topological Helpers for L5 (`I3AInv2Helpers`)

Provides:
* `side_tail_locallyPathConnected`: `LocallyPathConnectedSpace (X ∩ sideSet U s)` from `NeatFrontier U X`.
* `joinedIn_of_union_single_cell` & `compact_clopen_of_union_single_cell`: component separation
  when attaching a single compact cell whose intersection with `A` lies in one path component.
* `global_core_map_fix`: `H1I2.global_core_map` exposing pointwise identity on `X`.
* Path-connectedness of `coreDom p 2`, `attachArc p 2`, `cocoreDom p 2`, and `sphere (0 : CD 2) 1`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I3A
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport H1I2
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-! ## Local path connectedness of `X ∩ sideSet U s` without `R` -/

theorem sideSet_locallyPathConnected (s : Side) :
    LocallyPathConnectedSpace (sideSet U s) := by
  cases s with
  | bottom =>
    have : LocallyPathConnectedSpace P := ChartedSpace.locallyPathConnectedSpace Euclidean4 P
    let e : P ≃ₜ sideSet U .bottom := {
      toFun := fun p => ⟨bottom (U : Set P) p, ⟨p, rfl⟩⟩
      invFun := fun w => haPi U w.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, p, hp⟩ => Subtype.ext (by subst hp; rfl)
      continuous_toFun := (bottom (U : Set P)).continuous.subtype_mk _
      continuous_invFun := haPi_smooth.continuous.comp continuous_subtype_val }
    exact e.isQuotientMap.locallyPathConnectedSpace
  | top =>
    have : LocallyPathConnectedSpace U := ChartedSpace.locallyPathConnectedSpace Euclidean4 U
    let e : U ≃ₜ sideSet U .top := {
      toFun := fun u => ⟨top (U : Set P) u, ⟨u, rfl⟩⟩
      invFun := fun w => ⟨haPi U w.val, by
        rcases w.2 with ⟨u, hu⟩; rw [← hu]; exact u.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun ⟨_, u, hu⟩ => Subtype.ext (by subst hu; rfl)
      continuous_toFun := (top (U : Set P)).continuous.subtype_mk _
      continuous_invFun := (haPi_smooth.continuous.comp continuous_subtype_val).subtype_mk
        (fun w => by rcases w.2 with ⟨u, hu⟩; change haPi U w.val ∈ U; rw [← hu]; exact u.2) }
    exact e.isQuotientMap.locallyPathConnectedSpace

theorem side_tail_locallyPathConnected {X : Set (W U)} (N : NeatFrontier U X) (s : Side) :
    LocallyPathConnectedSpace (X ∩ sideSet U s : Set (W U)) := by
  have : LocallyPathConnectedSpace (sideSet U s) := sideSet_locallyPathConnected (U := U) s
  let A : Set (sideSet U s) := {w | w.val ∈ X}
  have hret : HasLocalRetraction A := by
    intro a
    obtain ⟨O, hO, haO, r, hr, hfix, hstr⟩ :=
      neat_hasLocalRetraction_strata N ⟨a.val.val, a.property⟩
    let O' : Set (sideSet U s) := Subtype.val ⁻¹' O
    have hO' : IsOpen O' := hO.preimage continuous_subtype_val
    let r' : O' → A := fun w =>
      ⟨⟨(r ⟨w.val.val, w.property⟩).val, hstr s ⟨w.val.val, w.property⟩ w.val.property⟩,
        (r ⟨w.val.val, w.property⟩).property⟩
    have hr' : Continuous r' :=
      ((continuous_subtype_val.comp (hr.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).subtype_mk _).subtype_mk _
    refine ⟨O', hO', haO, r', hr', ?_⟩
    intro w hwA
    apply Subtype.ext
    exact hfix ⟨w.val.val, w.property⟩ hwA
  have : LocallyPathConnectedSpace A := locallyPathConnected_of_localRetraction hret
  let e : A ≃ₜ (X ∩ sideSet U s : Set (W U)) := {
    toFun := fun x => ⟨x.val.val, x.property, x.val.property⟩
    invFun := fun x => ⟨⟨x.val, x.property.2⟩, x.property.1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.isQuotientMap.locallyPathConnectedSpace

/-! ## Component separation for a single attached cell -/

private theorem path_stays_in_closed_split {U₁ U₂ : Set (W U)}
    (h1 : IsClosed U₁) (h2 : IsClosed U₂) (hdisj : Disjoint U₁ U₂)
    {x y : W U} (γ : Path x y) (hγ : ∀ t, γ t ∈ U₁ ∪ U₂) (hx : x ∈ U₁) : y ∈ U₁ := by
  have hconn : IsConnected (range γ) := isConnected_range γ.continuous
  have hsub : range γ ⊆ U₁ ∪ U₂ := range_subset_iff.mpr hγ
  have h1' : IsClosed (γ ⁻¹' U₁) := h1.preimage γ.continuous
  have h2' : IsClosed (γ ⁻¹' U₂) := h2.preimage γ.continuous
  have huniv : γ ⁻¹' U₁ ∪ γ ⁻¹' U₂ = univ := by
    ext t; simp only [mem_union, mem_preimage, mem_univ, iff_true]; exact hγ t
  have hdisj' : Disjoint (γ ⁻¹' U₁) (γ ⁻¹' U₂) := hdisj.preimage γ
  have hclopen : IsClopen (γ ⁻¹' U₁) := by
    refine ⟨h1', ?_⟩
    have heq : (γ ⁻¹' U₁)ᶜ = γ ⁻¹' U₂ := by
      ext t; simp only [mem_compl_iff]
      constructor
      · intro h; exact (hγ t).resolve_left h
      · intro h h1t; exact Set.disjoint_left.mp hdisj h1t h
    rw [← isClosed_compl_iff, heq]; exact h2'
  have hall : γ ⁻¹' U₁ = univ :=
    hclopen.eq_univ ⟨(0 : unitInterval), by change γ 0 ∈ U₁; rwa [γ.source]⟩
  have h1mem : (1 : unitInterval) ∈ γ ⁻¹' U₁ := hall ▸ mem_univ _
  change γ 1 ∈ U₁ at h1mem
  rwa [γ.target] at h1mem

theorem joinedIn_of_union_single_cell {A D : Set (W U)}
    (hA : IsClosed A) [LocallyPathConnectedSpace A] (hD : IsClosed D)
    (hmeet : ∃ a₀ : A, ∀ w ∈ D ∩ A, JoinedIn A a₀.val w)
    {x y : A} (hxy : JoinedIn (A ∪ D) x.val y.val) : JoinedIn A x.val y.val := by
  let P : Set (W U) := Subtype.val '' pathComponent x
  let Q : Set (W U) := Subtype.val '' (pathComponent x)ᶜ
  have hPcl : IsClosed P := hA.isClosedMap_subtype_val _ (IsClopen.pathComponent x).isClosed
  have hQcl : IsClosed Q := hA.isClosedMap_subtype_val _ (IsClopen.pathComponent x).isOpen.isClosed_compl
  have hPQ : P ∪ Q = A := by
    ext w; constructor
    · rintro (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) <;> exact a.property
    · intro hw
      by_cases h : (⟨w, hw⟩ : A) ∈ pathComponent x
      · exact Or.inl ⟨⟨w, hw⟩, h, rfl⟩
      · exact Or.inr ⟨⟨w, hw⟩, h, rfl⟩
  have hDisjPQ : Disjoint P Q := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact hb ((Subtype.ext hab.symm) ▸ ha)
  have hxP : x.val ∈ P := ⟨x, mem_pathComponent_self x, rfl⟩
  obtain ⟨γ, hγ⟩ := hxy
  obtain ⟨a₀, ha₀⟩ := hmeet
  have hyP : y.val ∈ P := by
    by_cases ha : a₀ ∈ pathComponent x
    · have hDQ : Disjoint D Q := by
        rw [Set.disjoint_left]
        rintro w hwD ⟨b, hbQ, rfl⟩
        have hjb : Joined a₀ b := (joinedIn_iff_joined a₀.2 b.2).mp (ha₀ b.val ⟨hwD, b.2⟩)
        exact hbQ (ha.trans hjb)
      have hU : y.val ∈ P ∪ D :=
        path_stays_in_closed_split (hPcl.union hD) hQcl (Disjoint.union_left hDisjPQ hDQ)
          γ (fun t => by
            rcases hγ t with hA' | hD'
            · have hA'' : γ t ∈ P ∪ Q := by rwa [hPQ]
              rcases hA'' with h | h
              · exact Or.inl (Or.inl h)
              · exact Or.inr h
            · exact Or.inl (Or.inr hD')) (Or.inl hxP)
      rcases hU with h | h
      · exact h
      · exact ⟨y, ha.trans ((joinedIn_iff_joined a₀.2 y.2).mp (ha₀ y.val ⟨h, y.2⟩)), rfl⟩
    · have hDP : Disjoint D P := by
        rw [Set.disjoint_left]
        rintro w hwD ⟨b, hbP, rfl⟩
        have hjb : Joined b a₀ := ((joinedIn_iff_joined a₀.2 b.2).mp (ha₀ b.val ⟨hwD, b.2⟩)).symm
        exact ha (hbP.trans hjb)
      exact path_stays_in_closed_split hPcl (hQcl.union hD) (Disjoint.union_right hDisjPQ hDP.symm)
        γ (fun t => by
          rcases hγ t with hA' | hD'
          · have hA'' : γ t ∈ P ∪ Q := by rwa [hPQ]
            rcases hA'' with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr hD')) hxP
  obtain ⟨z, hz, hzy⟩ := hyP
  have heq : z = y := Subtype.ext hzy
  subst heq
  exact (joinedIn_iff_joined x.2 z.2).mpr hz

theorem compact_clopen_of_union_single_cell {A D : Set (W U)}
    (hA : IsClosed A) [LocallyPathConnectedSpace A] (hD : IsCompact D)
    (hmeet : ∃ a₀ : A, ∀ w ∈ D ∩ A, JoinedIn A a₀.val w)
    (x : A) (hK : IsCompact (connectedComponent x : Set A)) :
    ∃ M : Set (W U), IsCompact M ∧ x.val ∈ M ∧ M ⊆ A ∪ D ∧
      IsClopen (Subtype.val ⁻¹' M : Set (A ∪ D : Set (W U))) := by
  let P : Set (W U) := Subtype.val '' pathComponent x
  let Q : Set (W U) := Subtype.val '' (pathComponent x)ᶜ
  have hPcomp : IsCompact P := by
    have heq : pathComponent x = connectedComponent x := pathComponent_eq_connectedComponent x
    rw [show P = Subtype.val '' (connectedComponent x : Set A) by rw [← heq]]
    exact hK.image continuous_subtype_val
  have hPcl : IsClosed P := hPcomp.isClosed
  have hQcl : IsClosed Q := hA.isClosedMap_subtype_val _ (IsClopen.pathComponent x).isOpen.isClosed_compl
  have hDcl : IsClosed D := hD.isClosed
  have hPQ : P ∪ Q = A := by
    ext w; constructor
    · rintro (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) <;> exact a.property
    · intro hw
      by_cases h : (⟨w, hw⟩ : A) ∈ pathComponent x
      · exact Or.inl ⟨⟨w, hw⟩, h, rfl⟩
      · exact Or.inr ⟨⟨w, hw⟩, h, rfl⟩
  have hDisjPQ : Disjoint P Q := by
    rw [Set.disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩; exact hb ((Subtype.ext hab.symm) ▸ ha)
  have hxP : x.val ∈ P := ⟨x, mem_pathComponent_self x, rfl⟩
  obtain ⟨a₀, ha₀⟩ := hmeet
  by_cases ha : a₀ ∈ pathComponent x
  · have hDQ : Disjoint D Q := by
      rw [Set.disjoint_left]; rintro w hwD ⟨b, hbQ, rfl⟩
      exact hbQ (ha.trans ((joinedIn_iff_joined a₀.2 b.2).mp (ha₀ b.val ⟨hwD, b.2⟩)))
    refine ⟨P ∪ D, hPcomp.union hD, Or.inl hxP,
      union_subset (fun _ ⟨a, _, h⟩ => Or.inl (h ▸ a.2)) subset_union_right, ?_, ?_⟩
    · exact (hPcl.union hDcl).preimage continuous_subtype_val
    · have hcompl : (Subtype.val ⁻¹' (P ∪ D) : Set (A ∪ D : Set (W U)))ᶜ = Subtype.val ⁻¹' Q := by
        ext z; simp only [mem_compl_iff, mem_preimage, mem_union]
        constructor
        · intro h
          rcases z.property with hA' | hD'
          · have hA'' : z.val ∈ P ∪ Q := by rwa [hPQ]
            exact hA''.resolve_left (fun hp => h (Or.inl hp))
          · exact False.elim (h (Or.inr hD'))
        · rintro hQ (hP | hD')
          · exact Set.disjoint_left.mp hDisjPQ hP hQ
          · exact Set.disjoint_left.mp hDQ hD' hQ
      rw [← isClosed_compl_iff, hcompl]; exact hQcl.preimage continuous_subtype_val
  · have hDP : Disjoint D P := by
      rw [Set.disjoint_left]; rintro w hwD ⟨b, hbP, rfl⟩
      exact ha (hbP.trans ((joinedIn_iff_joined a₀.2 b.2).mp (ha₀ b.val ⟨hwD, b.2⟩)).symm)
    refine ⟨P, hPcomp, hxP, fun _ ⟨a, _, h⟩ => Or.inl (h ▸ a.2), ?_, ?_⟩
    · exact hPcl.preimage continuous_subtype_val
    · have hcompl : (Subtype.val ⁻¹' P : Set (A ∪ D : Set (W U)))ᶜ = Subtype.val ⁻¹' (Q ∪ D) := by
        ext z; simp only [mem_compl_iff, mem_preimage, mem_union]
        constructor
        · intro h
          rcases z.property with hA' | hD'
          · have hA'' : z.val ∈ P ∪ Q := by rwa [hPQ]
            exact Or.inl (hA''.resolve_left h)
          · exact Or.inr hD'
        · rintro (hQ | hD') hP
          · exact Set.disjoint_left.mp hDisjPQ hP hQ
          · exact Set.disjoint_left.mp hDP hD' hP
      rw [← isClosed_compl_iff, hcompl]; exact (hQcl.union hDcl).preimage continuous_subtype_val

/-! ## Global retraction map fixing the smaller closed tail -/

theorem global_core_map_fix {X Y D : Set (W U)} (hX : IsClosed X) (hY : IsClosed Y)
    (_hXY : X ⊆ Y) (hret : StratRetract U (Y \ interior X) (frontier X ∪ D)) :
    ∃ f : Y → W U, Continuous f ∧ (∀ y, f y ∈ X ∪ D) ∧
      (∀ y : Y, y.val ∈ X → f y = y.val) ∧
      (∀ (s : Side) (y : Y), y.val ∈ sideSet U s → f y ∈ sideSet U s) := by
  classical
  obtain ⟨_, H, _, hstay, hone, hfix, hbottom, htop⟩ := hret
  let f : Y → W U := fun y => if hx : y.val ∈ X then y.val else
    H (1, ⟨y.val, y.property, fun hi => hx (interior_subset hi)⟩)
  have f_old (y : Y) (hy : y.val ∈ X) : f y = y.val := by simp [f, hy]
  have f_trace (y : Y) (hy : y.val ∈ Y \ interior X) : f y = H (1, ⟨y.val, hy⟩) := by
    dsimp [f]; split_ifs with hx
    · exact (hfix 1 ⟨y.val, hy⟩ (Or.inl ⟨subset_closure hx, hy.2⟩)).symm
    · rfl
  let A : Set Y := Subtype.val ⁻¹' X
  let T : Set Y := Subtype.val ⁻¹' (Y \ interior X)
  have hfa : ContinuousOn f A := continuous_subtype_val.continuousOn.congr fun y hy => f_old y hy
  have hft : ContinuousOn f T := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (H.continuous.comp (continuous_const.prodMk
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).congr
      fun y => (f_trace y.val y.property).symm
  have hf : Continuous f := by
    have hc := hfa.union_of_isClosed hft (hX.preimage continuous_subtype_val)
      ((hY.inter isOpen_interior.isClosed_compl).preimage continuous_subtype_val)
    have hcov : A ∪ T = univ := by
      ext y; simp only [A, T, mem_union, mem_preimage, mem_sdiff, mem_univ, iff_true]
      by_cases hy : y.val ∈ X
      · exact Or.inl hy
      · exact Or.inr ⟨y.2, fun hi => hy (interior_subset hi)⟩
    rw [hcov, continuousOn_univ] at hc
    exact hc
  refine ⟨f, hf, ?_, f_old, ?_⟩
  · intro y; by_cases hy : y.val ∈ X
    · rw [f_old y hy]; exact Or.inl hy
    · have ht : y.val ∈ Y \ interior X := ⟨y.2, fun hi => hy (interior_subset hi)⟩
      rw [f_trace y ht]
      rcases hone ⟨y.val, ht⟩ with hf' | hD'
      · exact Or.inl (hX.frontier_subset hf')
      · exact Or.inr hD'
  · intro s y hs; by_cases hy : y.val ∈ X
    · rw [f_old y hy]; exact hs
    · have ht : y.val ∈ Y \ interior X := ⟨y.2, fun hi => hy (interior_subset hi)⟩
      rw [f_trace y ht]
      cases s with
      | bottom => exact hbottom 1 ⟨y.val, ht⟩ hs
      | top => exact htop 1 ⟨y.val, ht⟩ hs

end Poincare4D.H1.Handle.I3A
