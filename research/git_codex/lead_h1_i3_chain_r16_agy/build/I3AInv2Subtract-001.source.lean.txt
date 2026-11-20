import I3AInv2Preservation

/-!
# H1 Improvement 3 — Unconditional Proof of L5 (`.subtract` case and assembly) (`I3AInv2Subtract`)

Proves `inv2_subtract_twoHandle` via `HandleResultR2.retract_cocore` (3-disk cocores with
connected `S²` boundary and precompact support `closure O`), and combines it with
`inv2_attach_twoHandle` to discharge `TwoHandleInv2PreservationLeaf U` unconditionally.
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

theorem inv2_subtract_twoHandle {n : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
    (hX : IsClosed X) (S : HandleSiteR2 X N .subtract) (h2 : IsI3TwoHandle S)
    (O : Set (W U)) (hOcomp : IsCompact (closure O))
    (Res : HandleResultR2 X N .subtract (fun _ : Fin 1 => S) O)
    (hInv : InvUpTo 2 n X) : InvUpTo 2 n Res.tail := by
  have hInv1 : Inv1 X := hInv.1 (by omega)
  have hInv2 : Inv2 X := hInv.2.1 (by omega)
  let Y := Res.tail
  have hY : IsClosed Y := Res.closed
  have hYX : Y ⊆ X := Res.nested
  let C0 := Res.cocore 0
  let D : Set (W U) := C0.set
  have hk : S.k = 2 := h2.1
  have hp : S.placement = .interior ∨ ∃ s₀, S.placement = .mixed s₀ := h2.2
  have hdom : cocoreDom S.placement S.k = closedBall (0 : CD S.k) 1 := by
    rcases hp with hpi | ⟨s₀, hpm⟩
    · simp [cocoreDom, hpi]
    · simp [cocoreDom, hpm]
  have hD_stratum : ∀ {p : Placement} {g : CD S.k → W U}, CocoreStratum p g →
      (p = .interior → g '' cocoreDom p S.k ⊆ interiorStratum U) ∧
      (∀ s₀, p = .mixed s₀ → g '' cocoreDom p S.k ⊆ sideSet U s₀) := by
    intro p g hcs; cases p with
    | interior => exact ⟨fun _ => hcs, fun _ h => by cases h⟩
    | half _ => exact ⟨fun h => (by cases h), fun _ h => (by cases h)⟩
    | mixed s => exact ⟨fun h => (by cases h), fun s₀ h => (by cases h; exact hcs)⟩
  have hD_int : S.placement = .interior → D ⊆ interiorStratum U := (hD_stratum C0.in_stratum).1
  have hD_mix : ∀ s₀, S.placement = .mixed s₀ → D ⊆ sideSet U s₀ := (hD_stratum C0.in_stratum).2
  have hDcomp : IsCompact D := by
    change IsCompact (C0.map '' cocoreDom S.placement S.k)
    rw [hdom]
    exact (isCompact_closedBall (0 : CD S.k) 1).image C0.continuous
  have hD_pc : IsPathConnected D := by
    change IsPathConnected (C0.map '' cocoreDom S.placement S.k)
    rw [hdom]
    exact ((convex_closedBall (0 : CD S.k) 1).isPathConnected
      ⟨0, mem_closedBall_self zero_le_one⟩).image C0.continuous
  have hsph_pc : IsPathConnected (C0.map '' sphere (0 : CD S.k) 1) :=
    (isPathConnected_sphere_CD hk).image C0.continuous
  have hDY : D ∩ Y = C0.map '' sphere (0 : CD S.k) 1 := by
    ext w; constructor
    · rintro ⟨⟨q, hq, rfl⟩, hwY⟩
      rw [hdom] at hq
      have hq' : q ∈ sphere (0 : CD S.k) 1 ∨ q ∈ ball (0 : CD S.k) 1 := by
        rw [Metric.mem_closedBall] at hq
        rcases eq_or_lt_of_le hq with heq | hlt
        · exact Or.inl (Metric.mem_sphere.mpr heq)
        · exact Or.inr (Metric.mem_ball.mpr hlt)
      rcases hq' with hs | hb
      · exact ⟨q, hs, rfl⟩
      · have hins := C0.inside ⟨q, ⟨hb, hdom.symm ▸ ball_subset_closedBall hb⟩, rfl⟩
        have hnotF : C0.map q ∉ frontier Y := hins.2
        have hnotI : C0.map q ∉ interior Y := hins.1.2
        exact False.elim (hnotF ⟨subset_closure hwY, hnotI⟩)
    · rintro ⟨q, hq, rfl⟩
      have hqd : q ∈ cocoreDom S.placement S.k := hdom.symm ▸ sphere_subset_closedBall hq
      exact ⟨⟨q, hqd, rfl⟩, hY.frontier_subset (C0.boundary ⟨q, ⟨hq, hqd⟩, rfl⟩)⟩
  obtain ⟨a₀, ha₀_sph⟩ := hsph_pc.nonempty
  have ha₀Y : a₀ ∈ Y := (hDY ▸ ha₀_sph).2
  have hUeq : (⋃ i : Fin 1, (Res.cocore i).set) = D := by
    ext w; simp [D, C0, Fin.exists_fin_one]
  have hret_eq : StratRetract U (X \ interior Y) (frontier Y ∪ D) := by
    rw [← hUeq]; exact Res.retract_cocore
  obtain ⟨f, hfcont, hfmem, hffix, hfside⟩ := global_core_map_fix hY hX hYX hret_eq
  have : LocallyPathConnectedSpace Y := neat_locallyPathConnected Res.neat
  have hmeetY : ∃ a : Y, ∀ w ∈ D ∩ Y, JoinedIn Y a.val w :=
    ⟨⟨a₀, ha₀Y⟩, fun w hw =>
      (hsph_pc.joinedIn a₀ ha₀_sph w (hDY ▸ hw)).mono (fun z hz => (hDY ▸ hz).2)⟩
  -- 1. Prove Inv1 Y
  have hInv1Y : Inv1 Y := by
    intro y hKy
    obtain ⟨M, hMcomp, hyM, hMYD, hMclopen⟩ :=
      compact_clopen_of_union_single_cell hY hDcomp hmeetY y hKy
    let fC : X → (Y ∪ D : Set (W U)) := fun x => ⟨f x, hfmem x⟩
    have hfC : Continuous fC := hfcont.subtype_mk _
    let E : Set X := fC ⁻¹' (Subtype.val ⁻¹' M)
    have hEclopen : IsClopen E := hMclopen.preimage hfC
    have hyX : (⟨y.val, hYX y.2⟩ : X) ∈ E := by
      change f ⟨y.val, hYX y.2⟩ ∈ M
      rw [hffix ⟨y.val, hYX y.2⟩ y.2]
      exact hyM
    have hcomp_sub : connectedComponent (⟨y.val, hYX y.2⟩ : X) ⊆ E :=
      isConnected_connectedComponent.isPreconnected.subset_left_of_subset_union
        hEclopen.isOpen hEclopen.isClosed.isOpen_compl disjoint_compl_right
        (fun z _ => em _) ⟨⟨y.val, hYX y.2⟩, mem_connectedComponent, hyX⟩
    have himg_sub : Subtype.val '' (connectedComponent (⟨y.val, hYX y.2⟩ : X) : Set X) ⊆
        M ∪ closure O := by
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxO : x.val ∈ O
      · exact Or.inr (subset_closure hxO)
      · have hxY : x.val ∈ Y := by
          have : x.val ∈ X \ O := ⟨x.2, hxO⟩
          rw [← Res.outside] at this
          exact this.1
        have hxM : f x ∈ M := hcomp_sub hx
        rw [hffix x hxY] at hxM
        exact Or.inl hxM
    have himg_closed : IsClosed (Subtype.val '' (connectedComponent (⟨y.val, hYX y.2⟩ : X) : Set X)) :=
      hX.isClosedMap_subtype_val _ isClosed_connectedComponent
    have himg_comp : IsCompact (Subtype.val '' (connectedComponent (⟨y.val, hYX y.2⟩ : X) : Set X)) :=
      (hMcomp.union hOcomp).of_isClosed_subset himg_closed himg_sub
    exact hInv1 ⟨y.val, hYX y.2⟩ (Subtype.isCompact_iff.mpr himg_comp)
  -- 2. Prove Inv2 Y
  have hEnd (s : Side) : EndComponents (sideSet U s) Y := by
    have hEndX : EndComponents (sideSet U s) X := by cases s <;> [exact hInv2.1; exact hInv2.2]
    have : LocallyPathConnectedSpace (Y ∩ sideSet U s : Set (W U)) :=
      side_tail_locallyPathConnected Res.neat s
    have hYsideClosed : IsClosed (Y ∩ sideSet U s) := by
      refine hY.inter ?_
      cases s with
      | bottom =>
        rw [sideSet, ha_range_bottom]; exact isClosed_eq haHeight_smooth.continuous continuous_const
      | top =>
        rw [sideSet, ha_range_top]; exact isClosed_eq haHeight_smooth.continuous continuous_const
    constructor
    · intro y
      obtain ⟨x, hx⟩ := hEndX.1 ⟨y.val, hYX y.2⟩
      have hfxC : f x.val ∈ Y ∪ D := hfmem x.val
      have hfxS : f x.val ∈ sideSet U s := hfside s x.val x.2
      have hfx_to_Y : ∃ x' : {w : Y | w.val ∈ sideSet U s}, JoinedIn (Y ∪ D) x'.val.val (f x.val) := by
        rcases hfxC with hY' | hD'
        · exact ⟨⟨⟨f x.val, hY'⟩, hfxS⟩, JoinedIn.refl (Or.inl hY')⟩
        · rcases hp with hpi | ⟨s₀, hpm⟩
          · exact False.elim (Set.disjoint_left.mp (interiorStratum_disjoint_side s) (hD_int hpi hD') hfxS)
          · have hss : s₀ = s := by
              by_contra hne
              exact Set.disjoint_left.mp (sideSet_disjoint_of_ne hne) (hD_mix s₀ hpm hD') hfxS
            subst hss
            have ha0S : a₀ ∈ sideSet U s₀ := hD_mix s₀ hpm (hDY ▸ ha₀_sph).1
            refine ⟨⟨⟨a₀, ha₀Y⟩, ha0S⟩, ?_⟩
            exact (hD_pc.joinedIn a₀ (hDY ▸ ha₀_sph).1 (f x.val) hD').mono subset_union_right
      obtain ⟨x', hx'⟩ := hfx_to_Y
      have hfxy : JoinedIn (Y ∪ D) (f x.val) y.val := by
        obtain ⟨γ⟩ := hx
        have h : JoinedIn (Y ∪ D) (f x.val) (f ⟨y.val, hYX y.2⟩) :=
          ⟨γ.map hfcont, fun t => hfmem (γ t)⟩
        simpa only [hffix ⟨y.val, hYX y.2⟩ y.2] using h
      have hjY : JoinedIn Y x'.val.val y.val :=
        joinedIn_of_union_single_cell hY hDcomp.isClosed hmeetY (hx'.trans hfxy)
      exact ⟨x', (joinedIn_iff_joined x'.val.2 y.2).mp hjY⟩
    · intro x y hxy
      have hxyX : Joined (⟨x.val.val, hYX x.val.2⟩ : X) ⟨y.val.val, hYX y.val.2⟩ := by
        obtain ⟨γ⟩ := hxy
        exact ⟨γ.map (continuous_subtype_val.subtype_mk fun z : Y => hYX z.2)⟩
      have hxyXS := hEndX.2 ⟨⟨x.val.val, hYX x.val.2⟩, x.2⟩ ⟨⟨y.val.val, hYX y.val.2⟩, y.2⟩ hxyX
      have hxyCS : JoinedIn ((Y ∩ sideSet U s) ∪ (D ∩ sideSet U s)) x.val.val y.val.val := by
        obtain ⟨γ⟩ := hxyXS
        have hfx : f ⟨x.val.val, hYX x.val.2⟩ = x.val.val := hffix _ x.val.2
        have hfy : f ⟨y.val.val, hYX y.val.2⟩ = y.val.val := hffix _ y.val.2
        refine ⟨(γ.map (hfcont.comp continuous_subtype_val)).cast hfx.symm hfy.symm, fun t => ?_⟩
        have hm := hfmem (γ t).val
        have hs := hfside s (γ t).val (γ t).2
        rcases hm with hY' | hD'
        · exact Or.inl ⟨hY', hs⟩
        · exact Or.inr ⟨hD', hs⟩
      have hDsideClosed : IsClosed (D ∩ sideSet U s) := by
        refine hDcomp.isClosed.inter ?_
        cases s with
        | bottom => rw [sideSet, ha_range_bottom]; exact isClosed_eq haHeight_smooth.continuous continuous_const
        | top => rw [sideSet, ha_range_top]; exact isClosed_eq haHeight_smooth.continuous continuous_const
      have hmeetS : ∃ a : (Y ∩ sideSet U s : Set (W U)),
          ∀ w ∈ (D ∩ sideSet U s) ∩ (Y ∩ sideSet U s), JoinedIn (Y ∩ sideSet U s) a.val w := by
        by_cases hne : ((D ∩ sideSet U s) ∩ (Y ∩ sideSet U s)).Nonempty
        · rcases hp with hpi | ⟨s₀, hpm⟩
          · obtain ⟨w, ⟨hwD, hwS⟩, _⟩ := hne
            exact False.elim (Set.disjoint_left.mp (interiorStratum_disjoint_side s) (hD_int hpi hwD) hwS)
          · obtain ⟨w, ⟨hwD, hwS⟩, _⟩ := hne
            have hss : s₀ = s := by
              by_contra hne'; exact Set.disjoint_left.mp (sideSet_disjoint_of_ne hne') (hD_mix s₀ hpm hwD) hwS
            subst hss
            have ha0S : a₀ ∈ Y ∩ sideSet U s₀ := ⟨ha₀Y, hD_mix s₀ hpm (hDY ▸ ha₀_sph).1⟩
            refine ⟨⟨a₀, ha0S⟩, fun z hz => ?_⟩
            have hzs : z ∈ C0.map '' sphere (0 : CD S.k) 1 := hDY ▸ ⟨hz.1.1, hz.2.1⟩
            exact (hsph_pc.joinedIn a₀ ha₀_sph z hzs).mono
              (fun u hu => ⟨(hDY ▸ hu).2, hD_mix s₀ hpm (hDY ▸ hu).1⟩)
        · refine ⟨⟨x.val.val, x.val.2, x.2⟩, fun w hw => False.elim (hne ⟨w, hw⟩)⟩
      have hxyYS := joinedIn_of_union_single_cell hYsideClosed hDsideClosed hmeetS
        (x := ⟨x.val.val, x.val.2, x.2⟩) (y := ⟨y.val.val, y.val.2, y.2⟩) hxyCS
      obtain ⟨γ, hγ⟩ := hxyYS
      exact ⟨⟨⟨fun t => ⟨⟨γ t, (hγ t).1⟩, (hγ t).2⟩,
        (γ.continuous.subtype_mk _).subtype_mk _⟩,
        Subtype.ext (Subtype.ext γ.source), Subtype.ext (Subtype.ext γ.target)⟩⟩
  rw [invUpTo_two_iff]
  exact ⟨hInv1Y, hEnd .bottom, hEnd .top⟩

/-- Unconditional proof of Leaf L5 (`TwoHandleInv2PreservationLeaf U`). -/
theorem twoHandleInv2PreservationLeaf_holds : TwoHandleInv2PreservationLeaf U := by
  intro n X N hX mode S h2 O _hO hOcomp Res hInv
  cases mode with
  | attach => exact inv2_attach_twoHandle hX S h2 O Res hInv
  | subtract => exact inv2_subtract_twoHandle hX S h2 O hOcomp Res hInv

end Poincare4D.H1.Handle.I3A
