import I3CHalfCocore
import I3AInv2Subtract

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport H1I2
open I3A (global_core_map_fix compact_clopen_of_union_single_cell joinedIn_of_union_single_cell
  side_tail_locallyPathConnected)
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

private theorem cocore_set_cast {k : ℕ} {p p' : Placement} {Y T O : Set (W U)}
    (h : p = p') (C : CocoreR2 Y T O p k) : ((h ▸ C) : CocoreR2 Y T O p' k).set = C.set := by
  subst p'
  rfl

/-- The half-site subtraction case uses the curved hemisphere for the whole
tail and its equator for paths in the touched physical side. -/
theorem half_subtract_preserves_invUpTo_two {n : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 X N .subtract)
    (s₀ : Side) (hp : S.placement = .half s₀)
    (O : Set (W U)) (hOcomp : IsCompact (closure O))
    (Res : HandleResultR2 X N .subtract (fun _ : Fin 1 => S) O)
    (hInv : InvUpTo 2 n X) : InvUpTo 2 n Res.tail := by
  have hX := neat_isClosed N
  have hInv1 : Inv1 X := hInv.1 (by omega)
  have hInv2 : Inv2 X := hInv.2.1 (by omega)
  let Y := Res.tail
  have hY : IsClosed Y := Res.closed
  have hYX : Y ⊆ X := Res.nested
  let C : CocoreR2 Y (trace .subtract X Y) O (.half s₀) S.k := hp ▸ Res.cocore 0
  let D : Set (W U) := C.set
  let K := sphere (0 : CD S.k) 1 ∩ cocoreDom (.half s₀) S.k
  let F := K ∩ {q : CD S.k | q.2 = 0}
  have hDcomp : IsCompact D := by
    change IsCompact (C.map '' cocoreDom (.half s₀) S.k)
    exact ((isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const continuous_snd)).image C.continuous
  have hD_pc : IsPathConnected D :=
    ((halfCocoreDom_convex (s := s₀)).isPathConnected ⟨0,halfCocoreDom_zero⟩).image C.continuous
  have hsph_pc : IsPathConnected (C.map '' K) :=
    (halfCocoreDom_boundary_pathConnected (s := s₀)).image C.continuous
  have hrim_pc : IsPathConnected (C.map '' F) :=
    (halfCocoreDom_rim_pathConnected (s := s₀) S.le_two).image C.continuous
  have hDY : D ∩ Y = C.map '' K := by
    ext w
    constructor
    · rintro ⟨⟨q,hq,rfl⟩,hwY⟩
      rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hq.1) with h | h
      · exact ⟨q,⟨mem_sphere_zero_iff_norm.mpr h,hq⟩,rfl⟩
      · have hi := C.inside ⟨q,⟨mem_ball_zero_iff.mpr h,hq⟩,rfl⟩
        exact False.elim (hi.2 ⟨subset_closure hwY,hi.1.2⟩)
    · rintro ⟨q,hq,rfl⟩
      exact ⟨⟨q,hq.2,rfl⟩,hY.frontier_subset (C.boundary ⟨q,hq,rfl⟩)⟩
  have rim_in_side {y : W U} (hy : y ∈ C.map '' F) : y ∈ sideSet U s₀ := by
    obtain ⟨q,hq,rfl⟩ := hy
    exact C.in_stratum.1 ⟨q,⟨hq.1.2,hq.2⟩,rfl⟩
  have side_of_mem_cocore {y : W U} {s : Side} (hy : y ∈ D) (hs : y ∈ sideSet U s) :
      s₀ = s := by
    obtain ⟨q,hq,rfl⟩ := hy
    exact (halfCocore_side_read C hq hs).1
  obtain ⟨a₀, ha₀_rim⟩ := hrim_pc.nonempty
  have ha₀_sph : a₀ ∈ C.map '' K := image_mono inter_subset_left ha₀_rim
  have ha₀Y : a₀ ∈ Y := (hDY ▸ ha₀_sph).2
  have ha₀S : a₀ ∈ sideSet U s₀ := rim_in_side ha₀_rim
  have hUeq : (⋃ i : Fin 1, (Res.cocore i).set) = D := by
    rw [show (⋃ i : Fin 1, (Res.cocore i).set) = (Res.cocore 0).set by
      ext w; simp [Fin.exists_fin_one]]
    exact (cocore_set_cast hp (Res.cocore 0)).symm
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
        · have hss := side_of_mem_cocore hD' hfxS
          subst s
          exact ⟨⟨⟨a₀,ha₀Y⟩,ha₀S⟩,
            (hD_pc.joinedIn a₀ (hDY ▸ ha₀_sph).1 (f x.val) hD').mono subset_union_right⟩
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
        · obtain ⟨w,hw⟩ := hne
          have hss := side_of_mem_cocore hw.1.1 hw.1.2
          subst s
          refine ⟨⟨a₀,ha₀Y,ha₀S⟩,fun z hz => ?_⟩
          have hzSph : z ∈ C.map '' K := hDY ▸ ⟨hz.1.1,hz.2.1⟩
          have hzRim : z ∈ C.map '' F := by
            obtain ⟨q,hq,rfl⟩ := hzSph
            exact ⟨q,⟨hq,(halfCocore_side_read C hq.2 hz.1.2).2⟩,rfl⟩
          exact (hrim_pc.joinedIn a₀ ha₀_rim z hzRim).mono
            (fun u hu => ⟨(hDY ▸ (image_mono inter_subset_left hu : u ∈ C.map '' K)).2,
              rim_in_side hu⟩)
        · refine ⟨⟨x.val.val, x.val.2, x.2⟩, fun w hw => False.elim (hne ⟨w, hw⟩)⟩
      have hxyYS := joinedIn_of_union_single_cell hYsideClosed hDsideClosed hmeetS
        (x := ⟨x.val.val, x.val.2, x.2⟩) (y := ⟨y.val.val, y.val.2, y.2⟩) hxyCS
      obtain ⟨γ, hγ⟩ := hxyYS
      exact ⟨⟨⟨fun t => ⟨⟨γ t, (hγ t).1⟩, (hγ t).2⟩,
        (γ.continuous.subtype_mk _).subtype_mk _⟩,
        Subtype.ext (Subtype.ext γ.source), Subtype.ext (Subtype.ext γ.target)⟩⟩
  rw [invUpTo_two_iff]
  exact ⟨hInv1Y, hEnd .bottom, hEnd .top⟩

theorem half_two_subtract_preserves_invUpTo_two {n : ℕ} {X : Set (W U)}
    {N : NeatFrontier U X} (S : HandleSiteR2 X N .subtract) (_hk : S.k = 2)
    (s : Side) (hp : S.placement = .half s) (O : Set (W U))
    (hOcomp : IsCompact (closure O))
    (Res : HandleResultR2 X N .subtract (fun _ : Fin 1 => S) O)
    (hInv : InvUpTo 2 n X) : InvUpTo 2 n Res.tail :=
  half_subtract_preserves_invUpTo_two S s hp O hOcomp Res hInv

end Poincare4D.H1.Handle.I3C
