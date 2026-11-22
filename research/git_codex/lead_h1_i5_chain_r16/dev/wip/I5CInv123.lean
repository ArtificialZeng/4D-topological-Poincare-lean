import I5CInv123Retract
import I5CPi1Transfer
import H1I2LocalNeat

/-!
# §10 H1 Improvement 5 (`I5C`) — Unconditional Proof of L6 (`InteriorTwoHandleInv123Leaf`)

Proves `interiorTwoHandleInv123Leaf_holds : InteriorTwoHandleInv123Leaf U` with NO open hypotheses:
for both `.attach` and `.subtract` of a single interior 2-handle with compact-closure support,
`Inv1`, `Inv2`, and `Inv3` are preserved.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I5C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport H1I2

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem attach_core_path_to_base {X : Set (W U)} {N : NeatFrontier U X}
    (hX : IsClosed X) (S : HandleSiteR2 X N .attach) (hp : S.placement = .interior) (hk : S.k = 2)
    (y : (X ∪ S.disk : Set (W U))) :
    ∃ x : X, JoinedIn (X ∪ S.disk) y.val x.val := by
  rcases y.property with hx | hD
  · exact ⟨⟨y.val, hx⟩, JoinedIn.refl (Or.inl hx)⟩
  · have hD_sub : S.disk ⊆ X ∪ S.disk := subset_union_right
    have hdom_eq : coreDom S.placement S.k = closedBall 0 1 := by
      rw [hp]; have : ∀ {k : ℕ} (hk' : k = 2), coreDom .interior k = closedBall 0 1 := by
        rintro _ rfl; rfl
      exact this hk
    have hpc : IsPathConnected S.disk := by
      have hcb : IsPathConnected (closedBall (0 : Disk S.k) 1) :=
        (convex_closedBall (0 : Disk S.k) 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩
      rw [HandleSiteR2.disk, hdom_eq]
      exact hcb.image' S.smooth.continuous
    let x₀ : W U := S.core (diskCast hk (circlePoint 0))
    have hx₀_fr : x₀ ∈ frontier X := S.attaching ⟨diskCast hk (circlePoint 0),
      hp ▸ diskCast_mem_sphere hk (circlePoint_mem_sphere 0), rfl⟩
    have hx₀_D : x₀ ∈ S.disk := ⟨diskCast hk (circlePoint 0), by
      rw [hdom_eq]; exact sphere_subset_closedBall (diskCast_mem_sphere hk (circlePoint_mem_sphere 0)), rfl⟩
    exact ⟨⟨x₀, hX.frontier_subset hx₀_fr⟩, (hpc.joinedIn y.val hD x₀ hx₀_D).mono hD_sub⟩

private theorem inv123_attach {n : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
    (hX : IsClosed X) (hInv : InvUpTo 3 n X)
    (S : Fin 1 → HandleSiteR2 X N .attach) (hp : (S 0).placement = .interior) (hk : (S 0).k = 2)
    (O : Set (W U)) (Res : HandleResultR2 X N .attach S O) :
    InvUpTo 3 n Res.tail := by
  let C : Set (W U) := X ∪ ⋃ i : Fin 1, (S i).disk
  have hC_eq : C = X ∪ (S 0).disk := by simp [C]
  have hK_int : (⋃ i : Fin 1, (S i).disk) ⊆ interiorStratum U := by
    rw [iUnion_subset_iff]; intro i; rw [Subsingleton.elim i 0]
    exact hp ▸ (S 0).stratum
  have hK_disj : ∀ s : Side, Disjoint (S 0).disk (sideSet U s) := fun s => by
    rw [disjoint_left]; intro w hw hs
    apply hK_int (mem_iUnion.mpr ⟨0, hw⟩)
    cases s with | bottom => exact Or.inl hs | top => exact Or.inr hs
  let A_disk := coreDiskAttachment hX hX hX.frontier_subset (by simp [coreSide, disjoint_compl_left])
    (S 0) hp hk
  haveI : PathConnectedSpace (sphere (0 : Disk 2) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere (by norm_num) (0 : Disk 2) zero_le_one)
  have hInv1_C : Inv1 C := by
    rw [hC_eq]
    exact inv1_of_closed_reachable_subset hX subset_union_left (hInv.1 (by omega))
      (attach_core_path_to_base hX (S 0) hp hk)
  have hInv2_C : Inv2 C := by
    rw [hC_eq]
    have hside : ∀ s : Side, EndComponents (sideSet U s) (X ∪ (S 0).disk) := fun s => by
      have h2X : EndComponents (sideSet U s) X := by
        cases s with | bottom => exact (hInv.2.1 (by omega)).1 | top => exact (hInv.2.1 (by omega)).2
      let iXC : C(X, (X ∪ (S 0).disk : Set (W U))) :=
        ⟨fun x => ⟨x.val, Or.inl x.property⟩, continuous_subtype_val.subtype_mk _⟩
      refine ⟨?_, ?_⟩
      · intro y
        obtain ⟨x, hxy⟩ := attach_core_path_to_base hX (S 0) hp hk y
        obtain ⟨e, hxe⟩ := h2X.1 x
        refine ⟨⟨iXC e.val, e.property⟩, ?_⟩
        exact (hxe.map iXC.continuous).trans hxy.joined_subtype.symm
      · intro e₁ e₂ hj
        have he₁X : e₁.val.val ∈ X := e₁.val.property.resolve_right
          fun hD => disjoint_left.mp (hK_disj s) hD e₁.property
        have he₂X : e₂.val.val ∈ X := e₂.val.property.resolve_right
          fun hD => disjoint_left.mp (hK_disj s) hD e₂.property
        obtain ⟨γ⟩ := hj
        let a : (Subtype.val ⁻¹' X : Set (X ∪ (S 0).disk : Set (W U))) := ⟨e₁.val, he₁X⟩
        let b : (Subtype.val ⁻¹' X : Set (X ∪ (S 0).disk : Set (W U))) := ⟨e₂.val, he₂X⟩
        obtain ⟨δ, _⟩ := A_disk.path_homotopic_into a b γ
        let toX : C((Subtype.val ⁻¹' X : Set (X ∪ (S 0).disk : Set (W U))), X) :=
          ⟨fun z => ⟨z.val.val, z.property⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
        have hjX : Joined (⟨e₁.val.val, he₁X⟩ : X) ⟨e₂.val.val, he₂X⟩ := ⟨δ.map toX.continuous⟩
        have hsideX := h2X.2 ⟨⟨e₁.val.val, he₁X⟩, e₁.property⟩ ⟨⟨e₂.val.val, he₂X⟩, e₂.property⟩ hjX
        let toSide : C({w : X | w.val ∈ sideSet U s}, {w : (X ∪ (S 0).disk : Set (W U)) | w.val ∈ sideSet U s}) :=
          ⟨fun z => ⟨iXC z.val, z.property⟩, (iXC.continuous.comp continuous_subtype_val).subtype_mk _⟩
        exact hsideX.map toSide.continuous
    exact ⟨hside .bottom, hside .top⟩
  have hInv3_Y : Inv3 Res.tail := by
    have hside : ∀ s : Side, RelativePi1Zero (Res.tail ∩ sideSet U s) Res.tail inter_subset_left := fun s => by
      have h3X : RelativePi1Zero (X ∩ sideSet U s) X inter_subset_left := by
        cases s with | bottom => exact (hInv.2.2.1 (by omega)).1 | top => exact (hInv.2.2.1 (by omega)).2
      have h3C : RelativePi1Zero (X ∩ sideSet U s) (X ∪ ⋃ i : Fin 1, (S i).disk)
          (inter_subset_left.trans subset_union_left) := by
        intro x y γ
        let eC : (X ∪ ⋃ i : Fin 1, (S i).disk : Set (W U)) ≃ₜ (X ∪ (S 0).disk : Set (W U)) :=
          Homeomorph.setCongr hC_eq
        let a : (Subtype.val ⁻¹' X : Set (X ∪ (S 0).disk : Set (W U))) := ⟨eC (inc _ _ _ x), x.property.1⟩
        let b : (Subtype.val ⁻¹' X : Set (X ∪ (S 0).disk : Set (W U))) := ⟨eC (inc _ _ _ y), y.property.1⟩
        obtain ⟨δ₀, hδ₀⟩ := A_disk.path_homotopic_into a b (γ.map eC.continuous)
        let toX : C((Subtype.val ⁻¹' X : Set (X ∪ (S 0).disk : Set (W U))), X) :=
          ⟨fun z => ⟨z.val.val, z.property⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
        obtain ⟨δ, hδ⟩ := h3X x y (δ₀.map toX.continuous)
        refine ⟨δ, ?_⟩
        let iXC : C(X, (X ∪ ⋃ i : Fin 1, (S i).disk : Set (W U))) :=
          ⟨fun z => ⟨z.val, Or.inl z.property⟩, continuous_subtype_val.subtype_mk _⟩
        have hstep1 : γ.Homotopic ((δ₀.map toX.continuous).map iXC.continuous) := by
          have hm := hδ₀.map eC.symm.toContinuousMap
          have h1 : (γ.map eC.continuous).map eC.symm.continuous = γ := by ext t; exact eC.symm_apply_apply (γ t)
          have h2 : (δ₀.map continuous_subtype_val).map eC.symm.continuous =
              (δ₀.map toX.continuous).map iXC.continuous := by ext t; rfl
          have ha : eC.symm (eC (inc _ _ _ x)) = inc _ _ _ x := eC.symm_apply_apply _
          have hb : eC.symm (eC (inc _ _ _ y)) = inc _ _ _ y := eC.symm_apply_apply _
          have hc : (((γ.map eC.continuous).map eC.symm.continuous).cast ha.symm hb.symm).Homotopic
              (((δ₀.map continuous_subtype_val).map eC.symm.continuous).cast ha.symm hb.symm) := by
            have : ∀ {a₁ b₁ a₂ b₂ : (X ∪ ⋃ i : Fin 1, (S i).disk : Set (W U))} {u v : Path a₁ b₁},
                u.Homotopic v → (h₁ : a₂ = a₁) → (h₂ : b₂ = b₁) → (u.cast h₁ h₂).Homotopic (v.cast h₁ h₂) := by
              rintro _ _ _ _ _ _ h rfl rfl; exact h
            exact this hm ha.symm hb.symm
          have hc1 : ((γ.map eC.continuous).map eC.symm.continuous).cast ha.symm hb.symm = γ := by ext t; exact eC.symm_apply_apply (γ t)
          have hc2 : ((δ₀.map continuous_subtype_val).map eC.symm.continuous).cast ha.symm hb.symm =
              (δ₀.map toX.continuous).map iXC.continuous := by ext t; rfl
          rwa [hc1, hc2] at hc
        exact hstep1.trans (hδ.map iXC)
      exact inv3_of_retract_up s hX Res.closed Res.nested hK_int Res.retract_core h3C
    exact ⟨hside .bottom, hside .top⟩
  refine ⟨fun _ => inv1_core_to_tail S O Res hInv1_C,
    fun _ => inv2_core_to_tail S O Res hInv2_C,
    fun _ => hInv3_Y,
    fun h4 => absurd h4 (by omega), fun h5 => absurd h5 (by omega)⟩

private theorem inv123_subtract {n : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
    (hX : IsClosed X) (hInv : InvUpTo 3 n X)
    (S : Fin 1 → HandleSiteR2 X N .subtract) (hp : (S 0).placement = .interior) (hk : (S 0).k = 2)
    (O : Set (W U)) (hOcomp : IsCompact (closure O)) (Res : HandleResultR2 X N .subtract S O) :
    InvUpTo 3 n Res.tail := by
  let Y : Set (W U) := Res.tail
  have hY : IsClosed Y := Res.closed
  have hYX : Y ⊆ X := Res.nested
  let K : Set (W U) := (Res.cocore 0).set
  have hK_eq : (⋃ i : Fin 1, (Res.cocore i).set) = K := by simp [K]
  have hret : StratRetract U (X \ interior Y) (frontier Y ∪ K) := by
    simpa only [hK_eq] using Res.retract_cocore
  have hK_int : K ⊆ interiorStratum U := hp ▸ (Res.cocore 0).stratum
  have hK_disj : ∀ s : Side, Disjoint K (sideSet U s) := fun s => by
    rw [disjoint_left]; intro w hw hs
    apply hK_int hw; cases s with | bottom => exact Or.inl hs | top => exact Or.inr hs
  have hY_disj : Disjoint ((X \ interior Y) \ frontier Y) Y := by
    rw [disjoint_left]; rintro w ⟨⟨_, hni⟩, hnfr⟩ hy
    exact hnfr ⟨subset_closure hy, hni⟩
  let A_coc := cocoreDiskAttachment hY hY.frontier_subset hY_disj (Res.cocore 0) hp hk
  letI : SimplyConnectedSpace (sphere (0 : CD 2) 1) := simplyConnectedSpace_cd2Sphere
  obtain ⟨H, _, hH1, hHfix, hHs⟩ := global_core_retract hY hX hYX hret
  let r : C(X, (Y ∪ K : Set (W U))) := ⟨fun x => ⟨(H (1, x)).val, hH1 x⟩,
    (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hpath_X_to_Y : ∀ (a b : Y), Joined (⟨a.val, hYX a.property⟩ : X) ⟨b.val, hYX b.property⟩ →
      Joined a b := by
    intro a b ⟨γ⟩
    let γC := γ.map r.continuous
    have ha : r ⟨a.val, hYX a.property⟩ = ⟨a.val, Or.inl a.property⟩ :=
      Subtype.ext (congrArg Subtype.val (hHfix 1 _ (Or.inl a.property)))
    have hb : r ⟨b.val, hYX b.property⟩ = ⟨b.val, Or.inl b.property⟩ :=
      Subtype.ext (congrArg Subtype.val (hHfix 1 _ (Or.inl b.property)))
    let a' : (Subtype.val ⁻¹' Y : Set (Y ∪ K : Set (W U))) := ⟨⟨a.val, Or.inl a.property⟩, a.property⟩
    let b' : (Subtype.val ⁻¹' Y : Set (Y ∪ K : Set (W U))) := ⟨⟨b.val, Or.inl b.property⟩, b.property⟩
    obtain ⟨δ, _⟩ := A_coc.path_homotopic_into a' b' (γC.cast ha hb)
    let toY : C((Subtype.val ⁻¹' Y : Set (Y ∪ K : Set (W U))), Y) :=
      ⟨fun z => ⟨z.val.val, z.property⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    exact ⟨δ.map toY.continuous⟩
  have hInv1_Y : Inv1 Y := by
    intro y hy_comp
    haveI : LocallyPathConnectedSpace X := neat_locallyPathConnected N
    have hCy_comp : IsCompact (connectedComponentIn Y y.val) := by
      rw [connectedComponentIn_eq_image y.property]
      exact hy_comp.image continuous_subtype_val
    let x : X := ⟨y.val, hYX y.property⟩
    have hCx_sub : connectedComponentIn X y.val ⊆ connectedComponentIn Y y.val ∪ closure O := by
      intro w hw
      by_cases hwY : w ∈ Y
      · left
        have hwX : w ∈ X := hYX hwY
        rw [connectedComponentIn_eq_image x.property] at hw
        obtain ⟨z, hz, rfl⟩ := hw
        have hjX : Joined x z := (pathComponent_eq_connectedComponent x).symm ▸ hz
        have hjY : Joined y ⟨z.val, hwY⟩ := hpath_X_to_Y y ⟨z.val, hwY⟩ hjX
        rw [connectedComponentIn_eq_image y.property]
        exact ⟨⟨z.val, hwY⟩, pathComponent_subset_component y hjY, rfl⟩
      · right
        have hwX : w ∈ X := connectedComponentIn_subset X y.val hw
        have hwO : w ∈ O := by
          by_contra hno
          exact hwY ((Res.outside w hno).mpr hwX)
        exact subset_closure hwO
    have hCx_closed : IsClosed (connectedComponentIn X y.val) := by
      rw [connectedComponentIn_eq_image x.property]
      exact hX.isClosedMap_subtype_val _ isClosed_connectedComponent
    have hCx_comp : IsCompact (connectedComponentIn X y.val) :=
      (hCy_comp.union hOcomp).of_isClosed_subset hCx_closed hCx_sub
    apply hInv.1 (by omega) x
    rw [connectedComponentIn_eq_image x.property] at hCx_comp
    exact Subtype.isCompact_iff.mpr hCx_comp
  have hInv2_Y : Inv2 Y := by
    have hside : ∀ s : Side, EndComponents (sideSet U s) Y := fun s => by
      have h2X : EndComponents (sideSet U s) X := by
        cases s with | bottom => exact (hInv.2.1 (by omega)).1 | top => exact (hInv.2.1 (by omega)).2
      refine ⟨?_, ?_⟩
      · intro y
        obtain ⟨e, ⟨γ⟩⟩ := h2X.1 ⟨y.val, hYX y.property⟩
        have hreY : (H (1, e.val)).val ∈ Y :=
          (hH1 e.val).resolve_right fun hK => disjoint_left.mp (hK_disj s) hK (hHs s 1 e.val e.property)
        have hreS : (H (1, e.val)).val ∈ sideSet U s := hHs s 1 e.val e.property
        let e' : {w : Y | w.val ∈ sideSet U s} := ⟨⟨(H (1, e.val)).val, hreY⟩, hreS⟩
        have hb : r ⟨y.val, hYX y.property⟩ = ⟨y.val, Or.inl y.property⟩ :=
          Subtype.ext (congrArg Subtype.val (hHfix 1 _ (Or.inl y.property)))
        let a' : (Subtype.val ⁻¹' Y : Set (Y ∪ K : Set (W U))) := ⟨r e.val, hreY⟩
        let b' : (Subtype.val ⁻¹' Y : Set (Y ∪ K : Set (W U))) := ⟨⟨y.val, Or.inl y.property⟩, y.property⟩
        obtain ⟨δ, _⟩ := A_coc.path_homotopic_into a' b' ((γ.map r.continuous).cast rfl hb)
        let toY : C((Subtype.val ⁻¹' Y : Set (Y ∪ K : Set (W U))), Y) :=
          ⟨fun z => ⟨z.val.val, z.property⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
        exact ⟨e', ⟨δ.map toY.continuous⟩⟩
      · intro e₁ e₂ hj
        let iYX : C(Y, X) := ⟨fun w => ⟨w.val, hYX w.property⟩, continuous_subtype_val.subtype_mk _⟩
        have hjX : Joined (⟨iYX e₁.val, e₁.property⟩ : {w : X | w.val ∈ sideSet U s})
            ⟨iYX e₂.val, e₂.property⟩ := h2X.2 _ _ (hj.map iYX.continuous)
        obtain ⟨γ⟩ := hjX
        let rS : C({w : X | w.val ∈ sideSet U s}, {w : Y | w.val ∈ sideSet U s}) :=
          ⟨fun z => ⟨⟨(H (1, z.val)).val,
            (hH1 z.val).resolve_right fun hK => disjoint_left.mp (hK_disj s) hK (hHs s 1 z.val z.property)⟩,
            hHs s 1 z.val z.property⟩,
           ((continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk
             continuous_subtype_val))).subtype_mk _).subtype_mk _⟩
        have h1 : rS ⟨iYX e₁.val, e₁.property⟩ = e₁ :=
          Subtype.ext (Subtype.ext (congrArg Subtype.val (hHfix 1 _ (Or.inl e₁.val.property))))
        have h2 : rS ⟨iYX e₂.val, e₂.property⟩ = e₂ :=
          Subtype.ext (Subtype.ext (congrArg Subtype.val (hHfix 1 _ (Or.inl e₂.val.property))))
        exact ⟨(γ.map rS.continuous).cast h1 h2⟩
    exact ⟨hside .bottom, hside .top⟩
  have hInv3_Y : Inv3 Y := by
    have hside : ∀ s : Side, RelativePi1Zero (Y ∩ sideSet U s) Y inter_subset_left := fun s => by
      have h3X : RelativePi1Zero (X ∩ sideSet U s) X inter_subset_left := by
        cases s with | bottom => exact (hInv.2.2.1 (by omega)).1 | top => exact (hInv.2.2.1 (by omega)).2
      have h3C : RelativePi1Zero (Y ∩ sideSet U s) (Y ∪ K) (inter_subset_left.trans subset_union_left) :=
        inv3_of_retract_down s hY hX hYX hK_int hret h3X
      intro x y γ
      let iYC : C(Y, (Y ∪ K : Set (W U))) := ⟨fun w => ⟨w.val, Or.inl w.property⟩, continuous_subtype_val.subtype_mk _⟩
      obtain ⟨δ, hδC⟩ := h3C x y (γ.map iYC.continuous)
      refine ⟨δ, ?_⟩
      let δY := δ.map (inc (Y ∩ sideSet U s) Y inter_subset_left).continuous
      have hloopC : ((γ.trans δY.symm).map iYC.continuous).Homotopic (Path.refl (iYC (inc _ Y _ x))) := by
        apply Path.Homotopic.Quotient.eq.mp
        have h1 : ⟦γ.map iYC.continuous⟧ = ⟦δY.map iYC.continuous⟧ := Path.Homotopic.Quotient.eq.mpr hδC
        rw [Path.map_trans, Path.map_symm]
        change ⟦γ.map iYC.continuous⟧.trans ⟦δY.map iYC.continuous⟧.symm = ⟦Path.refl _⟧
        rw [h1, Path.Homotopic.Quotient.trans_symm]
      let toSub : C(Y, (Subtype.val ⁻¹' Y : Set (Y ∪ K : Set (W U)))) :=
        ⟨fun w => ⟨iYC w, w.property⟩, iYC.continuous.subtype_mk _⟩
      let fromSub : C((Subtype.val ⁻¹' Y : Set (Y ∪ K : Set (W U))), Y) :=
        ⟨fun z => ⟨z.val.val, z.property⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
      have hinj := (A_coc.pi1_bijective (toSub (inc _ Y _ x))).1
      have hmap_eq : FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (toSub (inc _ Y _ x))
          (CategoryTheory.End.of ⟦(γ.trans δY.symm).map toSub.continuous⟧) =
          FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (toSub (inc _ Y _ x)) 1 := by
        apply CategoryTheory.End.ext
        exact Path.Homotopic.Quotient.eq.mpr hloopC
      have hsub_null : ((γ.trans δY.symm).map toSub.continuous).Homotopic (Path.refl _) :=
        Path.Homotopic.Quotient.eq.mp (congrArg CategoryTheory.End.asHom (hinj hmap_eq))
      have hY_null : (γ.trans δY.symm).Homotopic (Path.refl _) := hsub_null.map fromSub
      apply Path.Homotopic.Quotient.eq.mp
      have hq : ⟦γ⟧.trans ⟦δY⟧.symm = ⟦Path.refl _⟧ := Path.Homotopic.Quotient.eq.mpr hY_null
      have hq' := congrArg (fun p => p.trans ⟦δY⟧) hq
      simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] using hq'
    exact ⟨hside .bottom, hside .top⟩
  refine ⟨fun _ => hInv1_Y, fun _ => hInv2_Y, fun _ => hInv3_Y,
    fun h4 => absurd h4 (by omega), fun h5 => absurd h5 (by omega)⟩

theorem interiorTwoHandleInv123Leaf_holds : InteriorTwoHandleInv123Leaf U := by
  intro mode n X N hX hInv S hp hk O _ hOcomp _ Res
  cases mode with
  | attach => exact inv123_attach hX hInv S hp hk O Res
  | subtract => exact inv123_subtract hX hInv S hp hk O hOcomp Res

end Poincare4D.H1.Handle.I5C
