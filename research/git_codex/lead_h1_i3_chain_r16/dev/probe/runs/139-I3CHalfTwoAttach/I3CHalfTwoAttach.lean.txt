import I3CPaired
import I3AInv2Preservation

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport H1I2
open I3A (joinedIn_of_union_single_cell sideSet_disjoint_of_ne)
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- A half attachment preserves the first two invariants if the old attaching
points lie in one old path component. This also applies to an index-one site
whose two feet already lie in that component. -/
theorem half_attach_preserves_invUpTo_two_of_same_component {n : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 X N .attach)
    (s₀ : Side) (hp : S.placement = .half s₀)
    (hAttach : ∃ a : X, a.val ∈ S.disk ∧ ∀ w ∈ S.disk ∩ X, JoinedIn X a.val w)
    (O : Set (W U)) (Res : HandleResultR2 X N .attach (fun _ : Fin 1 => S) O)
    (hInv : InvUpTo 2 n X) : InvUpTo 2 n Res.tail := by
  have hInv1 : Inv1 X := hInv.1 (by omega)
  have hInv2 : Inv2 X := hInv.2.1 (by omega)
  have hX := neat_isClosed N
  have hUeq : (⋃ _ : Fin 1, S.disk) = S.disk := iUnion_const S.disk
  have hCeq : X ∪ ⋃ _ : Fin 1, S.disk = X ∪ S.disk := by rw [hUeq]
  apply invUpTo_two_core_to_tail n (fun _ : Fin 1 => S) O Res
  rw [hCeq, invUpTo_two_iff]
  have hdisk_pc : IsPathConnected S.disk :=
    (show IsPathConnected (coreDom S.placement S.k) from by
      simp only [hp,coreDom]
      exact (convex_closedBall _ _).isPathConnected ⟨0,by simp⟩).image S.smooth.continuous
  have hSideS : S.disk ⊆ sideSet U s₀ := by
    have hs := S.in_stratum
    rw [hp] at hs
    intro w hw
    exact hs (by simpa only [HandleSiteR2.disk,hp] using hw)
  obtain ⟨a₀, ha₀D, hSame⟩ := hAttach
  have hreachX (y : (X ∪ S.disk : Set (W U))) : ∃ z : X, JoinedIn (X ∪ S.disk) y.val z.val := by
    rcases y.2 with hyX | hyD
    · exact ⟨⟨y.val, hyX⟩, JoinedIn.refl (Or.inl hyX)⟩
    · exact ⟨a₀, (hdisk_pc.joinedIn y.val hyD a₀.val ha₀D).mono subset_union_right⟩
  have hInv1C : Inv1 (X ∪ S.disk) := inv1_of_closed_reachable_subset hX subset_union_left hInv1 hreachX
  have : LocallyPathConnectedSpace X := neat_locallyPathConnected N
  have hDcomp : IsCompact S.disk := hUeq ▸ compact_coresR2 (fun _ : Fin 1 => S)
  have hEnd (s : Side) : EndComponents (sideSet U s) (X ∪ S.disk) := by
    have hEndX : EndComponents (sideSet U s) X := by cases s <;> [exact hInv2.1; exact hInv2.2]
    constructor
    · intro y
      obtain ⟨z, hz⟩ := hreachX y
      obtain ⟨x, hx⟩ := hEndX.1 z
      refine ⟨⟨⟨x.val.val, Or.inl x.val.2⟩, x.2⟩, ?_⟩
      exact (((joinedIn_iff_joined x.val.2 z.2).mpr hx).mono subset_union_left).trans hz.symm |>.joined_subtype
    · intro x y hxy
      have htoX (w : {z : (X ∪ S.disk : Set (W U)) | z.val ∈ sideSet U s}) :
          ∃ w' : {z : X | z.val ∈ sideSet U s}, JoinedIn ((X ∪ S.disk) ∩ sideSet U s) w.val.val w'.val.val := by
        rcases w.val.2 with hwX | hwD
        · exact ⟨⟨⟨w.val.val, hwX⟩, w.2⟩, JoinedIn.refl ⟨Or.inl hwX, w.2⟩⟩
        · have hss : s₀ = s := by
            by_contra hn
            exact Set.disjoint_left.mp (sideSet_disjoint_of_ne hn) (hSideS hwD) w.property
          subst s
          let a : {z : X | z.val ∈ sideSet U s₀} :=
            ⟨a₀,hSideS ha₀D⟩
          exact ⟨a,(hdisk_pc.joinedIn _ hwD _ ha₀D).mono
            (fun _ h => ⟨Or.inr h,hSideS h⟩)⟩
      obtain ⟨x', hx'⟩ := htoX x
      obtain ⟨y', hy'⟩ := htoX y
      have hxyC : JoinedIn (X ∪ S.disk) x'.val.val y'.val.val :=
        (hx'.mono inter_subset_left).symm.trans
          (((joinedIn_iff_joined x.val.2 y.val.2).mpr hxy).trans (hy'.mono inter_subset_left))
      have hxyX : JoinedIn X x'.val.val y'.val.val :=
        joinedIn_of_union_single_cell hX hDcomp.isClosed
          ⟨a₀,hSame⟩ hxyC
      have hxyS : JoinedIn (X ∩ sideSet U s) x'.val.val y'.val.val := by
        have hj := hEndX.2 x' y' ((joinedIn_iff_joined x'.val.2 y'.val.2).mp hxyX)
        obtain ⟨γ⟩ := hj
        exact ⟨γ.map (continuous_subtype_val.comp continuous_subtype_val),
          fun t => ⟨(γ t).val.2, (γ t).2⟩⟩
      have hfull : JoinedIn ((X ∪ S.disk) ∩ sideSet U s) x.val.val y.val.val :=
        hx'.trans ((hxyS.mono (inter_subset_inter_left _ subset_union_left)).trans hy'.symm)
      obtain ⟨γ, hγ⟩ := hfull
      exact ⟨⟨⟨fun t => ⟨⟨γ t, (hγ t).1⟩, (hγ t).2⟩,
        (γ.continuous.subtype_mk _).subtype_mk _⟩,
        Subtype.ext (Subtype.ext γ.source), Subtype.ext (Subtype.ext γ.target)⟩⟩
  exact ⟨hInv1C, hEnd .bottom, hEnd .top⟩

theorem half_two_attach_preserves_invUpTo_two {n : ℕ} {X : Set (W U)}
    {N : NeatFrontier U X} (S : HandleSiteR2 X N .attach) (hk : S.k = 2)
    (s₀ : Side) (hp : S.placement = .half s₀)
    (O : Set (W U)) (Res : HandleResultR2 X N .attach (fun _ : Fin 1 => S) O)
    (hInv : InvUpTo 2 n X) : InvUpTo 2 n Res.tail := by
  have hX := neat_isClosed N
  have hatt_pc : IsPathConnected (S.core '' attachArc S.placement S.k) :=
    (show IsPathConnected (attachArc S.placement S.k) from by
      simp only [hp,attachArc]
      apply isPathConnected_sphere _ _ zero_le_one
      rw [← Module.finrank_eq_rank]
      simpa using (show 1 < S.k by omega)).image S.smooth.continuous
  have hmeetX : S.disk ∩ X = S.core '' attachArc S.placement S.k := by
    ext w; constructor
    · rintro ⟨⟨x, hx, rfl⟩, hwX⟩
      by_contra hna
      have hna' : x ∉ attachArc S.placement S.k := fun h => hna ⟨x, h, rfl⟩
      exact S.side ⟨x, ⟨hx, hna'⟩, rfl⟩ hwX
    · rintro ⟨x, hx, rfl⟩
      have hxd : x ∈ coreDom S.placement S.k := by
        cases hpl : S.placement <;> simp only [coreDom, attachArc, hpl] at hx ⊢
        · exact sphere_subset_closedBall hx
        · exact sphere_subset_closedBall hx
        · exact ⟨sphere_subset_closedBall hx.1, hx.2⟩
      exact ⟨⟨x, hxd, rfl⟩, hX.frontier_subset (S.attaching ⟨x, hx, rfl⟩)⟩
  obtain ⟨a₀, ha₀_att⟩ := hatt_pc.nonempty
  have ha₀X : a₀ ∈ X := (hmeetX ▸ ha₀_att).2
  apply half_attach_preserves_invUpTo_two_of_same_component S s₀ hp _ O Res hInv
  exact ⟨⟨a₀,ha₀X⟩,(hmeetX ▸ ha₀_att).1,fun w hw =>
    (hatt_pc.joinedIn a₀ ha₀_att w (hmeetX ▸ hw)).mono
      (fun _ h => (hmeetX ▸ h).2)⟩

end Poincare4D.H1.Handle.I3C
