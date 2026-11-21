import I4CStatementsR23
import I4CSingleCocore

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.H1.Handle.I4S
open Poincare4D.H1 Poincare4D.H1.Handle I4C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

private theorem closed_attachment_reflects_components
    {Z : Type} [TopologicalSpace Z] {F D : Set Z} [LocallyPathConnectedSpace F]
    (hF : IsClosed F) (hD : IsClosed D)
    (hMeet : IsPreconnected {x : F | x.val ∈ D})
    (x y : F) (h : Joined (⟨x.val,Or.inl x.property⟩ : (F ∪ D : Set Z))
      ⟨y.val,Or.inl y.property⟩) :
    connectedComponent x = connectedComponent y := by
  let C := connectedComponent x
  let C₁ := Subtype.val '' C
  let C₂ := Subtype.val '' Cᶜ
  let A := F ∪ D
  let a : A := ⟨x.val,Or.inl x.property⟩
  let b : A := ⟨y.val,Or.inl y.property⟩
  by_contra hne
  have hy : y ∉ C := fun hh => hne (connectedComponent_eq hh)
  have h₁ : IsClosed C₁ := hF.isClosedMap_subtype_val _ isClosed_connectedComponent
  have h₂ : IsClosed C₂ := hF.isClosedMap_subtype_val _ isOpen_connectedComponent.isClosed_compl
  have hdis : Disjoint C₁ C₂ := disjoint_image_of_injective Subtype.val_injective disjoint_compl_right
  have hFcov : F ⊆ C₁ ∪ C₂ := by
    intro w hw
    by_cases hc : (⟨w,hw⟩ : F) ∈ C
    · exact Or.inl ⟨⟨w,hw⟩,hc,rfl⟩
    · exact Or.inr ⟨⟨w,hw⟩,hc,rfl⟩
  have ha₁ : a.val ∈ C₁ := mem_image_of_mem _ mem_connectedComponent
  have hb₂ : b.val ∈ C₂ := mem_image_of_mem _ hy
  have sep (L M : Set Z) (hL : IsClosed L) (hM : IsClosed M) (hLM : Disjoint L M)
      (hcov : A ⊆ L ∪ M) (ha : a.val ∈ L) (hb : b.val ∈ M) : False := by
    let J : Set A := Subtype.val ⁻¹' L
    have hJc : Jᶜ = Subtype.val ⁻¹' M := by
      ext w
      constructor
      · intro hw
        exact (hcov w.property).resolve_left hw
      · intro hw hwL
        exact hLM.le_bot ⟨hwL,hw⟩
    have hJ : IsClopen J := ⟨hL.preimage continuous_subtype_val,
      isClosed_compl_iff.mp (hJc.symm ▸ hM.preimage continuous_subtype_val)⟩
    obtain ⟨p⟩ := h
    have hP := (isPreconnected_range p.continuous).subset_isClopen hJ
      ⟨a,⟨0,p.source⟩,ha⟩
    exact hLM.le_bot ⟨hP ⟨1,p.target⟩,hb⟩
  by_cases hd : (C₁ ∩ D).Nonempty
  · obtain ⟨z,⟨u,hu,rfl⟩,hD₀⟩ := hd
    have hsub : {w : F | w.val ∈ D} ⊆ connectedComponent u :=
      hMeet.subset_connectedComponent hD₀
    have hDC₂ : Disjoint D C₂ := by
      rw [disjoint_left]
      rintro _ hD' ⟨w,hw,rfl⟩
      apply hw
      change w ∈ connectedComponent x
      rw [connectedComponent_eq hu]
      exact hsub hD'
    exact sep (C₁ ∪ D) C₂ (h₁.union hD) h₂ (disjoint_union_left.mpr ⟨hdis,hDC₂⟩)
      (by intro w hw; rcases hw with hw | hw
          · exact (hFcov hw).elim (fun h => Or.inl (Or.inl h)) Or.inr
          · exact Or.inl (Or.inr hw))
      (Or.inl ha₁) hb₂
  · have hDC₁ : Disjoint C₁ D := disjoint_iff_inter_eq_empty.mpr
      (Set.not_nonempty_iff_eq_empty.mp hd)
    exact sep C₁ (C₂ ∪ D) h₁ (h₂.union hD) (disjoint_union_right.mpr ⟨hdis,hDC₁⟩)
      (by intro w hw; rcases hw with hw | hw
          · exact (hFcov hw).elim Or.inl (fun h => Or.inr (Or.inl h))
          · exact Or.inr (Or.inr hw))
      ha₁ (Or.inl hb₂)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A subtraction supported away from the closed neighborhood of a point
does not change its frontier status. -/
theorem frontier_eq_off_support {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .subtract} {O : Set (W U)}
    (Res : HandleResultR2 X N .subtract S O) {x : W U} (hx : x ∉ closure O) :
    x ∈ frontier Res.tail ↔ x ∈ frontier X := by
  let G := (closure O)ᶜ
  have hG : IsOpen G := isClosed_closure.isOpen_compl
  have hX : Res.tail ∩ G = X ∩ G := by
    ext z
    constructor
    · exact fun h => ⟨Res.nested h.1,h.2⟩
    · intro h
      have h' : z ∈ X \ O := ⟨h.1,fun ho => h.2 (subset_closure ho)⟩
      rw [← Res.outside] at h'
      exact ⟨h'.1,h.2⟩
  have hC : Res.tailᶜ ∩ G = Xᶜ ∩ G := by
    ext z
    by_cases hz : z ∈ G
    · have he : z ∈ Res.tail ↔ z ∈ X := by
        have he := Set.ext_iff.mp hX z
        simpa only [mem_inter_iff,hz,and_true] using he
      simp [hz,he]
    · simp [hz]
  rw [frontier_eq_closure_inter_closure,frontier_eq_closure_inter_closure]
  exact ⟨fun h => ⟨mem_closure_of_inter_eq hG hX hx h.1,
      mem_closure_of_inter_eq hG hC hx h.2⟩,
    fun h => ⟨mem_closure_of_inter_eq hG hX.symm hx h.1,
      mem_closure_of_inter_eq hG hC.symm hx h.2⟩⟩

/-- An interior index-two subtraction leaves the corner subset and its
injection into frontier components intact. An attaching circle meets only one
old frontier component. -/
theorem archFree_of_single_interior_two {s : Side} {X : Set (W U)}
    (N : NeatFrontier U X) {S : Fin 1 → HandleSiteR2 X N .subtract}
    (hp : (S 0).placement = .interior) (hk : (S 0).k = 2) {O : Set (W U)}
    (hO : closure O ⊆ interiorStratum U) (Res : HandleResultR2 X N .subtract S O)
    (hAF : I4ArchFree s X) : I4ArchFree s Res.tail := by
  let Y := Res.tail
  have hCorner : frontierSide s Y = frontierSide s X := by
    ext w
    constructor
    · rintro ⟨hy,hs⟩
      exact ⟨(frontier_eq_off_support Res (fun h =>
        (sideSet_disjoint_interiorStratum s).le_bot ⟨hs,hO h⟩)).mp hy,hs⟩
    · rintro ⟨hx,hs⟩
      exact ⟨(frontier_eq_off_support Res (fun h =>
        (sideSet_disjoint_interiorStratum s).le_bot ⟨hs,hO h⟩)).mpr hx,hs⟩
  let F := frontier X
  let D := (S 0).disk
  have hDom : coreDom (S 0).placement (S 0).k = closedBall (0 : Disk (S 0).k) 1 := by
    rw [hp]
    rfl
  have hArc : attachArc (S 0).placement (S 0).k = sphere (0 : Disk (S 0).k) 1 := by
    rw [hp]
    rfl
  have hD : IsClosed D := by
    change IsClosed ((S 0).core '' coreDom (S 0).placement (S 0).k)
    rw [hDom]
    exact ((isCompact_closedBall (0 : Disk (S 0).k) 1).image (S 0).smooth.continuous).isClosed
  let e : C(attachArc (S 0).placement (S 0).k,F) :=
    ⟨fun z => ⟨(S 0).core z.val,(S 0).attaching (mem_image_of_mem _ z.property)⟩,
      ((S 0).smooth.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hDmeets : {x : F | x.val ∈ D} = range e := by
    ext w
    constructor
    · rintro ⟨z,hz,h⟩
      have ha : z ∈ attachArc (S 0).placement (S 0).k := by
        by_contra hz'
        have hi := (S 0).side ⟨z,⟨hz,hz'⟩,h⟩
        exact w.property.2 hi
      exact ⟨⟨z,ha⟩,Subtype.ext h⟩
    · rintro ⟨z,rfl⟩
      exact mem_image_of_mem _ (hDom.symm ▸ sphere_subset_closedBall (hArc ▸ z.property))
  have hMeet : IsPreconnected {x : F | x.val ∈ D} := by
    rw [hDmeets,← image_univ]
    exact (isConnected_iff_connectedSpace.mp (isConnected_attachArc_of_eq_two (S 0).placement hk))
      |>.toPreconnectedSpace.isPreconnected_univ.image e e.continuous.continuousOn
  let T := trace .subtract X Y
  obtain ⟨hsub,H,_,_,hEnd,hFix,_,_⟩ := Res.retract_core
  have hEnd' (w : T) : H (1,w) ∈ F ∪ D := by
    rcases hEnd w with hF | hD
    · exact Or.inl hF
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hD
      have he : i = 0 := Subsingleton.elim _ _
      right
      change H (1,w) ∈ (S 0).disk
      rwa [← he]
  let r : C(T,(F ∪ D : Set (W U))) :=
    ⟨fun w => ⟨H (1,w),hEnd' w⟩,
      (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk hEnd'⟩
  let i : C(frontier Y,T) :=
    ⟨fun z => ⟨z.val,Res.nested (Res.closed.frontier_subset z.property),z.property.2⟩,
      continuous_subtype_val.subtype_mk _⟩
  let eCorner : frontierSide s Y ≃ₜ frontierSide s X := Homeomorph.setCongr hCorner
  let : LocallyPathConnectedSpace (frontier Y) := frontier_locallyPathConnected Res.neat
  let : LocallyPathConnectedSpace F := frontier_locallyPathConnected N
  intro a b hab
  obtain ⟨u,rfl⟩ := cc_exists_mk a
  obtain ⟨v,rfl⟩ := cc_exists_mk b
  rw [ccMap_mk,ccMap_mk] at hab
  have hJ : Joined (inclFrontierSide s Y u) (inclFrontierSide s Y v) :=
    (connectedComponent_eq_iff_joined _ _).mp (ConnectedComponents.coe_eq_coe.mp hab)
  have hJ' := (hJ.map i.continuous).map r.continuous
  have he (w : frontierSide s Y) : r (i (inclFrontierSide s Y w)) =
      (⟨w.val,Or.inl (eCorner w).property.1⟩ : (F ∪ D : Set (W U))) := by
    apply Subtype.ext
    exact hFix 1 _ (Or.inl (eCorner w).property.1)
  rw [he,he] at hJ'
  have hcc := closed_attachment_reflects_components isClosed_frontier hD hMeet
    (inclFrontierSide s X (eCorner u)) (inclFrontierSide s X (eCorner v)) hJ'
  have hOld : ConnectedComponents.mk (eCorner u) = ConnectedComponents.mk (eCorner v) :=
    hAF (by rw [ccMap_mk,ccMap_mk]; exact ConnectedComponents.coe_eq_coe.mpr hcc)
  have hh := congrArg (ccMap ⟨eCorner.symm,eCorner.symm.continuous⟩) hOld
  rw [ccMap_mk,ccMap_mk] at hh
  change ConnectedComponents.mk (eCorner.symm (eCorner u)) =
    ConnectedComponents.mk (eCorner.symm (eCorner v)) at hh
  rwa [eCorner.symm_apply_apply,eCorner.symm_apply_apply] at hh

/-- The frontier and the original deep tail stay within the prescribed
upper index when the closure of the support lies inside its band. -/
theorem single_subtract_retains_band_data (R : OriginalRealization U) {m b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .subtract} {O : Set (W U)}
    (hO : closure O ⊆ band R m b) (Res : HandleResultR2 X N .subtract S O)
    (hF : frontier X ⊆ band R m b) (hDeep : originalTail R b ⊆ X) :
    frontier Res.tail ⊆ band R m b ∧ originalTail R b ⊆ Res.tail := by
  constructor
  · intro x hx
    by_cases hc : x ∈ closure O
    · exact hO hc
    · exact hF ((frontier_eq_off_support Res hc).mp hx)
  · intro x hx
    have hh : x ∈ X \ O := ⟨hDeep hx,fun ho =>
      (not_lt_of_ge hx) ((hO (subset_closure ho)).2)⟩
    rw [← Res.outside] at hh
    exact hh.1

end Poincare4D.H1.Handle.I4S
