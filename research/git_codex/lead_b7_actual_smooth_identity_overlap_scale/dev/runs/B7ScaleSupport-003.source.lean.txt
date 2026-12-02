import B7ScaleAtlas

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.B7IdentityScale

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (GeometricTower)
open B7Thinning B7RetainedScale B7OuterCollar
open B7AngularRepair (Rooms)
open DifferentialGeometry.Topology

variable {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q} {E : Extension Q k}
  (A : Band W k E)

private def phaseProject (b : ℝ × ℂ) : loopCircle × ℂ := ((b.1 : loopCircle),b.2)

theorem base_image_open (τ d : ℝ) (hd : d ≤ windowSize A) :
    IsOpen (pointOf A τ '' (Subtype.val ⁻¹' ball (center k τ) d : Set (baseWindow A τ))) := by
  let D := E.rooms
  let B := ball (center k τ) d
  let J := phaseProject '' B
  have hphase : IsOpenMap (fun s : ℝ => (s : loopCircle)) :=
    QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ))
  have hj : IsOpen J := (hphase.prodMap (Homeomorph.refl ℂ).isOpenMap) B isOpen_ball
  let read (p : openCarrier D k) : loopCircle × ℂ :=
    let q := coords D k ⟨p.val,openCarrier_subset D k p.property⟩
    (q.1,q.2.val)
  have hread : Continuous read := by
    have hc := (continuous_coords D k).comp
      (continuous_subtype_val.subtype_mk (fun p : openCarrier D k => openCarrier_subset D k p.property))
    exact hc.fst.prodMk (continuous_subtype_val.comp hc.snd)
  have he : pointOf A τ '' (Subtype.val ⁻¹' B : Set (baseWindow A τ)) =
      Subtype.val '' (read ⁻¹' J) := by
    ext p
    constructor
    · rintro ⟨b,hb,rfl⟩
      have hpoint : pointOf A τ b ∈ openCarrier D k := (point_open_iff D k _).2
        ((baseWindow_bounds A b.property).2.2.1.trans (by linarith [A.upper,A.pos]))
      refine ⟨⟨_,hpoint⟩,⟨b.val,hb,?_⟩,rfl⟩
      unfold read pointOf
      rw [coords_point]
      rfl
    · rintro ⟨p',⟨b,hb,hbp⟩,rfl⟩
      have hb' : b ∈ baseWindow A τ := hb.trans_le hd
      let q := coords D k ⟨p'.val,openCarrier_subset D k p'.property⟩
      have hphase : (b.1 : loopCircle) = q.1 := congrArg Prod.fst hbp
      have hnorm : b.2 = q.2.val := congrArg Prod.snd hbp
      refine ⟨⟨b,hb'⟩,hb,?_⟩
      unfold pointOf
      have hq : (((b.1 : loopCircle),⟨b.2,mem_closedBall_zero_iff.mpr
        ((baseWindow_bounds A hb').2.2.1.le.trans (by linarith [A.upper,A.pos]))⟩) :
          loopCircle × B7Parent.NormalDisk (D.radius k)) = q :=
        Prod.ext hphase (Subtype.ext hnorm)
      change point D k _ = _
      rw [hq]
      exact point_coords D k ⟨p'.val,openCarrier_subset D k p'.property⟩
  change IsOpen (pointOf A τ '' (Subtype.val ⁻¹' B : Set (baseWindow A τ)))
  rw [he]
  exact (open_openCarrier D k).isOpenMap_subtype_val _ (hj.preimage hread)

private theorem positive_rep_ne_core {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
    (f : C(P,X)) (p : P × unitInterval) (hp : p.2 ≠ 0) (x : X) :
    mappingCylinderProduct f p ≠ mappingCylinderOriginal f x := by
  let test : MappingCylinder f → Prop := Quot.lift
    (fun z : (P × unitInterval) ⊕ X => z = Sum.inl p) (by
      rintro a b ⟨u, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
      all_goals
        have he : (u,(0 : unitInterval)) ≠ p := fun h => hp (congrArg Prod.snd h).symm
        simp [he])
  intro he
  have hf : ((Sum.inl p : (P × unitInterval) ⊕ X) = Sum.inl p) =
      ((Sum.inr x : (P × unitInterval) ⊕ X) = Sum.inl p) := congrArg test he
  have hbad : (Sum.inr x : (P × unitInterval) ⊕ X) = Sum.inl p := Eq.mp hf rfl
  cases hbad

private theorem open_product_cylinder {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
    (f : C(P,X)) (S : Set (P × unitInterval)) (hS : IsOpen S) (hp : ∀ p ∈ S, p.2 ≠ 0) :
    IsOpen (mappingCylinderProduct f '' S) := by
  let q := adjunctionMk (fun a : P => (a,(0 : unitInterval))) f
  rw [← (isQuotientMap_adjunctionMk (fun a : P => (a,(0 : unitInterval))) f).isOpen_preimage]
  have he : q ⁻¹' (mappingCylinderProduct f '' S) = Sum.inl '' S := by
    ext x
    constructor
    · rintro ⟨p,hm,he⟩
      cases x with
      | inl u =>
        have eq : mappingCylinderProduct f p = mappingCylinderProduct f u := he
        have hu := product_eq_of_nonzero f (hp p hm) eq
        exact ⟨p,hm,congrArg Sum.inl hu⟩
      | inr x => exact (positive_rep_ne_core f p (hp p hm) x he).elim
    · rintro ⟨p,hm,rfl⟩
      exact ⟨p,hm,rfl⟩
  change IsOpen (q ⁻¹' (mappingCylinderProduct f '' S))
  rw [he]
  exact isOpenMap_inl _ hS

theorem actual_overlap_open (G : GeometricTower Q 3) (τ d : ℝ)
    (hd : d ≤ windowSize A) :
    IsOpen (overlapBlock A G τ '' nativeDomain A τ d) := by
  let D := pointOf A τ '' (Subtype.val ⁻¹' ball (center k τ) d : Set (baseWindow A τ))
  let J : Set unitInterval := Subtype.val ⁻¹' Ioi (1-d)
  let S := rootSpine G
  have hj : IsOpen J := isOpen_Ioi.preimage continuous_subtype_val
  have hS : IsOpen (D ×ˢ J) := (base_image_open A τ d hd).prod hj
  have hd' : d ≤ 1/8 := hd.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hzero (p : RootPositive Q × unitInterval) (hp : p ∈ D ×ˢ J) : p.2 ≠ 0 := by
    intro he
    have ht : 1-d < p.2.val := hp.2
    rw [he] at ht
    change 1-d < (0:ℝ) at ht
    linarith
  have he : overlapBlock A G τ '' nativeDomain A τ d =
      S.cylinder '' (mappingCylinderProduct S.collapse '' (D ×ˢ J)) := by
    ext x
    constructor
    · rintro ⟨⟨b,t⟩,hbt,rfl⟩
      exact ⟨_,⟨(pointOf A τ b,t),⟨⟨b,hbt.1,rfl⟩,hbt.2⟩,rfl⟩,rfl⟩
    · rintro ⟨_,⟨⟨p,t⟩,⟨⟨b,hb,rfl⟩,ht⟩,rfl⟩,rfl⟩
      exact ⟨(b,t),⟨hb,ht⟩,rfl⟩
  rw [he]
  exact S.cylinder.isOpenMap _ (open_product_cylinder S.collapse (D ×ˢ J) hS hzero)

/-- The patch has a connected open source through the actual radius
R, and both original-stage images fit one admitted original rim chart. -/
theorem admitted_open_connected_overlap (G : GeometricTower Q 3) (τ : ℝ) :
    SSRimCharts.rimChart (collar Q k) τ 0 ∈ (overlapAtlas Q).charts.atlas ∧
      ∃ (d c : ℝ) (hc : 0 < c) (hc' : c < 1),
        0 < d ∧
        (replacement (rootRooms Q)).scale (pointOf A τ ⟨center k τ,center_mem A τ⟩) < c ∧
        IsOpen (overlapBlock A G τ '' nativeDomain A τ d) ∧
        IsConnected (overlapBlock A G τ '' nativeDomain A τ d) ∧
        ∀ x ∈ overlapBlock A G τ '' nativeDomain A τ d,
          rootIn Q x ∈ (SSRimCharts.rimChart (collar Q k) τ 0).source ∧
          rootMap A hc hc' G x ∈ (SSRimCharts.rimChart (collar Q k) τ 0).source := by
  obtain ⟨d,c,hc,hc',hd,hle,hnew,hconn,hread⟩ := exists_connected_shared_overlap A G τ
  exact ⟨rim_mem_overlapAtlas k τ 0,d,c,hc,hc',hd,hnew,actual_overlap_open A G τ d hle,hconn,hread⟩

end Poincare4D.B7IdentityScale
