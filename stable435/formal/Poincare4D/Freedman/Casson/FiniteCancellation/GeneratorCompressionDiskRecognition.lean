import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorCompressionOuterPieces

/-! Whole-source disk recognition for the original capped compression.
The central disk is filled into the actual ribbon disk N; the original
outside remainder stays in its literal plane coordinate; the original
outer zero-normal circle is retained on the outer boundary. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorCompressionDiskRecognition
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open GeneratorCentralCompression GeneratorCentralEmbedding GeneratorCentralBoundaryCurve
open GeneratorCentralFilledDisk GeneratorOutsideFilledBand GeneratorOutsideCutQuad
open GeneratorCompressionOutside GeneratorOutsideCutSource GeneratorCompressionOuterPieces
open GeneratorOutsideKeptHomeomorph GeneratorFilledBandBoundary GeneratorCompressionPieceFibers
variable {r : ℝ}

theorem filledBand_norm_lt_three (hstrip : r≤GeneratorOutsideRibbon.radius)
    (z : filledBand hstrip) : ‖(z:Plane)‖<3 := by
  rcases z.property with ⟨q,hq⟩|⟨q,hq⟩
  · rw [←hq]
    exact GeneratorOutsideRibbon.ribbon_norm_lt_three _
  · rw [←hq]
    have hnorm := norm_add_le (GlobalSelfPlumbing.center q.1) (portRadius • (q.2:Plane))
    rw [norm_center,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤portRadius)] at hnorm
    have hd := mem_closedBall_zero_iff.mp q.2.property
    change ‖GlobalSelfPlumbing.center q.1+portRadius • (q.2:Plane)‖<3
    norm_num [portRadius] at hnorm
    norm_num [portRadius,Complex.real_smul]
    linarith

def outerPlane : C(OuterSource,Plane) :=
  ⟨fun p=>((4-(p.2:ℝ))/3) • (p.1:Plane),by fun_prop⟩

theorem norm_outerPlane (p : OuterSource) : ‖outerPlane p‖=4-(p.2:ℝ) := by
  change ‖((4-(p.2:ℝ))/3) • (p.1:Plane)‖=_
  rw [norm_smul,Real.norm_of_nonneg (by linarith [p.2.property.2] : 0≤(4-(p.2:ℝ))/3),
    mem_sphere_zero_iff_norm.mp p.1.property]
  ring

theorem outerPlane_one (p : OuterSource) (ht : p.2=1) : outerPlane p=(p.1:Plane) := by
  simp only [outerPlane,ContinuousMap.coe_mk,ht,Icc.coe_one]
  norm_num

theorem injective_outerPlane : Function.Injective outerPlane := by
  intro p q he
  have hn := congrArg norm he
  rw [norm_outerPlane,norm_outerPlane] at hn
  have ht : p.2=q.2 := Subtype.ext (by linarith)
  have hz : (p.1:Plane)=(q.1:Plane) := by
    apply smul_right_injective Plane (show (4-(p.2:ℝ))/3≠0 by linarith [p.2.property.2])
    change ((4-(p.2:ℝ))/3) • (p.1:Plane)=((4-(p.2:ℝ))/3) • (q.1:Plane)
    simpa only [outerPlane,ContinuousMap.coe_mk,←ht] using he
  exact Prod.ext (Subtype.ext hz) ht

theorem mem_contour_iff (hr0 : 0<r) (hrpi : r<Real.pi)
    (hstrip : r≤GeneratorOutsideRibbon.radius) (z : Schoenflies.Plane) :
    z∈contour hr0 hrpi hstrip ↔ ∃i : Side,∃t : unitInterval,
      quadSide (outsideQuad hr0 hrpi hstrip) i t=z := by
  rw [contour,GeneratorMarkedQuadrilateral.Quad.loop_image]
  constructor
  · rintro ((⟨t,rfl⟩|⟨t,rfl⟩)|(⟨t,rfl⟩|⟨t,rfl⟩))
    · exact ⟨(false,false),t,rfl⟩
    · exact ⟨(false,true),t,rfl⟩
    · exact ⟨(true,false),t,rfl⟩
    · exact ⟨(true,true),t,rfl⟩
  · rintro ⟨⟨b,c⟩,t,rfl⟩
    cases b <;> cases c
    · exact Or.inl (Or.inl (mem_range_self t))
    · exact Or.inl (Or.inr (mem_range_self t))
    · exact Or.inr (Or.inl (mem_range_self t))
    · exact Or.inr (Or.inr (mem_range_self t))

theorem central_outside_plane_iff (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (p : Central negative hr0 hr) (q : outsideKeptSet negative hr) :
    (centralToFilledDisk negative hr0 hrpi hr hstrip p:Plane)=(q.val:Plane) ↔
      centralInclusion negative hr0 hr hstrip p=outsideMap negative hr0 hr hstrip q := by
  constructor
  · intro he
    have hn : (centralToFilledDisk negative hr0 hrpi hr hstrip p:Plane)∉interior (filledBand hstrip) := by
      rw [he]
      exact (outsideKeptHomeomorph negative hr0 hrpi hr hstrip q).property.2
    have hc : GeneratorOutsideCutQuad.repr (centralToFilledDisk negative hr0 hrpi hr hstrip p:Plane)∈
        contour hr0 hrpi hstrip := by
      rw [contour_eq_frontier,←GeneratorOutsideCutQuad.repr.image_frontier]
      exact ⟨_,⟨subset_closure (centralToFilledDisk negative hr0 hrpi hr hstrip p).property,hn⟩,rfl⟩
    obtain ⟨i,t,hi⟩ := (mem_contour_iff hr0 hrpi hstrip _).mp hc
    have hv : ((GeneratorCentralBoundaryCurve.outsideBoundary negative hr0 hr hstrip i t).val:Plane)=
        (centralToFilledDisk negative hr0 hrpi hr hstrip p:Plane) :=
      GeneratorOutsideCutQuad.repr.injective ((outsideBoundary_value negative hr0 hrpi hr hstrip i t).trans hi)
    have hb := centralToFilledDisk_boundary negative hr0 hrpi hr hstrip i t
    have hp : p=boundaryPoint negative hr0 hr hstrip i t :=
      (centralToFilledDisk negative hr0 hrpi hr hstrip).injective (Subtype.ext (hv.symm.trans hb.symm))
    have hq : q=GeneratorCentralBoundaryCurve.outsideBoundary negative hr0 hr hstrip i t :=
      Subtype.ext (Subtype.ext (he.symm.trans hv.symm))
    exact (central_eq_outside_iff negative hr0 hr hstrip p q).mpr ⟨i,t,hp,hq⟩
  · intro he
    obtain ⟨i,t,rfl,rfl⟩ := (central_eq_outside_iff negative hr0 hr hstrip p q).mp he
    exact centralToFilledDisk_boundary negative hr0 hrpi hr hstrip i t

theorem central_ne_outer_plane (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (p : Central negative hr0 hr) (q : OuterSource) :
    (centralToFilledDisk negative hr0 hrpi hr hstrip p:Plane)≠outerPlane q := by
  intro he
  have hlt := filledBand_norm_lt_three hstrip (centralToFilledDisk negative hr0 hrpi hr hstrip p)
  rw [he,norm_outerPlane] at hlt
  linarith [q.2.property.2]

theorem outside_outer_plane_iff (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (q : outsideKeptSet negative hr) (p : OuterSource) :
    (q.val:Plane)=outerPlane p ↔ outsideMap negative hr0 hr hstrip q=outerMap negative hr0 hr hstrip p := by
  rw [outside_eq_outer_iff]
  constructor
  · intro he
    have hn := mem_closedBall_zero_iff.mp q.val.property.1
    rw [he,norm_outerPlane] at hn
    have ht : p.2=1 := by
      apply Subtype.ext
      change (p.2:ℝ)=1
      linarith [p.2.property.2]
    exact ⟨Subtype.ext (he.trans (outerPlane_one p ht)),ht⟩
  · rintro ⟨hz,ht⟩
    rw [outerPlane_one p ht,hz]
    rfl

abbrev Pieces (negative : Bool) (hr0 : 0<r) (hr : r<ExplicitProtectedTube.radius negative) :=
  Central negative hr0 hr ⊕ (outsideKeptSet negative hr ⊕ OuterSource)

def originalPieces (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    C(Pieces negative hr0 hr,GeneratorCompression.Compression negative hr hr0 hstrip) :=
  ⟨Sum.elim (centralInclusion negative hr0 hr hstrip)
    (Sum.elim (outsideMap negative hr0 hr hstrip) (outerMap negative hr0 hr hstrip)),
    (centralInclusion negative hr0 hr hstrip).continuous.sumElim
      ((outsideMap negative hr0 hr hstrip).continuous.sumElim (outerMap negative hr0 hr hstrip).continuous)⟩

def planePieces (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    C(Pieces negative hr0 hr,Plane) :=
  ⟨Sum.elim (fun p=>(centralToFilledDisk negative hr0 hrpi hr hstrip p:Plane))
    (Sum.elim (keptPlane negative hr) outerPlane),
    (continuous_subtype_val.comp (centralToFilledDisk negative hr0 hrpi hr hstrip).continuous).sumElim
      ((keptPlane negative hr).continuous.sumElim outerPlane.continuous)⟩

theorem surjective_originalPieces (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    Function.Surjective (originalPieces negative hr0 hr hstrip) := by
  intro p
  rcases compression_cases negative hr0 hr hstrip p with ⟨q,rfl⟩|⟨q,rfl⟩|⟨q,rfl⟩
  · exact ⟨Sum.inl q,rfl⟩
  · exact ⟨Sum.inr (Sum.inl q),rfl⟩
  · exact ⟨Sum.inr (Sum.inr q),rfl⟩

/-- Exact equality of ALL whole-piece fibres, in both directions. -/
theorem planePieces_eq_iff (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (p q : Pieces negative hr0 hr) :
    planePieces negative hr0 hrpi hr hstrip p=planePieces negative hr0 hrpi hr hstrip q ↔
      originalPieces negative hr0 hr hstrip p=originalPieces negative hr0 hr hstrip q := by
  cases p with
  | inl p => cases q with
    | inl q =>
      exact ((Subtype.val_injective.comp (centralToFilledDisk negative hr0 hrpi hr hstrip).injective).eq_iff.trans
        (injective_centralInclusion negative hr0 hr hstrip).eq_iff.symm)
    | inr q => cases q with
      | inl q => exact central_outside_plane_iff negative hr0 hrpi hr hstrip p q
      | inr q =>
        exact iff_of_false (central_ne_outer_plane negative hr0 hrpi hr hstrip p q)
          (central_ne_outer negative hr0 hr hstrip p q)
  | inr p => cases p with
    | inl p => cases q with
      | inl q => exact (eq_comm.trans (central_outside_plane_iff negative hr0 hrpi hr hstrip q p)).trans eq_comm
      | inr q => cases q with
        | inl q =>
          exact (isClosedEmbedding_keptPlane negative hr).injective.eq_iff.trans
            (injective_outsideMap negative hr0 hr hstrip).eq_iff.symm
        | inr q => exact outside_outer_plane_iff negative hr0 hr hstrip p q
    | inr p => cases q with
      | inl q =>
        exact iff_of_false (Ne.symm (central_ne_outer_plane negative hr0 hrpi hr hstrip q p))
          (Ne.symm (central_ne_outer negative hr0 hr hstrip q p))
      | inr q => cases q with
        | inl q => exact (eq_comm.trans (outside_outer_plane_iff negative hr0 hr hstrip q p)).trans eq_comm
        | inr q => exact injective_outerPlane.eq_iff.trans (injective_outerMap negative hr0 hr hstrip).eq_iff.symm

end Poincare4D.CoreFramedTubeBridge.GeneratorCompressionDiskRecognition
