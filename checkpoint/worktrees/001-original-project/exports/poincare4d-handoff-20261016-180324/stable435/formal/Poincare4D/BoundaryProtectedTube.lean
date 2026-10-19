import Poincare4D.BoundaryPeriodicTube
import Poincare4D.GlobalPlumbingCollar

/-! A strict restriction of the actual periodic tube that misses the entire
retained compact outer collar. The uniform transverse radius is produced from
actual core separation and continuity of the actual previously chosen tube. -/

noncomputable section

namespace Poincare4D.BoundaryProtectedTube

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs

theorem gamma_core_norm_lt_two {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖BoundaryPeriodicOutside.gamma t 0‖ < 2 := by
  have hf := BoundaryPeriodicOutside.smoothstep_mem ht
  have hr : |(BoundaryPeriodicOutside.gamma t 0).re| ≤ 1 := by
    rw [BoundaryPeriodicOutside.gamma_core_re]
    exact abs_le.mpr ⟨by linarith [hf.1,hf.2],by linarith [hf.1,hf.2]⟩
  have hi : |(BoundaryPeriodicOutside.gamma t 0).im| ≤ 7/16 := by
    rw [BoundaryPeriodicOutside.gamma_core_im]
    have hh := BoundaryPeriodicOutside.hump_nonneg ht
    have hb := BoundaryPeriodicOutside.hump_le_quarter t
    have hR : 0 ≤ portRadius := by norm_num [portRadius]
    have hn : 0 ≤ portRadius+3*portRadius*BoundaryPeriodicOutside.hump t :=
      add_nonneg hR (mul_nonneg (mul_nonneg (by norm_num) hR) hh)
    have he : portRadius+3*portRadius*t*(1-t) =
        portRadius+3*portRadius*BoundaryPeriodicOutside.hump t := by
      dsimp [BoundaryPeriodicOutside.hump]
      ring
    rw [he,abs_of_nonneg hn]
    norm_num [portRadius]
    dsimp [BoundaryPeriodicOutside.hump] at hh hb ⊢
    nlinarith
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)

theorem local_core_not_mem_collar (negative : Bool) (t : I) :
    (BoundaryPeriodicFamily.localFamily negative (t,BoundaryPeriodicFamily.zeroTransverse) :
      Space negative) ∉ range (GlobalPlumbingCollar.collar negative) := by
  intro h
  exact Set.disjoint_left.mp (GlobalPlumbingCollar.disjoint_collar_localInclusion negative)
    h ⟨_,rfl⟩

theorem outside_core_not_mem_collar (negative : Bool) (t : I) :
    (BoundaryPeriodicFamily.outsideFamily negative (t,BoundaryPeriodicFamily.zeroTransverse) :
      Space negative) ∉ range (GlobalPlumbingCollar.collar negative) := by
  rintro ⟨⟨p,s⟩,h⟩
  have he := (isClosedEmbedding_outsideInclusion negative).injective h
  have hn := congrArg (fun q : Outside => ‖(q.1:Plane)‖) he
  change ‖GlobalPlumbingCollar.collarBase p.1 s‖ = ‖BoundaryPeriodicOutside.gamma t 0‖ at hn
  rw [GlobalPlumbingCollar.norm_collarBase] at hn
  linarith [s.2.2,gamma_core_norm_lt_two t.2]

/-- Actual separation of the entire central circle from the entire compact
retained collar, not merely from its outer attaching marking. -/
theorem coreCircle_not_mem_collar (negative : Bool) (z : loopCircle) :
    (BoundaryPeriodicFamily.coreCircle negative z : Space negative) ∉
      range (GlobalPlumbingCollar.collar negative) := by
  obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective z
  change (BoundaryPeriodicFamily.periodicFamily negative
    (((t:ℝ):loopCircle),BoundaryPeriodicFamily.zeroTransverse) : Space negative) ∉ _
  rw [BoundaryPeriodicFamily.periodicFamily_interval]
  simp only [ParametricCirclePasting.closedPath,Path.trans_apply]
  split_ifs
  · exact local_core_not_mem_collar negative _
  · exact outside_core_not_mem_collar negative (unitInterval.symm _)

theorem disjoint_coreCircle_collar (negative : Bool) :
    Disjoint (range (fun z => (BoundaryPeriodicFamily.coreCircle negative z : Space negative)))
      (range (GlobalPlumbingCollar.collar negative)) := by
  rw [disjoint_left]
  rintro _ ⟨z,rfl⟩ h
  exact coreCircle_not_mem_collar negative z h

/-- Continuity of the actual chosen tube and compactness of its core
produce one positive closed-disk radius avoiding the old compact collar. -/
theorem exists_radius_avoiding_collar (negative : Bool) :
    ∃ δ : ℝ, 0 < δ ∧ δ < BoundaryPeriodicTube.radius negative ∧
      ∀ z : loopCircle, ∀ x : closedBall (0:Plane) (BoundaryPeriodicTube.radius negative),
        ‖(x:Plane)‖ ≤ δ →
        (BoundaryPeriodicTube.tube negative (z,x) : Space negative) ∉
          range (GlobalPlumbingCollar.collar negative) := by
  let F : C(BoundaryPeriodicTube.SolidTorus negative,Space negative) :=
    ⟨fun p => (BoundaryPeriodicTube.tube negative p : Space negative),
      continuous_subtype_val.comp (BoundaryPeriodicTube.tube negative).continuous⟩
  let V : Set (BoundaryPeriodicTube.SolidTorus negative) :=
    F ⁻¹' (range (GlobalPlumbingCollar.collar negative))ᶜ
  have hV : IsOpen V := ((GlobalPlumbingCollar.isClosedEmbedding_collar negative).isClosed_range.isOpen_compl).preimage F.continuous
  have hcore : (univ ×ˢ {BoundaryPeriodicTube.center negative}) ⊆ V := by
    rintro ⟨z,x⟩ ⟨_,hx⟩
    rcases mem_singleton_iff.mp hx with rfl
    change (BoundaryPeriodicTube.tube negative (z,BoundaryPeriodicTube.center negative) : Space negative) ∉ _
    rw [BoundaryPeriodicTube.tube_center]
    exact coreCircle_not_mem_collar negative z
  obtain ⟨A,B,_,hB,hA,hzero,hAB⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton hV hcore
  have hb : BoundaryPeriodicTube.center negative ∈ B := hzero (mem_singleton _)
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hB (BoundaryPeriodicTube.center negative) hb
  let δ := min (BoundaryPeriodicTube.radius negative/2) (ε/2)
  have hδ : 0 < δ := lt_min (half_pos (BoundaryPeriodicTube.radius_pos negative)) (half_pos hε)
  refine ⟨δ,hδ,(min_le_left _ _).trans_lt (half_lt_self (BoundaryPeriodicTube.radius_pos negative)),?_⟩
  intro z x hx
  have hxB : x ∈ B := by
    apply hball
    change dist (x:Plane) 0 < ε
    rw [dist_zero_right]
    exact hx.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε))
  exact hAB ⟨hA (mem_univ z),hxB⟩

def radius (negative : Bool) : ℝ := (exists_radius_avoiding_collar negative).choose

theorem radius_pos (negative : Bool) : 0 < radius negative :=
  (exists_radius_avoiding_collar negative).choose_spec.1

theorem radius_lt (negative : Bool) : radius negative < BoundaryPeriodicTube.radius negative :=
  (exists_radius_avoiding_collar negative).choose_spec.2.1

abbrev SolidTorus (negative : Bool) := loopCircle × closedBall (0:Plane) (radius negative)

def diskInclusion (negative : Bool) : closedBall (0:Plane) (radius negative) →
    closedBall (0:Plane) (BoundaryPeriodicTube.radius negative) :=
  Set.inclusion (closedBall_subset_closedBall (radius_lt negative).le)

theorem continuous_diskInclusion (negative : Bool) : Continuous (diskInclusion negative) :=
  continuous_subtype_val.subtype_mk _

def tube (negative : Bool) : C(SolidTorus negative,BoundarySpace negative) :=
  (BoundaryPeriodicTube.tube negative).comp
    ⟨Prod.map id (diskInclusion negative),continuous_id.prodMap (continuous_diskInclusion negative)⟩

theorem tube_eq_original (negative : Bool) (p : SolidTorus negative) :
    tube negative p = BoundaryPeriodicTube.tube negative (p.1,diskInclusion negative p.2) := rfl

theorem isClosedEmbedding_tube (negative : Bool) : IsClosedEmbedding (tube negative) := by
  apply (tube negative).continuous.isClosedEmbedding
  intro p q h
  have he := (BoundaryPeriodicTube.isClosedEmbedding_tube negative).injective h
  exact Prod.ext (congrArg (fun p : BoundaryPeriodicTube.SolidTorus negative => p.1) he)
    (Subtype.ext (congrArg (fun p : BoundaryPeriodicTube.SolidTorus negative => (p.2:Plane)) he))

def center (negative : Bool) : closedBall (0:Plane) (radius negative) :=
  ⟨0,by simp [(radius_pos negative).le]⟩

theorem tube_center (negative : Bool) (z : loopCircle) :
    tube negative (z,center negative) = BoundaryPeriodicFamily.coreCircle negative z :=
  BoundaryPeriodicTube.tube_center negative z

def interiorDiskInclusion (negative : Bool) : ball (0:Plane) (radius negative) →
    ball (0:Plane) (BoundaryPeriodicTube.radius negative) :=
  Set.inclusion (ball_subset_ball (radius_lt negative).le)

theorem isOpenEmbedding_interiorDiskInclusion (negative : Bool) :
    IsOpenEmbedding (interiorDiskInclusion negative) := .of_comp _
  isOpen_ball.isOpenEmbedding_subtypeVal isOpen_ball.isOpenEmbedding_subtypeVal

def interiorTube (negative : Bool) : loopCircle × ball (0:Plane) (radius negative) → BoundarySpace negative :=
  fun p => tube negative (p.1,⟨p.2,ball_subset_closedBall p.2.2⟩)

theorem isOpenEmbedding_interiorTube (negative : Bool) : IsOpenEmbedding (interiorTube negative) :=
  (BoundaryPeriodicTube.isOpenEmbedding_interiorTube negative).comp
    (IsOpenEmbedding.id.prodMap (isOpenEmbedding_interiorDiskInclusion negative))

theorem disjoint_tube_collar (negative : Bool) :
    Disjoint (range (fun p => (tube negative p : Space negative)))
      (range (GlobalPlumbingCollar.collar negative)) := by
  rw [disjoint_left]
  rintro _ ⟨p,rfl⟩ h
  exact (exists_radius_avoiding_collar negative).choose_spec.2.2 p.1 (diskInclusion negative p.2)
    (mem_closedBall_zero_iff.mp p.2.2) h

end Poincare4D.BoundaryProtectedTube
