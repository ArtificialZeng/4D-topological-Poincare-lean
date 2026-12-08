import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01H1_BranchGeometryFromLocalWallCharts4D

/-!
# Finite full-wall segment patches

The signed local framing has a closed straight segment as its exact
projected bad set. This module proves that the complement of such a
segment in its local ball is path-connected, and passes an arbitrary
finite disjoint family of these patches to the actual StagePaths
contract. No full-wall avoidance of the base is imposed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- The compact projected obstruction of a straight wall-crossing
chart, translated by its source center. -/
def cdxSolV3B_centerSegment (c : Euc 2) (d : ℝ) : Set (Euc 2) :=
  {x | (x-c) 0 = 0 ∧ |(x-c) 1| ≤ d}

theorem cdxSolV3B_centerSegment_sub_closedBall (c : Euc 2) {d : ℝ} (hd : 0 ≤ d) :
    cdxSolV3B_centerSegment c d ⊆ closedBall c d := by
  intro x hx
  rw [mem_closedBall,dist_eq_norm]
  have hsq : ‖x-c‖^2 = (x-c) 1^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp [Real.norm_eq_abs,sq_abs,hx.1]
  nlinarith [sq_abs ((x-c) 1),abs_nonneg ((x-c) 1),norm_nonneg (x-c),hx.2]

/-- Move a clear point radially to a strictly larger surrounding circle.
A point off the line stays off the line; a point on the line but off the
segment stays farther than the segment radius. This proof uses the
actual segment, not a replacement obstructing disk. -/
theorem cdxSolV3B_segment_radial_exit (c : Euc 2) {d D R : ℝ}
    (hd : 0 ≤ d) (hR : d < R) (hRD : R < D) {x : Euc 2}
    (hx : x ∈ ball c D \ cdxSolV3B_centerSegment c d) :
    ∃ y ∈ sphere c R, JoinedIn (ball c D \ cdxSolV3B_centerSegment c d) x y := by
  let w := x-c
  have hw0 : w ≠ 0 := by
    intro h
    apply hx.2
    change w 0 = 0 ∧ |w 1| ≤ d
    simp [h,hd]
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hwD : ‖w‖ < D := by
    simpa [w,dist_eq_norm] using mem_ball.mp hx.1
  let k := R/‖w‖
  have hk : 0 < k := div_pos (hd.trans_lt hR) hw
  have hkR : k*‖w‖ = R := by dsimp [k]; field_simp
  let y := c + k • w
  have hys : y ∈ sphere c R := by
    rw [mem_sphere,dist_eq_norm]
    change ‖c + k • w - c‖ = R
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hk.le,hkR]
  let a (t : unitInterval) : ℝ := (1-t.1) + t.1*k
  have ha : Continuous a :=
    (continuous_const.sub continuous_subtype_val).add (continuous_subtype_val.mul continuous_const)
  let f (t : unitInterval) : Euc 2 := c + a t • w
  have hf : Continuous f := continuous_const.add (ha.smul continuous_const)
  have hf0 : f 0 = x := by simp [f,a,w]
  have hf1 : f 1 = y := by simp [f,a,y]
  refine ⟨y,hys,⟨⟨f,hf,hf0,hf1⟩,fun t => ?_⟩⟩
  have ht0 : 0 ≤ t.1 := t.2.1
  have ht1 : t.1 ≤ 1 := t.2.2
  have ha0 : 0 < a t := by
    dsimp [a]
    rcases eq_or_lt_of_le ht1 with ht | ht
    · rw [ht]; simpa using hk
    · linarith [mul_nonneg ht0 hk.le]
  have hfw : f t - c = a t • w := add_sub_cancel_left _ _
  have hnorm : ‖f t-c‖ = (1-t.1)*‖w‖ + t.1*R := by
    rw [hfw,norm_smul,Real.norm_of_nonneg ha0.le]
    dsimp [a]
    rw [add_mul,mul_assoc,hkR]
  constructor
  · rw [mem_ball,dist_eq_norm]
    change ‖f t-c‖ < D
    rw [hnorm]
    by_cases h : t.1 = 1
    · simp [h,hRD]
    · have hpos := mul_pos (sub_pos.mpr (lt_of_le_of_ne ht1 h)) (sub_pos.mpr hwD)
      nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hRD.le)]
  · intro h
    change (f t-c) 0 = 0 ∧ |(f t-c) 1| ≤ d at h
    rw [hfw] at h
    have hw₀ : w 0 = 0 := by
      have h0 : a t * w 0 = 0 := h.1
      exact (mul_eq_zero.mp h0).resolve_left ha0.ne'
    have hw₁ : d < |w 1| := by
      by_contra! hle
      exact hx.2 ⟨hw₀,hle⟩
    have hw_norm : ‖w‖ = |w 1| := by
      have hsq : ‖w‖^2 = (w 1)^2 := by
        rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
        simp [Real.norm_eq_abs,sq_abs,hw₀]
      nlinarith [sq_abs (w 1),abs_nonneg (w 1),norm_nonneg w]
    have hle : dist (f t) c ≤ d :=
      mem_closedBall.mp (cdxSolV3B_centerSegment_sub_closedBall c hd
        (show f t ∈ cdxSolV3B_centerSegment c d by
          change (f t-c) 0 = 0 ∧ |(f t-c) 1| ≤ d
          rw [hfw]; exact h))
    rw [dist_eq_norm,hnorm] at hle
    rw [hw_norm] at hle
    by_cases ht : t.1 = 1
    · rw [ht] at hle
      simp at hle
      linarith
    · have hp := mul_pos (sub_pos.mpr (lt_of_le_of_ne ht1 ht)) (sub_pos.mpr hw₁)
      nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hR.le)]

theorem cdxSolV3B_ball_minus_segment_joinedIn
    (c : Euc 2) {d D : ℝ} (hd : 0 ≤ d) (hD : d < D)
    (x : Euc 2) (hx : x ∈ ball c D \ cdxSolV3B_centerSegment c d)
    (y : Euc 2) (hy : y ∈ ball c D \ cdxSolV3B_centerSegment c d) :
    JoinedIn (ball c D \ cdxSolV3B_centerSegment c d) x y := by
  let R := (d+D)/2
  have hR : d < R := by dsimp [R]; linarith
  have hRD : R < D := by dsimp [R]; linarith
  obtain ⟨x',hx',h₁⟩ := cdxSolV3B_segment_radial_exit c hd hR hRD hx
  obtain ⟨y',hy',h₂⟩ := cdxSolV3B_segment_radial_exit c hd hR hRD hy
  have hRank : 1 < Module.rank ℝ (Euc 2) := by
    rw [← Module.finrank_eq_rank (R := ℝ) (M := Euc 2),finrank_euclideanSpace_fin]
    norm_num
  have hMid := (isPathConnected_sphere hRank c (hd.trans hR.le)).joinedIn x' hx' y' hy'
  have hMid' : JoinedIn (ball c D \ cdxSolV3B_centerSegment c d) x' y' :=
    hMid.mono fun z hz => ⟨mem_ball.mpr ((mem_sphere.mp hz).trans_lt hRD),fun hb => by
      have hh := mem_closedBall.mp (cdxSolV3B_centerSegment_sub_closedBall c hd hb)
      rw [mem_sphere.mp hz] at hh
      linarith⟩
  exact (h₁.trans hMid').trans h₂.symm

section StagePaths

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {L wall : Set M} {b : FramedDiskBoundary M L}

/-- The actual Stage-2 path contract follows from finitely many model
segment patches in disjoint local rooms and the exact full-normal
membership identity. No branch type or partner type is singled out:
the same result applies to each A or B branch, including self-hit
and distinct-hit constructions. -/
theorem cdxSolV3B_stagePaths_of_segment_charts
    (st : SmoothModelSurfaceStage4D b)
    {n : ℕ} (c : Fin n → Euc 2) (d D : Fin n → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hD : ∀ i, d i < D i)
    (hRoom : ∀ i, closedBall (c i) (D i) ⊆ cdxAstraV3BOpenBase st.toThickened.genus)
    (hsep : ∀ i j, i ≠ j → Disjoint (closedBall (c i) (D i)) (closedBall (c j) (d j)))
    (hInner : ∀ i, ‖c i‖ + d i < (3/4 : ℝ))
    (hTor : ∀ j, Disjoint (st.torusMap j '' modelPuncturedTorus4D) wall)
    (hChart : ∀ (u : Euc 2), ‖u‖ < 1 →
      (∀ j, punctureRadius st.toThickened.genus ≤ ‖u-punctureCenter st.toThickened.genus j‖) →
      ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u,v.1)) ∈ wall ↔
        u ∈ ⋃ i, cdxSolV3B_centerSegment (c i) (d i)) :
    CdxAstraV3BStagePaths st wall := by
  refine cdxAstraV3B_stagePaths_of_local_wall_charts st c d D
    (fun i => cdxSolV3B_centerSegment (c i) (d i)) hd hD hRoom hsep
    (fun i => cdxSolV3B_centerSegment_sub_closedBall (c i) (hd i)) ?_
    (fun i => cdxSolV3B_ball_minus_segment_joinedIn (c i) (hd i) (hD i))
    hTor hChart
  intro i u hu
  have hh := mem_closedBall.mp (cdxSolV3B_centerSegment_sub_closedBall (c i) (hd i) hu)
  rw [dist_eq_norm] at hh
  have htri := norm_add_le (u-c i) (c i)
  rw [sub_add_cancel] at htri
  linarith [hInner i]

/-- Patchwise verification suffices: one need only check the full
membership test inside each local room and clearance outside the
rooms. The global exact union formula follows from the room/patch
separation. This is the appropriate interface for finitely many
independent local finger modifications. -/
theorem cdxSolV3B_stagePaths_of_local_segment_tests
    (st : SmoothModelSurfaceStage4D b)
    {n : ℕ} (c : Fin n → Euc 2) (d D : Fin n → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hD : ∀ i, d i < D i)
    (hRoom : ∀ i, closedBall (c i) (D i) ⊆ cdxAstraV3BOpenBase st.toThickened.genus)
    (hsep : ∀ i j, i ≠ j → Disjoint (closedBall (c i) (D i)) (closedBall (c j) (d j)))
    (hInner : ∀ i, ‖c i‖ + d i < (3/4 : ℝ))
    (hTor : ∀ j, Disjoint (st.torusMap j '' modelPuncturedTorus4D) wall)
    (hLocal : ∀ i (u : Euc 2), u ∈ closedBall (c i) (D i) → ∀ v : ClosedD2,
      st.baseMap (euc2ProdToEuc4 (u,v.1)) ∈ wall ↔
        u ∈ cdxSolV3B_centerSegment (c i) (d i))
    (hOutside : ∀ (u : Euc 2), ‖u‖ < 1 →
      (∀ j, punctureRadius st.toThickened.genus ≤ ‖u-punctureCenter st.toThickened.genus j‖) →
      (∀ i, u ∉ closedBall (c i) (D i)) → ∀ v : ClosedD2,
      st.baseMap (euc2ProdToEuc4 (u,v.1)) ∉ wall) :
    CdxAstraV3BStagePaths st wall := by
  classical
  refine cdxSolV3B_stagePaths_of_segment_charts st c d D hd hD hRoom hsep hInner hTor ?_
  intro u hu hp v
  by_cases h : ∃ i, u ∈ closedBall (c i) (D i)
  · obtain ⟨i,hi⟩ := h
    rw [hLocal i u hi v]
    constructor
    · intro hh
      exact Set.mem_iUnion.mpr ⟨i,hh⟩
    · intro hh
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hh
      by_cases hij : i = j
      · rwa [hij]
      · exact (Set.disjoint_left.mp (hsep i j hij) hi
          (cdxSolV3B_centerSegment_sub_closedBall (c j) (hd j) hj)).elim
  · have hout : ∀ i, u ∉ closedBall (c i) (D i) := fun i hi => h ⟨i,hi⟩
    constructor
    · exact fun hw => (hOutside u hu hp hout v hw).elim
    · intro hh
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hh
      exact (hout i (closedBall_subset_closedBall (hD i).le
        (cdxSolV3B_centerSegment_sub_closedBall (c i) (hd i) hi))).elim


/-- Genuine wall-clear branches, including local-fill branches for
which clearance has already been proved, are the empty-patch case. -/
theorem cdxSolV3B_stagePaths_of_openBody_clear
    (st : SmoothModelSurfaceStage4D b)
    (hClear : Disjoint (st.toThickened.thickening \ Set.range b.map) wall) :
    CdxAstraV3BStagePaths st wall := by
  refine cdxSolV3B_stagePaths_of_segment_charts (n := 0) st
    Fin.elim0 Fin.elim0 Fin.elim0
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) ?_ ?_
  · intro j
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ hwall
    apply Set.disjoint_left.mp hClear _ hwall
    refine ⟨?_,bdyV2_stage_torusPt_not_bdry' st j hz⟩
    rw [st.thickening_eq]
    exact Or.inr (Set.mem_iUnion.mpr ⟨j,⟨z,hz,rfl⟩⟩)
  · intro u hu hp v
    constructor
    · intro hwall
      let q : StandardHandle := (⟨u,mem_closedBall_zero_iff.mpr hu.le⟩,v)
      have hq : q ∈ puncturedDiscBase st.toThickened.genus st.genus_pos := hp
      have hth : st.baseMap (handleToEuc4 q) ∈ st.toThickened.thickening := by
        rw [st.thickening_eq]
        exact Or.inl ⟨_,⟨q,hq,rfl⟩,rfl⟩
      exact (Set.disjoint_left.mp hClear
        ⟨hth,bdyV2_stage_basePt_not_bdry' st hq hu⟩ hwall).elim
    · rintro hbad
      obtain ⟨i,_⟩ := Set.mem_iUnion.mp hbad
      exact i.elim0

/-- A finite certificate can be used uniformly for the mixed branch
family; all actual clearance conditions remain visible in its type. -/
structure CdxSolV3BSegmentCertificate (st : SmoothModelSurfaceStage4D b)
    (wall : Set M) where
  n : ℕ
  c : Fin n → Euc 2
  d : Fin n → ℝ
  D : Fin n → ℝ
  hd : ∀ i, 0 ≤ d i
  hD : ∀ i, d i < D i
  hRoom : ∀ i, closedBall (c i) (D i) ⊆ cdxAstraV3BOpenBase st.toThickened.genus
  hsep : ∀ i j, i ≠ j → Disjoint (closedBall (c i) (D i)) (closedBall (c j) (d j))
  hInner : ∀ i, ‖c i‖ + d i < (3/4 : ℝ)
  hTor : ∀ j, Disjoint (st.torusMap j '' modelPuncturedTorus4D) wall
  hChart : ∀ (u : Euc 2), ‖u‖ < 1 →
    (∀ j, punctureRadius st.toThickened.genus ≤ ‖u-punctureCenter st.toThickened.genus j‖) →
    ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u,v.1)) ∈ wall ↔
      u ∈ ⋃ i, cdxSolV3B_centerSegment (c i) (d i)

theorem CdxSolV3BSegmentCertificate.toStagePaths
    {st : SmoothModelSurfaceStage4D b} {wall : Set M}
    (H : CdxSolV3BSegmentCertificate st wall) : CdxAstraV3BStagePaths st wall :=
  cdxSolV3B_stagePaths_of_segment_charts st H.c H.d H.D H.hd H.hD
    H.hRoom H.hsep H.hInner H.hTor H.hChart


end StagePaths
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxSolV3B_centerSegment_sub_closedBall
#print axioms Poincare4DModern.Core.cdxSolV3B_segment_radial_exit
#print axioms Poincare4DModern.Core.cdxSolV3B_ball_minus_segment_joinedIn
#print axioms Poincare4DModern.Core.cdxSolV3B_stagePaths_of_segment_charts

#print axioms Poincare4DModern.Core.cdxSolV3B_stagePaths_of_openBody_clear
#print axioms Poincare4DModern.Core.CdxSolV3BSegmentCertificate.toStagePaths

#print axioms Poincare4DModern.Core.cdxSolV3B_stagePaths_of_local_segment_tests
