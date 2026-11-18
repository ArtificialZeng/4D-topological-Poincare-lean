import B7ScaleRooms

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Topology Metric
open scoped ContinuousMap
namespace Poincare4D.B7IdentityScale

open FiniteBranchingPlumbingTower (LevelTree)
open B7Thinning B7RetainedScale B7OuterCollar
open B7AngularRepair (Rooms)
open B7Parent (NormalDisk)
open DifferentialGeometry.Topology

variable {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q}

structure Band (W : OuterRooms I) (k : RootPort Q) (E : Extension Q k) where
  width : ℝ
  pos : 0 < width
  lower : (rootRooms Q).radius k - (W k).value/2 < (rootRooms Q).radius k - 2*width
  upper : (rootRooms Q).radius k + 2*width < E.rooms.radius k

def chooseBand (W : OuterRooms I) (k : RootPort Q) (E : Extension Q k) {η : ℝ} (hη : 0 < η) :
    Band W k E := by
  let R := (rootRooms Q).radius k
  let a := min ((W k).value/8) (min ((E.rooms.radius k-R)/4) (η/4))
  have hW := (W k).pos
  have hS := E.larger
  have ha : 0 < a := lt_min (by positivity) (lt_min (by linarith) (by positivity))
  have hl : a ≤ (W k).value/8 := min_le_left _ _
  have hu : a ≤ (E.rooms.radius k-R)/4 := (min_le_right _ _).trans (min_le_left _ _)
  exact ⟨a,ha,by linarith,by linarith⟩

theorem chooseBand_support_lt (W : OuterRooms I) (k : RootPort Q) (E : Extension Q k)
    {η : ℝ} (hη : 0 < η) : 2*(chooseBand W k E hη).width < η := by
  have h : (chooseBand W k E hη).width ≤ η/4 :=
    (min_le_right _ _).trans (min_le_right _ _)
  linarith

variable {E : Extension Q k} (A : Band W k E)

abbrev R (k : RootPort Q) := (rootRooms Q).radius k

theorem support_above_mark : delta Q k < R k-2*A.width := by
  linarith [A.lower,(W k).separate,(W k).pos,(I k).pos]

def bump (z : ℂ) : ℝ :=
  (1 - weight (R k-2*A.width) (R k-A.width) z) *
    weight (R k+A.width) (R k+2*A.width) z

theorem bump_bounds (z : ℂ) : 0 ≤ bump A z ∧ bump A z ≤ 1 := by
  obtain ⟨ha,hb⟩ := weight_bounds (R k-2*A.width) (R k-A.width) z
  obtain ⟨hc,hd⟩ := weight_bounds (R k+A.width) (R k+2*A.width) z
  exact ⟨mul_nonneg (sub_nonneg.mpr hb) hc,
    (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hb)).trans (by simp; linarith)⟩

theorem bump_zero_lower {z : ℂ} (hz : ‖z‖ ≤ R k-2*A.width) : bump A z = 0 := by
  have hx : 0 ≤ R k-2*A.width := (B7AngularRepair.port_delta_pos Q k).le.trans (support_above_mark A).le
  rw [bump,weight_one hx (by linarith [A.pos]) hz,sub_self,zero_mul]

theorem bump_zero_upper {z : ℂ} (hz : R k+2*A.width ≤ ‖z‖) : bump A z = 0 := by
  have hx : 0 ≤ R k+A.width := by
    linarith [A.pos,B7AngularRepair.port_delta_pos Q k,(rootRooms Q).lower k]
  rw [bump,weight_zero hx (by linarith [A.pos]) hz,mul_zero]

theorem bump_one {z : ℂ} (hl : R k-A.width ≤ ‖z‖) (hu : ‖z‖ ≤ R k+A.width) :
    bump A z = 1 := by
  have hx : 0 ≤ R k-2*A.width := (B7AngularRepair.port_delta_pos Q k).le.trans (support_above_mark A).le
  have hy : 0 ≤ R k+A.width := by linarith [hx,A.pos]
  rw [bump,weight_zero hx (by linarith [A.pos]) hl,weight_one hy (by linarith [A.pos]) hu,
    sub_zero,mul_one]

private def correction (c : ℝ) (p : RootPositive Q) : ℝ := by
  classical
  exact if h : p ∈ carrier E.rooms k then
    bump A (coords E.rooms k ⟨p,h⟩).2.val * (c - (replacement (rootRooms Q)).scale p)
  else 0

private theorem correction_on (c : ℝ) (p : carrier E.rooms k) :
    correction A c p.val =
      bump A (coords E.rooms k p).2.val * (c - (replacement (rootRooms Q)).scale p.val) :=
  dite_eq_left p.property

private theorem correction_off (c : ℝ) {p : RootPositive Q} (hp : p ∉ carrier E.rooms k) :
    correction A c p = 0 := dite_eq_right hp

private theorem correction_zero_outside_open (c : ℝ) {p : RootPositive Q}
    (hp : p ∉ openCarrier E.rooms k) : correction A c p = 0 := by
  by_cases hc : p ∈ carrier E.rooms k
  · let x : carrier E.rooms k := ⟨p,hc⟩
    have hr : E.rooms.radius k ≤ ‖(coords E.rooms k x).2.val‖ := by
      by_contra! h
      apply hp
      have hp' := (point_open_iff E.rooms k (coords E.rooms k x)).2 h
      rw [point_coords E.rooms k x] at hp'
      exact hp'
    rw [correction_on A c x,bump_zero_upper A (A.upper.le.trans hr),zero_mul]
  · exact correction_off A c hc

private theorem continuous_correction (c : ℝ) : Continuous (correction A c) := by
  let D := E.rooms
  have hS : ContinuousOn (correction A c) (carrier D k) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hz : Continuous (fun p : carrier D k => (coords D k p).2.val) :=
      continuous_subtype_val.comp (continuous_coords D k).snd
    have hw : Continuous (bump A) :=
      (continuous_const.sub (weight_smooth _ _).continuous).mul (weight_smooth _ _).continuous
    have hbase := (replacement (rootRooms Q)).scale.continuous.comp
      (continuous_subtype_val : Continuous (Subtype.val : carrier D k → RootPositive Q))
    convert (hw.comp hz).mul (continuous_const.sub hbase) using 1
    funext p
    exact correction_on A c p
  have hT : ContinuousOn (correction A c) (openCarrier D k)ᶜ :=
    continuousOn_const.congr (fun _ hp => correction_zero_outside_open A c hp)
  have hu : carrier D k ∪ (openCarrier D k)ᶜ = univ := by
    ext p
    simp only [mem_union,mem_compl_iff,mem_univ,iff_true]
    by_cases h : p ∈ openCarrier D k
    · exact Or.inl (openCarrier_subset D k h)
    · exact Or.inr h
  have h := hS.union_of_isClosed hT (closed_carrier D k) (open_openCarrier D k).isClosed_compl
  rw [hu,continuousOn_univ] at h
  exact h

def scaleFun (c : ℝ) (p : RootPositive Q) : ℝ :=
  (replacement (rootRooms Q)).scale p + correction A c p

theorem scale_at (c : ℝ) (q : loopCircle × NormalDisk (E.rooms.radius k)) :
    scaleFun A c (point E.rooms k q) =
      let b := (replacement (rootRooms Q)).scale (point E.rooms k q)
      b + bump A q.2.val * (c-b) := by
  let p : carrier E.rooms k := ⟨point E.rooms k q,point_mem E.rooms k q⟩
  change _ + correction A c p.val = _
  rw [correction_on A c p,coords_point]

theorem scale_off (c : ℝ) {p : RootPositive Q} (hp : p ∉ carrier E.rooms k) :
    scaleFun A c p = (replacement (rootRooms Q)).scale p := by
  rw [scaleFun,correction_off A c hp,add_zero]

theorem scale_off_band (c : ℝ) (q : loopCircle × NormalDisk (E.rooms.radius k))
    (hq : ‖q.2.val‖ ≤ R k-2*A.width ∨ R k+2*A.width ≤ ‖q.2.val‖) :
    scaleFun A c (point E.rooms k q) = (replacement (rootRooms Q)).scale (point E.rooms k q) := by
  rw [scale_at A c q]
  rcases hq with hq | hq
  · simp [bump_zero_lower A hq]
  · simp [bump_zero_upper A hq]

theorem scale_constant (c : ℝ) (q : loopCircle × NormalDisk (E.rooms.radius k))
    (hl : R k-A.width ≤ ‖q.2.val‖) (hu : ‖q.2.val‖ ≤ R k+A.width) :
    scaleFun A c (point E.rooms k q) = c := by
  rw [scale_at A c q,bump_one A hl hu]
  simp

theorem scale_bounds_and_locus {c : ℝ} (hc : 0 < c) (hc' : c < 1) (p : RootPositive Q) :
    (0 < scaleFun A c p ∧ scaleFun A c p ≤ 1) ∧
      (scaleFun A c p = 1 ↔ p ∈ Retained Q) := by
  let D := E.rooms
  let d := replacement (rootRooms Q)
  by_cases hp : p ∈ carrier D k
  · let q := coords D k ⟨p,hp⟩
    have hpoint : point D k q = p := point_coords D k ⟨p,hp⟩
    by_cases hr : ‖q.2.val‖ ≤ R k-2*A.width
    · have he := scale_off_band A c q (Or.inl hr)
      rw [hpoint] at he
      rw [he]
      exact ⟨⟨d.pos p,d.le_one p⟩,d.eq_one p⟩
    · have hn : p ∉ Retained Q := by
        rw [← hpoint,point_retained_iff]
        intro h
        apply hr
        have hd := support_above_mark A
        change ‖q.2.val‖ ≤ delta Q k/2 at h
        linarith [B7AngularRepair.port_delta_pos Q k]
      have hb : d.scale p < 1 := lt_of_le_of_ne (d.le_one p) (fun h => hn ((d.eq_one p).mp h))
      let w := bump A q.2.val
      have hread : scaleFun A c p = d.scale p + w*(c-d.scale p) := by
        rw [← hpoint]
        exact scale_at A c q
      have hwb := bump_bounds A q.2.val
      have hstrict : scaleFun A c p < 1 := by
        rw [hread]
        have e : d.scale p + w*(c-d.scale p) = (1-w)*d.scale p+w*c := by ring
        rw [e]
        by_cases hz : w = 0
        · simpa [hz] using hb
        · have hwpos : 0 < w := lt_of_le_of_ne hwb.1 (Ne.symm hz)
          have h₁ := mul_le_mul_of_nonneg_left hb.le (sub_nonneg.mpr hwb.2)
          have h₂ := mul_lt_mul_of_pos_left hc' hwpos
          linarith
      refine ⟨⟨?_,hstrict.le⟩,iff_of_false hstrict.ne hn⟩
      rw [hread]
      exact blend_bounds ⟨d.pos p,d.le_one p⟩ ⟨hc,hc'.le⟩ hwb |>.1
  · rw [scale_off A c hp]
    exact ⟨⟨d.pos p,d.le_one p⟩,d.eq_one p⟩

def patchedScale {c : ℝ} (hc : 0 < c) (hc' : c < 1) : RootScale Q (Retained Q) :=
  ⟨⟨scaleFun A c,(replacement (rootRooms Q)).scale.continuous.add (continuous_correction A c)⟩,
    fun p => (scale_bounds_and_locus A hc hc' p).1.1,
    fun p => (scale_bounds_and_locus A hc hc' p).1.2,
    fun p => (scale_bounds_and_locus A hc hc' p).2⟩

end Poincare4D.B7IdentityScale
