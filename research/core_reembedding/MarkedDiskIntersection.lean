import MarkedAuxiliaryDisk
import MarkedFingerModel

/-! Whole-source intersection calculation for the marked auxiliary disk.
The marked boundary arc is fixed for every time. The unique initial interior
intersection follows the specified exit arc and disappears through that arc.
No absence-of-other-sheets hypothesis is used in this explicit model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.CoreReembedding.MarkedDiskIntersection

open Set Metric Topology KinkyPlumbing
open RelativeConnectedFinger (a a_pos)
open MarkedAuxiliaryDisk

/-- An equality with the disk is classified against every point of the whole
connected source, including the cutoff region. -/
theorem whole_intersection_iff (c : ℝ) (z : Plane) (p : Disk) :
    MarkedFinger.map c z = diskMap p ↔
      (z = ConnectedFinger.negativeSource (b + p.1) ∧ (p.2 : ℝ) = 0) ∨
      (z = ConnectedFinger.positiveSource (b + p.1) ∧
        (p.1 : ℝ) * (p.2 : ℝ) = 0 ∧
        (p.2 : ℝ) = 2 * ((b + (p.1 : ℝ)) ^ 2 + a) - c) := by
  have hcut : RelativeConnectedFinger.cutoffY (b + (p.1 : ℝ)) = 1 :=
    RelativeConnectedFinger.cutoffY.one_of_mem_closedBall (by
      simpa [RelativeConnectedFinger.cutoffY] using height_in_plateau p.1)
  constructor
  · intro he
    have hx := congrArg (fun v : Ambient => v.1.re) he
    have hy := congrArg (fun v : Ambient => v.1.im) he
    have hz := congrArg (fun v : Ambient => v.2.re) he
    have hw := congrArg (fun v : Ambient => v.2.im) he
    simp only [MarkedFinger.map_fst_re, MarkedFinger.map_fst_im,
      MarkedFinger.map_snd_re, MarkedFinger.map_snd_im, diskMap,
      ContinuousMap.coe_mk, raw] at hx hy hz hw
    change z.re ^ 2 = 1 at hx
    change z.im = b + (p.1 : ℝ) at hy
    change z.re * (z.re ^ 2 - 1) = (p.1 : ℝ) * (p.2 : ℝ) at hz
    change z.re * (z.im ^ 2 + a) - c * MarkedFinger.weight z =
      -((b + (p.1 : ℝ)) ^ 2 + a) + (p.2 : ℝ) at hw
    rcases sq_eq_one_iff.mp hx with hx | hx
    · have hez : z = ConnectedFinger.positiveSource (b + (p.1 : ℝ)) :=
        Complex.ext (by simpa using hx) (by simpa using hy)
      refine Or.inr ⟨hez, ?_, ?_⟩
      · simpa [hx] using hz.symm
      · rw [MarkedFinger.weight_of_re_one hx, hy, hcut, hx] at hw
        linarith
    · have hez : z = ConnectedFinger.negativeSource (b + (p.1 : ℝ)) :=
        Complex.ext (by simpa using hx) (by simpa using hy)
      refine Or.inl ⟨hez, ?_⟩
      rw [MarkedFinger.weight_of_re_neg_one hx, hy, hx] at hw
      linarith
  · rintro (⟨rfl, hq⟩ | ⟨rfl, huq, hq⟩)
    · rw [MarkedFinger.negative_read]
      apply Prod.ext <;> apply Complex.ext <;> simp [diskMap, raw, hq]
    · rw [MarkedFinger.positive_read, hcut]
      refine Prod.ext ?_ ?_
      · rfl
      · refine Complex.ext huq.symm ?_
        change (b + (p.1 : ℝ)) ^ 2 + a - c * 1 =
          -((b + (p.1 : ℝ)) ^ 2 + a) + (p.2 : ℝ)
        linarith

/-- The lower edge lies on exactly the same negative source arc at all times. -/
theorem marked_boundary_fixed (c : ℝ) (u : Icc (-b / 16) (b / 16)) :
    MarkedFinger.map c (ConnectedFinger.negativeSource (b + u)) =
      diskMap (lowerPoint u) :=
  (whole_intersection_iff c _ _).2 (Or.inl ⟨rfl, rfl⟩)

/-- Away from the marked edge there is at most one intersection with the
whole source, and its exact position is given without an existential premise. -/
theorem off_edge_intersection_iff (c : ℝ) (z : Plane) (p : Disk)
    (hq : 0 < (p.2 : ℝ)) :
    MarkedFinger.map c z = diskMap p ↔
      (p.1 : ℝ) = 0 ∧ z = ConnectedFinger.positiveSource b ∧
        (p.2 : ℝ) = 5 * a / 2 - c := by
  rw [whole_intersection_iff]
  constructor
  · rintro (⟨_, he⟩ | ⟨hz, huq, he⟩)
    · exact False.elim (hq.ne' he)
    · have hu : (p.1 : ℝ) = 0 := (mul_eq_zero.mp huq).resolve_right hq.ne'
      refine ⟨hu, by simpa [hu] using hz, ?_⟩
      rw [hu, add_zero, b_sq] at he
      linarith
  · rintro ⟨hu, hz, he⟩
    apply Or.inr
    refine ⟨by simpa [hu] using hz, by simp [hu], ?_⟩
    rw [hu, add_zero, b_sq, he]
    ring

/-- The actual initial intersection is the first point of the prescribed arc. -/
theorem initial_interior_intersection :
    MarkedFinger.map 0 (ConnectedFinger.positiveSource b) = diskMap (exitArc 0) := by
  apply (off_edge_intersection_iff 0 _ _ (exitArc_interior (by norm_num)).2.2.1).2
  refine ⟨rfl, rfl, ?_⟩
  simp [exitArc, arcPoint]

/-- Until the endpoint, the intersection follows the specified embedded arc. -/
theorem intersection_tracks_exitArc (t : unitInterval) :
    MarkedFinger.map ((t : ℝ) * (5 * a / 2)) (ConnectedFinger.positiveSource b) =
      diskMap (exitArc t) := by
  apply (whole_intersection_iff _ _ _).2
  apply Or.inr
  refine ⟨by simp [exitArc, arcPoint], by simp [exitArc, arcPoint], ?_⟩
  change (1 - (t : ℝ)) * (5 * a / 2) = 2 * ((b + 0) ^ 2 + a) - _
  rw [add_zero, b_sq]
  ring

/-- At the exit time the incoming sheet meets the fixed marked boundary arc. -/
theorem exit_is_double_point :
    MarkedFinger.map (5 * a / 2) (ConnectedFinger.positiveSource b) =
      MarkedFinger.map (5 * a / 2) (ConnectedFinger.negativeSource b) := by
  calc
    _ = diskMap (exitArc 1) := by simpa using intersection_tracks_exitArc 1
    _ = diskMap (lowerPoint ⟨0, by constructor <;> linarith [b_pos]⟩) :=
      congrArg diskMap exitArc_end
    _ = _ := by simpa using (marked_boundary_fixed (5 * a / 2)
      ⟨0, by constructor <;> linarith [b_pos]⟩).symm

/-- After the intersection passes the marked edge there are no intersections
anywhere off that edge; in particular the full disk interior is disjoint. -/
theorem final_off_edge_disjoint (z : Plane) (p : Disk) (hq : 0 < (p.2 : ℝ)) :
    MarkedFinger.map MarkedFinger.maximum z ≠ diskMap p := by
  intro he
  have hh := ((off_edge_intersection_iff _ _ _ hq).1 he).2.2
  unfold MarkedFinger.maximum at hh
  change (p.2 : ℝ) = 5 * a / 2 - 21 * a / 8 at hh
  linarith [a_pos]

/-- At the final time even the disk boundary has no incidental contact
with the other sheet. The whole intersection is the prescribed fixed arc. -/
theorem final_whole_intersection_iff (z : Plane) (p : Disk) :
    MarkedFinger.map MarkedFinger.maximum z = diskMap p ↔
      z = ConnectedFinger.negativeSource (b + p.1) ∧ (p.2 : ℝ) = 0 := by
  rw [whole_intersection_iff]
  constructor
  · rintro (h | ⟨_, _, hq⟩)
    · exact h
    · have hu := p.1.property
      have hy0 : 0 ≤ b + (p.1 : ℝ) := by linarith [hu.1, b_pos]
      have hy1 : b + (p.1 : ℝ) ≤ 17 * b / 16 := by linarith [hu.2]
      have hsq : (b + (p.1 : ℝ)) ^ 2 ≤ (17 * b / 16) ^ 2 :=
        (sq_le_sq₀ hy0 (by linarith [b_pos])).2 hy1
      have hq0 := p.2.property.1
      norm_num [b, a, MarkedFinger.maximum, MarkedFinger.a] at hsq hq
      exact False.elim (by nlinarith)
  · exact Or.inl

end Poincare4D.CoreReembedding.MarkedDiskIntersection
