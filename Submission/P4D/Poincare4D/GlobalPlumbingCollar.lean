import Submission.P4D.Port436
import Submission.P4D.Poincare4D.GlobalSelfPlumbing
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section

/-!
An actual product collar of the retained outer marking in the compact global
self-plumbing quotient. Its image contains an open neighborhood of the whole
marking; no manifold structure on the rest of the quotient is assumed.
-/

noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.GlobalSelfPlumbing

namespace Poincare4D.GlobalPlumbingCollar

def collarBase (z : sphere (0 : Plane) 3) (t : unitInterval) : Plane :=
  (1 - (t : ℝ) / 3) • (z : Plane)

theorem norm_collarBase (z : sphere (0 : Plane) 3) (t : unitInterval) :
    ‖collarBase z t‖ = 3 - (t : ℝ) := by
  have ht := t.2.2
  rw [collarBase, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    mem_sphere_zero_iff_norm.mp z.2]
  ring

theorem collarBase_mem_outsideBase (z : sphere (0 : Plane) 3) (t : unitInterval) :
    collarBase z t ∈ outsideBase := by
  have ht0 := t.2.1
  have ht1 := t.2.2
  refine ⟨mem_closedBall_zero_iff.mpr (by rw [norm_collarBase]; linarith), ?_⟩
  have hd (b : Bool) : portRadius ≤ dist (collarBase z t) (center b) := by
    have h := dist_triangle (collarBase z t) (center b) 0
    rw [dist_zero_right, dist_zero_right, norm_center, norm_collarBase] at h
    norm_num [portRadius] at *
    linarith
  rintro (h | h)
  · exact (not_lt_of_ge (hd false)) (by simpa [GlobalSelfPlumbing.center] using h)
  · exact (not_lt_of_ge (hd true)) (by simpa [GlobalSelfPlumbing.center] using h)

def collarOutside : OuterTorus × unitInterval → Outside :=
  fun p => (⟨collarBase p.1.1 p.2, collarBase_mem_outsideBase p.1.1 p.2⟩, p.1.2)

theorem continuous_collarOutside : Continuous collarOutside := by
  exact (((continuous_const.sub
    ((continuous_subtype_val.comp continuous_snd).div_const 3)).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).subtype_mk _).prodMk
    (continuous_snd.comp continuous_fst)

theorem injective_collarOutside : Function.Injective collarOutside := by
  rintro ⟨⟨z, v⟩, s⟩ ⟨⟨w, u⟩, t⟩ h
  have hb : collarBase z s = collarBase w t :=
    congrArg (fun p : Outside => (p.1 : Plane)) h
  have hn := congrArg norm hb
  rw [norm_collarBase, norm_collarBase] at hn
  have hst : s = t := Subtype.ext (by linarith)
  subst t
  have hz : z = w := by
    apply Subtype.ext
    exact (smul_right_injective Plane (by have := s.2.2; linarith : (1 - (s : ℝ) / 3) ≠ 0)) hb
  have hv : v = u := congrArg (fun p : Outside => p.2) h
  subst w
  subst u
  rfl

theorem isClosedEmbedding_collarOutside : IsClosedEmbedding collarOutside :=
  continuous_collarOutside.isClosedEmbedding injective_collarOutside

def collar (negative : Bool) : OuterTorus × unitInterval → Space negative :=
  outsideInclusion negative ∘ collarOutside

theorem isClosedEmbedding_collar (negative : Bool) : IsClosedEmbedding (collar negative) :=
  (isClosedEmbedding_outsideInclusion negative).comp isClosedEmbedding_collarOutside

@[simp] theorem collar_zero (negative : Bool) (p : OuterTorus) :
    collar negative (p, 0) = outerMark negative p := by
  simp [collar, collarOutside, collarBase, outerMark, outerMarkOutside]

theorem collarOutside_ne_outsidePorts (p : OuterTorus × unitInterval) (a : Ports) :
    collarOutside p ≠ outsidePorts a := by
  intro h
  have he := congrArg (fun q : Outside => ‖(q.1 : Plane)‖) h
  change ‖collarBase p.1.1 p.2‖ = ‖center a.1 + (a.2.1 : Plane)‖ at he
  have hb := norm_add_le (center a.1) (a.2.1 : Plane)
  rw [norm_center, mem_sphere_zero_iff_norm.mp a.2.1.2] at hb
  rw [norm_collarBase] at he
  have ht := p.2.2.2
  norm_num [portRadius] at *
  linarith

theorem disjoint_collar_localInclusion (negative : Bool) :
    Disjoint (range (collar negative)) (range (localInclusion negative)) := by
  rw [disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  obtain ⟨a, _, ha⟩ :=
    (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts injective_outsidePorts
      q (collarOutside p)).mp hq
  exact collarOutside_ne_outsidePorts p a ha.symm

def outerOpen : Set Outside := {p | 2 < ‖(p.1 : Plane)‖}

theorem isOpen_outerOpen : IsOpen outerOpen :=
  isOpen_lt continuous_const ((continuous_subtype_val.comp continuous_fst).norm)

theorem outsidePorts_not_mem_outerOpen (a : Ports) : outsidePorts a ∉ outerOpen := by
  intro h
  change 2 < ‖center a.1 + (a.2.1 : Plane)‖ at h
  have hb := norm_add_le (center a.1) (a.2.1 : Plane)
  rw [norm_center, mem_sphere_zero_iff_norm.mp a.2.1.2] at hb
  norm_num [portRadius] at *
  linarith

def outerNeighborhood (negative : Bool) : Set (Space negative) :=
  outsideInclusion negative '' outerOpen

theorem preimage_outerNeighborhood (negative : Bool) :
    adjunctionMk (localPorts negative) outsidePorts ⁻¹' outerNeighborhood negative =
      Sum.inr '' outerOpen := by
  ext p
  cases p with
  | inl q =>
    constructor
    · rintro ⟨x, hx, he⟩
      obtain ⟨a, _, ha⟩ :=
        (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts injective_outsidePorts
          q x).mp he.symm
      exact (outsidePorts_not_mem_outerOpen a (ha ▸ hx)).elim
    · rintro ⟨_, _, h⟩
      cases h
  | inr x =>
    constructor
    · rintro ⟨y, hy, he⟩
      have hyx := (isClosedEmbedding_outsideInclusion negative).injective he
      exact ⟨x, hyx ▸ hy, rfl⟩
    · rintro ⟨y, hy, he⟩
      cases he
      exact ⟨x, hy, rfl⟩

theorem isOpen_outerNeighborhood (negative : Bool) : IsOpen (outerNeighborhood negative) := by
  rw [← (isQuotientMap_adjunctionMk (localPorts negative) outsidePorts).isCoinducing.isOpen_preimage,
    preimage_outerNeighborhood]
  exact isOpenMap_inr _ isOpen_outerOpen

theorem outerMark_mem_outerNeighborhood (negative : Bool) (p : OuterTorus) :
    outerMark negative p ∈ outerNeighborhood negative := by
  refine ⟨outerMarkOutside p, ?_, rfl⟩
  change 2 < ‖(p.1 : Plane)‖
  rw [mem_sphere_zero_iff_norm.mp p.1.2]
  norm_num

/-- The actual inverse radial coordinates on the open outer strip. -/
theorem outerOpen_subset_range_collarOutside : outerOpen ⊆ range collarOutside := by
  intro x hx
  let n : ℝ := ‖(x.1 : Plane)‖
  have hlo : 2 < n := hx
  have hhi : n ≤ 3 := mem_closedBall_zero_iff.mp x.1.2.1
  have hn : 0 < n := by linarith
  let z : sphere (0 : Plane) 3 := ⟨(3 / n) • (x.1 : Plane), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hn)]
    exact div_mul_cancel₀ 3 hn.ne'⟩
  let t : unitInterval := ⟨3 - n, by constructor <;> linarith⟩
  refine ⟨((z, x.2), t), ?_⟩
  apply Prod.ext
  · apply Subtype.ext
    change (1 - (3 - n) / 3) • ((3 / n) • (x.1 : Plane)) = (x.1 : Plane)
    rw [smul_smul]
    have hscalar : (1 - (3 - n) / 3) * (3 / n) = 1 := by
      field_simp [hn.ne']
      ring
    rw [hscalar, one_smul]
  · rfl

theorem outerNeighborhood_subset_range_collar (negative : Bool) :
    outerNeighborhood negative ⊆ range (collar negative) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨p, hp⟩ := outerOpen_subset_range_collarOutside hx
  exact ⟨p, congrArg (outsideInclusion negative) hp⟩

/-- This closed product embedding is a genuine outer collar: its image
contains an open neighborhood of every point of the retained marking. -/
theorem outerMark_subset_interior_range_collar (negative : Bool) :
    range (outerMark negative) ⊆ interior (range (collar negative)) := by
  rintro _ ⟨p, rfl⟩
  exact (isOpen_outerNeighborhood negative).subset_interior_iff.mpr
    (outerNeighborhood_subset_range_collar negative) (outerMark_mem_outerNeighborhood negative p)

def collarHomeomorph (negative : Bool) :
    OuterTorus × unitInterval ≃ₜ range (collar negative) :=
  (isClosedEmbedding_collar negative).isEmbedding.toHomeomorph

end Poincare4D.GlobalPlumbingCollar
