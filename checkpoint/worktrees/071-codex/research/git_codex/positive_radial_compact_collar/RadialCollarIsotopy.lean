import RadialCollarHomeomorph
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Support

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped NNReal
namespace Poincare4D.PositiveRadialCompactCollar

abbrev Time := Set.Icc (0 : ℝ) 1

def interpolatedRadius (p : Parameters) (s : Time) : ℝ :=
  (1 - (s : ℝ)) * p.a + (s : ℝ) * p.b

theorem interpolatedRadius_mem (p : Parameters) (s : Time) :
    interpolatedRadius p s ∈ Ioo 0 p.outer := by
  exact (convex_Ioo (𝕜 := ℝ) 0 p.outer)
    ⟨p.a_pos, p.a_lt_outer⟩ ⟨p.b_pos, p.b_lt_outer⟩
    (sub_nonneg.mpr s.property.2) s.property.1 (by ring)

def Parameters.interpolate (p : Parameters) (s : Time) : Parameters :=
  ⟨(p.a, interpolatedRadius p s, p.outer), p.a_pos,
    (interpolatedRadius_mem p s).1, p.a_lt_outer, (interpolatedRadius_mem p s).2⟩

@[simp] theorem Parameters.interpolate_a (p : Parameters) (s : Time) :
    (p.interpolate s).a = p.a := rfl
@[simp] theorem Parameters.interpolate_b (p : Parameters) (s : Time) :
    (p.interpolate s).b = interpolatedRadius p s := rfl
@[simp] theorem Parameters.interpolate_outer (p : Parameters) (s : Time) :
    (p.interpolate s).outer = p.outer := rfl

theorem continuous_interpolatedRadius :
    Continuous (fun z : Parameters × Time => interpolatedRadius z.1 z.2) := by
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
    (Parameters.continuous_a.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_snd).mul
        (Parameters.continuous_b.comp continuous_fst))

theorem Parameters.continuous_interpolate :
    Continuous (fun z : Parameters × Time => z.1.interpolate z.2) := by
  exact ((continuous_a.comp continuous_fst).prodMk
    (continuous_interpolatedRadius.prodMk (continuous_outer.comp continuous_fst))).subtype_mk _

/-- The marked-radius interpolation gives actual homeomorphisms at all times. -/
def isotopy (p : Parameters) (s : Time) : ℝ≥0 ≃ₜ ℝ≥0 :=
  homeomorph (p.interpolate s)

theorem continuous_isotopy :
    Continuous (fun z : Parameters × Time × ℝ≥0 => isotopy z.1 z.2.1 z.2.2) := by
  exact continuous_homeomorph.comp
    ((Parameters.continuous_interpolate.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))

theorem continuous_isotopy_symm :
    Continuous (fun z : Parameters × Time × ℝ≥0 => (isotopy z.1 z.2.1).symm z.2.2) := by
  exact continuous_homeomorph_symm.comp
    ((Parameters.continuous_interpolate.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))

@[simp] theorem isotopy_zero (p : Parameters) :
    isotopy p ⟨0, by norm_num⟩ = Homeomorph.refl ℝ≥0 := by
  apply homeomorph_diagonal
  simp [interpolatedRadius]

@[simp] theorem isotopy_one (p : Parameters) :
    isotopy p ⟨1, by norm_num⟩ = homeomorph p := by
  have hp : p.interpolate ⟨1, by norm_num⟩ = p := by
    apply Subtype.ext
    simp [Parameters.interpolate, interpolatedRadius, Parameters.a,
      Parameters.b, Parameters.outer]
  rw [isotopy, hp]

theorem isotopy_fixed (p : Parameters) (s : Time) (r : ℝ≥0)
    (hr : p.outer ≤ (r : ℝ)) : isotopy p s r = r :=
  homeomorph_fixed (p.interpolate s) r hr

theorem isotopy_threshold (p : Parameters) (s : Time) (r : ℝ≥0) :
    (isotopy p s r : ℝ) ≤ interpolatedRadius p s ↔ (r : ℝ) ≤ p.a :=
  homeomorph_le_b_iff (p.interpolate s) r

def Parameters.outerRadius (p : Parameters) : ℝ≥0 :=
  ⟨p.outer, le_of_lt (p.a_pos.trans p.a_lt_outer)⟩

/-- A single spatial compact interval contains the support at every time. -/
theorem isotopy_displacement_tsupport_subset (p : Parameters) (s : Time) :
    tsupport (fun r : ℝ≥0 => (isotopy p s r : ℝ) - (r : ℝ)) ⊆
      Icc 0 p.outerRadius := by
  apply closure_minimal _ isClosed_Icc
  intro r hr
  refine ⟨zero_le, ?_⟩
  by_contra hn
  have houter : p.outer ≤ (r : ℝ) := le_of_lt (lt_of_not_ge hn)
  exact hr (sub_eq_zero.mpr (congrArg (fun x : ℝ≥0 => (x : ℝ))
    (isotopy_fixed p s r houter)))

theorem isotopy_displacement_hasCompactSupport (p : Parameters) (s : Time) :
    HasCompactSupport (fun r : ℝ≥0 => (isotopy p s r : ℝ) - (r : ℝ)) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (isotopy_displacement_tsupport_subset p s)

end Poincare4D.PositiveRadialCompactCollar
