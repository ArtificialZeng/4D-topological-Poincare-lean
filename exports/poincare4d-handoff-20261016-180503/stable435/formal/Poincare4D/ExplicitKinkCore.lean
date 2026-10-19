import Poincare4D.FiniteShrinking
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# An actual polynomial core with exactly one double point

The sphere map `(x,y,z) ↦ (x,y,xz,s yz)`, for nonzero `s`, has precisely one
nontrivial fiber, its two poles. Restricting to an actual embedded source disk
containing both poles produces a genuine disk map with that double point and
an injective boundary. This is core geometry, not yet a four-dimensional kinky
handle, a framed attaching pair, or a proof of its regular-neighborhood type.
-/

noncomputable section

namespace Poincare4D.ExplicitKinkCore

open Set Metric Topology
open DifferentialGeometry.Topology
open scoped ContDiff

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev S2 := sphere (0 : E3) 1

/-- The actual ambient polynomial, retaining its transverse parameter. -/
def polynomial (s : ℝ) (x : E3) : E4 :=
  WithLp.toLp 2 ![x 0, x 1, x 0 * x 2, s * x 1 * x 2]

@[simp] theorem polynomial_zero_coord (s : ℝ) (x : E3) : polynomial s x 0 = x 0 := rfl
@[simp] theorem polynomial_one_coord (s : ℝ) (x : E3) : polynomial s x 1 = x 1 := rfl
@[simp] theorem polynomial_two_coord (s : ℝ) (x : E3) : polynomial s x 2 = x 0 * x 2 := rfl
@[simp] theorem polynomial_three_coord (s : ℝ) (x : E3) :
    polynomial s x 3 = s * x 1 * x 2 := rfl

theorem polynomial_contDiff (s : ℝ) : ContDiff ℝ ∞ (polynomial s) := by
  have hi (i : Fin 3) : ContDiff ℝ ∞ (fun x : E3 => x i) := contDiff_piLp_apply 2
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun x : E3 => x 0)
    exact hi 0
  · change ContDiff ℝ ∞ (fun x : E3 => x 1)
    exact hi 1
  · change ContDiff ℝ ∞ (fun x : E3 => x 0 * x 2)
    exact (hi 0).mul (hi 2)
  · change ContDiff ℝ ∞ (fun x : E3 => s * x 1 * x 2)
    exact (contDiff_const.mul (hi 1)).mul (hi 2)

def north : S2 := ⟨EuclideanSpace.single 2 1, by simp⟩
def south : S2 := ⟨-EuclideanSpace.single 2 1, by simp⟩
def equator : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩

theorem north_ne_south : north ≠ south := by
  intro h
  have hc := congrArg (fun x : S2 => x.1 2) h
  norm_num [north, south] at hc

def core (s : ℝ) (x : S2) : E4 := polynomial s x.1

theorem core_continuous (s : ℝ) : Continuous (core s) :=
  (polynomial_contDiff s).continuous.comp continuous_subtype_val

@[simp] theorem core_north (s : ℝ) : core s north = 0 := by
  ext i
  fin_cases i <;> simp [core, polynomial, north]

@[simp] theorem core_south (s : ℝ) : core s south = 0 := by
  ext i
  fin_cases i <;> simp [core, polynomial, south]

theorem eq_pole_of_first_coordinates_zero (x : S2) (h0 : x.1 0 = 0) (h1 : x.1 1 = 0) :
    x = north ∨ x = south := by
  have hn : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hsq := EuclideanSpace.real_norm_sq_eq x.1
  have hz : (x.1 2) ^ 2 = 1 := by
    simpa [Fin.sum_univ_succ, h0, h1, hn] using hsq.symm
  rcases sq_eq_one_iff.mp hz with hz | hz
  · left
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [north, h0, h1, hz]
  · right
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [south, h0, h1, hz]

/-- No hidden extra double fibers: all collisions are precisely the two poles. -/
theorem core_eq_iff (s : ℝ) (hs : s ≠ 0) (x y : S2) :
    core s x = core s y ↔
      x = y ∨ (x = north ∧ y = south) ∨ (x = south ∧ y = north) := by
  constructor
  · intro h
    by_cases hxy : x = y
    · exact Or.inl hxy
    have h0 : x.1 0 = y.1 0 := congrArg (fun z : E4 => z 0) h
    have h1 : x.1 1 = y.1 1 := congrArg (fun z : E4 => z 1) h
    have h2 : x.1 0 * x.1 2 = y.1 0 * y.1 2 := congrArg (fun z : E4 => z 2) h
    have h3 : s * x.1 1 * x.1 2 = s * y.1 1 * y.1 2 :=
      congrArg (fun z : E4 => z 3) h
    have hz : x.1 2 ≠ y.1 2 := by
      intro hz
      apply hxy
      apply Subtype.ext
      ext i
      fin_cases i <;> assumption
    have hx0 : x.1 0 = 0 := by
      have hm : x.1 0 * (x.1 2 - y.1 2) = 0 := by rw [← h0] at h2; nlinarith
      exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hz)
    have hx1 : x.1 1 = 0 := by
      have hm : s * x.1 1 * (x.1 2 - y.1 2) = 0 := by rw [← h1] at h3; nlinarith
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right
        (sub_ne_zero.mpr hz))).resolve_left hs
    have hy0 : y.1 0 = 0 := h0.symm.trans hx0
    have hy1 : y.1 1 = 0 := h1.symm.trans hx1
    rcases eq_pole_of_first_coordinates_zero x hx0 hx1 with hx | hx <;>
      rcases eq_pole_of_first_coordinates_zero y hy0 hy1 with hy | hy
    · exact False.elim (hxy (hx.trans hy.symm))
    · exact Or.inr (Or.inl ⟨hx, hy⟩)
    · exact Or.inr (Or.inr ⟨hx, hy⟩)
    · exact False.elim (hxy (hx.trans hy.symm))
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- An actual closed disk in the source sphere contains both preimages
strictly inside. Its complement is nonempty; the construction uses a genuine
puncture chart, not a supplied disk-recognition assertion. -/
theorem exists_source_disk :
    ∃ c : EmbeddedClosedCell 2 S2,
      north ∈ c.interiorSet ∧ south ∈ c.interiorSet ∧ c.carrier ≠ univ := by
  have hK : IsCompact ({north, south} : Set S2) := (isCompact_singleton).union isCompact_singleton
  have hproper : ({north, south} : Set S2) ≠ univ := by
    intro h
    have he : equator ∈ ({north, south} : Set S2) := h ▸ mem_univ _
    simp only [mem_insert_iff, mem_singleton_iff] at he
    rcases he with he | he <;>
      have hc := congrArg (fun x : S2 => x.1 0) he <;>
      norm_num [equator, north, south] at hc
  obtain ⟨c, hc, hcp⟩ := exists_embeddedClosedCell_sphere_of_isCompact hK hproper
  exact ⟨c, hc (by simp), hc (by simp), hcp⟩

/-- A genuine disk map with a unique unordered pair of distinct preimages,
both strictly interior, and an injective actual boundary restriction. -/
theorem exists_disk_with_one_double_point (s : ℝ) (hs : s ≠ 0) :
    ∃ (f : Disk 2 → E4) (a b : Disk 2),
      Continuous f ∧ a ≠ b ∧ a ∈ diskInterior 2 ∧ b ∈ diskInterior 2 ∧
      f a = 0 ∧ f b = 0 ∧
      (∀ x y, f x = f y ↔ x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧
      Set.InjOn f (diskSphere 2) := by
  obtain ⟨c, hn, hsouth, _⟩ := exists_source_disk
  obtain ⟨a, ha, hca⟩ := hn
  obtain ⟨b, hb, hcb⟩ := hsouth
  let f : Disk 2 → E4 := core s ∘ c.map
  have hinj := c.isClosedEmbedding.injective
  have hab : a ≠ b := by
    intro heq
    exact north_ne_south (hca.symm.trans ((congrArg c.map heq).trans hcb))
  have hfiber (x y : Disk 2) :
      f x = f y ↔ x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    change core s (c.map x) = core s (c.map y) ↔ _
    rw [core_eq_iff s hs]
    simp only [← hca, ← hcb, hinj.eq_iff]
  refine ⟨f, a, b, (core_continuous s).comp c.isClosedEmbedding.continuous,
    hab, ha, hb, ?_, ?_, hfiber, ?_⟩
  · change core s (c.map a) = 0
    rw [hca, core_north]
  · change core s (c.map b) = 0
    rw [hcb, core_south]
  · intro x hx y hy hxy
    rcases (hfiber x y).mp hxy with heq | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact heq
    · exact False.elim (disjoint_left.mp (disjoint_diskSphere_diskInterior 2) hx ha)
    · exact False.elim (disjoint_left.mp (disjoint_diskSphere_diskInterior 2) hx hb)

end Poincare4D.ExplicitKinkCore
