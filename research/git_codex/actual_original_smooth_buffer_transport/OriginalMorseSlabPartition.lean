import ActualOriginalNormalFrameGeometry
import Mathlib.Topology.LocallyFinite

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.OriginalSmoothBufferTransport
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open OriginalCountableMorseDecomposition

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U)

/-- Add a genuinely regular bottom endpoint below the whole original function.
The original first level need not lie below all critical values. -/
def slabLevel : ℕ → ℝ
  | 0 => min (-4) (R.inputs.level 0 - 1)
  | n+1 => R.inputs.level n

@[simp] theorem slabLevel_zero : slabLevel R 0=min (-4) (R.inputs.level 0 - 1) := rfl
@[simp] theorem slabLevel_succ (n : ℕ) : slabLevel R (n+1)=R.inputs.level n := rfl

theorem slabLevel_strictMono : StrictMono (slabLevel R) := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero =>
      change min (-4) (R.inputs.level 0-1)<R.inputs.level 0
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  | succ n =>
      exact R.inputs.level_strictMono (Nat.lt_succ_self n)

theorem slabLevel_cofinal (c : ℝ) : ∃n,c<slabLevel R n := by
  obtain ⟨n,hn⟩ := R.inputs.cofinal c
  exact ⟨n+1,hn⟩

theorem slabLevel_initial_below (x : CappedCylinder (U:Set P)) :
    slabLevel R 0<R.function x := by
  have h := R.function_bounded_below x
  have hm : slabLevel R 0≤-4 := min_le_left _ _
  linarith

/-- All partition endpoints are regular on the actual native space AND both
physical ends. No independent regular-value selection is an input. -/
theorem slabLevel_regular (n : ℕ) :
    RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function)
      (slabLevel R n) := by
  cases n with
  | zero =>
      refine ⟨?_,?_,?_⟩
      · intro x hx _
        exact (ne_of_gt (slabLevel_initial_below R x)) hx
      · intro x hx _
        have h := slabLevel_initial_below R (bottom (U:Set P) x)
        rw [R.bottom_baseline] at h
        exact (ne_of_gt h) hx
      · intro x hx _
        have h := slabLevel_initial_below R (top (U:Set P) x)
        rw [R.top_baseline] at h
        exact (ne_of_gt h) hx
  | succ n =>
      refine ⟨?_,?_,?_⟩
      · intro x hx
        exact R.inputs.regular n x (by rw [hx]; exact ⟨le_rfl,(R.inputs.lower n).le⟩)
      · intro x hx
        exact R.inputs.bottom_regular n x
          (by rw [hx]; exact ⟨le_rfl,(R.inputs.lower n).le⟩)
      · intro x hx
        exact R.inputs.top_regular n x
          (by rw [hx]; exact ⟨le_rfl,(R.inputs.lower n).le⟩)

theorem slab_open_intervals_disjoint : Pairwise (fun n m : ℕ =>
    Disjoint (Ioo (slabLevel R n) (slabLevel R (n+1)))
      (Ioo (slabLevel R m) (slabLevel R (m+1)))) := by
  intro n m hnm
  apply Set.disjoint_left.mpr
  intro c hn hm
  rcases lt_or_gt_of_ne hnm with hlt | hgt
  · have h := (slabLevel_strictMono R).monotone (Nat.succ_le_of_lt hlt)
    exact (not_lt_of_ge h) (hm.1.trans hn.2)
  · have h := (slabLevel_strictMono R).monotone (Nat.succ_le_of_lt hgt)
    exact (not_lt_of_ge h) (hn.1.trans hm.2)

/-- Every actual native critical point occurs in exactly one open slab.
The initial compact slab is included instead of silently discarding it. -/
theorem critical_in_unique_slab (x : CappedCylinder (U:Set P))
    (hc : IsCriticalPointAt nativeModel R.function x) :
    ∃!n,R.function x∈Ioo (slabLevel R n) (slabLevel R (n+1)) := by
  have hex : ∃n,R.function x<slabLevel R (n+1) := by
    obtain ⟨n,hn⟩ := R.inputs.cofinal (R.function x)
    exact ⟨n,hn⟩
  let n := Nat.find hex
  have hr : R.function x<slabLevel R (n+1) := Nat.find_spec hex
  have hl : slabLevel R n<R.function x := by
    cases hN : Nat.find hex with
    | zero =>
        simpa [n,hN] using slabLevel_initial_below R x
    | succ k =>
        have hmin := Nat.find_min hex (show k<Nat.find hex by rw [hN]; omega)
        have hle : slabLevel R (k+1)≤R.function x := le_of_not_gt hmin
        have hne : slabLevel R (k+1)≠R.function x := by
          intro heq
          exact (slabLevel_regular R (k+1)).1 x heq.symm hc
        simpa [n,hN] using lt_of_le_of_ne hle hne
  refine ⟨n,⟨hl,hr⟩,?_⟩
  intro m hm
  by_contra hmn
  exact Set.disjoint_left.mp (slab_open_intervals_disjoint R hmn) hm ⟨hl,hr⟩

/-- Closed slab preimages are a genuinely locally finite family on the
original W, by continuity and cofinality of its actual level sequence. -/
theorem closed_slabs_locallyFinite : LocallyFinite (fun n =>
    R.function ⁻¹' Icc (slabLevel R n) (slabLevel R (n+1))) := by
  intro x
  obtain ⟨N,hN⟩ := slabLevel_cofinal R (R.function x)
  let O := R.function ⁻¹' Iio (slabLevel R N)
  have hO : O∈𝓝 x :=
    ((isOpen_Iio.preimage R.data.smooth.continuous).mem_nhds hN)
  refine ⟨O,hO,(Set.finite_Iio N).subset ?_⟩
  rintro n ⟨y,hy,hyO⟩
  change n<N
  by_contra hn
  have hle := (slabLevel_strictMono R).monotone (le_of_not_gt hn)
  exact (not_lt_of_ge (hle.trans hy.1)) hyO

theorem closed_slab_compact (n : ℕ) : IsCompact
    (R.function ⁻¹' Icc (slabLevel R n) (slabLevel R (n+1))) := by
  exact (R.data.sublevels (slabLevel R (n+1))).of_isClosed_subset
    (isClosed_Icc.preimage R.data.smooth.continuous) (fun _ hx => hx.2)

/-- Any actual compact-support choices inside the open slabs inherit local
finiteness. This is used by the global Morse-perturbation assembly. -/
theorem slab_supports_locallyFinite (K : ℕ→Set (CappedCylinder (U:Set P)))
    (hK : ∀n,K n⊆R.function ⁻¹' Ioo (slabLevel R n) (slabLevel R (n+1))) :
    LocallyFinite K :=
  (closed_slabs_locallyFinite R).subset fun n _x hx =>
    ⟨(hK n hx).1.le,(hK n hx).2.le⟩

/-- Same-band perturbations cannot bring arbitrarily high original slabs
into a bounded sublevel. This is stronger than local finiteness alone. -/
theorem slab_upper_bound (r : ℝ) : ∃B : ℝ, ∀n,
    slabLevel R n≤r → slabLevel R (n+1)≤B := by
  obtain ⟨N,hN⟩ := slabLevel_cofinal R r
  refine ⟨slabLevel R N,?_⟩
  intro n hn
  have hlt : n<N := by
    by_contra h
    have hle := (slabLevel_strictMono R).monotone (le_of_not_gt h)
    linarith
  exact (slabLevel_strictMono R).monotone (Nat.succ_le_of_lt hlt)

end Poincare4D.OriginalSmoothBufferTransport
