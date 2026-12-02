import ARCAssemblyTarget

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

namespace Assembly

def line : ℝ →L[ℝ] Disk 1 :=
  ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 0 1)

def coord : Disk 1 →L[ℝ] ℝ := EuclideanSpace.proj 0

theorem line_eq (t : ℝ) : line t = EuclideanSpace.single 0 t := by
  ext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp [line, EuclideanSpace.single]

@[simp] theorem coord_line (t : ℝ) : coord (line t) = t := by
  rw [line_eq]
  simp [coord, EuclideanSpace.proj, EuclideanSpace.single]

@[simp] theorem line_coord (x : Disk 1) : line (coord x) = x := by
  ext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp [line_eq, coord, EuclideanSpace.proj, EuclideanSpace.single]

theorem line_injective : Injective line := Function.LeftInverse.injective coord_line
theorem coord_injective : Injective coord := Function.LeftInverse.injective line_coord

@[simp] theorem line_left : line (-1) = left := line_eq _
@[simp] theorem line_right : line 1 = right := line_eq _
@[simp] theorem coord_left : coord left = -1 := by rw [← line_left, coord_line]
@[simp] theorem coord_right : coord right = 1 := by rw [← line_right, coord_line]

theorem norm_line (t : ℝ) : ‖line t‖ = |t| := by
  rw [line_eq, show (EuclideanSpace.single 0 t : Disk 1) = PiLp.single 2 0 t from rfl,
    PiLp.norm_single, Real.norm_eq_abs]

theorem norm_coord (x : Disk 1) : ‖x‖ = |coord x| :=
  (congrArg norm (line_coord x).symm).trans (norm_line _)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)}

theorem mem_coreDom_iff (A : ArcRequest X) (x : Disk 1) :
    x ∈ coreDom A.placement 1 ↔ coord x ∈ Icc (-1) 1 := by
  rw [seed_coreDom_eq, mem_closedBall_zero_iff, norm_coord, abs_le]
  rfl

theorem attachArc_eq (A : ArcRequest X) : attachArc A.placement 1 = {left, right} := by
  have hs : attachArc A.placement 1 = sphere 0 1 := by
    cases hp : A.placement with
    | interior => rfl
    | half s => rfl
    | mixed s => exact (A.not_mixed s hp).elim
  rw [hs]
  ext x
  rw [mem_sphere, dist_zero_right, norm_coord]
  change |coord x| = 1 ↔ x = left ∨ x = right
  rw [← coord_injective.eq_iff, ← coord_injective.eq_iff, coord_left, coord_right]
  constructor
  · intro h
    by_cases hx : 0 ≤ coord x
    · exact Or.inr (by rwa [abs_of_nonneg hx] at h)
    · exact Or.inl (by rw [abs_of_neg (lt_of_not_ge hx)] at h; linarith)
  · rintro (h | h) <;> rw [h] <;> norm_num

/-- A continuous linear map followed by a translation. -/
def affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (c : F) (x : E) : F :=
  L x + c

theorem affine_smooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (c : F) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (affine L c) :=
  (L.contDiff.add contDiff_const).contMDiff

theorem affine_immersion {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E →L[ℝ] F} (hL : Injective L) (c : F) (x : E) :
    Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) (affine L c) x) := by
  have hd : HasFDerivAt (affine L c) L x := L.hasFDerivAt.add_const c
  rw [mfderiv_eq_fderiv, hd.fderiv]
  exact (NormedSpace.fromTangentSpace (affine L c x)).symm.injective.comp
    (hL.comp (NormedSpace.fromTangentSpace x).injective)

theorem immersion_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → W U} {x : E} (heq : f =ᶠ[𝓝 x] g)
    (hg : Injective (mfderiv 𝓘(ℝ,E) nativeModel g x)) :
    Injective (mfderiv 𝓘(ℝ,E) nativeModel f x) := by
  rw [heq.mfderiv_eq]
  exact (tangentSpaceCast nativeModel (g x) (f x)).injective.comp hg

/-- Time on the closed unit interval, in the original one-coordinate disk. -/
def unitTime : Disk 1 → ℝ := affine ((1/2 : ℝ) • coord) (1/2)

theorem unitTime_eq (x : Disk 1) : unitTime x = (coord x + 1)/2 := by
  change (1/2 : ℝ) * coord x + 1/2 = _
  ring

theorem unitTime_injective : Injective unitTime := by
  intro x y h
  apply coord_injective
  rw [unitTime_eq, unitTime_eq] at h
  linarith

theorem unitTime_immersion (x : Disk 1) :
    Injective (mfderiv 𝓘(ℝ,Disk 1) 𝓘(ℝ) unitTime x) :=
  affine_immersion ((smul_right_injective ℝ (by norm_num : (1/2 : ℝ) ≠ 0)).comp
    coord_injective) _ x

@[simp] theorem unitTime_left : unitTime left = 0 := by rw [unitTime_eq, coord_left]; norm_num
@[simp] theorem unitTime_right : unitTime right = 1 := by rw [unitTime_eq, coord_right]; norm_num

theorem unitTime_mem (A : ArcRequest X) {x : Disk 1} (hx : x ∈ coreDom A.placement 1) :
    unitTime x ∈ Icc 0 1 := by
  obtain ⟨hlo, hhi⟩ := (mem_coreDom_iff A x).mp hx
  rw [unitTime_eq]
  exact ⟨by linarith, by linarith⟩

/-- Affine reparametrization of a segment from its unit-time interval to the disk coordinate. -/
def stretch (l r u : ℝ) : ℝ := 2 * (u-l) / (r-l) - 1

theorem stretch_eq_affine (l r : ℝ) :
    stretch l r = affine ((2/(r-l)) • ContinuousLinearMap.id ℝ ℝ) (-2*l/(r-l)-1) := by
  funext u
  change 2 * (u-l) / (r-l) - 1 = (2/(r-l))*u + (-2*l/(r-l)-1)
  ring

theorem stretch_injective {l r : ℝ} (h : l < r) : Injective (stretch l r) := by
  intro x y hxy
  unfold stretch at hxy
  have h' : 2 * (x-l) / (r-l) = 2 * (y-l) / (r-l) := by linarith only [hxy]
  have hm := (div_left_inj' (sub_ne_zero.mpr h.ne')).mp h'
  linarith

@[simp] theorem stretch_left (l r : ℝ) : stretch l r l = -1 := by simp [stretch]

@[simp] theorem stretch_right {l r : ℝ} (h : l < r) : stretch l r r = 1 := by
  unfold stretch
  rw [mul_div_cancel_right₀ _ (sub_ne_zero.mpr h.ne')]
  norm_num

theorem stretch_bijOn {l r : ℝ} (h : l < r) : BijOn (stretch l r) (Icc l r) (Icc (-1) 1) := by
  have hd : 0 < r-l := sub_pos.mpr h
  refine ⟨?_, (stretch_injective h).injOn, ?_⟩
  · intro x hx
    change -1 ≤ stretch l r x ∧ stretch l r x ≤ 1
    have hlo := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr hx.1)) hd.le
    have hhi : 2 * (x-l) / (r-l) ≤ 2 := (div_le_iff₀ hd).mpr (by linarith [hx.2])
    unfold stretch
    exact ⟨by linarith, by linarith⟩
  · intro y hy
    refine ⟨l+(y+1)/2*(r-l), ?_, ?_⟩
    · have hy0 : 0 ≤ (y+1)/2 := by linarith [hy.1]
      have hy1 : (y+1)/2 ≤ 1 := by linarith [hy.2]
      have h0 := mul_nonneg hy0 hd.le
      have h1 := mul_le_of_le_one_left hd.le hy1
      exact ⟨by linarith, by linarith⟩
    · unfold stretch
      apply sub_eq_iff_eq_add.mpr
      apply (div_eq_iff (ne_of_gt hd)).mpr
      ring

theorem line_stretch_bijOn (A : ArcRequest X) {l r : ℝ} (h : l < r) :
    BijOn (line ∘ stretch l r) (Icc l r) (coreDom A.placement 1) := by
  refine ⟨?_, (line_injective.comp (stretch_injective h)).injOn, ?_⟩
  · intro x hx
    rw [mem_coreDom_iff A, comp_apply, coord_line]
    exact (stretch_bijOn h).mapsTo hx
  · intro x hx
    obtain ⟨u, hu, heq⟩ := (stretch_bijOn h).surjOn ((mem_coreDom_iff A x).mp hx)
    exact ⟨u, hu, by rw [comp_apply, heq, line_coord]⟩

end Assembly
end Poincare4D.H1.Handle.H1I2.ARCTransport
