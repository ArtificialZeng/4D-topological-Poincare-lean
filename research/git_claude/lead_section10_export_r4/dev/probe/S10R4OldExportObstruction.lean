import Section10AdapterTarget
import LocalCornerObstruction
import CornerModel

/-!
LEAD-CL-S10-EXPORT-R4. Does the corner obstruction transfer to the OLD §10 export?
Original theorem INCOMPLETE.

COMPILED here:
* the facts of the OLD record that feed the obstruction (full free face in the upper
  face, zero upper chart coordinate there, the foot seam, the all-point tangent demand);
* a one-sided form of the local obstruction, on the closed quadrant, for any target;
* `old_export_corner_germ_false`: an OLD `CanonicalPresentationR3` together with a
  `CornerGerm` at one three-handle corner is contradictory.

NOT compiled: producing a `CornerGerm` from the bare OLD record of a cancelling pair.
Its fields are exactly the three chart-passage facts that the record does not contain.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.S10R4
open CompactTriadInterface Section10SkeletonR3 TriadContractR4
open TriadContractR3.OnePair.CornerObstruction (E F ray_derivative)

/-- Closed quadrant of the two inward normal coordinates of a handle corner. -/
def Quadrant : Set E := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}

theorem ray_mem_quadrant (j : Fin 5) {t : ℝ} (ht : 0 ≤ t) :
    t • (Pi.single j (1 : ℝ) : E) ∈ Quadrant := by
  constructor <;>
  · simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp [ht]

theorem ray_within {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → ℝ}
    {f' : E →L[ℝ] ℝ} (hf : HasFDerivWithinAt f f' Quadrant 0) (j : Fin 5) :
    HasDerivWithinAt (fun t : ℝ => f (t • (Pi.single j (1 : ℝ) : E))) (f' (Pi.single j 1))
      (Ici 0) 0 := by
  have hline : HasDerivWithinAt (fun t : ℝ => t • (Pi.single j (1 : ℝ) : E)) (Pi.single j 1)
      (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : E)).hasDerivWithinAt
  have hf' : HasFDerivWithinAt f f' Quadrant ((fun t : ℝ => t • (Pi.single j (1 : ℝ) : E)) 0) := by
    simpa using hf
  exact hf'.comp_hasDerivWithinAt 0 hline (fun t ht => ray_mem_quadrant j ht)

theorem within_ray_unique {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivWithinAt f a (Ici 0) 0) (hg : HasDerivWithinAt g b (Ici 0) 0)
    (hfg : f =ᶠ[𝓝[Ici (0 : ℝ)] 0] g) (hzero : f 0 = g 0) : a = b :=
  (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0) hf (hg.congr_of_eventuallyEq hfg hzero)

/-- One-sided local obstruction. `G` is differentiable only on the closed quadrant
(a handle chart at a corner), `ν` is the upper normal coordinate of the final chart,
`H` is a two-sided old-face patch. Then the normal differential of `G` vanishes. -/
theorem normal_differential_zero_within {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : E → V) (D : E →L[ℝ] V) (ν : V →L[ℝ] ℝ) (H : F → V) (DH : F →L[ℝ] V)
    (hG : HasFDerivWithinAt G D Quadrant 0) (hH : HasFDerivAt H DH 0)
    (hseam0 : G 0 = H 0)
    (hold : ∀ᶠ w in 𝓝 (0 : F), ν (G 0) ≤ ν (H w))
    (hfree : (fun t : ℝ => ν (G (t • Pi.single 0 1))) =ᶠ[𝓝[Ici (0 : ℝ)] 0] fun _ => ν (G 0))
    (hfoot : ∀ i : Fin 4, (fun t : ℝ => G (t • Pi.single i.succ 1))
      =ᶠ[𝓝[Ici (0 : ℝ)] 0] fun t => H (t • Pi.single i 1)) :
    ν.comp D = 0 := by
  have hνH : HasFDerivAt (ν ∘ H) (ν.comp DH) 0 := ν.hasFDerivAt.comp 0 hH
  have hHzero : ν.comp DH = 0 := by
    have hm : IsLocalMin (ν ∘ H) (0 : F) := by
      filter_upwards [hold] with w hw
      simpa only [Function.comp_apply, ← hseam0] using hw
    exact hm.hasFDerivAt_eq_zero hνH
  have hνG : HasFDerivWithinAt (ν ∘ G) (ν.comp D) Quadrant 0 :=
    ν.hasFDerivAt.comp_hasFDerivWithinAt 0 hG
  have hfirst : (ν.comp D) (Pi.single 0 1) = 0 :=
    within_ray_unique (ray_within (V := V) hνG 0) (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (ν (G 0)))
      hfree (by simp)
  have hrest (i : Fin 4) : (ν.comp D) (Pi.single i.succ 1) = 0 := by
    have he := within_ray_unique (ray_within (V := V) hνG i.succ)
      (ray_derivative hνH (Pi.single i 1)).hasDerivWithinAt
      ((hfoot i).mono fun _ ht => congrArg ν ht) (by simp [hseam0])
    simpa [hHzero] using he
  have hzero : (ν.comp D).toLinearMap = 0 := by
    apply (Pi.basisFun ℝ (Fin 5)).ext
    intro i
    simp only [Pi.basisFun_apply, ContinuousLinearMap.coe_coe, LinearMap.zero_apply]
    exact Fin.cases hfirst hrest i
  ext v
  exact congrArg (fun l : E →ₗ[ℝ] ℝ => l v) hzero

/-- A map into a five-dimensional space with vanishing normal differential loses rank. -/
theorem not_injective_of_normal_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 5) (D : E →L[ℝ] V) (ν : V →L[ℝ] ℝ)
    (hν : ν ≠ 0) (h : ν.comp D = 0) : ¬ Injective D := by
  intro hinj
  have hsurj : Surjective D.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hdim])).mp hinj
  obtain ⟨w,hw⟩ : ∃ w, ν w ≠ 0 := by
    by_contra hc
    exact hν (ContinuousLinearMap.ext fun w => not_not.mp (not_exists.mp hc w))
  obtain ⟨v,hv⟩ := hsurj w
  have h0 : ν (D v) = 0 := congrArg (fun l : E →L[ℝ] ℝ => l v) h
  have hv' : D v = w := hv
  rw [hv'] at h0
  exact hw h0

section Old
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- Model vector space of the OLD corner model `triadModel`. -/
abbrev CornerSpace := EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1)

/-- OLD record: the WHOLE free face of every three-cell, corner included, is in the upper face. -/
theorem old_free_face_upper (C : CanonicalPresentationR3 U) (j : Fin C.filtration.three)
    (q : Handle 3) (hq : q ∈ FreeFace 3) :
    C.filtration.threeLayer.cells (j,q) ∈ C.triad.upper := by
  rw [C.filtration.threeLayer.upper_eq]
  exact Or.inr ⟨(j,q),hq,rfl⟩

/-- OLD record: in every chart of the final triad, upper-face points have zero second
(upper normal) coordinate. So the free face lies in a smooth boundary hypersurface. -/
theorem old_upper_coordinate_zero (C : CanonicalPresentationR3 U) (x y : C.triad.carrier)
    (hy : y ∈ (@chartAt Corner5 _ _ _ C.triad.charts x).source) (hu : y ∈ C.triad.upper) :
    (@chartAt Corner5 _ _ _ C.triad.charts x y).2.val 0 = 0 := by
  obtain ⟨b,hb⟩ := C.triad.face_normal_form x
  exact ((hb y hy).2.1.mp hu).2

/-- OLD record: on its foot a three-cell IS the attaching map into the earlier stage. -/
theorem old_foot_seam (C : CanonicalPresentationR3 U) (q : Fin C.filtration.three × Foot 3) :
    C.filtration.threeLayer.cells (q.1,q.2.val) =
      inc _ _ C.filtration.threeLayer.inclusion (C.filtration.threeLayer.attach q).val :=
  C.filtration.threeLayer.seam q

/-- Handle-chart image of the corner point. -/
def oldBase (C : CanonicalPresentationR3 U) (q : Handle 3) : CornerSpace :=
  letI := C.filtration.threeLayer.handle_smooth.charts
  extChartAt triadModel q q

/-- The three-cell `j`, written in the handle chart at `q` and the final chart at its image. -/
def oldWritten (C : CanonicalPresentationR3 U) (j : Fin C.filtration.three) (q : Handle 3) :
    CornerSpace → CornerSpace :=
  letI := C.filtration.threeLayer.handle_smooth.charts
  letI := C.triad.charts
  writtenInExtChartAt triadModel triadModel q
    (fun r : Handle 3 => C.filtration.threeLayer.cells (j,r))

/-- The chart-level corner configuration of a cancelling pair for the OLD export,
at the corner point `q` of three-handle `j`. Geometric meaning of the fields:
* `frame`, `quadrant`: linear coordinates adapted to the handle chart at the corner;
  coordinate 0 points into the foot (along the free face is `x 1 = 0`), coordinates
  1..4 span the foot, and the closed quadrant stays in the chart's model domain;
* `ν`: the upper normal coordinate of the final chart (`old_upper_coordinate_zero`);
* `patch`: the earlier stage's outgoing face near the attaching point, read in the
  final chart, TWO-SIDED because the corner attaches in the INTERIOR of the
  two-handle's free face; `old` says it stays inside the final triad;
* `free`: the free-face ray stays in the upper face (`old_free_face_upper`);
* `foot`: on the foot the cell is the old patch (`old_foot_seam`).
None of the fields mentions a derivative of the three-cell. -/
structure CornerGerm (C : CanonicalPresentationR3 U) (j : Fin C.filtration.three)
    (q : Handle 3) where
  frame : E ≃L[ℝ] CornerSpace
  quadrant : ∀ x ∈ Quadrant, oldBase C q + frame x ∈ range triadModel
  ν : CornerSpace →L[ℝ] ℝ
  ν_ne : ν ≠ 0
  patch : F → CornerSpace
  patchD : F →L[ℝ] CornerSpace
  patch_diff : HasFDerivAt patch patchD 0
  seam0 : oldWritten C j q (oldBase C q + frame 0) = patch 0
  old : ∀ᶠ w in 𝓝 (0 : F), ν (oldWritten C j q (oldBase C q + frame 0)) ≤ ν (patch w)
  free : (fun t : ℝ => ν (oldWritten C j q (oldBase C q + frame (t • Pi.single 0 1))))
    =ᶠ[𝓝[Ici (0 : ℝ)] 0] fun _ => ν (oldWritten C j q (oldBase C q + frame 0))
  foot : ∀ i : Fin 4,
    (fun t : ℝ => oldWritten C j q (oldBase C q + frame (t • Pi.single i.succ 1)))
      =ᶠ[𝓝[Ici (0 : ℝ)] 0] fun t => patch (t • Pi.single i 1)

/-- COMPILED TRANSFER, conditional on the chart passage: an OLD export with the corner
configuration of a cancelling pair is contradictory. The contradiction is with the OLD
field `RelativeLayer.cells_tangent` at the corner point. -/
theorem old_export_corner_germ_false (C : CanonicalPresentationR3 U)
    (j : Fin C.filtration.three) (q : Handle 3) (K : CornerGerm C j q) : False := by
  letI := C.filtration.threeLayer.handle_smooth.charts
  letI := C.triad.charts
  have hsm := C.filtration.threeLayer.cells_smooth j
  have hmd : MDifferentiableAt triadModel triadModel
      (fun r : Handle 3 => C.filtration.threeLayer.cells (j,r)) q :=
    (hsm.mdifferentiable (by simp)) q
  have hinj := C.filtration.threeLayer.cells_tangent j q
  have hdw := hmd.differentiableWithinAt_writtenInExtChartAt.hasFDerivWithinAt
  set Dw := fderivWithin ℝ (writtenInExtChartAt triadModel triadModel q
    (fun r : Handle 3 => C.filtration.threeLayer.cells (j,r))) (range triadModel)
    (extChartAt triadModel q q) with hDw
  have hDinj : Injective Dw := by
    intro v w hvw
    have h := @hinj ((tangentSpaceCastModel triadModel q).symm v)
      ((tangentSpaceCastModel triadModel q).symm w) (by
        rw [hmd.mfderiv]
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
        exact congrArg _ hvw)
    simpa using h
  have hin : HasFDerivWithinAt (fun x : E => oldBase C q + K.frame x)
      (K.frame : E →L[ℝ] CornerSpace) Quadrant 0 :=
    ((K.frame : E →L[ℝ] CornerSpace).hasFDerivAt.const_add _).hasFDerivWithinAt
  have hbase : oldBase C q + K.frame 0 = extChartAt triadModel q q := by
    simp [oldBase]
  have hG : HasFDerivWithinAt (fun x : E => oldWritten C j q (oldBase C q + K.frame x))
      (Dw.comp (K.frame : E →L[ℝ] CornerSpace)) Quadrant 0 := by
    have hdw' : HasFDerivWithinAt (oldWritten C j q) Dw (range triadModel)
        ((fun x : E => oldBase C q + K.frame x) 0) := by
      rw [show (fun x : E => oldBase C q + K.frame x) 0 = extChartAt triadModel q q from hbase]
      exact hdw
    exact hdw'.comp 0 hin K.quadrant
  have hz := normal_differential_zero_within _ _ K.ν K.patch K.patchD hG K.patch_diff
    K.seam0 K.old K.free K.foot
  have hdim : Module.finrank ℝ CornerSpace = 5 := by simp
  exact not_injective_of_normal_zero hdim _ K.ν K.ν_ne hz (hDinj.comp K.frame.injective)

end Old
end Poincare4D.S10R4
