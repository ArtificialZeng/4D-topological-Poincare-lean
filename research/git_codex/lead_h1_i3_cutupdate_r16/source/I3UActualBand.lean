import I5XCompactProgram
import I3CExchangeSelection

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

private theorem actual_cap_noncompact (R : OriginalRealization U) :
    ¬ IsCompact (univ : Set U) := by
  obtain ⟨e⟩ := R.cap_euclidean
  intro h
  have hh := h.image e.continuous
  rw [image_univ,e.surjective.range_eq] at hh
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_ball (0 : Euclidean4)).mp hh.isBounded
  have hx := mem_ball_zero_iff.mp (hr (mem_univ (EuclideanSpace.single 0 (|r|+1))))
  have hn : ‖EuclideanSpace.single (0 : Fin 4) (|r|+1)‖ = |r|+1 := by
    simp [EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |r|+1)]
  rw [hn] at hx
  linarith [le_abs_self r]

private theorem actual_bottom_noncompact (R : OriginalRealization U) :
    ¬ IsCompact (univ : Set P) := by
  intro h
  have hW : IsCompact (univ : Set (W U)) := by
    simpa using R.bottom_retraction_proper.isCompact_preimage h
  apply actual_cap_noncompact R
  simpa using R.top_proper.isCompact_preimage hW

private theorem face_escapes_exhaustion {A : Type} [TopologicalSpace A] (R : OriginalRealization U)
    (f : A → W U) (hf : IsProperMap f) (hA : ¬ IsCompact (univ : Set A)) (k : ℕ) :
    ∃ x : A, f x ∉ R.exhaustion k := by
  by_contra! hh
  apply hA
  have he : f ⁻¹' R.exhaustion k = univ := eq_univ_of_forall hh
  simpa only [he] using hf.isCompact_preimage (R.exhaustion.isCompact k)

/-- An actual band meets both faces, with a top face point outside its
closed support. The statement uses the same realization throughout. -/
theorem actual_band_meets_faces_and_omits_far_top (R : OriginalRealization U) :
    ∃ (b : ℕ) (p : P) (q u : U),
      bottom (U : Set P) p ∈ H1.band R 0 b ∧ top (U : Set P) q ∈ H1.band R 0 b ∧
      top (U : Set P) u ∉ closure (H1.band R 0 b) := by
  obtain ⟨p,hp⟩ := face_escapes_exhaustion R (bottom (U : Set P)) R.bottom_proper
    (actual_bottom_noncompact R) 0
  obtain ⟨q,hq⟩ := face_escapes_exhaustion R (top (U : Set P)) R.top_proper
    (actual_cap_noncompact R) 0
  obtain ⟨j,hj⟩ := R.exhaustion.exists_mem (bottom (U : Set P) p)
  obtain ⟨k,hk⟩ := R.exhaustion.exists_mem (top (U : Set P) q)
  let b := max j k + 1
  have hm : StrictMono R.inputs.level := strictMono_nat_of_lt_succ fun n =>
    (R.inputs.lower n).trans (R.inputs.upper n)
  have hjb : j < b := Nat.lt_succ_of_le (le_max_left _ _)
  have hkb : k < b := Nat.lt_succ_of_le (le_max_right _ _)
  rw [R.exhaustion_eq] at hp hq hj hk
  obtain ⟨u,hu⟩ := face_escapes_exhaustion R (top (U : Set P)) R.top_proper
    (actual_cap_noncompact R) b
  refine ⟨b,p,q,u,⟨lt_of_not_ge hp,hj.trans_lt (hm hjb)⟩,
    ⟨lt_of_not_ge hq,hk.trans_lt (hm hkb)⟩,?_⟩
  exact fun hin => hu (closure_minimal
    (fun _ h => (R.exhaustion_eq b).symm ▸ h.2.le) (R.exhaustion.isCompact b).isClosed hin)

end Poincare4D.H1.Handle.I3U
