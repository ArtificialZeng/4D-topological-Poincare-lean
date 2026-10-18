import RealCLMNormInstances
import DifferentialGeometry.Geometry.Geodesic.Equation.MetricSprayFiniteRegularity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Necessary metric-coordinate identities extracted from the read-only qinz
reference, without its unrelated curvature-derivative estimates. Exact source
locations and excerpt hashes are recorded in local-metric-extraction.json. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter
open scoped ContDiff Topology
namespace Poincare4D.ManifoldArcRealization.LocalMetricIsometry
open DifferentialGeometry
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem isom_jet_one
    (B : E -> E →L[Real] E →L[Real] Real)
    (C : F -> F →L[Real] F →L[Real] Real)
    (Phi : E -> F) (A : E -> E →L[Real] F) {x : E}
    (DB : E →L[Real] E →L[Real] E →L[Real] Real)
    (DC : F →L[Real] F →L[Real] F →L[Real] Real)
    (L : E →L[Real] F) (DA : E →L[Real] E →L[Real] F)
    (hB : HasFDerivAt B DB x) (hC : HasFDerivAt C DC (Phi x))
    (hPhi : HasFDerivAt Phi L x) (hA : HasFDerivAt A DA x)
    (hiso : ∀ᶠ y in nhds x, forall u v : E,
      B y u v = C (Phi y) (A y u) (A y v))
    (u v w : E) :
    DB w u v =
      DC (L w) (A x u) (A x v) +
        C (Phi x) (DA w u) (A x v) +
        C (Phi x) (A x u) (DA w v) := by
  have hu : HasFDerivAt (fun _ : E => u) 0 x :=
    hasFDerivAt_const (𝕜 := Real) u x
  have hv : HasFDerivAt (fun _ : E => v) 0 x :=
    hasFDerivAt_const (𝕜 := Real) v x
  have hleft := (hB.clm_apply hu).clm_apply hv
  have hCphi_raw : HasFDerivAt (C ∘ Phi) (DC.comp L) x := by
    exact @HasFDerivAt.comp Real _ E _ _ F _ _
      (F →L[Real] F →L[Real] Real) _ _ Phi L x C DC hC hPhi
  have hCphi : HasFDerivAt (fun y : E => C (Phi y)) (DC.comp L) x := by
    exact hCphi_raw.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hAu := hA.clm_apply hu
  have hAv := hA.clm_apply hv
  have hright := (hCphi.clm_apply hAu).clm_apply hAv
  have hscalar :
      (fun y : E => B y u v) =ᶠ[nhds x]
        fun y => C (Phi y) (A y u) (A y v) := by
    filter_upwards [hiso] with y hy
    exact hy u v
  have hderiv := Filter.EventuallyEq.fderiv_eq (𝕜 := Real) hscalar
  rw [hleft.fderiv, hright.fderiv] at hderiv
  have hw := DFunLike.congr_fun hderiv w
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply,
    map_zero, zero_add] at hw
  linear_combination hw


variable {E0 F0 : Type*} [NormedAddCommGroup E0] [NormedSpace ℝ E0]
  [NormedAddCommGroup F0] [NormedSpace ℝ F0]
theorem isom_koszul
    (B : E0 -> E0 →L[Real] E0 →L[Real] Real)
    (C : F0 -> F0 →L[Real] F0 →L[Real] Real)
    (Phi : E0 -> F0) (A : E0 -> E0 →L[Real] F0) {x : E0}
    (DB : E0 →L[Real] E0 →L[Real] E0 →L[Real] Real)
    (DC : F0 →L[Real] F0 →L[Real] F0 →L[Real] Real)
    (L : E0 →L[Real] F0) (DA : E0 →L[Real] E0 →L[Real] F0)
    (hB : HasFDerivAt B DB x) (hC : HasFDerivAt C DC (Phi x))
    (hPhi : HasFDerivAt Phi L x) (hA : HasFDerivAt A DA x)
    (hiso : ∀ᶠ y in nhds x, forall u v : E0,
      B y u v = C (Phi y) (A y u) (A y v))
    (hAx : A x = L)
    (hCsymm : forall a b : F0, C (Phi x) a b = C (Phi x) b a)
    (hDAsymm : forall a b : E0, DA a b = DA b a)
    (u v w : E0) :
    C (Phi x) (DA u v) (L w) =
      MetricKoszul.koszulCov DB u v w -
        MetricKoszul.koszulCov DC (L u) (L v) (L w) := by
  have h1 := isom_jet_one B C Phi A DB DC L DA hB hC hPhi hA hiso v w u
  have h2 := isom_jet_one B C Phi A DB DC L DA hB hC hPhi hA hiso u w v
  have h3 := isom_jet_one B C Phi A DB DC L DA hB hC hPhi hA hiso u v w
  rw [hAx] at h1 h2 h3
  rw [hDAsymm u w, hCsymm (L v) (DA w u)] at h1
  rw [hDAsymm v u, hDAsymm v w] at h2
  rw [MetricKoszul.koszul_cov_apply, MetricKoszul.koszul_cov_apply]
  linear_combination -(1 / 2 : Real) * h1 - (1 / 2 : Real) * h2 +
    (1 / 2 : Real) * h3

theorem second_eq_koszul
    [CompleteSpace E0] [CompleteSpace F0]
    [CoerciveBilinInverse E0] [CoerciveBilinInverse F0]
    (B : E0 →L[Real] E0 →L[Real] Real)
    (C : F0 →L[Real] F0 →L[Real] Real)
    (e : E0 ≃L[Real] F0)
    (DB : E0 →L[Real] E0 →L[Real] E0 →L[Real] Real)
    (DC : F0 →L[Real] F0 →L[Real] F0 →L[Real] Real)
    (DA : E0 →L[Real] E0 →L[Real] F0)
    (hBco : IsCoercive B) (hCco : IsCoercive C)
    (hisom : forall a b : E0, C (e a) (e b) = B a b)
    (hpair : forall u v w : E0,
      C (DA u v) (e w) =
        MetricKoszul.koszulCov DB u v w -
          MetricKoszul.koszulCov DC (e u) (e v) (e w))
    (u v : E0) :
    DA u v =
      e (MetricKoszul.koszulVec hBco DB u v) -
        MetricKoszul.koszulVec hCco DC (e u) (e v) := by
  let sourceKoszul := MetricKoszul.koszulVec hBco DB u v
  let targetKoszul := MetricKoszul.koszulVec hCco DC (e u) (e v)
  calc
    DA u v = hCco.sharp (C (DA u v)) := (hCco.sharp_apply _).symm
    _ = hCco.sharp (C (e sourceKoszul - targetKoszul)) := by
      congr 1
      apply ContinuousLinearMap.ext
      intro t
      obtain ⟨w, rfl⟩ := e.surjective t
      simp only [map_sub, sub_apply]
      rw [hisom]
      unfold sourceKoszul targetKoszul
      rw [MetricKoszul.apply_koszul_vec, MetricKoszul.apply_koszul_vec]
      exact hpair u v w
    _ = e sourceKoszul - targetKoszul := hCco.sharp_apply _

theorem isom_second_eq
    [CompleteSpace E0] [CompleteSpace F0]
    [CoerciveBilinInverse E0] [CoerciveBilinInverse F0]
    (B : E0 -> E0 →L[Real] E0 →L[Real] Real)
    (C : F0 -> F0 →L[Real] F0 →L[Real] Real)
    (Phi : E0 -> F0) (A : E0 -> E0 →L[Real] F0) {x : E0}
    (DB : E0 →L[Real] E0 →L[Real] E0 →L[Real] Real)
    (DC : F0 →L[Real] F0 →L[Real] F0 →L[Real] Real)
    (e : E0 ≃L[Real] F0) (DA : E0 →L[Real] E0 →L[Real] F0)
    (hB : HasFDerivAt B DB x) (hC : HasFDerivAt C DC (Phi x))
    (hPhi : HasFDerivAt Phi (e : E0 →L[Real] F0) x)
    (hA : HasFDerivAt A DA x)
    (hiso : ∀ᶠ y in nhds x, forall u v : E0,
      B y u v = C (Phi y) (A y u) (A y v))
    (hAx : A x = (e : E0 →L[Real] F0))
    (hCsymm : forall a b : F0, C (Phi x) a b = C (Phi x) b a)
    (hDAsymm : forall a b : E0, DA a b = DA b a)
    (hBco : IsCoercive (B x)) (hCco : IsCoercive (C (Phi x)))
    (u v : E0) :
    DA u v =
      e (MetricKoszul.koszulVec hBco DB u v) -
        MetricKoszul.koszulVec hCco DC (e u) (e v) := by
  apply second_eq_koszul (B x) (C (Phi x)) e DB DC DA hBco hCco
  · intro a b
    have hxiso := mem_of_mem_nhds hiso
    change ∀ u v : E0, B x u v = C (Phi x) (A x u) (A x v) at hxiso
    have hab := hxiso a b
    rw [hAx] at hab
    change C (Phi x) ((e : E0 →L[Real] F0) a)
        ((e : E0 →L[Real] F0) b) = B x a b
    exact hab.symm
  · exact fun a b c => isom_koszul B C Phi A DB DC
      (e : E0 →L[Real] F0) DA hB hC hPhi hA hiso hAx hCsymm
      hDAsymm a b c


end Poincare4D.ManifoldArcRealization.LocalMetricIsometry
