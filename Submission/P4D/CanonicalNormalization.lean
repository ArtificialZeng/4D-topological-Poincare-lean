import Submission.P4D.Port436
import Submission.P4D.CanonicalPointInverse
import Submission.P4D.AmbientContractionNaturality
import Submission.P4D.ShrinkFormalDomain
import Submission.P4D.NormalizedEndpointAgreement
import Submission.P4D.LocalPointInverse

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Two actual formal homotopies from arbitrary original point-germ data
meet at the same normalized endpoint. The regular germ is produced, not input. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofFormalSpatialGerms LashofAmbientFormalContraction

namespace LashofFormalPointComparison

variable {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace A] [CompactSpace A] [T2Space A]

/-- Both canonical contractions meet at exactly the same whole spatial germ.
The right-hand regular germ is the actual quotient-defined inverse, rather
than a fresh existential witness or a supplied homotopy. -/
theorem canonical_normalized_endpoint
    (F : FormalGerm (E := E) A E E ({0} : Set E)) :
    reparam (contractGerm F) (atTime 1) =
      reparam (contractGerm (regularDifferential (E := E)
        (LashofFormalCanonicalPointInverse.pointInverse F))) (atTime 1) := by
  obtain ⟨_r,_hr,R,_hball,_hRtop,hR,hRF⟩ :=
    exists_ball_representative F ⊤ (mem_univ (0 : E))
  obtain ⟨g,W,h0W,hWR,hWg,_hc,hvalue⟩ :=
    LashofFormalPointLocalInverse.exists_regular_point_inverse R
  let D := regularDifferentialRepresentative (E := E) g
  have h0D : (0 : E) ∈ D.domain := D.contains (mem_singleton 0)
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp D.domain.isOpen 0 h0D
  let V : TopologicalSpace.Opens E := ⟨Metric.ball 0 r,Metric.isOpen_ball⟩
  have hXV : ({0} : Set E) ⊆ V := by
    rintro x rfl
    exact Metric.mem_ball_self hr
  let S := shrinkDomain D V hXV hball
  have hS : Convex ℝ (S.domain : Set E) := convex_ball 0 r
  have hz : ∀ (a : A) (y : W),
      point R.domain a ⟨0,R.contains (mem_singleton 0)⟩ y.val ∈ R.map.source ∧
      point S.domain a ⟨0,S.contains (mem_singleton 0)⟩ y.val ∈ S.map.source ∧
      R.map.toFun (point R.domain a ⟨0,R.contains (mem_singleton 0)⟩ y.val) =
        S.map.toFun (point S.domain a ⟨0,S.contains (mem_singleton 0)⟩ y.val) := by
    intro a y
    have h := hvalue a y
    have hp : totalInclusion (E := E) hball
        (point V a ⟨0,hXV (mem_singleton 0)⟩ y.val) =
        LashofFormalPointLocalInverse.originFibrePoint g.domain
          (g.contains (mem_singleton 0)) a y.val := by
      apply Subtype.ext
      rfl
    refine ⟨h.1,?_,?_⟩
    · change totalInclusion (E := E) hball
        (point V a ⟨0,hXV (mem_singleton 0)⟩ y.val) ∈ D.map.source
      rw [hp]
      exact h.2.1
    · change R.map.toFun _ = D.map.toFun (totalInclusion (E := E) hball
        (point V a ⟨0,hXV (mem_singleton 0)⟩ y.val))
      rw [hp]
      exact h.2.2.symm
  have hginv : LashofFormalCanonicalPointInverse.pointInverse F =
      LashofRegularGerms.germ g := by
    rw [← hRF]
    exact LashofFormalCanonicalPointInverse.pointInverse_eq_of_point_inverse R g
      ⟨W,h0W,hWR,hWg,hvalue⟩
  rw [hginv, contractGerm_eq F R hR hRF]
  have hSD : germ S = regularDifferential (E := E) (LashofRegularGerms.germ g) :=
    germ_shrinkDomain D V hXV hball
  rw [contractGerm_eq _ S hS hSD]
  exact normalized_endpoint_germs_eq R S hR hS W h0W hz

#print axioms canonical_normalized_endpoint

end LashofFormalPointComparison
