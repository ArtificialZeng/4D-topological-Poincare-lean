import Submission.P4D.Port436
import Submission.P4D.FormalReparam
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Manifold.HasGroupoid

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Restrict an actual ambient formal representative to one real open
neighborhood without changing its germ. The ball producer supplies a common
convex domain for the two formal contractions in the point comparison. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalRebase

namespace LashofFormalSpatialGerms

variable {E P M Q : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q] [ChartedSpace E M] [ChartedSpace E Q] {X : Set M}

/-- Shrink only the spatial base domain; both physical tangent points remain
in the same original M and the source is exactly the original inverse image. -/
def shrinkDomain (F : FormalRepresentative (E := E) P M Q X)
    (V : TopologicalSpace.Opens M) (hXV : X ⊆ V) (hVF : V ≤ F.domain) :
    FormalRepresentative (E := E) P M Q X where
  domain := V
  contains := hXV
  base := F.base.comp (baseInclusion hVF)
  map := rebaseRepresentative (tangentMicrobundle (E := E) (M := M))
    (tangentMicrobundle (E := E) (M := Q))
    (spatialProjection P F.domain) (spatialProjection P V)
    (baseInclusion hVF) (fun _ => rfl) F.base F.map

@[simp] theorem shrinkDomain_source (F : FormalRepresentative (E := E) P M Q X)
    (V : TopologicalSpace.Opens M) (hXV : X ⊆ V) (hVF : V ≤ F.domain) :
    (shrinkDomain F V hXV hVF).map.source =
      totalInclusion (E := E) hVF ⁻¹' F.map.source := rfl

@[simp] theorem shrinkDomain_apply (F : FormalRepresentative (E := E) P M Q X)
    (V : TopologicalSpace.Opens M) (hXV : X ⊆ V) (hVF : V ≤ F.domain)
    (z : FamilyTotal (E := E) P M V) :
    (shrinkDomain F V hXV hVF).map.toFun z =
      F.map.toFun (totalInclusion (E := E) hVF z) := rfl

theorem shrinkDomain_agrees (F : FormalRepresentative (E := E) P M Q X)
    (V : TopologicalSpace.Opens M) (hXV : X ⊆ V) (hVF : V ≤ F.domain) :
    UniformlyAgree (shrinkDomain F V hXV hVF) F := by
  let R := shrinkDomain F V hXV hVF
  refine ⟨V,hXV,le_rfl,hVF,R.map.source,R.map.open_source,
    R.map.section_mem_source,?_⟩
  intro z hz
  change totalInclusion (E := E) (le_refl V) z ∈ R.map.source ∧
    totalInclusion (E := E) hVF z ∈ F.map.source ∧
    R.map.toFun (totalInclusion (E := E) (le_refl V) z) =
      F.map.toFun (totalInclusion (E := E) hVF z)
  rw [totalInclusion_id]
  exact ⟨hz,hz,rfl⟩

@[simp] theorem germ_shrinkDomain (F : FormalRepresentative (E := E) P M Q X)
    (V : TopologicalSpace.Opens M) (hXV : X ⊆ V) (hVF : V ≤ F.domain) :
    germ (shrinkDomain F V hXV hVF) = germ F :=
  Quotient.sound (shrinkDomain_agrees F V hXV hVF)

end LashofFormalSpatialGerms

namespace LashofFormalPointComparison

open LashofFormalSpatialGerms
variable {E A Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace A] [TopologicalSpace Q] [ChartedSpace E Q]

/-- An arbitrary actual point germ has a representative on a convex ball
inside any prescribed open neighborhood of zero. No global extension of its
base or bundle map is assumed. -/
theorem exists_ball_representative (F : FormalGerm (E := E) A E Q ({0} : Set E))
    (W : TopologicalSpace.Opens E) (h0W : (0 : E) ∈ W) :
    ∃ (r : ℝ) (_hr : 0 < r)
      (R : FormalRepresentative (E := E) A E Q ({0} : Set E)),
      (R.domain : Set E) = Metric.ball 0 r ∧ R.domain ≤ W ∧
      Convex ℝ (R.domain : Set E) ∧ germ R = F := by
  obtain ⟨R,rfl⟩ := exists_representative F
  have h0R : (0 : E) ∈ R.domain := R.contains (mem_singleton 0)
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp
    (W.isOpen.inter R.domain.isOpen) 0 ⟨h0W,h0R⟩
  let V : TopologicalSpace.Opens E := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  have h0V : ({0} : Set E) ⊆ V := by
    intro x hx
    have hx0 : x = 0 := hx
    subst x
    exact Metric.mem_ball_self hr
  have hVR : V ≤ R.domain := fun _ hx => (hs hx).2
  refine ⟨r,hr,shrinkDomain R V h0V hVR,rfl,
    (fun _ hx => (hs hx).1),?_,germ_shrinkDomain R V h0V hVR⟩
  exact convex_ball 0 r

#print axioms exists_ball_representative
#print axioms LashofFormalSpatialGerms.shrinkDomain_agrees

end LashofFormalPointComparison
