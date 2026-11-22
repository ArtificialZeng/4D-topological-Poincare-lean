import H3XSelectedCleanPath
import H3XNormalTubeRoute
import H3XCleanCutDisk

/-! The selected clear path can be extended onto a nonzero parallel copy,
with actual embedded cut disks at both endpoints. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X
open OriginalCountableMorseDecomposition Section10Skeleton
open H2F H2R5 H2R5PortBridge H3 Matrix
open DifferentialGeometry.Topology (Disk)
open CompactTriadInterface (zeroDisk)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {labels : Diagram106Labels}
  {I : AnchoredH3Input seed labels} {T : RawMiddle I.read.blueprint.core}
  {M : CanonicalMiddleR5 I T} {i : ℕ} {A : DMatrix (B := I.read.blueprint) i}
  {S : PassPresentation (B := I.read.blueprint) i A}
  {e : TransvectionStruct (DIndex (B := I.read.blueprint) i) ℤ}

private theorem cut_at_clean_point (M : CanonicalMiddleR5 I T) (f : C(Sphere2,BareMiddleR5 I i))
    (x : Sphere2) (hx : f x ∉ bareAscendingR5 I T i) :
    ∃ d : C(SlideDisk,Sphere2), IsClosedEmbedding d ∧ d (zeroDisk 2) = x ∧
      ∀ p, f (d p) ∉ bareAscendingR5 I T i := by
  let G := f ⁻¹' (bareAscendingR5 I T i)ᶜ
  have hG : IsOpen G := (M.bare_ascending_closed i).isOpen_compl.preimage f.continuous
  obtain ⟨d⟩ := clean_disk_in_sphere_patch G hG x hx
  exact ⟨d.disk,d.embedded,d.center,fun p => d.inside (mem_range_self p)⟩

/-- Relative endpoints of a genuine path from the moving belt onto the
marked normal tube. Both closed cut disks miss all augmented ascenders. -/
theorem selected_slide_endpoints (H : OrientedBeltHits M.a S) :
    ∃ (z : Disk 2) (left right : C(SlideDisk,Sphere2)), z.val ≠ 0 ∧
      IsClosedEmbedding left ∧ IsClosedEmbedding right ∧
      let parallel := Relative23.parallelSphere S.passed (Fin.cast S.three_eq.symm e.i) z
      JoinedIn (bareAscendingR5 I T i)ᶜ
        (S.beltInBare (I := I) e.j (left (zeroDisk 2)))
        (S.toBareMiddle (I := I) (parallel (right (zeroDisk 2)))) ∧
      (∀ p, S.beltInBare (I := I) e.j (left p) ∉ bareAscendingR5 I T i) ∧
      ∀ p, S.toBareMiddle (I := I) (parallel (right p)) ∉ bareAscendingR5 I T i := by
  obtain ⟨q⟩ := selected_belts_join_away_from_ascending M H e
  let G := (S.toBareMiddle (I := I)) ⁻¹' (bareAscendingR5 I T i)ᶜ
  have hG : IsOpen G :=
    (M.bare_ascending_closed i).isOpen_compl.preimage (S.toBareMiddle (I := I)).continuous
  have hx : S.beltInBare (I := I) e.j q.first ∉ bareAscendingR5 I T i := by
    simpa only [q.route.source] using q.clear 0
  have hy : S.beltInBare (I := I) e.i q.second ∉ bareAscendingR5 I T i := by
    simpa only [q.route.target] using q.clear 1
  obtain ⟨tail⟩ := clean_parallel_segment S.passed (Fin.cast S.three_eq.symm e.i) q.second hG hy
  let parallel := Relative23.parallelSphere S.passed (Fin.cast S.three_eq.symm e.i) tail.offset
  let f := (S.toBareMiddle (I := I)).comp parallel
  have hfin : f q.second ∉ bareAscendingR5 I T i := by
    have hc := tail.clean 1
    rw [tail.segment.target] at hc
    exact hc
  obtain ⟨left,hleft,hcenterL,hcutL⟩ := cut_at_clean_point (M := M)
    (S.beltInBare (I := I) e.j) q.first hx
  obtain ⟨right,hright,hcenterR,hcutR⟩ := cut_at_clean_point (M := M) f q.second hfin
  have joinedOld : JoinedIn (bareAscendingR5 I T i)ᶜ
      (S.beltInBare (I := I) e.j q.first) (S.beltInBare (I := I) e.i q.second) :=
    ⟨q.route,q.clear⟩
  have joinedNormal : JoinedIn (bareAscendingR5 I T i)ᶜ
      (S.beltInBare (I := I) e.i q.second) (f q.second) :=
    ⟨tail.segment.map (S.toBareMiddle (I := I)).continuous,tail.clean⟩
  refine ⟨tail.offset,left,right,tail.nonzero,hleft,hright,?_,hcutL,hcutR⟩
  simpa only [hcenterL,hcenterR,f,parallel,ContinuousMap.comp_apply] using joinedOld.trans joinedNormal

#print axioms selected_slide_endpoints
end Poincare4D.H3X
