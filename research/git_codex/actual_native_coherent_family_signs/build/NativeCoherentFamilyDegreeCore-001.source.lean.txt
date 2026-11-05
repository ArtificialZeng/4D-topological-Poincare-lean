import NativeCoherentFamilyDegreeTarget
import NativeCoherentFamilyLocalMain
import NativeTubeRoleFiniteReduction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeCoherentFamilySigns
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualWhitneyMeetingEndpointSignComparison ActualOriginalHomologicalIncidence
open ActualNativeTubeRoleSymmetry ActualSphereFiniteLocalDegree TransverseSphereIntersections
open ActualNativeTubeRoleCoefficient
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Real Sard supplies the finite reference pair INTERNALLY for each family
pair. Its full source-hit sum and actual parallel homotopies use the SAME
coherent row/column units and retain the entire local property. -/
theorem nativeCoherentFamilyDegreeTarget_holds : nativeCoherentFamilyDegreeTarget := by
  classical
  intro X _ _ _ _ oX I J r s hr hs O Q T S eT eS
  obtain ⟨rowUnit,columnUnit,hrow,hcolumn,hlocal⟩ :=
    actual_native_coherent_family_local X oX I J r s hr hs O Q T S eT eS
  refine ⟨rowUnit,columnUnit,hrow,hcolumn,hlocal,?_⟩
  intro i j
  obtain ⟨a₀,b₀,hf,hg,htr⟩ := exists_actual_finite_transverse_pair
    (O i) (T i) (Q j) (S j) (hr i) (hs j)
  obtain ⟨E,hpoint,_hback,_hfinite,hsum⟩ :=
    actual_native_hit_exchange X (r i) (s j) (O i) (T i) (Q j) (S j) a₀ b₀
  have hcount : tubeIncidenceDegree (Q j) (S j) (eS j) (sliceMap (O i) (T i) a₀) =
      (rowUnit i*columnUnit j)*
        tubeIncidenceDegree (O i) (T i) (eT i) (sliceMap (Q j) (S j) b₀) := by
    let _ := hf.fintype
    let _ := hg.fintype
    calc
      _ = ∑ᶠ p : nativeHits (O i) (T i) (Q j) (S j) a₀ b₀,
          actualTubeSourceIndex (Q j) (S j) (eS j) (sliceMap (O i) (T i) a₀) b₀ hf p :=
        (originalTubeFiniteLocalDegreeTarget_holds X (s j) (Q j) (S j) (eS j)
          (sliceMap (O i) (T i) a₀) b₀ hf).2
      _ = ∑ᶠ q : nativeHits (Q j) (S j) (O i) (T i) b₀ a₀,
          actualTubeSourceIndex (Q j) (S j) (eS j) (sliceMap (O i) (T i) a₀) b₀ hf (E.symm q) :=
        hsum _
      _ = ∑ᶠ q : nativeHits (Q j) (S j) (O i) (T i) b₀ a₀,
          (rowUnit i*columnUnit j)*actualTubeSourceIndex (O i) (T i) (eT i)
            (sliceMap (Q j) (S j) b₀) a₀ hg q := by
        apply finsum_congr
        intro q
        exact hlocal i j a₀ b₀ hf hg htr (E.symm q) q
          ((hpoint (E.symm q)).symm.trans (by rw [E.apply_symm_apply]))
      _ = (rowUnit i*columnUnit j)*
          ∑ᶠ q : nativeHits (Q j) (S j) (O i) (T i) b₀ a₀,
            actualTubeSourceIndex (O i) (T i) (eT i) (sliceMap (Q j) (S j) b₀) a₀ hg q := by
        simp only [finsum_eq_sum_of_fintype,Finset.mul_sum]
      _ = _ := congrArg (fun z : ℤ => (rowUnit i*columnUnit j)*z)
        (originalTubeFiniteLocalDegreeTarget_holds X (r i) (O i) (T i) (eT i)
          (sliceMap (Q j) (S j) b₀) a₀ hg).2.symm
  intro a b
  have ha := tube_incidence_parallel (Q j) (S j) (eS j) (O i) (T i) a a₀
  have hb := tube_incidence_parallel (O i) (T i) (eT i) (Q j) (S j) b b₀
  rw [nativeTubeSphere_eq_sliceMap (O i) (T i) a,
    nativeTubeSphere_eq_sliceMap (O i) (T i) a₀] at ha
  rw [nativeTubeSphere_eq_sliceMap (Q j) (S j) b,
    nativeTubeSphere_eq_sliceMap (Q j) (S j) b₀] at hb
  exact ha.trans (hcount.trans (congrArg (fun z : ℤ => (rowUnit i*columnUnit j)*z) hb.symm))

#print axioms nativeCoherentFamilyDegreeTarget_holds
end Poincare4D.ActualNativeCoherentFamilySigns
