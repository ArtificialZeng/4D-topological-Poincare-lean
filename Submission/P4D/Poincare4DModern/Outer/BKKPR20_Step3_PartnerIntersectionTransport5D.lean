import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothDoubleTubeAlgebra5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A7_Prelims5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact transport of algebraic intersection counts from the two
partner caps to the attached double tube. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold BigOperators

section Pairings
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] (orient : SmoothOrientation4D M)

/-- Intersections of disjoint framed sphere cores are empty, in particular
their algebraic intersection is zero. -/
theorem step3_annularAlgInter_zero_of_disjoint
    (L T : AnnularCInfFramedSphere M ∅)
    (hd : Disjoint (Set.range L.core) (Set.range T.core)) :
    ∃ hfin : {q : SphereS2 × SphereS2 | L.core q.1 = T.core q.2}.Finite,
      annularAlgInter orient L T hfin = 0 := by
  classical
  have he : {q : SphereS2 × SphereS2 | L.core q.1 = T.core q.2} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro q hq
    exact Set.disjoint_left.mp hd ⟨q.1,rfl⟩ ⟨q.2,hq.symm⟩
  have hfin : {q : SphereS2 × SphereS2 | L.core q.1 = T.core q.2}.Finite :=
    he.symm ▸ Set.finite_empty
  refine ⟨hfin,?_⟩
  letI : Fintype {q : SphereS2 × SphereS2 | L.core q.1 = T.core q.2} := hfin.fintype
  unfold annularAlgInter
  exact Finset.sum_eq_zero fun q _ => (he ▸ q.2 : q.1 ∈ (∅ : Set _)).elim

/-- Against an external regular target whose core misses L and both neck
bands, every finite transverse intersection and every sign of the final
double tube comes from one of the two original partner caps. -/
theorem smoothDoubleTube_partner_intersections_transport
    {L G : AnnularCInfFramedSphere M ∅}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀}
    {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (T : AnnularCInfFramedSphere M ∅)
    (hL : Disjoint (Set.range T.core) (Set.range L.core))
    (havoid₁ : ∀ (a w : SphereS2), |w.1 2 - 1/2| ≤ 1/8 →
      T.core a ≠ N.toAnnularCInfFramedSphere.core w)
    (havoid₂ : ∀ (a w : SphereS2), |w.1 2 + 1/2| ≤ 1/8 →
      T.core a ≠ N.toAnnularCInfFramedSphere.core w)
    (hPzone : ∀ (a w : SphereS2), T.core a = (G.shiftFrame v₁ r₀ hr₀ hb₁).core w →
      -1/4 < w.1 2)
    (hNzone : ∀ (a w : SphereS2),
      T.core a = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core w →
      w.1 2 < 1/4)
    (hfinP : {q : SphereS2 × SphereS2 | T.core q.1 = (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.2}.Finite)
    (hfinN : {q : SphereS2 × SphereS2 |
      T.core q.1 = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2}.Finite)
    (htrP : ∀ q : SphereS2 × SphereS2, T.core q.1 = (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D T q.1)
        (annularSphereLocalCoreMap4D (G.shiftFrame v₁ r₀ hr₀ hb₁) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0)
    (htrN : ∀ q : SphereS2 × SphereS2,
      T.core q.1 = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D T q.1)
        (annularSphereLocalCoreMap4D (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) :
    let D := N.toAnnularCInfFramedSphere
    ∃ hfin : {q : SphereS2 × SphereS2 | D.core q.1 = T.core q.2}.Finite,
      (∀ q : SphereS2 × SphereS2, D.core q.1 = T.core q.2 →
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D D q.1)
          (annularSphereLocalCoreMap4D T q.2)
          (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
      annularAlgInter orient D T hfin =
        annularAlgInter orient T (G.shiftFrame v₁ r₀ hr₀ hb₁) hfinP +
        annularAlgInter orient T (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D hfinN := by
  classical
  let D := N.toAnnularCInfFramedSphere
  obtain ⟨hfinL,hzero⟩ := step3_annularAlgInter_zero_of_disjoint orient T L hL
  obtain ⟨hfinD,htrD,hsumD⟩ := smoothDoubleTube_algebraic_duality_4d orient N
    (X := SphereS2) (fun w => T.core w) (annularSphereLocalCoreMap4D T)
    sphereLocalCoord4D (annularSphereLocalCoreMap4D_apply_coord T)
    havoid₁ havoid₂ (fun a w he => (Set.disjoint_left.mp hL ⟨a,rfl⟩ ⟨w,he.symm⟩).elim)
    hPzone hNzone hfinL hfinP hfinN
  have hfin : {q : SphereS2 × SphereS2 | D.core q.1 = T.core q.2}.Finite := by
    let e : {q : SphereS2 × SphereS2 | T.core q.1 = D.core q.2} ≃
        {q : SphereS2 × SphereS2 | D.core q.1 = T.core q.2} :=
      { toFun := fun q => ⟨(q.1.2,q.1.1),q.2.symm⟩
        invFun := fun q => ⟨(q.1.2,q.1.1),q.2.symm⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    letI : Finite {q : SphereS2 × SphereS2 | T.core q.1 = D.core q.2} := hfinD.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ e)
  refine ⟨hfin,?_,?_⟩
  · intro q hq
    rw [← manifoldTransverseSign4D_swap_s3b orient
      (by rw [annularSphereLocalCoreMap4D_apply_coord,annularSphereLocalCoreMap4D_apply_coord]; exact hq)]
    rcases htrD (q.2,q.1) hq.symm with ⟨w,hw,_⟩ | ⟨w,hw,hsign⟩ | ⟨w,hw,hsign⟩
    · exact (Set.disjoint_left.mp hL ⟨q.2,rfl⟩ ⟨w,hw.symm⟩).elim
    · rw [hsign]; exact htrP (q.2,w) hw
    · rw [hsign]; exact htrN (q.2,w) hw
  · rw [annularAlgInter_comm_A7 orient T D hfinD hfin]
    change annularAlgInter orient T D hfinD =
        annularAlgInter orient T (G.shiftFrame v₁ r₀ hr₀ hb₁) hfinP +
        annularAlgInter orient T (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D hfinN
    change annularAlgInter orient T D hfinD =
        annularAlgInter orient T L hfinL +
        annularAlgInter orient T (G.shiftFrame v₁ r₀ hr₀ hb₁) hfinP +
        annularAlgInter orient T (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D hfinN at hsumD
    rw [hzero,zero_add] at hsumD
    exact hsumD

end Pairings

#print axioms step3_annularAlgInter_zero_of_disjoint
#print axioms smoothDoubleTube_partner_intersections_transport

end Poincare4DModern.Outer
