import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Y2_SupportedCapCoordinates4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Y3_OrientedSourceGerms4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Install prescribed regular germs on a single immersed cap, inside arbitrary
neighborhoods of a finite collection of distinct interior source sites. -/

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private def translation (a : Euc4) : SmoothEucDiffeo 4 where
  toEquiv := {
    toFun := fun z => a + z
    invFun := fun z => z - a
    left_inv := fun z => show a + z - a = z by abel
    right_inv := fun z => show a + (z - a) = z by abel }
  contDiff_toFun := contDiff_const.add contDiff_id
  contDiff_invFun := contDiff_id.sub contDiff_const

/-- Reparametrize near all selected preimages on one cap. Each germ has its
own orientation sign in the first base coordinate. The new cap has the same framed image, the
same open framed image, and is pointwise unchanged outside the given rooms. -/
theorem cdxAstraV3B_realize_finite_cap_germs
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {I : Type} [Finite I] (a : I → Euc4) (ha : Injective a)
    (O : I → Set Euc4) (hO : ∀ i, O i ∈ 𝓝 (a i))
    (hInt : ∀ i, O i ⊆ handleToEuc4 '' handleInterior)
    (F : I → Euc4 → M)
    (germ : ∀ i, ∃ (d : ℝ) (A : Euc4 → Euc4), 0 < d ∧ A 0 = 0 ∧
      ContDiffOn ℝ ∞ A (ball 0 d) ∧ Bijective (fderiv ℝ A 0) ∧
      ∀ z ∈ ball 0 d, C.disc.extMap (a i + A z) = F i z) :
    ∃ (D : SmoothCap4D b) (σ : I → Bool),
      range D.disc.framing = range C.disc.framing ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ z, (∀ i, z ∉ O i) → D.disc.extMap z = C.disc.extMap z) ∧
      ∀ i, (fun z => D.disc.extMap (a i + z)) =ᶠ[𝓝 0] F i ∘ cdxAstraV3B_coordinateFlip 0 (σ i) := by
  classical
  let near (i : I) : Set Euc4 := ⋂ j : {j : I // j ≠ i}, {z | dist z (a i) < dist z (a j.1)}
  have hn (i : I) : near i ∈ 𝓝 (a i) := by
    apply (isOpen_iInter_of_finite fun j : {j : I // j ≠ i} =>
      isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)).mem_nhds
    exact mem_iInter.mpr fun j => by simpa using dist_pos.mpr (ha.ne j.2.symm)
  choose R hR hSub using fun i => Metric.mem_nhds_iff.mp (inter_mem (hO i) (hn i))
  let U (i : I) := ball (a i) (R i)
  have hSep : Pairwise (Disjoint on U) := by
    intro i j hij
    apply disjoint_left.mpr
    intro z hi hj
    exact lt_asymm (show dist z (a i) < dist z (a j) from mem_iInter.mp (hSub i hi).2 ⟨j,hij.symm⟩)
      (mem_iInter.mp (hSub j hj).2 ⟨i,hij⟩)
  have mk (i : I) : ∃ (σ : Bool) (D : SmoothEucDiffeo 4),
      (∀ z ∉ U i, D.toEquiv z = z) ∧
      (fun z => C.disc.extMap (D.toEquiv (a i + z))) =ᶠ[𝓝 0] F i ∘ cdxAstraV3B_coordinateFlip 0 σ := by
    obtain ⟨d,A,hd,h0,hcd,hbij,heq⟩ := germ i
    obtain ⟨σ,ψ,hout,hin⟩ := cdxAstraV3B_supported_source_germ_at 0 (ball_mem_nhds _ hd) hcd h0 hbij (hR i)
    let T := translation (a i)
    refine ⟨σ,(T.symm.trans ψ).trans T,?_,?_⟩
    · intro z hz
      change a i + ψ.toEquiv (z - a i) = z
      rw [hout _ (le_of_not_gt fun h => hz (mem_ball.mpr (by simpa [dist_eq_norm] using h)))]
      abel
    · have hsmall : ∀ᶠ z in 𝓝 (0:Euc4), cdxAstraV3B_coordinateFlip 0 σ z ∈ ball 0 d := by
        have hf := (cdxAstraV3B_coordinateFlip 0 σ).continuous.continuousAt (x := 0)
        apply hf.preimage_mem_nhds
        simpa using ball_mem_nhds (0:Euc4) hd
      filter_upwards [hin,hsmall] with z hz hs
      change C.disc.extMap (a i + ψ.toEquiv (a i + z - a i)) = _
      rw [show a i + z - a i = z by abel, hz]
      exact heq _ hs
  choose σ D hD hGerm using mk
  obtain ⟨T,hT,hOut⟩ := cdxAstraV3B_finite_source_coordinate_changes U hSep D hD
  have hTfix (z) (hz : z ∉ ⋃ i, U i) := hOut z fun i hi => hz (mem_iUnion.mpr ⟨i,hi⟩)
  obtain ⟨B,hB,hr,ho⟩ := cdxAstraV3B_reparametrize_cap_interior C T
    (iUnion_subset fun i z hz => hInt i (hSub i hz).1) hTfix
  refine ⟨B,σ,hr,ho,?_,?_⟩
  · intro z hz
    rw [hB, Function.comp_apply, hOut z fun i hi => hz i (hSub i hi).1]
  · intro i
    filter_upwards [hGerm i,ball_mem_nhds (0:Euc4) (hR i)] with z h hz
    have hmem : a i + z ∈ U i := by simpa [U,mem_ball,dist_eq_norm] using hz
    change B.disc.extMap (a i + z) = _
    rw [hB, Function.comp_apply, hT i _ hmem]
    exact h

#print axioms cdxAstraV3B_realize_finite_cap_germs
end Poincare4DModern.Core
