import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_07_NeckOnlySweep4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- The actual strict-neck localization from body avoidance applies to any
continuous or noncontinuous image set, not only the raw collars. -/
theorem cdx24P2_bodyClear_neckOnly
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {Z_extra X : Set M} (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hX : Disjoint X (extra05_bodyAndNeckSlabObs Qv))
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hp : S1.isParTorus l j) :
    ∀ z ∈ modelPuncturedTorus4D,
      (S1.t l).torusMap j z ∈ X → z ∈ cdx24Neck516Domain :=
  fun _ hz hx => cdx24_bodyClear_parContact_neck516 S1 hSplit hX l j hp hz hx

/-- A compact neck witness includes the upper transition slice, although the
strict-neck predicate excludes that slice. This prevents solving the exterior
contact premise just by putting the entire complementary slice into the
predeclared extra obstacle. -/
theorem cdx24P2_predeclared_guard_not_cover_exterior
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {Z_extra : Set M} (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hp : S1.isParTorus l j) :
    ¬ ((S1.t l).torusMap j '' (modelPuncturedTorus4D \ cdx24Neck516Domain) ⊆ Z_extra) := by
  intro hcover
  have h := hSplit l j
  cases hk : S1.kind l j with
  | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk] at hp
  | parallelTorus m sgn α ρ hα hρ0 hρ hA hB =>
    rw [hk] at h
    obtain ⟨Kn,hKc,hKd,hKs⟩ := h
    let W : ℝ → Euc4 := fun t => euc2ProdToEuc4 (t • torusBaseE0,0)
    let H : ℝ → M := fun t => (S1.t l).torusMap j (torusChordMap (W t))
    let I : Set ℝ := Icc (1 / 4) (5 / 16)
    have hWc : Continuous W :=
      continuous_euc2ProdToEuc4.comp ((continuous_id.smul continuous_const).prodMk continuous_const)
    have hnorm (t : ℝ) (ht : t ∈ I) : ‖(euc4ToEuc2Prod (W t)).1‖ = t := by
      dsimp [W]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_of_nonneg (by linarith [ht.1])]
      rw [norm_torusBaseE0,mul_one]
    have hW2 (t : ℝ) : (euc4ToEuc2Prod (W t)).2 = 0 :=
      congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (t • torusBaseE0,0))
    have hMod (t : ℝ) (ht : t ∈ I) : torusChordMap (W t) ∈ modelPuncturedTorus4D :=
      torusChordMap_mem_modelPuncturedTorus4D (by rw [hnorm t ht]; exact ht.1)
        (by rw [hnorm t ht]; linarith [ht.2]) (by rw [hW2]; simp)
    have hInv (t : ℝ) (ht : t ∈ I) :
        torusChordMap (W t) ∈ torusChordOpenDom ∧
        torusChordInv (torusChordMap (W t)) = W t :=
      torusChordInv_torusChordMap (by rw [hnorm t ht]; linarith [ht.2]) (by rw [hW2]; norm_num)
    have hHc : ContinuousOn H I :=
      ((S1.t l).htor_cd j).continuousOn.comp
        (contDiffOn_torusChordMap.continuousOn.comp hWc.continuousOn
          (fun t ht => by change ‖(euc4ToEuc2Prod (W t)).1‖ < 2; rw [hnorm t ht]; linarith [ht.2]))
        (fun t ht => (S1.t l).htor_dom j (hMod t ht))
    have hIco : Ico (1 / 4 : ℝ) (5 / 16) ⊆ I ∩ H ⁻¹' Kn := by
      intro t ht
      have hI : t ∈ I := ⟨ht.1,ht.2.le⟩
      refine ⟨hI,(hKs (torusChordMap (W t)) (hMod t hI)).1 ⟨(hInv t hI).1,?_⟩⟩
      rw [(hInv t hI).2,hnorm t hI]
      exact ht.2
    have hClosed : IsClosed (I ∩ H ⁻¹' Kn) :=
      hHc.preimage_isClosed_of_isClosed isClosed_Icc hKc.isClosed
    have hb : (5 / 16 : ℝ) ∈ closure (Ico (1 / 4 : ℝ) (5 / 16)) := by
      rw [closure_Ico (by norm_num : (1 / 4 : ℝ) ≠ 5 / 16)]
      exact ⟨by norm_num,le_rfl⟩
    have hEnd := closure_minimal hIco hClosed hb
    have hbmod := hMod (5 / 16) hEnd.1
    have hbnot : torusChordMap (W (5 / 16)) ∉ cdx24Neck516Domain := by
      intro hh
      have hlt := hh.2.2
      rw [(hInv (5 / 16) hEnd.1).2,hnorm (5 / 16) hEnd.1] at hlt
      exact lt_irrefl _ hlt
    exact Set.disjoint_left.mp hKd hEnd.2
      (Or.inl (Or.inl (hcover ⟨_,⟨hbmod,hbnot⟩,rfl⟩)))

end
#print axioms cdx24P2_bodyClear_neckOnly
#print axioms cdx24P2_predeclared_guard_not_cover_exterior
end Poincare4DModern.Core
