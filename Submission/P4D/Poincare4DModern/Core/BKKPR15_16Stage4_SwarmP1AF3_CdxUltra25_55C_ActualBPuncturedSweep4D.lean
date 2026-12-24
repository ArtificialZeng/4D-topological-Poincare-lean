import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_54C_LowSweepGenericTranslation4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_54A_FiniteHitRoundPuncture4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Genuine punctured low-sweep escape from an actual smooth B filling:
a small Sard translation followed by one stereographic round puncture
removes every intersection with the filling. A positive ambient
neighborhood remains in the corner and clear of all already avoided
closed obstacles. This is a free puncture and does not specify the
framed finger seam, the symplectic cap data or the global body factory. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M}

def cdxUltra25_translatedLowSweepParam
    (C : SmoothChart4D M K) (α : ℝ) (v : Euc4) (w : BoundaryS1 × BoundaryS1) : M :=
  C.e.symm (C.scaledAffine (cdxUltra25_lowSweep α (w.1.1,w.2.1)) + v)

private theorem translatedParam_range55
    (C : SmoothChart4D M K) (α : ℝ) (v : Euc4) :
    Set.range (cdxUltra25_translatedLowSweepParam C α v) =
      cdxUltra25_translatedLowSweep C α v := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,⟨(w.1.1,w.2.1),⟨w.1.2,w.2.2⟩,rfl⟩,rfl⟩
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨(⟨w.1,hw.1⟩,⟨w.2,hw.2⟩),rfl⟩

private theorem translatedParam_props55
    (C : SmoothChart4D M K) (α : ℝ) (v : Euc4)
    (hT : ∀ z ∈ cdxUltra25_lowSweepSet α, C.scaledAffine z+v ∈ C.e.target) :
    Injective (cdxUltra25_translatedLowSweepParam C α v) ∧
      Continuous (cdxUltra25_translatedLowSweepParam C α v) := by
  let G := fun w : BoundaryS1 × BoundaryS1 => C.scaledAffine (cdxUltra25_lowSweep α (w.1.1,w.2.1)) + v
  have hG (w : BoundaryS1 × BoundaryS1) : G w ∈ C.e.target :=
    hT _ ⟨(w.1.1,w.2.1),⟨w.1.2,w.2.2⟩,rfl⟩
  refine ⟨?_, C.e.continuousOn_symm.comp_continuous ?_ hG⟩
  · intro w q h
    have he := C.e.symm.injOn (hG w) (hG q) h
    have he' : C.scaledAffine (cdxUltra25_lowSweep α (w.1.1,w.2.1)) =
        C.scaledAffine (cdxUltra25_lowSweep α (q.1.1,q.2.1)) := add_right_cancel he
    have hw : (w.1.1,w.2.1) ∈ cdxUltra25_lowSweepDomain := ⟨w.1.2,w.2.2⟩
    have hq : (q.1.1,q.2.1) ∈ cdxUltra25_lowSweepDomain := ⟨q.1.2,q.2.2⟩
    have he'' : cdxUltra25_lowSweep α (w.1.1,w.2.1) = cdxUltra25_lowSweep α (q.1.1,q.2.1) :=
      C.scaledAffineHomeo.injective he'
    have hp : (w.1.1,w.2.1) = (q.1.1,q.2.1) :=
      cdxUltra25_lowSweep_injOn α hw hq he''
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))
  · have h₁ : Continuous (fun w : BoundaryS1 × BoundaryS1 => (w.1 : Euc2)) :=
      continuous_subtype_val.comp continuous_fst
    have h₂ : Continuous (fun w : BoundaryS1 × BoundaryS1 => (w.2 : Euc2)) :=
      continuous_subtype_val.comp continuous_snd
    have h₃ : Continuous (fun w : BoundaryS1 × BoundaryS1 =>
      cdxUltra25_lowSweep α (w.1.1,w.2.1)) :=
        (cdxUltra25_lowSweep_contDiff α).continuous.comp (h₁.prodMk h₂)
    exact (C.scaledAffineHomeo.continuous.comp h₃).add continuous_const

/-- Every smooth compact disc-like carrier can be avoided by a
genuine one-disk-punctured low torus, including its puncture boundary,
after an arbitrarily small translation. The two essential coordinate
circles survive. Its whole positive-radius metric neighborhood can be
kept within the prescribed open corner region and away from both the
carrier and any previously avoided closed obstacle set. -/
theorem cdxUltra25_exists_puncturedLowSweep_clear_smoothCarrier
    (C : SmoothChart4D M K) (hC : 4*C.scale ≤ C.radius) (α : ℝ)
    (F : Euc2 → M) (hF : ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ F)
    (D : Set Euc2) (hD : IsCompact D)
    (Z : Set M) (hZ : IsClosed Z)
    (hClear : Disjoint (C.scaledEmbed '' cdxUltra25_lowSweepSet α) Z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : Euc4, ‖v‖ < ε ∧ ∃ p q : BoundaryS1, ∃ R δ : ℝ,
      0 < R ∧ 0 < δ ∧
      (∀ z ∈ cdxUltra25_lowSweepSet α, C.scaledAffine z+v ∈ C.e.target) ∧
      let f := cdxUltra25_translatedLowSweepParam C α v
      let A := Set.univ \ cdxUltra25_productStereo p q '' ball (0:Euc2) R
      Injective f ∧ Continuous f ∧ IsCompact (f '' A) ∧
      (({p} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {q})) ⊆ A ∧
      Metric.thickening δ (f '' A) ⊆ C.imgOpenBall ∧
      Disjoint (Metric.thickening δ (f '' A)) (Z ∪ F '' D) := by
  obtain ⟨v,hv,hT,hIn,hDisj,hFin⟩ :=
    cdxUltra25_exists_translated_lowSweep_finite_hits C hC α F hF D hD Z hZ hClear ε hε
  let f := cdxUltra25_translatedLowSweepParam C α v
  have hrange : Set.range f = cdxUltra25_translatedLowSweep C α v :=
    translatedParam_range55 C α v
  obtain ⟨hi,hcont⟩ := translatedParam_props55 C α v hT
  have hFin' : (Set.range f ∩ F '' D).Finite := by rw [hrange]; exact hFin
  obtain ⟨p,q,R,hR,hAvoid,hSlices⟩ :=
    cdxUltra25_finite_ambient_hits_puncturable f hi (F '' D) hFin'
  let A := Set.univ \ cdxUltra25_productStereo p q '' ball (0:Euc2) R
  have hA : IsCompact (f '' A) := (cdxUltra25_productStereo_retained_compact p q R).image hcont
  have hsub : f '' A ⊆ cdxUltra25_translatedLowSweep C α v := by
    rw [← hrange]
    exact image_subset_range _ _
  have hRoom : IsOpen (C.imgOpenBall ∩ (Z ∪ F '' D)ᶜ) :=
    C.isOpen_imgOpenBall.inter ((hZ.union (hD.image hF.continuous).isClosed).isOpen_compl)
  have hARoom : f '' A ⊆ C.imgOpenBall ∩ (Z ∪ F '' D)ᶜ := by
    intro x hx
    refine ⟨hIn (hsub hx),?_⟩
    rintro (hz|hd)
    · exact Set.disjoint_left.mp hDisj (hsub hx) hz
    · exact Set.disjoint_left.mp hAvoid hx hd
  obtain ⟨δ,hδ,hδsub⟩ := hA.exists_thickening_subset_open hRoom hARoom
  refine ⟨v,hv,p,q,R,δ,hR,hδ,hT,hi,hcont,hA,hSlices, hδsub.trans inter_subset_left,?_⟩
  rw [Set.disjoint_left]
  exact fun x hx hz => (hδsub hx).2 hz


section ActualB

variable [SecondCountableTopology M] {r : M → HalfLine} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r
    (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- The smooth-carrier result applies to an arbitrary actual prepared
B cap, including every admissible pushed B cap; neither graph geometry
nor confinement in the corner chart is needed. The entire clearance
neighborhood has both literal control budgets. -/
theorem cdxUltra25_exists_puncturedLowSweep_clear_actualB
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (m : Qv.Q.S.κ) (α : ℝ)
    (C_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)))
    (Z : Set M) (hZ : IsClosed Z)
    (hClear : Disjoint ((Qv.Q.cornerChart m).chart.scaledEmbed '' cdxUltra25_lowSweepSet α) Z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : Euc4, ‖v‖ < ε ∧ ∃ p q : BoundaryS1, ∃ R δ : ℝ,
      0 < R ∧ 0 < δ ∧
      (∀ z ∈ cdxUltra25_lowSweepSet α,
        (Qv.Q.cornerChart m).chart.scaledAffine z+v ∈ (Qv.Q.cornerChart m).chart.e.target) ∧
      let f := cdxUltra25_translatedLowSweepParam (Qv.Q.cornerChart m).chart α v
      let A := Set.univ \ cdxUltra25_productStereo p q '' ball (0:Euc2) R
      let U := Metric.thickening δ (f '' A)
      Injective f ∧ Continuous f ∧ IsCompact (f '' A) ∧
      (({p} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {q})) ⊆ A ∧
      U ⊆ (Qv.Q.cornerChart m).chart.imgOpenBall ∧
      Disjoint U (Z ∪ Set.range C_B.disc.core) ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) U ∧
      HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) U := by
  let F := discCoreMap4D C_B.disc
  have hEq : F '' (closedBall (0:Euc2) 1) = Set.range C_B.disc.core := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,(discCoreMap4D_eq_core C_B.disc ⟨u,hu⟩).symm⟩
    · rintro ⟨u,rfl⟩
      exact ⟨u.1,u.2,discCoreMap4D_eq_core C_B.disc u⟩
  obtain ⟨v,hv,p,q,R,δ,hR,hδ,hT,hi,hcont,hcmp,hSlices,hInside,hDisj⟩ :=
    cdxUltra25_exists_puncturedLowSweep_clear_smoothCarrier
      (Qv.Q.cornerChart m).chart (Qv.Q.cornerChart m).scale_four.le α
      F (swarmW03_contMDiff_discCoreMap4D C_B.disc) (closedBall (0:Euc2) 1)
      (isCompact_closedBall _ _) Z hZ hClear ε hε
  rw [hEq] at hDisj
  have hBud := cdx25p1_corner_chart_budget_v4 Qv m
    (hInside.trans (Qv.Q.cornerChart m).chart.imgOpenBall_subset_imgBall)
  exact ⟨v,hv,p,q,R,δ,hR,hδ,hT,hi,hcont,hcmp,hSlices,hInside,hDisj,hBud.1,hBud.2⟩

end ActualB

#print axioms cdxUltra25_exists_puncturedLowSweep_clear_smoothCarrier
#print axioms cdxUltra25_exists_puncturedLowSweep_clear_actualB

end Poincare4DModern.Core
