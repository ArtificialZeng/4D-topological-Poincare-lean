import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_04_BBLinkingObstruction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_GlobalInitialBoundaryLinkingAudit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
A budget-wide obstruction to changing the separated witness. All points
of a cap controlled at radius `ε` must satisfy simultaneous control
inequalities with every attaching core point. The allowed band is
independent of which cap fills that boundary. A crossing certificate
on these bands therefore survives arbitrary admissible changes of the
separated witness, not merely carrier-contained or small metric changes.
The certificate itself is an additional geometric premise.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Abstract

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M}
  (r : M → HalfLine) (ε : ControlRadius)

/-- Two-sided control band determined only by the fixed attaching core. -/
def cdxUltra25B_controlBand (b : FramedDiskBoundary M K) : Set M :=
  {p | ∀ z : BoundaryS1,
    dist (r (cdxUltra25_attachCore b z)) (r p) < ε (r (cdxUltra25_attachCore b z)) ∧
    dist (r p) (r (cdxUltra25_attachCore b z)) < ε (r p)}

theorem cdxUltra25B_controlled_core_in_band
    {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (hSmall : HasControlDiameter r ε (Set.range C.disc.framing)) :
    Set.range C.disc.core ⊆ cdxUltra25B_controlBand r ε b := by
  rintro _ ⟨u,rfl⟩ z
  have hC : C.disc.core u ∈ Set.range C.disc.framing :=
    C.disc.range_core_subset ⟨u,rfl⟩
  have hB : cdxUltra25_attachCore b z ∈ Set.range C.disc.framing :=
    C.disc.range_core_subset ⟨boundaryS1ToD2 z,C.disc.core_agrees_boundary z⟩
  exact ⟨hSmall _ hB _ hC,hSmall _ hC _ hB⟩

/-- The obstruction geometry is expressed on a common subset of the
budget-wide bands rather than on the range of any particular cap. -/
structure CdxUltra25BBudgetCrossingCert
    (b₁ b₂ : FramedDiskBoundary M K) where
  U₁ : Set M
  U₂ : Set M
  coords : M → Euc2 × Euc2
  hCont : ContinuousOn coords (U₁ ∪ U₂)
  hInj : InjOn coords (U₁ ∪ U₂)
  hSlab₁ : ∀ p ∈ U₁, ‖(coords p).2‖ < 1
  hSlab₂ : ∀ p ∈ U₂, ‖(coords p).1‖ < 1
  hBdy₁ : ∀ z : BoundaryS1, coords (cdxUltra25_attachCore b₁ z) = (z.1,0)
  hBdy₂ : ∀ z : BoundaryS1, coords (cdxUltra25_attachCore b₂ z) = (0,z.1)

theorem cdxUltra25B_crossing_inside_allowed_sets
    {b₁ b₂ : FramedDiskBoundary M K}
    (H : CdxUltra25BBudgetCrossingCert b₁ b₂)
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    (hSub₁ : Set.range C₁.disc.core ⊆ H.U₁)
    (hSub₂ : Set.range C₂.disc.core ⊆ H.U₂) :
    ∃ u v : ClosedD2, C₁.disc.core u = C₂.disc.core v := by
  let f : C(ClosedD2,Euc2 × Euc2) :=
    ⟨fun u => H.coords (C₁.disc.core u), H.hCont.comp_continuous
      C₁.disc.core.continuous (fun u => Or.inl (hSub₁ ⟨u,rfl⟩))⟩
  let g : C(ClosedD2,Euc2 × Euc2) :=
    ⟨fun v => H.coords (C₂.disc.core v), H.hCont.comp_continuous
      C₂.disc.core.continuous (fun v => Or.inr (hSub₂ ⟨v,rfl⟩))⟩
  have hf (u : ClosedD2) (hu : ‖(u : Euc 2)‖ = 1) : f u = (u.1,0) := by
    let z : BoundaryS1 := ⟨u.1,mem_sphere_zero_iff_norm.mpr hu⟩
    have hz : boundaryS1ToD2 z = u := Subtype.ext rfl
    change H.coords (C₁.disc.core u) = _
    rw [← hz,C₁.disc.core_agrees_boundary]
    exact H.hBdy₁ z
  have hg (v : ClosedD2) (hv : ‖(v : Euc 2)‖ = 1) : g v = (0,v.1) := by
    let z : BoundaryS1 := ⟨v.1,mem_sphere_zero_iff_norm.mpr hv⟩
    have hz : boundaryS1ToD2 z = v := Subtype.ext rfl
    change H.coords (C₂.disc.core v) = _
    rw [← hz,C₂.disc.core_agrees_boundary]
    exact H.hBdy₂ z
  obtain ⟨u,v,hEq⟩ := caseASep_crossing_disks_intersect f g hf hg
    (fun u => H.hSlab₁ _ (hSub₁ ⟨u,rfl⟩))
    (fun v => H.hSlab₂ _ (hSub₂ ⟨v,rfl⟩))
  exact ⟨u,v,H.hInj (Or.inl (hSub₁ ⟨u,rfl⟩)) (Or.inr (hSub₂ ⟨v,rfl⟩)) hEq⟩

theorem cdxUltra25B_controlled_boundary_crossing
    {b₁ b₂ : FramedDiskBoundary M K}
    (H : CdxUltra25BBudgetCrossingCert b₁ b₂)
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    (hSmall₁ : HasControlDiameter r ε (Set.range C₁.disc.framing))
    (hSmall₂ : HasControlDiameter r ε (Set.range C₂.disc.framing))
    (hBand₁ : cdxUltra25B_controlBand r ε b₁ ⊆ H.U₁)
    (hBand₂ : cdxUltra25B_controlBand r ε b₂ ⊆ H.U₂) :
    ∃ u v : ClosedD2, C₁.disc.core u = C₂.disc.core v :=
  cdxUltra25B_crossing_inside_allowed_sets H C₁ C₂
    ((cdxUltra25B_controlled_core_in_band r ε C₁ hSmall₁).trans hBand₁)
    ((cdxUltra25B_controlled_core_in_band r ε C₂ hSmall₂).trans hBand₂)

end Abstract

section Sub25

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

theorem cdxUltra25B_generic_controlled
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    HasControlDiameter r (extra05_r1WhitRadius η_fill)
      (Set.range (G.C x).disc.framing) := by
  apply HasControlDiameter.mono (G.sub x)
  rcases x with ⟨k,⟨j|j,h⟩⟩
  · exact (sep.hCpar_small k j h).1
  · exact (sep.hCpar_small k j h).2

/-- Every generic family over every admissible separated witness has
a B-B hit under a fixed-boundary budget-wide crossing certificate.
This is independent of the chosen initial cap carriers. -/
theorem cdxUltra25B_budget_crossing_no_caseA
    (sep₀ : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep₀.hG_eq)
    (hne : x ≠ y) (hx : x.2.1.isRight = true) (hy : y.2.1.isRight = true)
    (H : CdxUltra25BBudgetCrossingCert
      (extra05E_sub25_parBdry x) (extra05E_sub25_parBdry y))
    (hBand₁ : cdxUltra25B_controlBand r (extra05_r1WhitRadius η_fill)
      (extra05E_sub25_parBdry x) ⊆ H.U₁)
    (hBand₂ : cdxUltra25B_controlBand r (extra05_r1WhitRadius η_fill)
      (extra05E_sub25_parBdry y) ⊆ H.U₂)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)) :
    ¬ ∃ Sel : Extra05EPunctureSelection G,
      ∀ z (u : Sel.P z), (Sel.partner z u).1.2.1.isRight = false := by
  obtain ⟨u,v,hEq⟩ := cdxUltra25B_controlled_boundary_crossing r
    (extra05_r1WhitRadius η_fill) H (G.C x) (G.C y)
    (cdxUltra25B_generic_controlled sep G x) (cdxUltra25B_generic_controlled sep G y)
    hBand₁ hBand₂
  intro hSel
  exact hne (congrArg Prod.fst ((cdxUltra25_sub25_caseA_targets_iff G).mp hSel x y u v hx hy hEq))

/-- Disjoint fixed-boundary control bands eliminate cross hits even
when the two initial caps and the generic family are replaced. -/
theorem cdxUltra25B_budget_disjoint_no_pair
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hDisj : Disjoint
      (cdxUltra25B_controlBand r (extra05_r1WhitRadius η_fill) (extra05E_sub25_parBdry x))
      (cdxUltra25B_controlBand r (extra05_r1WhitRadius η_fill) (extra05E_sub25_parBdry y))) :
    Disjoint (Set.range (G.C x).disc.core) (Set.range (G.C y).disc.core) :=
  hDisj.mono
    (cdxUltra25B_controlled_core_in_band r _ (G.C x) (cdxUltra25B_generic_controlled sep G x))
    (cdxUltra25B_controlled_core_in_band r _ (G.C y) (cdxUltra25B_generic_controlled sep G y))

end Sub25
#print axioms cdxUltra25B_controlBand
#print axioms cdxUltra25B_controlled_core_in_band
#print axioms cdxUltra25B_crossing_inside_allowed_sets
#print axioms cdxUltra25B_controlled_boundary_crossing
#print axioms cdxUltra25B_generic_controlled
#print axioms cdxUltra25B_budget_crossing_no_caseA
#print axioms cdxUltra25B_budget_disjoint_no_pair
end Poincare4DModern.Core
