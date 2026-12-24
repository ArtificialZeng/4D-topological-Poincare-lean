import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3PendingGeometry4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3PendingActiveWhitneyClearance4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Transfer the complete actual current strict-interior genericity
of one pending Whitney after the reciprocal ambient clearance. The
new active map has exactly the same current sheet coincidences and
local germs at each such coincidence. The old fixed source incidence
therefore survives, including the finite hit set and actual guide
avoidance. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ δW δ' : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ} {D : Stage3MixedWhitneyArcs S}
  (T : Stage3SelectedMixedWhitneyFamily D δW)
  {N : D.κ → Set M} {V : Stage2BalancedDETData P δ'} {L : Set D.κ}
  (R : Stage3PendingGeometry T N V L)

namespace Stage3PendingGeometry
include R

/-- The original collar boundary is also contained in the current
edited sheet family, by exact source protection on the active guides. -/
theorem collar_boundary_in_current_union {k : D.κ} (hk : k∈L)
    (hN : ∀ k, D.image k ⊆ interior (N k)) :
    T.collar k '' parabLensBdry4D ⊆ stage3CoreUnion V := by
  refine (D.collar_boundary_in_guide k (T.radius_pos k) (T.disc_eq k) (T.sphere_eq k)).trans ?_
  intro x hx
  rcases hx with ⟨t,rfl⟩|⟨t,rfl⟩
  · have hMem : (S.F₁ (D.pair k).disc).core (D.α k t) ∈ N k :=
      interior_subset (hN k (Or.inl ⟨t,rfl⟩))
    have he := (R.guide k hk).1 _ _ (Or.inl hMem)
    exact Set.mem_iUnion.mpr ⟨(D.pair k).disc,Or.inl ⟨D.α k t,he⟩⟩
  · have hMem : (S.G₁ (D.pair k).sphere).core (D.β k t) ∈ N k :=
      interior_subset (hN k (Or.inr ⟨t,rfl⟩))
    have he := (R.guide k hk).2 _ _ (Or.inl hMem)
    exact Set.mem_iUnion.mpr ⟨(D.pair k).sphere,Or.inr ⟨D.β k t,he⟩⟩

/-- Current geometric sheet conditions are transported to a modified
active core as soon as exact coincidence and germ agreement at all
current sheet hits is proved. Those are actual outputs of reciprocal
foreign-W double-point clearance, not added geometric hypotheses. -/
theorem active_current_genericity_of_hit_agreement
    {k : D.κ} (hk : k ∈ L) (α : Euc 2 → M)
    (hAgree : ∀ p ∈ parabLens2D, ∀ a : SheetDom ι,
      α p = sheetCore V.F₁ V.G₁ a ↔ (T.framed k).wCore p = sheetCore V.F₁ V.G₁ a)
    (hGerm : ∀ p ∈ parabLens2D, (T.framed k).wCore p ∈ stage3CoreUnion V →
      α =ᶠ[𝓝 p] (T.framed k).wCore)
    (hN : ∀ k, D.image k ⊆ interior (N k))
    (hOld : ∀ k, {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
      (T.framed k).wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}.Finite)
    (hGuide : ∀ p ∈ parabLensInt2D, ∀ l (t : unitInterval),
      (T.framed k).wCore p ≠ D.discArc l t ∧ (T.framed k).wCore p ≠ D.sphereArc l t) :
    (∀ p ∈ parabLensInt2D, ∀ i (x : ClosedD2), IsManifoldTransverseAt 4 α (discCoreMap4D (V.F₁ i)) p x.1) ∧
    (∀ p ∈ parabLensInt2D, ∀ i (u : SphereS2), IsManifoldTransverseAt 4 α
      (sphereLocalCoreMap4D (V.G₁ i) u) p (sphereLocalCoord4D u)) ∧
    (∀ p ∈ parabLensInt2D, ∀ a b : SheetDom ι, a ≠ b →
      sheetCore V.F₁ V.G₁ a = sheetCore V.F₁ V.G₁ b → α p ≠ sheetCore V.F₁ V.G₁ a) ∧
    (∀ p ∈ parabLensInt2D, ∀ l ∈ L, ∀ t : unitInterval,
      α p ≠ D.discArc l t ∧ α p ≠ D.sphereArc l t) ∧
    {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧ α pa.1 = sheetCore V.F₁ V.G₁ pa.2}.Finite ∧
    (∀ p ∈ parabLens2D, ∀ i (x : ClosedD2), α p = (V.F₁ i).core x →
      T.carrier k ⊆ stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier i) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro p hp i x he
    have hpL := parabLensInt2D_subset_parabLens2D hp
    have he' : α p = sheetCore V.F₁ V.G₁ (Sum.inl (i,x)) := he.trans (discCoreMap4D_eq_core _ _)
    have hOldHit := (hAgree p hpL (Sum.inl (i,x))).mp he'
    have hMem : (T.framed k).wCore p ∈ stage3CoreUnion V :=
      Set.mem_iUnion.mpr ⟨i,Or.inl ⟨x,hOldHit.symm⟩⟩
    have hEv := hGerm p hpL hMem
    have hOldTr := R.F_transv k hk p hp i x (hEv.eq_of_nhds.symm.trans he)
    change LinearMap.range (fderiv ℝ (chartAt Euc4 (α p) ∘ α) p).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (chartAt Euc4 (α p) ∘ discCoreMap4D (V.F₁ i)) x.1).toLinearMap = ⊤
    rw [hEv.eq_of_nhds,(hEv.fun_comp (chartAt Euc4 ((T.framed k).wCore p))).fderiv_eq]
    exact hOldTr
  · intro p hp i u he
    have hpL := parabLensInt2D_subset_parabLens2D hp
    have hu : sphereLocalCoreMap4D (V.G₁ i) u (sphereLocalCoord4D u) = (V.G₁ i).core u := by
      unfold sphereLocalCoreMap4D
      rw [sphereLocalParam4D_sphereLocalCoord4D]
      exact (V.G₁ i).extMap_eq u ⟨0,mem_closedBall_self zero_le_one⟩
    have he' : α p = sheetCore V.F₁ V.G₁ (Sum.inr (i,u)) := he.trans hu
    have hOldHit := (hAgree p hpL (Sum.inr (i,u))).mp he'
    have hMem : (T.framed k).wCore p ∈ stage3CoreUnion V :=
      Set.mem_iUnion.mpr ⟨i,Or.inr ⟨u,hOldHit.symm⟩⟩
    have hEv := hGerm p hpL hMem
    have hOldTr := R.G_transv k hk p hp i u (hEv.eq_of_nhds.symm.trans he)
    change LinearMap.range (fderiv ℝ (chartAt Euc4 (α p) ∘ α) p).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (chartAt Euc4 (α p) ∘ sphereLocalCoreMap4D (V.G₁ i) u)
        (sphereLocalCoord4D u)).toLinearMap = ⊤
    rw [hEv.eq_of_nhds,(hEv.fun_comp (chartAt Euc4 ((T.framed k).wCore p))).fderiv_eq]
    exact hOldTr
  · intro p hp a b hne he h
    exact R.no_sheet_double k hk p hp a b hne he ((hAgree p (parabLensInt2D_subset_parabLens2D hp) a).mp h)
  · intro p hp l hl t
    have hpL := parabLensInt2D_subset_parabLens2D hp
    have hF : (V.F₁ (D.pair l).disc).core (D.α l t) = D.discArc l t :=
      (R.guide l hl).1 _ _ (Or.inl (interior_subset (hN l (Or.inl ⟨t,rfl⟩))))
    have hG : (V.G₁ (D.pair l).sphere).core (D.β l t) = D.sphereArc l t :=
      (R.guide l hl).2 _ _ (Or.inl (interior_subset (hN l (Or.inr ⟨t,rfl⟩))))
    refine ⟨fun he => ?_, fun he => ?_⟩
    · exact (hGuide p hp l t).1
        (((hAgree p hpL (Sum.inl ((D.pair l).disc,D.α l t))).mp (he.trans hF.symm)).trans hF)
    · exact (hGuide p hp l t).2
        (((hAgree p hpL (Sum.inr ((D.pair l).sphere,D.β l t))).mp (he.trans hG.symm)).trans hG)
  · exact (Stage3PendingGeometry.finite_current_strict_hits T R hN hOld hk).subset
      (fun pa h => ⟨h.1,(hAgree pa.1 (parabLensInt2D_subset_parabLens2D h.1) pa.2).mp h.2⟩)
  · intro p hp i x he
    exact Stage3PendingGeometry.F_hit_has_original_incidence T R hk hp i x
      ((hAgree p hp (Sum.inl (i,x))).mp he).symm

end Stage3PendingGeometry
#print axioms Stage3PendingGeometry.collar_boundary_in_current_union
#print axioms Stage3PendingGeometry.active_current_genericity_of_hit_agreement
end Poincare4DModern.Core
