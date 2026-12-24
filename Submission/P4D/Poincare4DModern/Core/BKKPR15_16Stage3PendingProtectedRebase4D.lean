import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3PendingArcRebase4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3LocalMoves4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Protection of the actual pending source strips under supported edits.
All source germs and forbidden-point conditions needed by the rebased
arc system follow from source-labelled old/new pointwise agreement in
one fixed compact guide neighborhood. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section Germs
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {K : Set M} {N : Set M}

theorem stage3_discCoreMap_eventuallyEq_of_protected
    {b : FramedDiskBoundary M K} (F F' : CInfFramedDisc b)
    (h : ∀ x : ClosedD2, F.core x ∈ N → F'.core x = F.core x)
    (x : ClosedD2) (hx : x.1 ∈ OpenD2) (hN : F.core x ∈ interior N) :
    discCoreMap4D F' =ᶠ[𝓝 x.1] discCoreMap4D F := by
  have hc : Continuous (discCoreMap4D F) :=
    F.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
  have hn : discCoreMap4D F x.1 ∈ interior N := by rw [discCoreMap4D_eq_core]; exact hN
  filter_upwards [hc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hn),
    Metric.isOpen_ball.mem_nhds hx] with u hu hu'
  let z : ClosedD2 := ⟨u,Metric.ball_subset_closedBall hu'⟩
  change discCoreMap4D F' z.1 = discCoreMap4D F z.1
  rw [discCoreMap4D_eq_core,discCoreMap4D_eq_core]
  apply h z
  rw [← discCoreMap4D_eq_core F z]
  exact interior_subset hu

/-- Exact local sphere-core equality on the whole hemisphere source. -/
private def stage3_protected_sphereParam (u : SphereS2) (q : Euc 2) : SphereS2 :=
  ⟨sphereLocalParam4D u q,by
    unfold sphereLocalParam4D
    split_ifs
    · exact sphereS2HemispherePlus_mem_sphere q
    · exact sphereS2HemisphereMinusOriented_mem_sphere q⟩

private lemma stage3_protected_sphereParam_center (u : SphereS2) :
    stage3_protected_sphereParam u (sphereLocalCoord4D u) = u :=
  Subtype.ext (sphereLocalParam4D_sphereLocalCoord4D u)

private lemma stage3_protected_sphereParam_cont (u : SphereS2) :
    Continuous (stage3_protected_sphereParam u) := by
  refine Continuous.subtype_mk ?_ _
  change Continuous (sphereLocalParam4D u)
  unfold sphereLocalParam4D
  split_ifs
  · exact contDiff_sphereS2HemispherePlus.continuous
  · unfold sphereS2HemisphereMinusOriented
    exact contDiff_sphereS2HemisphereMinus.continuous.comp
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => by
        fin_cases j
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).continuous.neg))

private lemma stage3_protected_sphereCore_eq (G : CInfFramedSphere M K) (u : SphereS2) (q : Euc 2) :
    sphereLocalCoreMap4D G u q = G.core (stage3_protected_sphereParam u q) :=
  G.extMap_eq (stage3_protected_sphereParam u q) ⟨0,Metric.mem_closedBall_self zero_le_one⟩

theorem stage3_sphereLocalCoreMap_eventuallyEq_of_protected
    (G G' : CInfFramedSphere M K)
    (h : ∀ u : SphereS2, G.core u ∈ N → G'.core u = G.core u)
    (u : SphereS2) (hu : G.core u ∈ interior N) :
    sphereLocalCoreMap4D G' u =ᶠ[𝓝 (sphereLocalCoord4D u)] sphereLocalCoreMap4D G u := by
  have hc : Continuous (sphereLocalCoreMap4D G u) := by
    have he : sphereLocalCoreMap4D G u = G.core ∘ stage3_protected_sphereParam u :=
      funext (stage3_protected_sphereCore_eq G u)
    rw [he]
    exact G.core.continuous.comp (stage3_protected_sphereParam_cont u)
  have hn : sphereLocalCoreMap4D G u (sphereLocalCoord4D u) ∈ interior N := by
    rw [stage3_protected_sphereCore_eq,stage3_protected_sphereParam_center]
    exact hu
  filter_upwards [hc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hn)] with q hq
  rw [stage3_protected_sphereCore_eq,stage3_protected_sphereCore_eq]
  apply h _
  rw [← stage3_protected_sphereCore_eq G u q]
  exact interior_subset hq

end Germs

section Pending
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ δ' δ'' : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ} (D : Stage3MixedWhitneyArcs S)

namespace Stage3MixedWhitneyArcs

/-- Pending guide protection refers to both old and current source
images. This prevents a different source from moving into an unchanged
pending guide neighborhood. -/
def ProtectedCoreAgreement (V : Stage2BalancedDETData P δ') (L : Set D.κ) (N : D.κ → Set M) : Prop :=
  ∀ k ∈ L,
    (∀ i (x : ClosedD2), (S.F₁ i).core x ∈ N k ∨ (V.F₁ i).core x ∈ N k →
      (V.F₁ i).core x = (S.F₁ i).core x) ∧
    (∀ i (u : SphereS2), (S.G₁ i).core u ∈ N k ∨ (V.G₁ i).core u ∈ N k →
      (V.G₁ i).core u = (S.G₁ i).core u)

lemma protectedCoreAgreement_initial (L : Set D.κ) (N : D.κ → Set M) :
    D.ProtectedCoreAgreement S L N :=
  fun _ _ => ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩

/-- A supported edit disjoint from all still-pending neighborhoods
preserves exactly the protection invariant. -/
theorem protectedCoreAgreement_of_supported_edit
    {V : Stage2BalancedDETData P δ'} {V' : Stage2BalancedDETData P δ''}
    {L L' : Set D.κ} {N : D.κ → Set M} {C : Set M}
    (h : D.ProtectedCoreAgreement V L N) (hL : L' ⊆ L)
    (hDisj : ∀ k ∈ L', Disjoint C (N k))
    (hF : ∀ i, CoreEditSupported (V.F₁ i).core (V'.F₁ i).core C)
    (hG : ∀ i, CoreEditSupported (V.G₁ i).core (V'.G₁ i).core C) :
    D.ProtectedCoreAgreement V' L' N := by
  intro k hk
  have he := h k (hL hk)
  refine ⟨?_,?_⟩
  · intro i x hx
    rcases hx with hOld|hNew
    · have hEq := he.1 i x (Or.inl hOld)
      have hNo : (V.F₁ i).core x ∉ C :=
        fun hm => Set.disjoint_left.mp (hDisj k hk) hm (by rw [hEq]; exact hOld)
      exact ((hF i).eq_of_old_outside hNo).trans hEq
    · have hNo : (V'.F₁ i).core x ∉ C := fun hm => Set.disjoint_left.mp (hDisj k hk) hm hNew
      have hEq := (hF i).eq_of_new_outside hNo
      exact hEq.trans (he.1 i x (Or.inr (by rw [← hEq]; exact hNew)))
  · intro i u hu
    rcases hu with hOld|hNew
    · have hEq := he.2 i u (Or.inl hOld)
      have hNo : (V.G₁ i).core u ∉ C := fun hm => Set.disjoint_left.mp (hDisj k hk) hm (by rw [hEq]; exact hOld)
      exact ((hG i).eq_of_old_outside hNo).trans hEq
    · have hNo : (V'.G₁ i).core u ∉ C := fun hm => Set.disjoint_left.mp (hDisj k hk) hm hNew
      have hEq := (hG i).eq_of_new_outside hNo
      exact hEq.trans (he.2 i u (Or.inr (by rw [← hEq]; exact hNew)))

/-- An actual pending mixed arc restriction exists using only old/new
source protection in the fixed neighborhoods, exact pending labels and
unchanged distinguished diagonal parameters. Its charts and raw maps
are the old ones by definition. -/
def rebasePendingOfProtected (V : Stage2BalancedDETData P δ')
    (L : Set D.κ) (N : D.κ → Set M) (dm gm : D.κ → ℝ)
    (hdm : ∀ k, 0 < dm k ∧ dm k ≤ D.discMargin k)
    (hgm : ∀ k, 0 < gm k ∧ gm k ≤ D.sphereMargin k)
    (hN : ∀ k, D.image k ⊆ interior (N k))
    (hFmargin : ∀ k (u : Euc 2), |u 0| ≤ 1/4+dm k → |u 1-D.discY k| ≤ dm k →
      discCoreMap4D (S.F₁ (D.pair k).disc) (D.discMap k u) ∈ interior (N k))
    (hGmargin : ∀ k (u : Euc 2), |u 0| ≤ 1/4+gm k → |u 1-D.sphereY k| ≤ gm k →
      (S.G₁ (D.pair k).sphere).core (D.rawSphereParam k u) ∈ interior (N k))
    (hProtect : D.ProtectedCoreAgreement V L N)
    (hdiag : ∀ i, (V.diag_dual_pt i).1 = (S.diag_dual_pt i).1)
    (hexact : ∀ i j, V.excessMixed i j = D.pendingMixed L i j) : Stage3MixedWhitneyArcs V := by
  apply D.rebasePending V L dm gm hdm hgm hdiag hexact
  · intro k hk s
    let i := (D.pair k).disc
    let j := (D.pair k).sphere
    let x := (D.pair k).discPoint s
    let u := (D.pair k).spherePoint s
    have hxN : (S.F₁ i).core x ∈ interior (N k) := by
      exact hN k (Or.inl ⟨endParam s,by change (S.F₁ i).core (D.α k (endParam s)) = _; rw [D.α_end]⟩)
    have huN : (S.G₁ j).core u ∈ interior (N k) := by
      exact hN k (Or.inr ⟨endParam s,by change (S.G₁ j).core (D.β k (endParam s)) = _; rw [D.β_end]⟩)
    rw [p1a_transverseSign_congr_nhds P.orient
      (stage3_discCoreMap_eventuallyEq_of_protected (S.F₁ i) (V.F₁ i)
        (fun y hy => (hProtect k hk).1 i y (Or.inl hy)) x ((D.pair k).disc_interior s) hxN)
      (stage3_sphereLocalCoreMap_eventuallyEq_of_protected (S.G₁ j) (V.G₁ j)
        (fun y hy => (hProtect k hk).2 j y (Or.inl hy)) u huN)]
    exact (D.pair k).signed s
  · intro k hk u h0 h1 hbad
    let i := (D.pair k).disc
    have hRect := D.discRect k u (by linarith [(hdm k).2]) (h1.trans (hdm k).2)
    let x : ClosedD2 := ⟨D.discMap k u,Metric.ball_subset_closedBall hRect.1⟩
    have hOldN : (S.F₁ i).core x ∈ N k := by
      apply interior_subset
      rw [← discCoreMap4D_eq_core]
      exact hFmargin k u h0 h1
    have hEq := (hProtect k hk).1 i x (Or.inl hOldN)
    rcases hbad with ⟨z,⟨j,y,hne,he⟩,hz⟩|hd
    · have hzx : z = x := Subtype.ext hz
      subst z
      have hNewN : (V.F₁ j).core y ∈ N k := by rw [← he,hEq]; exact hOldN
      have hEq' := (hProtect k hk).1 j y (Or.inr hNewN)
      apply hRect.2
      exact Or.inl ⟨x,⟨j,y,hne,hEq.symm.trans (he.trans hEq')⟩,rfl⟩
    · apply hRect.2
      exact Or.inr (by rw [← hdiag]; exact hd)
  · intro k hk u h0 h1 hbad
    let i := (D.pair k).sphere
    let x := D.rawSphereParam k u
    have hRect := D.sphereRect k u (by linarith [(hgm k).2]) (h1.trans (hgm k).2)
    have hOldN : (S.G₁ i).core x ∈ N k := interior_subset (hGmargin k u h0 h1)
    have hEq := (hProtect k hk).2 i x (Or.inl hOldN)
    rcases hbad with ⟨j,y,hne,he⟩|hd
    · have hNewN : (V.G₁ j).core y ∈ N k := by rw [← he,hEq]; exact hOldN
      have hEq' := (hProtect k hk).2 j y (Or.inr hNewN)
      exact hRect (Or.inl ⟨j,y,hne,hEq.symm.trans (he.trans hEq')⟩)
    · exact hRect (Or.inr (by rw [← hdiag]; exact hd))

end Stage3MixedWhitneyArcs
end Pending

#print axioms Stage3MixedWhitneyArcs.protectedCoreAgreement_of_supported_edit
#print axioms Stage3MixedWhitneyArcs.rebasePendingOfProtected

end Poincare4DModern.Core
