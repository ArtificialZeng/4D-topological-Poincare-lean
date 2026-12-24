import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3PendingGeometry4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ActualMasterForeignGeometry4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The local full-guide master consequences on all remaining pending
Whitney cores. At a foreign W the stationary disc support is absent.
Stationary sphere germs are unchanged, and any moved sphere point
uses the exact foreign-source classification of the merged master.
This proves all three local hypotheses of the reachable-state update. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ δ' δW : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  {D : Stage3MixedWhitneyArcs S}
  (T : Stage3SelectedMixedWhitneyFamily D δW)
  {N : D.κ → Set M} {V V' : Stage2BalancedDETData P δ'} {L L' : Set D.κ}
  (R : Stage3PendingGeometry T N V L) (hLL : L' ⊆ L)

include R hLL

set_option maxHeartbeats 1200000 in
/-- Actual foreign transversality and both no-triple clauses needed by
`Stage3PendingGeometry.of_supported_edits`. The only new sheet is one
exact moving spherical source patch; every local model input is the
proved full-guide master result, and every stationary source germ is
unchanged. The conclusions hold globally on each remaining pending
Whitney, not only within the compact moving support. -/
theorem stage3_pending_geometry_local_of_model
    (j₀ : ι) (ψ : Euc 2 → SphereS2) (PG : Set (Euc 2)) (f : Euc 2 → M)
    (hψ : Function.Injective ψ)
    (hEq : ∀ p ∈ PG, f p = (V'.G₁ j₀).core (ψ p))
    (hStatEq : ∀ i u, ¬(i=j₀ ∧ u∈ψ '' PG) → (V'.G₁ i).core u = (V.G₁ i).core u)
    (hStatGerm : ∀ i u, ¬(i=j₀ ∧ u∈ψ '' PG) →
      sphereLocalCoreMap4D (V'.G₁ i) u =ᶠ[𝓝 (sphereLocalCoord4D u)]
        sphereLocalCoreMap4D (V.G₁ i) u)
    {UF : Set M} (hF : ∀ i, CoreEditSupported (V.F₁ i).core (V'.F₁ i).core UF)
    (hFforeign : ∀ k ∈ L', Disjoint UF ((T.framed k).wCore '' parabLens2D))
    (hModelTransv : ∀ p ∈ PG, ∀ k ∈ L', ∀ q ∈ parabLens2D,
      IsManifoldTransverseAt 4 (T.framed k).wCore
        (sphereLocalCoreMap4D (V'.G₁ j₀) (ψ p)) q (sphereLocalCoord4D (ψ p)))
    (hNoF : ∀ p ∈ PG, ∀ i (x : ClosedD2), f p ≠ (V'.F₁ i).core x)
    (hNoStatG : ∀ p ∈ PG, ∀ k ∈ L', ∀ q ∈ parabLens2D,
      f p = (T.framed k).wCore q →
      ∀ i u, ¬(i=j₀ ∧ u∈ψ '' PG) → f p ≠ (V.G₁ i).core u)
    (hNoDouble : ∀ p p', p∈PG → p'∈PG → p≠p' → f p = f p' →
      ∀ k ∈ L', ∀ q∈parabLens2D, f p ≠ (T.framed k).wCore q)
    (hUnique : ∀ p∈PG, ∀ k∈L', ∀ l∈L', ∀ q∈parabLens2D, ∀ v∈parabLens2D,
      f p=(T.framed k).wCore q → f p=(T.framed l).wCore v → k=l ∧ q=v) :
    (∀ k ∈ L', ∀ p ∈ parabLensInt2D, ∀ i (u : SphereS2),
      IsManifoldTransverseAt 4 (T.framed k).wCore
        (sphereLocalCoreMap4D (V'.G₁ i) u) p (sphereLocalCoord4D u)) ∧
    (∀ k ∈ L', ∀ p ∈ parabLensInt2D, ∀ a b : SheetDom ι, a ≠ b →
      sheetCore V'.F₁ V'.G₁ a = sheetCore V'.F₁ V'.G₁ b →
      (T.framed k).wCore p ≠ sheetCore V'.F₁ V'.G₁ a) ∧
    (∀ k ∈ L', ∀ l ∈ L', k ≠ l →
      ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      (T.framed k).wCore p = (T.framed l).wCore q →
      ∀ a : SheetDom ι, (T.framed k).wCore p ≠ sheetCore V'.F₁ V'.G₁ a) := by
  classical
  let moved (a : SheetDom ι) : Prop := ∃ p ∈ PG, a = Sum.inr (j₀,ψ p)
  have hStatic (k : D.κ) (hk : k ∈ L') (q : Euc 2) (hq : q ∈ parabLens2D)
      (a : SheetDom ι) (ha : ¬moved a)
      (he : (T.framed k).wCore q = sheetCore V'.F₁ V'.G₁ a) :
      sheetCore V'.F₁ V'.G₁ a = sheetCore V.F₁ V.G₁ a := by
    rcases a with ⟨i,x⟩ | ⟨i,u⟩
    · change (T.framed k).wCore q = (V'.F₁ i).core x at he
      exact (hF i).eq_of_new_outside (fun hx => Set.disjoint_left.mp (hFforeign k hk) hx ⟨q,hq,he⟩)
    · exact hStatEq i u (fun ⟨hi,p,hp,hpu⟩ => ha ⟨p,hp,by rw [hpu,hi]⟩)
  have hNoOther (p : Euc 2) (hp : p∈PG) (k : D.κ) (hk : k∈L')
      (q : Euc 2) (hq : q∈parabLens2D) (hW : f p=(T.framed k).wCore q)
      (a : SheetDom ι) (hne : a ≠ Sum.inr (j₀,ψ p)) :
      f p ≠ sheetCore V'.F₁ V'.G₁ a := by
    intro hh
    rcases a with ⟨i,x⟩ | ⟨i,u⟩
    · exact hNoF p hp i x hh
    · by_cases hm : i=j₀ ∧ u∈ψ '' PG
      · obtain ⟨hi,p',hp',rfl⟩ := hm
        subst i
        have hne' : p≠p' := by intro he; apply hne; rw [he]
        have hf : f p=f p' := hh.trans (hEq p' hp').symm
        exact hNoDouble p p' hp hp' hne' hf k hk q hq hW
      · exact hNoStatG p hp k hk q hq hW i u hm (hh.trans (hStatEq i u hm))
  refine ⟨?_,?_,?_⟩
  · intro k hk p hp i u
    by_cases hm : i=j₀ ∧ u∈ψ '' PG
    · obtain ⟨hi,v,hv,rfl⟩ := hm
      subst i
      exact hModelTransv v hv k hk p (parabLensInt2D_subset_parabLens2D hp)
    · intro he
      have hEv := hStatGerm i u hm
      have hOld : (T.framed k).wCore p =
          sphereLocalCoreMap4D (V.G₁ i) u (sphereLocalCoord4D u) := he.trans hEv.eq_of_nhds
      have ht := R.G_transv k (hLL hk) p hp i u hOld
      change LinearMap.range (fderiv ℝ (chartAt Euc4 ((T.framed k).wCore p) ∘ (T.framed k).wCore) p).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 ((T.framed k).wCore p) ∘ sphereLocalCoreMap4D (V'.G₁ i) u)
          (sphereLocalCoord4D u)).toLinearMap = ⊤
      rw [(hEv.fun_comp (chartAt Euc4 ((T.framed k).wCore p))).fderiv_eq]
      exact ht
  · intro k hk q hq a b hne hab hwa
    have hwb := hwa.trans hab
    have hqL := parabLensInt2D_subset_parabLens2D hq
    by_cases ha : moved a
    · obtain ⟨p,hp,rfl⟩ := ha
      have hfW : f p=(T.framed k).wCore q := (hEq p hp).trans hwa.symm
      exact hNoOther p hp k hk q hqL hfW b hne.symm (hfW.trans hwb)
    · by_cases hb : moved b
      · obtain ⟨p,hp,rfl⟩ := hb
        have hfW : f p=(T.framed k).wCore q := (hEq p hp).trans hwb.symm
        exact hNoOther p hp k hk q hqL hfW a hne (hfW.trans hwa)
      · have haEq := hStatic k hk q hqL a ha hwa
        have hbEq := hStatic k hk q hqL b hb hwb
        exact R.no_sheet_double k (hLL hk) q hq a b hne
          (haEq.symm.trans (hab.trans hbEq)) (hwa.trans haEq)
  · intro k hk l hl hkl p hp q hq he a hwa
    by_cases ha : moved a
    · obtain ⟨v,hv,rfl⟩ := ha
      have hfW : f v=(T.framed k).wCore p := (hEq v hv).trans hwa.symm
      exact hkl (hUnique v hv k hk l hl p hp q hq hfW (hfW.trans he)).1
    · exact R.no_foreign_sheet_hit k (hLL hk) l (hLL hl) hkl p hp q hq he a
        (hwa.trans (hStatic k hk p hp a ha hwa))

#print axioms stage3_pending_geometry_local_of_model

end Poincare4DModern.Core
