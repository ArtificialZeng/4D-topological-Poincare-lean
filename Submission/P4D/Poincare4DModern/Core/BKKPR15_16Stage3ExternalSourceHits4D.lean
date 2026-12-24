import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ActualHitPatches4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Select only those actual source patches with a genuine strict
Whitney hit at their center. Filtering the finite enumerated source
charts preserves all exact patch conditions. In the post-F-push
state, this ensures every original external chart is a sphere chart. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section ActualHits
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)

theorem exists_actual_external_hit_patches_with_source_hits
    {δW : ControlRadius} {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
    (hboundary : W.wCore '' (parabLens2D \ parabLensInt2D) ⊆ ⋃ l, D.image l)
    (htrD : ∀ p ∈ parabLensInt2D, ∀ i (x : ClosedD2),
      IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (S.F₁ i)) p x.1)
    (htrG : ∀ p ∈ parabLensInt2D, ∀ i (u : SphereS2),
      IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (S.G₁ i) u) p (sphereLocalCoord4D u))
    (hnoDp : ∀ p ∈ parabLensInt2D, ∀ a d : SheetDom ι, a ≠ d →
      sheetCore S.F₁ S.G₁ a = sheetCore S.F₁ S.G₁ d → W.wCore p ≠ sheetCore S.F₁ S.G₁ a)
    (harc : ∀ p ∈ parabLensInt2D, ∀ l (t : unitInterval),
      W.wCore p ≠ D.discArc l t ∧ W.wCore p ≠ D.sphereArc l t)
    (hfinite : {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
      W.wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}.Finite) :
    ∃ (n : ℕ) (source : Fin n → SheetDom ι)
      (surf : Fin n → Euc 2 → M) (c : Fin n → Euc 2) (rad : Fin n → ℝ),
      Function.Injective source ∧
      (∀ j, surf j = stage3ActualSourceChartMap S (source j)) ∧
      (∀ j, c j = stage3ActualSourceChartCenter (source j)) ∧
      (∀ j, Metric.closedBall (c j) (rad j) ⊆ stage3ActualSourceChartDomain (source j)) ∧
      (∀ j, 0 < rad j) ∧
      (∀ j, ∃ p ∈ parabLensInt2D, W.wCore p = surf j (c j)) ∧
      (∀ j, ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (surf j)) ∧
      (∀ j, surf j (c j) = sheetCore S.F₁ S.G₁ (source j)) ∧
      (∀ p ∈ parabLensInt2D, ∀ a : SheetDom ι, W.wCore p = sheetCore S.F₁ S.G₁ a →
        ∃ j, source j = a ∧ W.wCore p = surf j (c j)) ∧
      (∀ j, ∀ p ∈ parabLens2D, ∀ y ∈ Metric.closedBall (c j) (rad j),
        W.wCore p = surf j y → p ∈ parabLensInt2D ∧ y = c j) ∧
      (∀ j, ∀ p ∈ parabLens2D, ∀ y ∈ Metric.closedBall (c j) (rad j),
        IsManifoldTransverseAt 4 W.wCore (surf j) p y) ∧
      (∀ j, {py : Euc 2 × Euc 2 | py.1 ∈ parabLens2D ∧
        py.2 ∈ Metric.closedBall (c j) (rad j) ∧ W.wCore py.1 = surf j py.2}.Finite) ∧
      (∀ j₁ j₂, ∀ y₁ ∈ Metric.closedBall (c j₁) (rad j₁), ∀ y₂ ∈ Metric.closedBall (c j₂) (rad j₂),
        (j₁ ≠ j₂ ∨ y₁ ≠ y₂) → surf j₁ y₁ = surf j₂ y₂ → ∀ p ∈ parabLens2D, W.wCore p ≠ surf j₁ y₁) := by
  classical
  obtain ⟨n,source,surf,c,rad,hsource,hmap,hc,hdom,hrad,hsm,hcenter,hcover,hexact,htr,hfin,havoid⟩ :=
    exists_actual_external_hit_patches_with_sources D W hboundary htrD htrG hnoDp harc hfinite
  let Good := {j : Fin n // ∃ p ∈ parabLensInt2D, W.wCore p = surf j (c j)}
  letI : Fintype Good := Fintype.ofFinite Good
  let m := Fintype.card Good
  let e : Fin m ≃ Good := (Fintype.equivFin _).symm
  let j₀ (j : Fin m) : Fin n := (e j).1
  have hj₀ : Function.Injective j₀ := fun j l he => e.injective (Subtype.ext he)
  refine ⟨m,source ∘ j₀,surf ∘ j₀,c ∘ j₀,rad ∘ j₀,hsource.comp hj₀,
    fun j => hmap (j₀ j),fun j => hc (j₀ j),fun j => hdom (j₀ j),fun j => hrad (j₀ j),
    fun j => (e j).2,fun j => hsm (j₀ j),fun j => hcenter (j₀ j),?_,?_,?_,?_,?_⟩
  · intro p hp z he
    obtain ⟨j,hj,hjEq⟩ := hcover p hp z he
    let gj : Good := ⟨j,p,hp,hjEq⟩
    let l := e.symm gj
    have hl : j₀ l = j := congrArg Subtype.val (e.apply_symm_apply gj)
    exact ⟨l,by change source (j₀ l) = z; rw [hl]; exact hj,
      by change W.wCore p = surf (j₀ l) (c (j₀ l)); rw [hl]; exact hjEq⟩
  · intro j p hp y hy he; exact hexact (j₀ j) p hp y hy he
  · intro j p hp y hy; exact htr (j₀ j) p hp y hy
  · intro j; exact hfin (j₀ j)
  · intro j l y₁ hy₁ y₂ hy₂ hne he p hp
    exact havoid (j₀ j) (j₀ l) y₁ hy₁ y₂ hy₂
      (hne.imp (fun h e => h (hj₀ e)) id) he p hp


/-- After all strict Whitney interior intersections with discs have
been removed, every selected actual external chart is a sphere chart. -/
theorem actual_source_hits_sphere_only
    {δW : ControlRadius} {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
    {n : ℕ} {source : Fin n → SheetDom ι} {surf : Fin n → Euc 2 → M} {c : Fin n → Euc 2}
    (hcenter : ∀ j, surf j (c j) = sheetCore S.F₁ S.G₁ (source j))
    (hhit : ∀ j, ∃ p ∈ parabLensInt2D, W.wCore p = surf j (c j))
    (hNoF : ∀ p ∈ parabLensInt2D, ∀ i (x : ClosedD2), W.wCore p ≠ (S.F₁ i).core x) :
    ∃ index : Fin n → ι, ∃ anchor : Fin n → SphereS2,
      ∀ j, source j = Sum.inr (index j,anchor j) := by
  have h (j : Fin n) : ∃ i u, source j = Sum.inr (i,u) := by
    cases hs : source j with
    | inl a =>
      rcases a with ⟨i,x⟩
      obtain ⟨p,hp,he⟩ := hhit j
      have hh := he.trans (hcenter j)
      rw [hs] at hh
      exact (hNoF p hp i x hh).elim
    | inr a =>
      exact ⟨a.1,a.2,rfl⟩
  choose index anchor htag using h
  exact ⟨index,anchor,htag⟩

#print axioms actual_source_hits_sphere_only

end ActualHits
#print axioms exists_actual_external_hit_patches_with_source_hits
end Poincare4DModern.Core
