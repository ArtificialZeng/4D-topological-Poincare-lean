import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Complex.Basic

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology
namespace Poincare4D.ActualOriginalAccumulatedCapFingerStep
abbrev WindowModel := 𝓡∂ 4

structure CapFingerWindow (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] where
  γ : ℝ → ℂ
  U : Set ℂ
  Hβ : ℝ → Diffeomorph WindowModel WindowModel X X ∞
  B : ℝ → ℂ → X
  A₂ : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) WindowModel (ℂ × ℂ) X ∞
  Ewin : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) WindowModel (ℂ × ℂ) X ∞
  a : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ ℂ ∞
  b : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ ℂ ∞

def capFingerWindowRead
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold WindowModel ∞ X]
    (σ : Type) (L : Set ℂ) (axis : ℝ → ℂ × ℂ) (startAxis exitAxis : ℂ → ℂ × ℂ)
    (V : (ℂ → X) → Set ℂ → Prop) (g : ℂ → X) (R : ℝ)
    (S : σ → X) (Qt : Set X) (βcur f : ℂ → X) (O Pacc : Set ℂ)
    (p y exitLens exitCap : ℂ) (w : CapFingerWindow X) : Prop :=
  let K := closedBall (0 : ℂ) R
  let Bacc := g '' Pacc ∪ f '' Pacc
  let Qsafe := (Bacc ∪ range S) ∪ Qt
  let γ := w.γ
  let U := w.U
  let Hβ := w.Hβ
  let B := w.B
  let A₂ := w.A₂
  let Ewin := w.Ewin
  let a := w.a
  let b := w.b
  V (B 1) (O ∪ U) ∧
    γ 0 = p ∧ γ 1 = exitLens ∧ Injective γ ∧ ContDiff ℝ ∞ γ ∧
    (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ interior L) ∧
    IsOpen U ∧ IsCompact (closure U) ∧ closure U ⊆ interior L ∧
    B 0 = βcur ∧
    ContMDiff ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,ℂ)) WindowModel ∞ (fun q : ℝ × ℂ => B q.1 q.2) ∧
    Hβ 0 = Diffeomorph.refl WindowModel X ∞ ∧
    (∀ t z, z ∈ L → B t z = Hβ t (βcur z)) ∧
    (∀ t z, z ∉ L → B t z = βcur z) ∧
    (∀ t z q, q ∈ f '' K ∪ Bacc ∪ range S → (B t z = q ↔ βcur z = q)) ∧
    (∀ t z, βcur z ∈ f '' K ∪ Bacc ∪ range S → B t =ᶠ[𝓝 z] βcur) ∧
    A₂.target ⊆ Qsafeᶜ ∧ Ewin.target ⊆ A₂.target ∧
    (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ A₂.source ∧ A₂ (axis t) = B 1 (γ t) ∧
      B 1 (γ t) ∈ A₂.target ∧ A₂.symm (B 1 (γ t)) = axis t) ∧
    (0 : ℂ) ∈ a.target ∧ (0 : ℂ) ∈ b.target ∧ a.symm 0 = y ∧ b.symm 0 = exitCap ∧
    a.source ⊆ ball (0 : ℂ) R ∧ b.source ⊆ ball (0 : ℂ) R ∧ Disjoint a.source b.source ∧
    Disjoint a.source (f ⁻¹' ((B 1) '' frontier L)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ Ewin.source ∧ Ewin (axis t) = B 1 (γ t) ∧
      B 1 (γ t) ∈ Ewin.target ∧ Ewin.symm (B 1 (γ t)) = axis t) ∧
    K ∩ f ⁻¹' Ewin.target ⊆ a.source ∪ b.source ∧
    (∀ x ∈ a.source, startAxis (a x) ∈ Ewin.source ∧ f x = Ewin (startAxis (a x))) ∧
    (∀ x ∈ b.source, exitAxis (b x) ∈ Ewin.source ∧ f x = Ewin (exitAxis (b x))) ∧
    (∀ z ∈ L, B 1 z ∈ Ewin.target →
      ∃ v : ℂ, (v,0) ∈ Ewin.source ∧ v.re ≤ 1 ∧ B 1 z = Ewin (v,0)) ∧
    (∀ z ∈ interior L, ∀ x ∈ a.source ∩ K,
      B 1 z = f x → z = p ∧ x = y) ∧
    B 1 p = f y


end Poincare4D.ActualOriginalAccumulatedCapFingerStep
