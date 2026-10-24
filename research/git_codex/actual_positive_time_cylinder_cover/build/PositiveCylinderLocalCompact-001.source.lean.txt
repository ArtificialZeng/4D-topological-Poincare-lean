import PositiveCylinderTarget
import CompactChartPiece
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualPositiveTimeCylinderCover
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Ambient)
open ManifoldRelativeImmersion (IPlane ICoord JFour)

/-- Finite cover from genuine local smooth pieces; only compactness is new here.
The smooth pieces themselves are supplied by the existing chart clamp. -/
theorem finite_of_local (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] (F : ℂ → X)
    (K : Set ℂ) (hK : IsCompact K)
    (hloc : ∀ x ∈ K, ∃ δ : ℝ, 0 < δ ∧ ∃ e : ℂ → X,
      ContMDiff IPlane JFour ∞ e ∧ ∀ y ∈ K, y ∈ closedBall x δ → e y = F y) :
    ∃ n : ℕ, ∃ e : Fin n → ℂ → X, ∃ L : Fin n → Set ℂ,
      (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (L i)) ∧
      ∀ x ∈ K, F x ∈ ⋃ i, e i '' L i := by
  classical
  by_cases hne : K.Nonempty
  · obtain ⟨x₀,hx₀⟩ := hne
    obtain ⟨_,_,e₀,_,_⟩ := hloc x₀ hx₀
    have hall : ∀ x : ℂ, ∃ δ : ℝ, ∃ e : ℂ → X,
        x ∈ K → 0 < δ ∧ ContMDiff IPlane JFour ∞ e ∧
          ∀ y ∈ K, y ∈ closedBall x δ → e y = F y := by
      intro x
      by_cases hx : x ∈ K
      · obtain ⟨δ,hδ,e,he,heq⟩ := hloc x hx
        exact ⟨δ,e,fun _ => ⟨hδ,he,heq⟩⟩
      · exact ⟨1,e₀,fun h => False.elim (hx h)⟩
    choose δ e hP using hall
    obtain ⟨s,hsK,hcov⟩ := hK.elim_nhds_subcover (fun x => ball x (δ x))
      (fun x hx => ball_mem_nhds x (hP x hx).1)
    let pts : Fin (Fintype.card s) → ℂ := fun i => ((Fintype.equivFin s).symm i : ℂ)
    have hpK : ∀ i, pts i ∈ K := fun i => hsK _ ((Fintype.equivFin s).symm i).2
    refine ⟨Fintype.card s,fun i => e (pts i),fun i => closedBall (pts i) (δ (pts i)),
      fun i => (hP _ (hpK i)).2.1,fun _ => isCompact_closedBall _ _,?_⟩
    intro x hx
    obtain ⟨x',hx's,hxb⟩ := mem_iUnion₂.mp (hcov hx)
    let i := Fintype.equivFin s ⟨x',hx's⟩
    have hi : pts i = x' := by simp [pts,i]
    refine mem_iUnion.mpr ⟨i,x,?_,?_⟩
    · change x ∈ closedBall (pts i) (δ (pts i))
      rw [hi]
      exact ball_subset_closedBall hxb
    · change e (pts i) x = F x
      rw [hi]
      exact (hP x' (hsK _ hx's)).2.2 x hx (ball_subset_closedBall hxb)
  · refine ⟨0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,?_⟩
    intro x hx
    exact False.elim (hne ⟨x,hx⟩)

/-- Chart selection may vary, so the closed angular endpoints need not belong
 to the outside chart. Every chosen chart still reads the same actual F. -/
theorem finite_of_charts (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] (F : ℂ → X)
    (g : ℂ → Ambient) (hg : ContDiff ℝ ∞ g) (K : Set ℂ) (hK : IsCompact K)
    (hchart : ∀ x ∈ K, ∃ φ : PartialDiffeomorph ICoord JFour Ambient X ∞,
      g x ∈ φ.source ∧ ∀ y ∈ K, g y ∈ φ.source → φ (g y) = F y) :
    ∃ n : ℕ, ∃ e : Fin n → ℂ → X, ∃ L : Fin n → Set ℂ,
      (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (L i)) ∧
      ∀ x ∈ K, F x ∈ ⋃ i, e i '' L i := by
  apply finite_of_local X F K hK
  intro x hx
  obtain ⟨φ,hφ,hr⟩ := hchart x hx
  obtain ⟨δ,hδ,hsub,e,he,heq⟩ := ActualCompactChartPieceCover.local_piece X φ g hg x hφ
  exact ⟨δ,hδ,e,he,fun y hy hball => (heq y hball).trans (hr y hy (hsub ⟨y,hball,rfl⟩))⟩
end Poincare4D.ActualPositiveTimeCylinderCover
#print axioms Poincare4D.ActualPositiveTimeCylinderCover.finite_of_charts
