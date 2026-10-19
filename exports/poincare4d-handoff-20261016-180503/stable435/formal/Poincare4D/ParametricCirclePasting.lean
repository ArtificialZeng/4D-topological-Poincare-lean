import DifferentialGeometry.Topology.LoopSpace.Rotation

/-! Jointly continuous circle pasting of two actual interval families whose
two full parameter faces agree. No compactness of the transverse parameter
space is assumed: the actual interval-circle quotient is proper and remains
quotient after multiplying by any parameter space. -/

noncomputable section

namespace Poincare4D.ParametricCirclePasting

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology

variable {B X Y : Type*} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]

def slice (F : C(I × B, X)) (b : B) : Path (F (0, b)) (F (1, b)) where
  toFun t := F (t, b)
  continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
  source' := rfl
  target' := rfl

def returnPath (F G : C(I × B, X))
    (h₀ : ∀ b, F (0, b) = G (0, b)) (h₁ : ∀ b, F (1, b) = G (1, b))
    (b : B) : Path (F (1, b)) (F (0, b)) :=
  (slice G b).symm.cast (h₁ b) (h₀ b)

def closedPath (F G : C(I × B, X))
    (h₀ : ∀ b, F (0, b) = G (0, b)) (h₁ : ∀ b, F (1, b) = G (1, b))
    (b : B) : Path (F (0, b)) (F (0, b)) :=
  (slice F b).trans (returnPath F G h₀ h₁ b)

theorem continuous_slice_family (F : C(I × B, X)) :
    Continuous (fun p : B × I => slice F p.1 p.2) :=
  F.continuous.comp continuous_swap

theorem continuous_return_family (F G : C(I × B, X))
    (h₀ : ∀ b, F (0, b) = G (0, b)) (h₁ : ∀ b, F (1, b) = G (1, b)) :
    Continuous (fun p : B × I => returnPath F G h₀ h₁ p.1 p.2) := by
  change Continuous (fun p : B × I => G (unitInterval.symm p.2, p.1))
  exact G.continuous.comp ((unitInterval.continuous_symm.comp continuous_snd).prodMk continuous_fst)

theorem continuous_closed_family (F G : C(I × B, X))
    (h₀ : ∀ b, F (0, b) = G (0, b)) (h₁ : ∀ b, F (1, b) = G (1, b)) :
    Continuous (fun p : B × I => closedPath F G h₀ h₁ p.1 p.2) :=
  Path.trans_continuous_family (slice F) (continuous_slice_family F)
    (returnPath F G h₀ h₁) (continuous_return_family F G h₀ h₁)

theorem continuous_circle_family (F G : C(I × B, X))
    (h₀ : ∀ b, F (0, b) = G (0, b)) (h₁ : ∀ b, F (1, b) = G (1, b)) :
    Continuous (fun p : B × loopCircle => pathToCircle (closedPath F G h₀ h₁ p.1) p.2) := by
  apply (unitInterval_to_loopCircle_prod_quotient B).continuous_iff.mpr
  exact (continuous_closed_family F G h₀ h₁).congr
    (fun p => (pathToCircle_coe (closedPath F G h₀ h₁ p.1) p.2).symm)

def rawCircleMap (F G : C(I × B, X))
    (h₀ : ∀ b, F (0, b) = G (0, b)) (h₁ : ∀ b, F (1, b) = G (1, b)) :
    C(B × loopCircle, X) :=
  ⟨fun p => pathToCircle (closedPath F G h₀ h₁ p.1) p.2,
    continuous_circle_family F G h₀ h₁⟩

def circleMap (F G : C(I × B, X))
    (h₀ : ∀ b, F (0, b) = G (0, b)) (h₁ : ∀ b, F (1, b) = G (1, b)) :
    C(loopCircle × B, X) :=
  (rawCircleMap F G h₀ h₁).comp
    (⟨Prod.swap, continuous_swap⟩ : C(loopCircle × B, B × loopCircle))

theorem circleMap_interval (F G : C(I × B, X))
    (h₀ : ∀ b, F (0, b) = G (0, b)) (h₁ : ∀ b, F (1, b) = G (1, b))
    (t : I) (b : B) :
    circleMap F G h₀ h₁ (((t : ℝ) : loopCircle), b) = closedPath F G h₀ h₁ b t := by
  change pathToCircle (closedPath F G h₀ h₁ b) ((t : ℝ) : loopCircle) = _
  exact pathToCircle_coe _ _

theorem circleMap_zero (F G : C(I × B, X))
    (h₀ : ∀ b, F (0, b) = G (0, b)) (h₁ : ∀ b, F (1, b) = G (1, b)) (b : B) :
    circleMap F G h₀ h₁ (0, b) = F (0, b) := by
  change pathToCircle (closedPath F G h₀ h₁ b) 0 = _
  exact pathToCircle_zero _

theorem circleMap_unique (F G : C(I × B, X))
    (h₀ : ∀ b, F (0, b) = G (0, b)) (h₁ : ∀ b, F (1, b) = G (1, b))
    (H : C(loopCircle × B, X))
    (hH : ∀ t : I, ∀ b : B, H (((t : ℝ) : loopCircle), b) = closedPath F G h₀ h₁ b t) :
    H = circleMap F G h₀ h₁ := by
  ext ⟨z, b⟩
  obtain ⟨t, rfl⟩ := unitInterval_to_loopCircle_surjective z
  exact (hH t b).trans (circleMap_interval F G h₀ h₁ t b).symm

theorem circleMap_natural (F G : C(I × B, X))
    (h₀ : ∀ b, F (0, b) = G (0, b)) (h₁ : ∀ b, F (1, b) = G (1, b))
    (q : C(X, Y)) :
    q.comp (circleMap F G h₀ h₁) =
      circleMap (q.comp F) (q.comp G) (fun b => congrArg q (h₀ b))
        (fun b => congrArg q (h₁ b)) := by
  apply circleMap_unique
  intro t b
  rw [ContinuousMap.comp_apply, circleMap_interval]
  simp only [closedPath, Path.trans_apply]
  split_ifs <;> rfl

end Poincare4D.ParametricCirclePasting
