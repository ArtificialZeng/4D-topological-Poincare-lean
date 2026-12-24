import Submission.P4D.Port436
import Submission.P4D.OriginalHandleUnionExtension
import Submission.P4D.SimplexIntervalTime

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The actual edge of a simplicial homotopy with the point as parameter.
No realization of a general simplicial set or prism triangulation is used. -/
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite CartesianMonoidalCategory
open scoped Simplicial ContinuousMap

namespace LashofPointRelativeRepresentatives

variable {X : SSet}

def pointIntervalSection : Δ[1] ⟶ (Δ[0] : SSet) ⊗ Δ[1] :=
  lift (SSet.stdSimplex.σ (0 : Fin 1)) (𝟙 _)

def pointHomotopy (x : X _⦋1⦌) :
    SSet.Homotopy (SSet.yonedaEquiv.symm (X.δ 1 x))
      (SSet.yonedaEquiv.symm (X.δ 0 x)) where
  h := snd (Δ[0] : SSet) Δ[1] ≫ SSet.yonedaEquiv.symm x
  h₀ := by
    rw [← Category.assoc,SSet.ι₀_snd,← SSet.stdSimplex.δ_one_eq_const]
    exact SSet.yonedaEquiv_symm_naturality_left (SimplexCategory.δ (1 : Fin 2)) x
  h₁ := by
    rw [← Category.assoc,SSet.ι₁_snd,← SSet.stdSimplex.δ_zero_eq_const]
    exact SSet.yonedaEquiv_symm_naturality_left (SimplexCategory.δ (0 : Fin 2)) x
  rel := by ext n x; exact (show False from x.1.property).elim

def pointHomotopyEdge {f g : Δ[0] ⟶ X} (H : SSet.Homotopy f g) : X _⦋1⦌ :=
  SSet.yonedaEquiv (pointIntervalSection ≫ H.h)

theorem pointHomotopyEdge_start {f g : Δ[0] ⟶ X} (H : SSet.Homotopy f g) :
    X.δ 1 (pointHomotopyEdge H) = SSet.yonedaEquiv f := by
  change X.map (SimplexCategory.δ (1 : Fin 2)).op
    (SSet.yonedaEquiv (pointIntervalSection ≫ H.h)) = SSet.yonedaEquiv f
  rw [SSet.yonedaEquiv_naturality]
  have h : (SSet.stdSimplex.δ (1 : Fin 2) : Δ[0] ⟶ Δ[1]) ≫
      pointIntervalSection = SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · ext
    · simp [pointIntervalSection,SSet.stdSimplex.δ_one_eq_const]
  exact congrArg SSet.yonedaEquiv
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun t => t ≫ H.h) h).trans H.h₀))

theorem pointHomotopyEdge_end {f g : Δ[0] ⟶ X} (H : SSet.Homotopy f g) :
    X.δ 0 (pointHomotopyEdge H) = SSet.yonedaEquiv g := by
  change X.map (SimplexCategory.δ (0 : Fin 2)).op
    (SSet.yonedaEquiv (pointIntervalSection ≫ H.h)) = SSet.yonedaEquiv g
  rw [SSet.yonedaEquiv_naturality]
  have h : (SSet.stdSimplex.δ (0 : Fin 2) : Δ[0] ⟶ Δ[1]) ≫
      pointIntervalSection = SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · ext
    · simp [pointIntervalSection,SSet.stdSimplex.δ_zero_eq_const]
  exact congrArg SSet.yonedaEquiv
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun t => t ≫ H.h) h).trans H.h₁))

theorem pointHomotopyEdge_pointHomotopy (x : X _⦋1⦌) :
    pointHomotopyEdge (pointHomotopy x) = x := by
  simp [pointHomotopyEdge,pointHomotopy,pointIntervalSection,← Category.assoc]

/-- A point instance of the proved comparison produces an actual edge whose
projection is the chosen original edge itself. -/
theorem exists_point_edge_comparison {A B C D : SSet}
    (p : A ⟶ B) (q : C ⟶ D) (dA : A ⟶ C) (dB : B ⟶ D)
    (comparison : LashofRelativeComparisonIsoTransport.StrictRelativeComparison p q dA dB)
    (f : B _⦋0⦌) (φ : C _⦋0⦌) (hOld : D _⦋1⦌)
    (h₀ : D.δ 1 hOld = dB.app _ f) (h₁ : D.δ 0 hOld = q.app _ φ) :
    ∃ (g : A _⦋0⦌) (H : C _⦋1⦌),
      p.app _ g = f ∧ C.δ 1 H = dA.app _ g ∧ C.δ 0 H = φ ∧
        q.app _ H = hOld := by
  let h : SSet.Homotopy (SSet.yonedaEquiv.symm f ≫ dB)
      (SSet.yonedaEquiv.symm φ ≫ q) := {
    h := (pointHomotopy hOld).h
    h₀ := by
      change SSet.ι₀ ≫ (pointHomotopy hOld).h = SSet.yonedaEquiv.symm f ≫ dB
      simpa only [h₀,SSet.yonedaEquiv_symm_comp] using (pointHomotopy hOld).h₀
    h₁ := by
      change SSet.ι₁ ≫ (pointHomotopy hOld).h = SSet.yonedaEquiv.symm φ ≫ q
      simpa only [h₁,SSet.yonedaEquiv_symm_comp] using (pointHomotopy hOld).h₁
    rel := by ext n x; exact (show False from x.1.property).elim }
  obtain ⟨g,hg,H,hH⟩ := comparison Δ[0] (SSet.yonedaEquiv.symm f)
    (SSet.yonedaEquiv.symm φ) h
  refine ⟨SSet.yonedaEquiv g,pointHomotopyEdge H,?_,?_,?_,?_⟩
  · rw [← SSet.yonedaEquiv_comp,hg,Equiv.apply_symm_apply]
  · rw [pointHomotopyEdge_start,SSet.yonedaEquiv_comp]
  · rw [pointHomotopyEdge_end,Equiv.apply_symm_apply]
  · change q.app _ (SSet.yonedaEquiv (pointIntervalSection ≫ H.h)) = _
    rw [← SSet.yonedaEquiv_comp,Category.assoc,hH]
    exact pointHomotopyEdge_pointHomotopy hOld

#print axioms pointHomotopy
#print axioms pointHomotopyEdge
#print axioms pointHomotopyEdge_start
#print axioms pointHomotopyEdge_end
#print axioms pointHomotopyEdge_pointHomotopy
#print axioms exists_point_edge_comparison
end LashofPointRelativeRepresentatives
