import LowSpinePi1Target
import ThreeStageMeridian
import DifferentialGeometry.Topology.Homotopy.SquareBoundary

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualLowSpinePi1Proof
open Set Topology Function unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)
open ThreeStageMeridian

section Generic
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem map_fromPath (f : C(X, Y)) {x : X} (γ : Path x x) :
    FundamentalGroup.map f x (FundamentalGroup.fromPath ⟦γ⟧) =
      FundamentalGroup.fromPath ⟦γ.map f.continuous⟧ := rfl

theorem fromPath_toPath {x : X} (g : FundamentalGroup X x) :
    FundamentalGroup.fromPath (FundamentalGroup.toPath g) = g := rfl

theorem map_surjective_of_paths (f : C(X, Y)) (x : X)
    (h : ∀ γ : Path (f x) (f x), ∃ γ' : Path x x, (γ'.map f.continuous).Homotopic γ) :
    Surjective (FundamentalGroup.map f x) := by
  intro g
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  obtain ⟨γ', h'⟩ := h γ
  refine ⟨FundamentalGroup.fromPath ⟦γ'⟧, ?_⟩
  rw [map_fromPath, ← fromPath_toPath g, ← hγ]
  exact congrArg _ (Quotient.sound h')

theorem map_injective_of_paths (f : C(X, Y)) (x : X)
    (h : ∀ γ : Path x x, (γ.map f.continuous).Homotopic (Path.refl (f x)) → γ.Homotopic (Path.refl x)) :
    Injective (FundamentalGroup.map f x) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  rw [← fromPath_toPath g, ← hγ] at hg ⊢
  rw [map_fromPath] at hg
  have h0 : (⟦γ.map f.continuous⟧ : Path.Homotopic.Quotient (f x) (f x)) = ⟦Path.refl (f x)⟧ :=
    congrArg FundamentalGroup.toPath hg
  have h1 : (γ.map f.continuous).Homotopic (Path.refl (f x)) := Quotient.exact h0
  exact congrArg _ (Quotient.sound (h γ h1))

end Generic

/-- **Nonemptiness, supplied.** A depth-1 vertex exists (`NoTerminalVertices` at the root), and its literal meridian
point lies in `T₃ − C₁₋₂` (CP1 `meridianPoint_mem`). -/
theorem lowSpine_nonempty (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) :
    (threeStagePrefix T \ lowSpine T).Nonempty := by
  have hk : 0 < T.kinkCount 0 (rootVertex T) := hT 0 (rootVertex T)
  let w : Vertex T 1 := (T.children 0).symm ⟨rootVertex T, ⟨0, hk⟩⟩
  exact ⟨meridianPoint T w ⟨1, by simp⟩, meridianPoint_mem T w ⟨1, by simp⟩⟩

end Poincare4D.ActualLowSpinePi1Proof
