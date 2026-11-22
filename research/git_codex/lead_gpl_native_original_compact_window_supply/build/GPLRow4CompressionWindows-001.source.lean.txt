import GPLCompactWindowSupply
import GPLGlobalResult
import CylSHomeo

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.Row4Design
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2
open GPL.Global

variable {Q : LevelTree}
  (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q)
  (D : Geometry (coreAmbient E)) (a b : PortIndex Q 1)
  (S : ImmersedSurface (coreAmbient E) (R.compression a.1 a.2).sphere)

/-- The literal compression sphere and the proper extended core supply
windows on their original parameter spaces. The core window is the entire
preimage of the chosen compact subset of the original complement. -/
theorem compressionCoreWindows_holds (hS : S.source.regular = univ)
    (L : Set (Complement Q)) (hL : IsCompact L) :
    ∃ (W : Window D S) (V : Window D (E.core_immersion b)),
      W.window = (univ : Set CylinderSphere) ∧ V.window = E.core b ⁻¹' L := by
  obtain ⟨W, hW⟩ := compactWindow_holds S D univ isCompact_univ
    (by rw [hS])
  obtain ⟨V, hV⟩ := compactWindow_holds (E.core_immersion b) D (E.core b ⁻¹' L)
    ((E.core_proper b).isCompact_preimage hL) (by rw [E.core_regular b]; exact subset_univ _)
  exact ⟨W, V, hW, hV⟩

/-- Once the original compression/core problem has been supplied, its
actual native time-one immersion also has the entire cylinder window. -/
theorem timeOneCompressionWindow_holds (hS : S.source.regular = univ)
    (P : Problem D S (E.core_immersion b)) (ε : ℝ) (hε : 0 < ε) :
    ∃ J : Result P ε, ∃ W : Window D J.immersion,
      W.window = (univ : Set CylinderSphere) ∧
      (R.compression a.1 a.2).sphere.Homotopic
        (moved (J.lift 1) (R.compression a.1 a.2).sphere) := by
  obtain ⟨J⟩ := globalDiskTransversality_holds
    (Complement Q) CylinderSphere Plane (coreAmbient E) D
    (R.compression a.1 a.2).sphere (E.core b) S (E.core_immersion b) P ε hε
  obtain ⟨W, hW⟩ := compactWindow_holds J.immersion D univ isCompact_univ
    (by rw [J.same_source, hS])
  let f := (R.compression a.1 a.2).sphere
  refine ⟨J, W, hW, ⟨?_⟩⟩
  refine {
    toContinuousMap := ⟨fun q => J.lift q.1 (f q.2), ?_⟩
    map_zero_left := ?_
    map_one_left := fun _ => rfl }
  · exact J.lift_joint.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (f.continuous.comp continuous_snd))
  · intro x
    change J.lift 0 (f x) = f x
    rw [J.lift_initial 0 le_rfl]
    rfl

end Poincare4D.Row4Design
