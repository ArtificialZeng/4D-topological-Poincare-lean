import OpenProductCollapseCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalNormalTubeCollapse
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart

/-- Compactness of the actual unchanged norm-defined S² source, internally supplied. -/
theorem actual_cellBoundary3_compact : CompactSpace (CellBoundary 3) := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact {x : EuclideanSpace ℝ (Fin 3) | ‖x‖=1}
  rw [cellBoundary3_set_eq_sphere]
  exact isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {s : ℝ}

omit [IsManifold JFour ∞ X] in
/-- Genuine global continuity of the ORIGINAL whole tube collapse. -/
theorem normalTubeCollapse_continuous (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q) :
    Continuous (normalTubeCollapse Q S) := by
  let _ : CompactSpace (CellBoundary 3) := actual_cellBoundary3_compact
  exact openProductCollapse_continuous Q S.toHomeomorph

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem normalTubeCollapse_apply (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q) (w : NormalSphereProduct s) :
    normalTubeCollapse Q S (S w).val=(w.1 : OnePoint (NormalBall s)) :=
  openProductCollapse_apply Q S.toHomeomorph w

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem normalTubeCollapse_infty_iff (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q) (x : X) :
    normalTubeCollapse Q S x=OnePoint.infty ↔ x∉Q :=
  openProductCollapse_infty_iff Q S.toHomeomorph x

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- The COMPLETE finite-value fibre is precisely the SAME original parallel sphere. -/
theorem normalTubeCollapse_fibre (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q) (b : NormalBall s) :
    normalTubeCollapse Q S ⁻¹' {(b : OnePoint (NormalBall s))}=range (normalSlice Q S b) := by
  have hp := openProductCollapse_preimage_finite Q S.toHomeomorph ({b} : Set (NormalBall s))
  rw [image_singleton] at hp
  change openProductCollapse Q S.toHomeomorph ⁻¹' {(b : OnePoint (NormalBall s))}=_
  rw [hp]
  ext x
  constructor
  · rintro ⟨w,hw,hx⟩
    have hb : w.1=b := hw.1
    refine ⟨w.2,?_⟩
    change (S (b,w.2)).val=x
    rw [←hb]
    exact hx
  · rintro ⟨u,rfl⟩
    exact ⟨(b,u),⟨rfl,mem_univ _⟩,rfl⟩

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem normalCollapseRead_on_tube (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (b : NormalBall s) (x : X) (hx : x∈Q) :
    normalCollapseRead Q S b x=ambientNormal Q S x := by
  unfold normalCollapseRead normalTubeCollapse openProductCollapse ambientNormal
  rw [dite_eq_left hx,dite_eq_left hx]
  rfl

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- Real open-neighborhood equality, not merely equality of values on the sphere. -/
theorem normalCollapseRead_germ (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (b : NormalBall s) (x : X) (hx : x∈Q) :
    normalCollapseRead Q S b =ᶠ[𝓝 x] ambientNormal Q S :=
  Filter.eventuallyEq_of_mem (Q.isOpen.mem_nhds hx) (normalCollapseRead_on_tube Q S b)

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- The true finite target-coordinate read has the original local smoothness and derivative. -/
theorem normalCollapseRead_actual_jet (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (b : NormalBall s) (x : X) (hx : x∈Q) :
    ContMDiffAt JFour 𝓘(ℝ,E2) ∞ (normalCollapseRead Q S b) x ∧
    mfderiv JFour 𝓘(ℝ,E2) (normalCollapseRead Q S b) x=
      mfderiv JFour 𝓘(ℝ,E2) (ambientNormal Q S) x := by
  have hg := normalCollapseRead_germ Q S b x hx
  exact ⟨(ambientNormal_smoothAt Q S hx).congr_of_eventuallyEq hg,hg.mfderiv_eq⟩

end Poincare4D.ActualOriginalNormalTubeCollapse
#print axioms Poincare4D.ActualOriginalNormalTubeCollapse.normalTubeCollapse_continuous
#print axioms Poincare4D.ActualOriginalNormalTubeCollapse.normalCollapseRead_actual_jet
