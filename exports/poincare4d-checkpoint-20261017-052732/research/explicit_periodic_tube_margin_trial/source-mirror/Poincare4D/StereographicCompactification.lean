import Mathlib.Topology.Compactification.OnePoint.Sphere

/-! The compactification associated to the very same stereographic chart,
with finite and pole values retained pointwise. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SphereDiskExtension
open Set Metric Topology OnePoint
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev S2 := sphere (0:E3) 1
local instance : Fact (Module.finrank ℝ E3 = 2+1) := ⟨by simp [E3]⟩

def chart (p:S2) : OpenPartialHomeomorph S2 Plane := stereographic' 2 p

@[simp] theorem chart_source (p:S2) : (chart p).source = {p}ᶜ :=
  stereographic'_source p

@[simp] theorem chart_target (p:S2) : (chart p).target = univ :=
  stereographic'_target p

theorem isOpenEmbedding_inverse (p:S2) : IsOpenEmbedding (chart p).symm :=
  (chart p).symm.isOpenEmbedding (by simp)

theorem range_inverse (p:S2) : range (chart p).symm = {p}ᶜ := by
  rw [← chart_source p]
  apply le_antisymm
  · rintro y ⟨x,rfl⟩
    exact (chart p).map_target (by simp)
  · exact (chart p).symm.target_subset_range

theorem inverse_ne_pole (p:S2) (x:Plane) : (chart p).symm x ≠ p := by
  have h : (chart p).symm x ∈ ({p}:Set S2)ᶜ := range_inverse p ▸ mem_range_self x
  exact h

def compactification (p:S2) : OnePoint Plane ≃ₜ S2 :=
  OnePoint.equivOfIsEmbeddingOfRangeEq p (chart p).symm
    (isOpenEmbedding_inverse p).isEmbedding (range_inverse p)

@[simp] theorem compactification_coe (p:S2) (x:Plane) :
    compactification p (x:OnePoint Plane) = (chart p).symm x := rfl

@[simp] theorem compactification_infty (p:S2) : compactification p ∞ = p := rfl

@[simp] theorem compactification_symm_inverse (p:S2) (x:Plane) :
    (compactification p).symm ((chart p).symm x) = (x:OnePoint Plane) :=
  (compactification p).symm_apply_apply x

/-- A planar homeomorphism compactifies in these same coordinates. -/
def transport (p q:S2) (F:Plane ≃ₜ Plane) : S2 ≃ₜ S2 :=
  ((compactification q).symm.trans F.onePointCongr).trans (compactification p)

@[simp] theorem transport_inverse (p q:S2) (F:Plane ≃ₜ Plane) (x:Plane) :
    transport p q F ((chart q).symm x) = (chart p).symm (F x) := by
  change compactification p (F.onePointCongr ((compactification q).symm ((chart q).symm x))) = _
  rw [compactification_symm_inverse]
  rfl

@[simp] theorem transport_pole (p q:S2) (F:Plane ≃ₜ Plane) : transport p q F q = p := by
  change compactification p (F.onePointCongr ((compactification q).symm q)) = p
  have h : (compactification q).symm q = (∞:OnePoint Plane) :=
    (compactification q).symm_apply_apply ∞
  rw [h]
  rfl

end Poincare4D.SphereDiskExtension
