import CompactChartAmbientTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCompactChartAmbientExtension
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion

/-- Public set-complement API exposes the coordinate invariance needed by
the actual consumer. The native extension/gluing theorem is reused unchanged. -/
theorem coordinate_preserves_carrier {Y : Type} {f : Y → Y}
    (hinj : Injective f) {K V : Set Y} (hKV : K⊆V)
    (hfix : ∀ p,p∉K → f p=p) : MapsTo f V V := by
  have hsurj : SurjOn f Vᶜ Vᶜ := by
    intro p hp
    exact ⟨p,hp,hfix p (fun h => hp (hKV h))⟩
  simpa only [compl_compl] using hsurj.mapsTo_compl hinj

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable (e : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
  (Phi : ℝ → ((ℂ × ℂ) ≃ₘ[ℝ] (ℂ × ℂ)))

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- Exact all-source-parameter equation from the EXISTING explicit extension. -/
theorem explicit_extension_conjugate (t : ℝ) (p : ℂ × ℂ) (hp : p∈e.source) :
    OpenPartialHomeomorph.extendById e.symm.toOpenPartialHomeomorph (Phi t) (e p)=e (Phi t p) := by
  classical
  change (if e p∈e.target then e (Phi t (e.symm (e p))) else e p)=e (Phi t p)
  rw [ite_eq_left (e.map_source hp)]
  exact congrArg (fun q : ℂ × ℂ => e (Phi t q)) (e.left_inv hp)

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem explicit_extension_inverse_conjugate (t : ℝ) (p : ℂ × ℂ) (hp : p∈e.source) :
    OpenPartialHomeomorph.extendById e.symm.toOpenPartialHomeomorph (Phi t).symm (e p)=
      e ((Phi t).symm p) := by
  classical
  change (if e p∈e.target then e ((Phi t).symm (e.symm (e p))) else e p)=e ((Phi t).symm p)
  rw [ite_eq_left (e.map_source hp)]
  exact congrArg (fun q : ℂ × ℂ => e ((Phi t).symm q)) (e.left_inv hp)

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem explicit_extension_initial
    (hPhi0 : Phi 0=Diffeomorph.refl 𝓘(ℝ,ℂ × ℂ) (ℂ × ℂ) ∞) (x : X) :
    OpenPartialHomeomorph.extendById e.symm.toOpenPartialHomeomorph (Phi 0) x=x := by
  classical
  rw [hPhi0]
  change (if x∈e.target then e (e.symm x) else x)=x
  split_ifs with hx
  · exact e.toPartialEquiv.right_inv hx
  · rfl

end Poincare4D.ActualCompactChartAmbientExtension
