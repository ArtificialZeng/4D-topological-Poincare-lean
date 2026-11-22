import GPLCoveredStageStatements

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {T : ImmersedSurface M g}

/-- A stored prepared tile gives native transversality at a carried actual
incidence. Both equality and rank are read in its genuine common chart. -/
theorem PreparedTile.transverse_of_carries (I : PreparedTile S T D) (a : A) (b : B)
    (hc : I.carries a b) (hab : f a = g b) : TransverseAt S T a b := by
  let p := I.first
  let q := I.second
  let u := S.source.chart p.center
  let w := T.source.chart q.center
  let j := D.atlas.anchor p.slot
  let c := M.charts.chart j
  have hp := p.parameter_cover (I.source_pairs hc.2.2).1
  have hq := q.parameter_cover (I.source_pairs hc.2.2).2
  have hy : M.into (g b) ∈ c.source := by
    have h := p.image_in_chart (u a) hp
    change M.into (f (u.symm (u a))) ∈ c.source at h
    rwa [u.left_inv hc.1, hab] at h
  have hF : p.extension =ᶠ[nhds (u a)] c ∘ M.into ∘ f ∘ u.symm := by
    filter_upwards [p.open_parameter.mem_nhds hp] with z hz
    exact p.coordinates hz
  have hG : q.extension =ᶠ[nhds (w b)] c ∘ M.into ∘ g ∘ w.symm := by
    filter_upwards [q.open_parameter.mem_nhds hq] with z hz
    have h := q.coordinates hz
    rwa [show q.slot = p.slot from I.same_slot] at h
  have hEq : p.extension (u a) = q.extension (w b) := by
    have h₁ := hF.eq_of_nhds
    have h₂ := hG.eq_of_nhds
    change p.extension (u a) = c (M.into (f (u.symm (u a)))) at h₁
    change q.extension (w b) = c (M.into (g (w.symm (w b)))) at h₂
    rw [u.left_inv hc.1, hab] at h₁
    rw [w.left_inv hc.2.1] at h₂
    exact h₁.trans h₂.symm
  have hRank := I.prepared (u a,w b) hc.2.2 hEq
  exact native_transverse_of_common_germs (k := Homeomorph.refl X) S rfl p q a b
    (by
      obtain ⟨a₀, ha₀, he⟩ := (I.source_pairs hc.2.2).1
      exact (u.injOn (p.in_source ha₀) hc.1 he) ▸ ha₀)
    (by
      obtain ⟨b₀, hb₀, he⟩ := (I.source_pairs hc.2.2).2
      exact (w.injOn (q.in_source hb₀) hc.2.1 he) ▸ hb₀)
    j hab hy p.extension q.extension
    (p.smooth_extension.differentiable (by simp) _) (q.smooth_extension.differentiable (by simp) _)
    hF hG hRank

end Poincare4D.GPL.Global
