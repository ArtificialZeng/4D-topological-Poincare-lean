import ActualOriginalDisjointEndTubes
import CompactFlowLocalization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalTransverseEndTubes
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes
variable {M:Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M]

/-- Genuine inverse support preserves every set containing the support. -/
theorem mapsTo_of_inverse_fixed_outside
    (F:Diffeomorph 𝓘(ℝ,Euclidean4) 𝓘(ℝ,Euclidean4) M M ∞)
    {K D:Set M}(hKD:K⊆D)(hfix:∀x∉K,F.symm x=x) : MapsTo F D D := by
  intro x hx
  by_contra hn
  have hnot : F x∉K := fun h=>hn (hKD h)
  have he : F x=x := (hfix (F x) hnot).symm.trans (F.symm_apply_apply x)
  apply hn
  rw [he]
  exact hx

/-- SAME radius/domain/chart and zero axis transported by actual ambient F. -/
def pushForwardTube {D:Set M}{p q:M}(T:RegularArcTube D p q)
    (F:Diffeomorph 𝓘(ℝ,Euclidean4) 𝓘(ℝ,Euclidean4) M M ∞)
    (hp:F p=p)(hq:F q=q)(hD:MapsTo F D D) : RegularArcTube D p q where
  center := F ∘ T.center
  smooth := F.contMDiff.comp T.smooth
  initial := by change F (T.center 0)=p;rw [T.initial,hp]
  terminal := by change F (T.center 1)=q;rw [T.terminal,hq]
  center_mem := fun t ht=>hD (T.center_mem t ht)
  center_inj := by
    intro s hs t ht he
    exact T.center_inj hs ht (F.injective he)
  center_regular := by
    intro t ht hz
    have hc := mfderiv_comp_apply t
      (F.symm.mdifferentiable (by simp) (F (T.center t)))
      ((F.contMDiff.comp T.smooth).mdifferentiable (by simp) t) (1:ℝ)
    have heq : F.symm ∘ (F ∘ T.center)=T.center :=
      funext (fun s=>F.symm_apply_apply (T.center s))
    rw [heq,hz,map_zero] at hc
    exact T.center_regular t ht hc
  chart := T.chart.trans F.toPartialDiffeomorph
  radius := T.radius
  radius_pos := T.radius_pos
  axis := by
    intro t
    change F (T.chart (t,0))=F (T.center t)
    rw [T.axis]
  source := fun z=>⟨T.source z,mem_univ _⟩
  embedding := by exact F.toHomeomorph.isClosedEmbedding.comp T.embedding
  image_mem := fun z=>hD (T.image_mem z)

@[simp] theorem pushForwardTube_radius {D:Set M}{p q:M}(T:RegularArcTube D p q)
    (F:Diffeomorph 𝓘(ℝ,Euclidean4) 𝓘(ℝ,Euclidean4) M M ∞)
    (hp:F p=p)(hq:F q=q)(hD:MapsTo F D D) :
    (pushForwardTube T F hp hq hD).radius=T.radius := rfl
@[simp] theorem pushForwardTube_center {D:Set M}{p q:M}(T:RegularArcTube D p q)
    (F:Diffeomorph 𝓘(ℝ,Euclidean4) 𝓘(ℝ,Euclidean4) M M ∞)
    (hp:F p=p)(hq:F q=q)(hD:MapsTo F D D) :
    (pushForwardTube T F hp hq hD).center=F ∘ T.center := rfl
@[simp] theorem pushForwardTube_chart {D:Set M}{p q:M}(T:RegularArcTube D p q)
    (F:Diffeomorph 𝓘(ℝ,Euclidean4) 𝓘(ℝ,Euclidean4) M M ∞)
    (hp:F p=p)(hq:F q=q)(hD:MapsTo F D D) :
    (pushForwardTube T F hp hq hD).chart=T.chart.trans F.toPartialDiffeomorph := rfl
/-- Exact pointwise law on SAME original closed domain, not reselected tube. -/
@[simp] theorem pushForwardTube_map {D:Set M}{p q:M}(T:RegularArcTube D p q)
    (F:Diffeomorph 𝓘(ℝ,Euclidean4) 𝓘(ℝ,Euclidean4) M M ∞)
    (hp:F p=p)(hq:F q=q)(hD:MapsTo F D D)(z:ClosedArcTubeDomain T.radius) :
    arcTubeMap 𝓘(ℝ,Euclidean4) (pushForwardTube T F hp hq hD).chart
      (pushForwardTube T F hp hq hD).radius z=
      F (arcTubeMap 𝓘(ℝ,Euclidean4) T.chart T.radius z) := rfl
end Poincare4D.ActualOriginalTransverseEndTubes
