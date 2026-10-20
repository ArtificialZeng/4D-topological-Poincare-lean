import AmbientSmoothLevelAtlas
import ActualRegularBoundaryExtensions

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelSmooth
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open DifferentialGeometry DifferentialGeometry.Manifold.RegularLevel

variable {S : Type} [TopologicalSpace S] [ChartedSpace Euclidean4 S]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Retain the ACTUAL produced ambient slice, rather than choosing a
homeomorphism from a topological-only existence proposition. -/
structure ProductBoundarySliceData (f : S × unitInterval → ℝ) (c : ℝ) (p : S) where
  V : Opens (S × ℝ)
  origin_mem : (p,0)∈V
  depth_bound : (V : Set (S × ℝ))⊆{z : S × ℝ | z.2<1/2}
  G : S × ℝ → ℝ
  G_smooth : ContMDiffOn ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ G V
  anchor_value : f (p,0)=c
  G_origin : G (p,0)=c
  agreement : ∀ q : S × unitInterval, nativeProductCoordinates q∈V →
    G (nativeProductCoordinates q)=f q
  Φ : PartialDiffeomorph ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ))
    ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) V (EuclideanHalfSpace 4 × ℝ) ∞
  center_mem : (⟨(p,0),origin_mem⟩ : V)∈Φ.source
  readout : ∀ z∈Φ.source, (Φ z).1.val 0=z.val.2+1 ∧ (Φ z).2=G z.val-c

variable [IsManifold 𝓘(ℝ,Euclidean4) ∞ S]

/-- Actual pair IFT supplies the retained data from a produced regular
extension. The original W consumers construct ALL inputs internally. -/
def ProductBoundarySliceData.ofExtension
    (f : S × unitInterval → ℝ) (c : ℝ) (p : S) (hc : f (p,0)=c)
    (V : Opens (S × ℝ)) (hp : (p,0)∈V)
    (hV : (V : Set (S × ℝ))⊆{z : S × ℝ | z.2<1/2})
    (G : S × ℝ → ℝ)
    (hG : ContMDiffOn ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ G V)
    (heq : ∀ q : S × unitInterval, nativeProductCoordinates q∈V →
      G (nativeProductCoordinates q)=f q)
    (hs : Surjective (mfderiv ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ × ℝ)
      (fun z : S × ℝ => (G z-c,z.2)) (p,0))) : ProductBoundarySliceData f c p := by
  let I := (𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)
  let Ψ : V → ℝ := fun z => G z.val-c
  let B : V → ℝ := fun z => z.val.2
  let x : V := ⟨(p,0),hp⟩
  have hGM : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun z : V => G z.val) := by
    intro z
    exact (hG.contMDiffAt (V.isOpen.mem_nhds z.property)).comp z contMDiff_subtype_val.contMDiffAt
  have hΨ : ContMDiff I 𝓘(ℝ,ℝ) ∞ Ψ := hGM.sub contMDiff_const
  have hB : ContMDiff I 𝓘(ℝ,ℝ) ∞ B := contMDiff_snd.comp contMDiff_subtype_val
  have hd : MDifferentiableAt I 𝓘(ℝ,ℝ × ℝ)
      (fun z : S × ℝ => (G z-c,z.2)) (p,0) :=
    (((hG.contMDiffAt (V.isOpen.mem_nhds hp)).sub contMDiffAt_const).mdifferentiableAt
      (by simp)).prodMk_space mdifferentiableAt_snd
  have hder : mfderiv I 𝓘(ℝ,ℝ × ℝ) (fun z : V => (Ψ z,B z)) x =
      mfderiv I 𝓘(ℝ,ℝ × ℝ) (fun z : S × ℝ => (G z-c,z.2)) (p,0) := by
    change mfderiv I 𝓘(ℝ,ℝ × ℝ)
      ((fun z : S × ℝ => (G z-c,z.2)) ∘ (Subtype.val : V → S × ℝ)) x = _
    rw [mfderiv_comp x hd (hasMFDerivAt_subtype_val (I := I) V x).mdifferentiableAt]
    ext v
    exact congrArg (mfderiv I 𝓘(ℝ,ℝ × ℝ) (fun z : S × ℝ => (G z-c,z.2)) (p,0))
      (mfderiv_subtype_val_apply (I := I) V x v)
  have hsurj : Surjective (mfderiv I 𝓘(ℝ,ℝ × ℝ) (fun z : V => (Ψ z,B z)) x) := by
    rw [hder]
    exact hs
  have hdim : Module.finrank ℝ (Euclidean4 × ℝ)=3+1+Module.finrank ℝ ℝ := by simp [Euclidean4]
  let coords := exists_depth_preserving_slice_coordinates (d := 3)
    hdim hΨ hB (BoundarylessManifold.isInteriorPoint (I := I) (x := x)) (show B x=0 from rfl) hsurj
  let Φ := coords.choose
  have hx := coords.choose_spec.1
  have hread := coords.choose_spec.2
  exact {
    V := V
    origin_mem := hp
    depth_bound := hV
    G := G
    G_smooth := hG
    anchor_value := hc
    G_origin := (heq (p,0) hp).trans hc
    agreement := heq
    Φ := Φ
    center_mem := hx
    readout := hread }

end Poincare4D.ActualRegularMiddleLevelSmooth
