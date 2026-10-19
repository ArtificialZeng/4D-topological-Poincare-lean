import ActualRegularBoundaryExtensions

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport DifferentialGeometry
open DifferentialGeometry.Manifold.RegularLevel

variable {S : Type} [TopologicalSpace S] [ChartedSpace Euclidean4 S]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ S]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The literal level in the actual produced extension, on its positive
physical half collar. This is only an auxiliary chart domain, not a
redefinition of the original full level. -/
abbrev ExtensionSlice (V : Opens (S × ℝ)) (G : S × ℝ → ℝ) (c : ℝ) :=
  {z : V // G z.val = c ∧ 0 ≤ z.val.2}

/-- Genuine halfspace chart from actual pair-submersion data, retaining the
literal depth coordinate throughout the resulting level chart. -/
theorem exists_extension_slice_chart
    (V : Opens (S × ℝ)) (G : S × ℝ → ℝ)
    (hG : ContMDiffOn ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ G (V : Set (S × ℝ)))
    (p : S) (hp : (p,0) ∈ V) (c : ℝ) (hc : G (p,0) = c)
    (hs : Surjective (mfderiv ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ × ℝ)
      (fun z : S × ℝ => (G z-c,z.2)) (p,0))) :
    ∃ e : OpenPartialHomeomorph (ExtensionSlice V G c) (EuclideanHalfSpace 4),
      (⟨⟨(p,0),hp⟩,hc,le_rfl⟩ : ExtensionSlice V G c) ∈ e.source ∧
      ∀ z ∈ e.source, (e z).val 0 = z.val.val.2 := by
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
  have hdim : Module.finrank ℝ (Euclidean4 × ℝ) = 3+1+Module.finrank ℝ ℝ := by
    simp [Euclidean4]
  obtain ⟨Φ,hx,hread⟩ := exists_depth_preserving_slice_coordinates (d := 3)
    hdim hΨ hB (BoundarylessManifold.isInteriorPoint (I := I) (x := x)) (show B x=0 from rfl) hsurj
  let Q : V → Prop := fun z => G z.val=c ∧ 0≤z.val.2
  have hΦ (z : V) (hz : z ∈ Φ.source) : Q z ↔ ((Φ z).2=0 ∧ (1:ℝ)≤(Φ z).1.val 0) := by
    rw [(hread z hz).1,(hread z hz).2]
    dsimp [Q,Ψ,B]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  let z₀ : ExtensionSlice V G c := ⟨x,hc,le_rfl⟩
  let e := sliceChart Q Φ (c := 1) zero_le_one hΦ z₀
  refine ⟨e,hx,?_⟩
  intro z hz
  have hreadz := hread z.val hz
  have hv := sliceChart_apply_val Q Φ zero_le_one hΦ z₀ hz
  change (sliceChart Q Φ zero_le_one hΦ z₀ z).val 0 = z.val.val.2
  change (e z).val 0 = z.val.val.2
  rw [hv,slice_coord_sub,hreadz.1]
  dsimp [B]
  ring

end Poincare4D.ActualRegularMiddleLevelBoundary
