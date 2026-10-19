import ActualNativeEndBoxes

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.CappedEndRounding
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperMorseSlabCrossing EndLocalRounding

/-- The source coordinate normed space and original tangent model may differ.
Only the actual smooth inverse identity is used. -/
theorem noncritical_of_coordinate_leftInverse
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ F H} {φ : E→X} {ψ : X→E} {f : E→ℝ} {y : E}
    (hφ : MDifferentiableAt 𝓘(ℝ,E) I φ y)
    (hψ : MDifferentiableAt I 𝓘(ℝ,E) ψ (φ y))
    (hpoint : ψ (φ y)=y) (hinv : ∀ᶠ z in 𝓝 y,ψ (φ z)=z)
    (hf : DifferentiableAt ℝ f y) (hreg : fderiv ℝ f y≠0) :
    ¬IsCriticalPointAt I (f ∘ ψ) (φ y) := by
  have hf' : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f (ψ (φ y)) := by
    rw [hpoint]
    exact hf.mdifferentiableAt
  have hactual := hf'.comp (φ y) hψ
  have hloc : (f ∘ ψ) ∘ φ =ᶠ[𝓝 y] f := hinv.mono (fun z hz => congrArg f hz)
  intro hc
  change mfderiv I 𝓘(ℝ,ℝ) (f ∘ ψ) (φ y)=0 at hc
  have hd := hloc.mfderiv_eq (I:=𝓘(ℝ,E)) (I':=𝓘(ℝ,ℝ))
  rw [mfderiv_comp y hactual hφ,hc,ContinuousLinearMap.zero_comp,mfderiv_eq_fderiv] at hd
  apply hreg
  ext v
  have hv := congrArg (fun L => L ((NormedSpace.fromTangentSpace y).symm v)) hd
  change 0=fderiv ℝ f y v at hv
  exact hv.symm

variable {k : ℕ} {hk : k≤4} {c : ℝ}

/-- Thin-strip regularity of the restriction to the actual four-dimensional
end, with the original E4 model rather than the Morse model. -/
theorem native_end_restriction_regular {X : Type*} [TopologicalSpace X]
    [ChartedSpace Euclidean4 X] {f : X→ℝ} (D : MorseChart 4 k hk c fourModel f)
    (ε r δ R₀ R₁ τ s : ℝ) (hε : 0<ε) (hδ : 0<δ) (hδr : δ<r^2)
    (hR : R₀<R₁) (hR₀ : 0≤R₀) (hbig : 2*(r^2+2*ε+δ)≤R₀^2)
    (hδR : 40*δ<R₁^2-R₀^2)
    (hthin : 2*τ<min (min ε (r^2/2)) ((r^2-δ)/2))
    (hs : s∈Icc (0:ℝ) 1) (y : MorseModel 4)
    (hy : morseNorm 4 y<min D.R D.smoothRadius)
    (hstrip : |endFamily hk c ε r δ R₀ R₁ s (y,0)|≤2*τ) :
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x : X => endFamily hk c ε r δ R₀ R₁ s (D.χ.symm x,0)) (D.χ y) := by
  have hsrc := D.closedBall_subset_source y (hy.trans_le (min_le_left _ _)).le
  have hχ : ContMDiffAt 𝓘(ℝ,MorseModel 4) 𝓘(ℝ,Euclidean4) ∞ D.χ y :=
    (ContinuousLinearEquiv.contMDiffAt_transContinuousLinearEquiv_right
      (I:=𝓘(ℝ,Euclidean4)) fourCoordinates).mp (chart_smooth_inverse_at D y hy).1
  have hinv : ∀ᶠ z in 𝓝 y,D.χ.symm (D.χ z)=z := by
    filter_upwards [D.χ.open_source.mem_nhds hsrc] with z hz
    exact D.χ.left_inv hz
  exact noncritical_of_coordinate_leftInverse
    (hχ.mdifferentiableAt (by simp))
    ((original_chart_inverse_smooth D y hy).mdifferentiableAt (by simp))
    (D.χ.left_inv hsrc) hinv
    (((contDiff_endFamily hk c ε r δ R₀ R₁ s).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp)).differentiableAt
    (endFamily_boundary_regular hk c ε r δ R₀ R₁ τ hε hδ hδr hR hR₀ hbig hδR
      hthin s hs y hstrip)

variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P] (U : Opens P)
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

theorem bottomEndFamily_on_end {f : P→ℝ} (D : MorseChart 4 k hk c fourModel f)
    (ε r δ R₀ R₁ s : ℝ) (x : P) :
    bottomEndFamily U D ε r δ R₀ R₁ s (ProperCobordism.bottom (U:Set P) x)=
      endFamily hk c ε r δ R₀ R₁ s (D.χ.symm x,0) := rfl

theorem topEndFamily_on_end {f : U→ℝ} (D : MorseChart 4 k hk c fourModel f)
    (ε r δ R₀ R₁ s : ℝ) (x : U) :
    topEndFamily U D ε r δ R₀ R₁ s (ProperCobordism.top (U:Set P) x)=
      endFamily hk c ε r δ R₀ R₁ s (D.χ.symm x,0) := by
  dsimp only [topEndFamily,ProperCobordism.top,ContinuousMap.coe_mk]
  rw [dite_eq_left x.property]
  change endFamily _ _ _ _ _ _ _ _ (_,1-1)=_
  rw [sub_self]

theorem bottom_native_boundary_regular {f : P→ℝ} (D : MorseChart 4 k hk c fourModel f)
    (ε r δ R₀ R₁ τ s : ℝ) (hε : 0<ε) (hδ : 0<δ) (hδr : δ<r^2)
    (hR : R₀<R₁) (hR₀ : 0≤R₀) (hbig : 2*(r^2+2*ε+δ)≤R₀^2)
    (hδR : 40*δ<R₁^2-R₀^2)
    (hthin : 2*τ<min (min ε (r^2/2)) ((r^2-δ)/2))
    (hs : s∈Icc (0:ℝ) 1) (y : MorseModel 4)
    (hy : morseNorm 4 y<min D.R D.smoothRadius)
    (hstrip : |bottomEndFamily U D ε r δ R₀ R₁ s
      (ProperCobordism.bottom (U:Set P) (D.χ y))|≤2*τ) :
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x : P => bottomEndFamily U D ε r δ R₀ R₁ s
        (ProperCobordism.bottom (U:Set P) x)) (D.χ y) := by
  have hsrc := D.closedBall_subset_source y (hy.trans_le (min_le_left _ _)).le
  simp only [bottomEndFamily_on_end,D.χ.left_inv hsrc] at hstrip
  exact native_end_restriction_regular D ε r δ R₀ R₁ τ s hε hδ hδr hR hR₀ hbig
    hδR hthin hs y hy hstrip

theorem top_native_boundary_regular {f : U→ℝ} (D : MorseChart 4 k hk c fourModel f)
    (ε r δ R₀ R₁ τ s : ℝ) (hε : 0<ε) (hδ : 0<δ) (hδr : δ<r^2)
    (hR : R₀<R₁) (hR₀ : 0≤R₀) (hbig : 2*(r^2+2*ε+δ)≤R₀^2)
    (hδR : 40*δ<R₁^2-R₀^2)
    (hthin : 2*τ<min (min ε (r^2/2)) ((r^2-δ)/2))
    (hs : s∈Icc (0:ℝ) 1) (y : MorseModel 4)
    (hy : morseNorm 4 y<min D.R D.smoothRadius)
    (hstrip : |topEndFamily U D ε r δ R₀ R₁ s
      (ProperCobordism.top (U:Set P) (D.χ y))|≤2*τ) :
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x : U => topEndFamily U D ε r δ R₀ R₁ s
        (ProperCobordism.top (U:Set P) x)) (D.χ y) := by
  have heq : (fun x : U => topEndFamily U D ε r δ R₀ R₁ s
      (ProperCobordism.top (U:Set P) x))=
      fun x : U => endFamily hk c ε r δ R₀ R₁ s (D.χ.symm x,0) := by
    funext x
    exact topEndFamily_on_end U D ε r δ R₀ R₁ s x
  rw [heq]
  have hsrc := D.closedBall_subset_source y (hy.trans_le (min_le_left _ _)).le
  simp only [topEndFamily_on_end,D.χ.left_inv hsrc] at hstrip
  exact native_end_restriction_regular D ε r δ R₀ R₁ τ s hε hδ hδr hR hR₀ hbig
    hδR hthin hs y hy hstrip

end Poincare4D.CappedEndRounding
