import EndModelFamily

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace Poincare4D.EndLocalRounding
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment

theorem notCritical_of_chart_inverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ E H} {φ : E→X} {ψ : X→E} {f : E→ℝ} {y : E}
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

variable {n k : ℕ} {hk : k≤n} {c : ℝ}
  {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}

theorem chart_smooth_inverse_at (D : MorseChart n k hk c I f) (y : MorseModel n)
    (hy : morseNorm n y<min D.R D.smoothRadius) :
    ContMDiffAt 𝓘(ℝ,MorseModel n) I ∞ D.χ y ∧
      ContMDiffAt I 𝓘(ℝ,MorseModel n) ∞ D.χ.symm (D.χ y) := by
  have hR : morseNorm n y<D.R := hy.trans_le (min_le_left _ _)
  have hs : morseNorm n y<D.smoothRadius := hy.trans_le (min_le_right _ _)
  have hsrc : y∈D.χ.source := D.closedBall_subset_source y hR.le
  have hball : y∈Metric.ball (0:MorseModel n) D.smoothRadius := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (morseNorm_piNorm_le y).trans_lt hs
  have hx : D.χ y∈D.χ '' (D.χ.source∩Metric.ball (0:MorseModel n) D.smoothRadius) :=
    ⟨y,⟨hsrc,hball⟩,rfl⟩
  have hopen : IsOpen (D.χ '' (D.χ.source∩Metric.ball (0:MorseModel n) D.smoothRadius)) :=
    D.χ.isOpen_image_of_subset_source (D.χ.open_source.inter Metric.isOpen_ball) inter_subset_left
  have hsub : D.χ '' (D.χ.source∩Metric.ball (0:MorseModel n) D.smoothRadius) ⊆
      D.χ '' Metric.ball (0:MorseModel n) D.smoothRadius := by
    rintro z ⟨w,hw,rfl⟩
    exact ⟨w,hw.2,rfl⟩
  exact ⟨(D.contMDiffOn y hball).contMDiffAt (Metric.isOpen_ball.mem_nhds hball),
    (D.symm_contMDiffOn.mono hsub _ hx).contMDiffAt (hopen.mem_nhds hx)⟩

/-- The same original end chart is used; the second coordinate is actual
linear inward height, not a changed smooth structure or square-root chart. -/
def chartEndFamily (D : MorseChart n k hk c I f) (ε r δ R₀ R₁ s : ℝ)
    (z : X × ℝ) : ℝ := endFamily hk c ε r δ R₀ R₁ s (D.χ.symm z.1,z.2)

theorem chartEndFamily_pullback (D : MorseChart n k hk c I f)
    (ε r δ R₀ R₁ s : ℝ) (y : MorseModel n) (t : ℝ) (hy : y∈D.χ.source) :
    chartEndFamily D ε r δ R₀ R₁ s (D.χ y,t)=endFamily hk c ε r δ R₀ R₁ s (y,t) := by
  simp only [chartEndFamily,D.χ.left_inv hy]

theorem chartEndFamily_ambient_regular (D : MorseChart n k hk c I f)
    (ε r δ R₀ R₁ s : ℝ) (hδ : 0<δ) (hδR : 40*δ<R₁^2-R₀^2)
    (hs : s∈Icc (0:ℝ) 1) (y : MorseModel n) (t : ℝ)
    (hy : morseNorm n y<min D.R D.smoothRadius) :
    ¬IsCriticalPointAt (I.prod 𝓘(ℝ,ℝ)) (chartEndFamily D ε r δ R₀ R₁ s) (D.χ y,t) := by
  have hsrc := D.closedBall_subset_source y (hy.trans_le (min_le_left _ _)).le
  obtain ⟨hχ,hχs⟩ := chart_smooth_inverse_at D y hy
  have hinv : ∀ᶠ z : MorseModel n × ℝ in 𝓝 (y,t),
      Prod.map D.χ.symm id (Prod.map D.χ id z)=z := by
    have hopen : IsOpen (D.χ.source ×ˢ (univ : Set ℝ)) := D.χ.open_source.prod isOpen_univ
    filter_upwards [hopen.mem_nhds ⟨hsrc,mem_univ t⟩] with z hz
    exact Prod.ext (D.χ.left_inv hz.1) rfl
  change ¬IsCriticalPointAt (I.prod 𝓘(ℝ,ℝ))
    ((endFamily hk c ε r δ R₀ R₁ s) ∘ Prod.map D.χ.symm id) (D.χ y,t)
  have hid : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (id : ℝ→ℝ) t := contMDiffAt_id
  have hfwd := hχ.prodMap hid
  have hrev := hχs.prodMap hid
  apply notCritical_of_chart_inverse (I:=I.prod 𝓘(ℝ,ℝ))
    (φ:=Prod.map D.χ id) (ψ:=Prod.map D.χ.symm id) (y:=(y,t))
  · rw [modelWithCornersSelf_prod, ←chartedSpaceSelf_prod]
    exact hfwd.mdifferentiableAt (by simp)
  · rw [modelWithCornersSelf_prod, ←chartedSpaceSelf_prod]
    exact hrev.mdifferentiableAt (by simp)
  · exact Prod.ext (D.χ.left_inv hsrc) rfl
  · exact hinv
  · exact ((contDiff_endFamily hk c ε r δ R₀ R₁ s).differentiable (by simp)).differentiableAt
  · exact endFamily_ambient_regular hk c ε r δ R₀ R₁ s hδ hδR hs (y,t)


theorem chartEndFamily_smooth_at (D : MorseChart n k hk c I f)
    (ε r δ R₀ R₁ s : ℝ) (y : MorseModel n) (t : ℝ)
    (hy : morseNorm n y<min D.R D.smoothRadius) :
    ContMDiffAt (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (chartEndFamily D ε r δ R₀ R₁ s) (D.χ y,t) := by
  have hsrc := D.closedBall_subset_source y (hy.trans_le (min_le_left _ _)).le
  obtain ⟨_,hχs⟩ := chart_smooth_inverse_at D y hy
  have hcoord : ContMDiffAt (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,MorseModel n × ℝ) ∞
      (Prod.map D.χ.symm id) (D.χ y,t) := by
    have hprod := hχs.prodMap
      (contMDiffAt_id : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (id : ℝ→ℝ) t)
    rw [modelWithCornersSelf_prod, ←chartedSpaceSelf_prod]
    exact hprod
  exact (contDiff_endFamily hk c ε r δ R₀ R₁ s).contMDiff.contMDiffAt.comp (D.χ y,t) hcoord

theorem chartEndFamily_boundary_regular (D : MorseChart n k hk c I f)
    (ε r δ R₀ R₁ τ s : ℝ) (hε : 0<ε) (hδ : 0<δ) (hδr : δ<r^2)
    (hR : R₀<R₁) (hR₀ : 0≤R₀) (hbig : 2*(r^2+2*ε+δ)≤R₀^2)
    (hδR : 40*δ<R₁^2-R₀^2)
    (hthin : 2*τ<min (min ε (r^2/2)) ((r^2-δ)/2))
    (hs : s∈Icc (0:ℝ) 1) (y : MorseModel n)
    (hy : morseNorm n y<min D.R D.smoothRadius)
    (hstrip : |chartEndFamily D ε r δ R₀ R₁ s (D.χ y,0)|≤2*τ) :
    ¬IsCriticalPointAt I (fun x : X => chartEndFamily D ε r δ R₀ R₁ s (x,0)) (D.χ y) := by
  have hsrc := D.closedBall_subset_source y (hy.trans_le (min_le_left _ _)).le
  obtain ⟨hχ,hχs⟩ := chart_smooth_inverse_at D y hy
  have hinv : ∀ᶠ z in 𝓝 y,D.χ.symm (D.χ z)=z := by
    filter_upwards [D.χ.open_source.mem_nhds hsrc] with z hz
    exact D.χ.left_inv hz
  change ¬IsCriticalPointAt I
    ((fun y : MorseModel n => endFamily hk c ε r δ R₀ R₁ s (y,0)) ∘ D.χ.symm) (D.χ y)
  exact notCritical_of_chart_inverse
    (hχ.mdifferentiableAt (by simp)) (hχs.mdifferentiableAt (by simp))
    (D.χ.left_inv hsrc) hinv
    (((contDiff_endFamily hk c ε r δ R₀ R₁ s).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp)).differentiableAt
    (endFamily_boundary_regular hk c ε r δ R₀ R₁ τ hε hδ hδr hR hR₀ hbig hδR hthin s hs y
      (by simpa only [chartEndFamily_pullback D ε r δ R₀ R₁ s y 0 hsrc] using hstrip))

theorem chartEndFamily_outside (D : MorseChart n k hk c I f)
    (ε r δ R₀ R₁ s : ℝ) (hR : R₀<R₁) (hR₀ : 0≤R₀)
    (y : MorseModel n) (t : ℝ) (hy : morseNorm n y≤D.R)
    (houter : R₁^2≤morseNorm n y^2+2*t) :
    chartEndFamily D ε r δ R₀ R₁ s (D.χ y,t)=f (D.χ y)+t-c+ε*(1-2*s) := by
  rw [chartEndFamily_pullback D ε r δ R₀ R₁ s y t (D.closedBall_subset_source y hy),
    endFamily_outside hk c ε r δ R₀ R₁ s hR hR₀ (y,t) houter,D.normalForm_on y hy]

#print axioms chartEndFamily_ambient_regular
#print axioms chartEndFamily_smooth_at
#print axioms chartEndFamily_boundary_regular
#print axioms chartEndFamily_outside
end Poincare4D.EndLocalRounding
