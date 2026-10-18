import CappedRoundingGeometry

noncomputable section
set_option autoImplicit false
open Set Function Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeCriticalAttachment
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseHandleCharts ProperMorseSlabCrossing BoundaryCompatibleSeed

/-- A regular original end remains regular on the actual comparison's thin
zero strip, because its height is a proved scalar translate of that end. -/
theorem shifted_end_regular {Q : Type} [TopologicalSpace Q] [ChartedSpace Euclidean4 Q]
    (f : Q→ℝ) (hf : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f)
    (c a ε τ : ℝ) (hε : 0≤ε) (hwidth : ε+2*τ≤a)
    (hreg : ∀x,f x∈Icc (c-a) (c+a) → ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f x)
    (s : ℝ) (hs : s∈Icc 0 1) (x : Q) (hx : |f x-c+ε*(1-2*s)|≤2*τ) :
    ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) (fun y=>f y-c+ε*(1-2*s)) x := by
  have hprod : -ε≤ε*(1-2*s) ∧ ε*(1-2*s)≤ε := by
    constructor <;> nlinarith [hs.1,hs.2]
  have hfx : f x∈Icc (c-a) (c+a) := by
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    constructor <;> linarith [hprod.1,hprod.2]
  intro hc
  apply hreg x hfx
  have he : (fun y=>f y-c+ε*(1-2*s)) = (fun y=>f y+(-c+ε*(1-2*s))) := by
    funext y
    ring
  rw [he] at hc
  have hfour : ContMDiff fourModel 𝓘(ℝ,ℝ) ∞ f :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I:=𝓘(ℝ,Euclidean4)) fourCoordinates).mpr hf
  have hc4 := (isCriticalPointAt_transContinuousLinearEquiv_iff
    (𝓘(ℝ,Euclidean4)) fourCoordinates (fun y=>f y+(-c+ε*(1-2*s))) x).mpr hc
  exact (isCriticalPointAt_transContinuousLinearEquiv_iff (𝓘(ℝ,Euclidean4)) fourCoordinates f x).mp
    (constant_shift_criticalPoint hfour x (-c+ε*(1-2*s)) hc4)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)
omit [T2Space P] in
private local instance chartedCap : ChartedSpace Euclidean4 U :=
  TopologicalSpace.Opens.instChartedSpace (s:=U)
variable {k : ℕ} {hk : k≤5} {c a : ℝ} {g : CappedCylinder (U:Set P)→ℝ}
  (D : MorseChart 5 k hk c fiveModel g) (q : RoundingData D a)

omit [T2Space P] in
theorem comparison_end_values
    (hD : Disjoint D.χ.target (range (bottom (U:Set P)) ∪ range (top (U:Set P))))
    (f₀ : P→ℝ) (f₁ : U→ℝ) (h₀ : g∘bottom (U:Set P)=f₀) (h₁ : g∘top (U:Set P)=f₁) :
    (∀ s x, comparisonFamily D q s (bottom (U:Set P) x)=f₀ x-c+q.ε*(1-2*s)) ∧
    (∀ s x, comparisonFamily D q s (top (U:Set P) x)=f₁ x-c+q.ε*(1-2*s)) := by
  have hv (z) (hz : z∈range (bottom (U:Set P)) ∪ range (top (U:Set P))) (s) :=
    comparisonFamily_outside D q (fun hK => Set.disjoint_left.mp hD
      (roundingRegion_subset_target D q hK) hz) s
  constructor
  · intro s x
    rw [hv _ (Or.inl ⟨x,rfl⟩) s]
    rw [show g (bottom (U:Set P) x)=f₀ x from congrFun h₀ x]
  · intro s x
    rw [hv _ (Or.inr ⟨x,rfl⟩) s]
    rw [show g (top (U:Set P) x)=f₁ x from congrFun h₁ x]

omit [T2Space P] in
theorem comparison_end_regularity
    (hD : Disjoint D.χ.target (range (bottom (U:Set P)) ∪ range (top (U:Set P))))
    (f₀ : P→ℝ) (f₁ : U→ℝ) (h₀ : g∘bottom (U:Set P)=f₀) (h₁ : g∘top (U:Set P)=f₁)
    (hf₀ : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₀)
    (hf₁ : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₁)
    (hr₀ : ∀x,f₀ x∈Icc (c-a) (c+a) → ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ x)
    (hr₁ : ∀x,f₁ x∈Icc (c-a) (c+a) → ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ x) :
    (∀s∈Icc (0:ℝ) 1, ∀x, |comparisonFamily D q s (bottom (U:Set P) x)|≤2*q.τ →
      ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) (comparisonFamily D q s ∘ bottom (U:Set P)) x) ∧
    (∀s∈Icc (0:ℝ) 1, ∀x, |comparisonFamily D q s (top (U:Set P) x)|≤2*q.τ →
      ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) ((fun y : U => comparisonFamily D q s (top (U:Set P) y))) x) := by
  obtain ⟨hv₀,hv₁⟩ := comparison_end_values U D q hD f₀ f₁ h₀ h₁
  constructor
  · intro s hs x hx
    have he : comparisonFamily D q s ∘ bottom (U:Set P) =
        (fun y=>f₀ y-c+q.ε*(1-2*s)) := funext (hv₀ s)
    rw [he]
    rw [hv₀ s x] at hx
    exact shifted_end_regular f₀ hf₀ c a q.ε q.τ q.ε_pos.le q.width hr₀ s hs x hx
  · intro s hs x hx
    have he : (fun y : U => comparisonFamily D q s (top (U:Set P) y)) =
        (fun y=>f₁ y-c+q.ε*(1-2*s)) := funext (hv₁ s)
    rw [he]
    rw [hv₁ s x] at hx
    exact shifted_end_regular f₁ hf₁ c a q.ε q.τ q.ε_pos.le q.width hr₁ s hs x hx

/-- Actual open product collars persist through the explicit comparison.
Their formulas are consequences of compact interior support and the original
germs, not new extension or boundary-preservation assumptions. -/
theorem comparison_product_germs
    (hD : Disjoint D.χ.target (range (bottom (U:Set P)) ∪ range (top (U:Set P))))
    (f₀ : P→ℝ) (f₁ : U→ℝ)
    (NB NT : Set (CappedCylinder (U:Set P))) (hNB : IsOpen NB) (hNT : IsOpen NT)
    (hb : range (bottom (U:Set P))⊆NB) (ht : range (top (U:Set P))⊆NT)
    (hB : EqOn g (bottomForm U f₀) NB) (hTU : ∀z∈NT,z.val.1∈U)
    (hT : EqOn g (topForm U f₁) NT) :
    ∃ NB' NT' : Set (CappedCylinder (U:Set P)), IsOpen NB' ∧ IsOpen NT' ∧
      range (bottom (U:Set P))⊆NB' ∧ range (top (U:Set P))⊆NT' ∧
      NB'⊆NB ∧ NT'⊆NT ∧ (∀z∈NT',z.val.1∈U) ∧
      EqOn (roundedFunction D q) (fun z=>bottomForm U f₀ z+q.ε) NB' ∧
      EqOn (roundedFunction D q) (fun z=>topForm U f₁ z+q.ε) NT' ∧
      (∀s,EqOn (comparisonFamily D q s) (fun z=>bottomForm U f₀ z-c+q.ε*(1-2*s)) NB') ∧
      (∀s,EqOn (comparisonFamily D q s) (fun z=>topForm U f₁ z-c+q.ε*(1-2*s)) NT') := by
  obtain ⟨O,hO,hends,hround,hfamily⟩ := exists_rounding_complement U D q _ hD
  refine ⟨NB∩O,NT∩O,hNB.inter hO,hNT.inter hO,
    (fun z hz=>⟨hb hz,hends (Or.inl hz)⟩),(fun z hz=>⟨ht hz,hends (Or.inr hz)⟩),
    inter_subset_left,inter_subset_left,(fun z hz=>hTU z hz.1),?_,?_,?_,?_⟩
  · intro z hz
    simpa only [hB hz.1] using hround hz.2
  · intro z hz
    simpa only [hT hz.1] using hround hz.2
  · intro s z hz
    simpa only [hB hz.1] using hfamily s hz.2
  · intro s z hz
    simpa only [hT hz.1] using hfamily s hz.2

end Poincare4D.NativeCriticalAttachment
