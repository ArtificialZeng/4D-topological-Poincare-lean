import NativeRoundedAdjunction

noncomputable section
set_option autoImplicit false
open Set Manifold Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeCriticalAttachment
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment

variable {m k : ℕ} {hk : k ≤ m+1} {c a : ℝ}
  {H X : Type} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel (m+1)) H} {f : X → ℝ}
  (D : MorseChart (m+1) k hk c I f) (q : RoundingData D a)

/-- Actual interpolation whose endpoints are the rounded and original upper
sublevels. It is not a flow or a transport certificate. -/
def comparisonFamily (s : ℝ) (x : X) : ℝ :=
  (1-s)*(roundedFunction D q x-c)+s*(f x-c-q.ε)

theorem comparisonFamily_zero : {x | comparisonFamily D q 0 x ≤ 0} =
    sublevel (roundedFunction D q) c := by
  ext x
  simp [comparisonFamily, sublevel]

theorem comparisonFamily_one : {x | comparisonFamily D q 1 x ≤ 0} =
    sublevel f (c+q.ε) := by
  ext x
  simp only [comparisonFamily, sub_self, zero_mul, one_mul, zero_add, mem_ofPred_eq]
  change f x-c-q.ε ≤ 0 ↔ f x ≤ c+q.ε
  constructor <;> intro h <;> linarith

theorem comparisonFamily_outside {x : X} (hx : x ∉ roundingRegion D q) (s : ℝ) :
    comparisonFamily D q s x = f x-c+q.ε*(1-2*s) := by
  dsimp [comparisonFamily]
  rw [roundedFunction_outside D q hx]
  ring

theorem contMDiff_comparisonFamily [T2Space X] (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) :
    ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun z : X×ℝ => comparisonFamily D q z.2 z.1) :=
  contMDiff_morseSublevelIsotopyFamily hk c q.ε q.r q.δ q.R₀ q.R₁ q.R₂ D hf
    q.R₀_R₁ q.R₀_nonneg q.R₁_R₂ q.R₂_le q.R₂_smooth

theorem isCompact_comparisonFamily_strip [T2Space X] (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f)
    (hc : IsCompact (f ⁻¹' Icc (c-a) (c+a))) :
    IsCompact {z : X×ℝ | |comparisonFamily D q z.2 z.1| ≤ 2*q.τ ∧ z.2∈Icc 0 1} :=
  isCompact_morseSublevelIsotopyFamily_strip hk c q.ε q.r q.δ q.R₀ q.R₁ q.R₂ a D hf q.τ
    q.ε_pos q.R₀_R₁ q.R₀_nonneg q.R₁_R₂ q.R₂_le q.R₂_smooth q.width hc

/-- Native-model regularity is deduced from a genuine isolated critical band.
No condition that the interpolation is regular is taken as an input. -/
theorem comparisonFamily_no_critical [T2Space X] (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f)
    (hu : ∀ x, f x∈Icc (c-a) (c+a) → x=D.p ∨ ¬IsCriticalPointAt I f x)
    (s : ℝ) (hs : s∈Icc 0 1) (x : X)
    (hx : |comparisonFamily D q s x| ≤ 2*q.τ) :
    ¬IsCriticalPointAt I (comparisonFamily D q s) x :=
  no_critical_morseSublevelIsotopyFamily_strip hk c q.ε q.r q.δ q.R₀ q.R₁ q.R₂ a q.τ D
    q.ε_pos q.δ_pos q.δ_lt q.R₀_R₁ q.R₀_nonneg q.big q.transition q.thin
    q.R₁_R₂ q.R₂_le q.R₂_smooth hf q.width hu s hs hx

/-- The deep original lower sublevel is separated from the entire comparison
strip, with unchanged endpoint sign. This supplies the relative fixed-set
premises of the eventual native transport. -/
theorem comparisonFamily_deep {x : X}
    (hx : f x≤c-q.ε-(q.r^2+q.δ)/2) :
    (∀s∈Icc (0:ℝ) 1, 2*q.τ < |comparisonFamily D q s x|) ∧
    (comparisonFamily D q 0 x≤0 ↔ comparisonFamily D q 1 x≤0) := by
  have hη : q.r^2+q.δ ≤ 2*((q.r^2+q.δ)/2) := by linarith
  have hητ : 2*q.τ < (q.r^2+q.δ)/2 := by
    have hthin := q.thin.trans_le (min_le_right (min q.ε (q.r^2/2)) ((q.r^2-q.δ)/2))
    linarith [q.δ_pos]
  exact ⟨morseSublevelIsotopyFamily_strip_of_deep hk c q.ε q.r q.δ q.R₀ q.R₁ q.R₂
      ((q.r^2+q.δ)/2) q.τ D q.ε_pos.le q.δ_pos q.R₁_R₂ q.R₂_le hη hητ q.τ_pos.le hx,
    morseSublevelIsotopyFamily_sign_deep hk c q.ε q.r q.δ q.R₀ q.R₁ q.R₂
      ((q.r^2+q.δ)/2) D q.ε_pos.le q.δ_pos q.R₁_R₂ q.R₂_le hη hx⟩

end Poincare4D.NativeCriticalAttachment
