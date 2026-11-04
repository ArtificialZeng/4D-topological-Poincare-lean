import CocoreAxisCap

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical NNReal
namespace Poincare4D.ActualInitialCocoreAxis
open DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open EndRoundingSameCut PositiveConeGauge PositiveConeCompactCollar BoundedModelEndPair
open ActualBoundedEndPair CommonEndCutProducer ActualCompactCollarScaleContract
open EndLocalRounding NativeCriticalAttachment

/-- The bounded pair uses its actual cap branch and the actual cone rounding;
the lower compact extension is never substituted for the chosen cap map. -/
theorem bounded_initial_axis {n k : ℕ} (hk : k≤n) (c ε : ℝ) (hε : 0<ε)
    (C : Config) (D : ℝ) (hD : 0<D)
    (δ R₀ R₁ : ℝ) (hδ : 0<δ) (hδr : δ<C.r₁^2)
    (hRR : R₀<R₁) (hR₀ : 0≤R₀) (hbig : 2*(C.r₁^2+2*ε+δ)≤R₀^2)
    (z : OriginalCap hk ε C.r₀ C.h) (hn : negPart hk z.val.1=0) (ht : z.val.2=0) :
    (boundedModelInitialHomeomorph hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig
      ⟨z.val,Or.inr z.property⟩).val=
        (recombine hk 0 ((C.r₁/C.r₀) • posPart hk z.val.1),0) := by
  rw [boundedModelInitial_apply,boundedModelEndPair_cell]
  change coneRound hk ε C.r₁ δ (comparisonCell hk ε C.r₀ C.h C.r₁ hε
    C.r₀_pos C.h_pos C.r₁_pos z)=_
  rw [comparisonCell_axis hk ε C.r₀ C.h C.r₁ hε C.r₀_pos C.h_pos C.r₁_pos z hn ht]
  exact coneRound_axis hk ε C.r₁ δ hε C.r₁_pos hδ hδr _

section ModelParameters
variable {n k : ℕ} {hk : k≤n} {center η : ℝ}
  {H X : Type} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}
  {chart : MorseChart n k hk center I f}

def cocoreParameterPoint (hk : k≤n) (d : CutData) (x : StandardHandle k (n-k)) : MorseModel n×ℝ :=
  (modelHandleMap hk d.E d.R (parameters d (x,0)).1,d.e*((parameters d (x,0)).2:ℝ)/2)

/-- Whole original cut-axis computation; the original closed handle parameter
is unchanged, and all chart/depth/rounding data are actual prior outputs. -/
theorem actual_cut_axis (c : ℝ) (d : CutData) (hR : 0<d.R)
    (q : RoundingData chart η) (S : CollarScaleData q.ε q.r q.R₂ (sourceEnergy d))
    (heq : d.δ=q.ε) (x : StandardHandle k (n-k))
    (hx : (x.1:EuclideanSpace ℝ (Fin k))=0) :
    (actualCutHomeomorph hk c d hR q S heq
      ⟨cocoreParameterPoint hk d x,Or.inr ⟨(x,0),rfl⟩⟩).val=
        (recombine hk 0 (q.r • (x.2:EuclideanSpace ℝ (Fin (n-k)))),0) := by
  let C := actualConfig hk d hR q S
  have hw : cocoreParameterPoint hk d x∈rectangularCap hk d.δ C.r₀ C.h := by
    change cocoreParameterPoint hk d x∈rectangularCap hk d.δ (d.R*d.s) (d.e*d.s/2)
    rw [←range_original_parameters hk d hR]
    exact ⟨(x,0),rfl⟩
  let z : OriginalCap hk d.δ C.r₀ C.h := ⟨cocoreParameterPoint hk d x,hw⟩
  have ht : z.val.2=0 := by
    change d.e*((parameters d (x,0)).2:ℝ)/2=0
    rw [(parameters_zero_time_iff d (x,0)).mpr rfl]
    simp
  have hn : negPart hk z.val.1=0 := by
    change negPart hk (modelHandleMap hk d.E d.R (parameters d (x,0)).1)=0
    rw [modelHandleMap_negPart]
    change _ • (factor d (x,0) • (x.1:EuclideanSpace ℝ (Fin k)))=0
    rw [hx,smul_zero,smul_zero]
  have hp : posPart hk z.val.1=(d.R*d.s) • (x.2:EuclideanSpace ℝ (Fin (n-k))) := by
    change posPart hk (modelHandleMap hk d.E d.R (parameters d (x,0)).1)=_
    rw [modelHandleMap_posPart]
    change d.R • (d.s • (x.2:EuclideanSpace ℝ (Fin (n-k))))=_
    rw [smul_smul]
  have hbig : 2*(C.r₁^2+2*d.δ+q.δ)≤q.R₀^2 := by
    simpa only [C,actualConfig,originalCutConfig,heq] using q.big
  have ha := bounded_initial_axis hk c d.δ d.δ_pos C S.depth S.depth_pos
    q.δ q.R₀ q.R₁ q.δ_pos q.δ_lt q.R₀_R₁ q.R₀_nonneg hbig z hn ht
  change (boundedModelInitialHomeomorph hk c d.δ d.δ_pos C S.depth S.depth_pos
    q.δ q.R₀ q.R₁ q.δ_pos q.δ_lt q.R₀_R₁ q.R₀_nonneg hbig ⟨z.val,Or.inr z.property⟩).val=_
  rw [ha,hp]
  change (recombine hk 0 ((q.r/(d.R*d.s)) • ((d.R*d.s) •
    (x.2:EuclideanSpace ℝ (Fin (n-k))))),0)=_
  rw [smul_smul,div_mul_cancel₀ _ (mul_pos hR d.s_pos).ne']
end ModelParameters

end Poincare4D.ActualInitialCocoreAxis
