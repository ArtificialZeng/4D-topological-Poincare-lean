import BoundedPhysicalRestriction
import CompactCollarScales

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualBoundedEndPair
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open NativeCriticalAttachment ProperMorseHandleAttachment CommonEndCutProducer
open PositiveConeCompactCollar CompactLowerNormalExtension EndRoundingSameCut BoundedModelEndPair
open ActualCompactCollarScaleContract

variable {n k : ℕ} (hk : k≤n) (c : ℝ)
variable {center η : ℝ} {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
variable {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}
variable {chart : MorseChart n k hk center I f}
variable (d : CutData) (hR : 0<d.R) (q : RoundingData chart η)
variable (S : CollarScaleData q.ε q.r q.R₂ (sourceEnergy d)) (heq : d.δ=q.ε)

def cutSource : Set (MorseModel n × ℝ) :=
  lowerCone hk c d.δ ∪ range (fun z : Cell k (n-k) =>
    (modelHandleMap hk d.E d.R (parameters d z).1,d.e*((parameters d z).2:ℝ)/2))

include hR in
theorem cutSource_eq_rectangle :
    cutSource hk c d=lowerCone hk c d.δ ∪ rectangularCap hk d.δ (d.R*d.s) (d.e*d.s/2) := by
  rw [cutSource,range_original_parameters hk d hR]

def actualConfig : Config :=
  originalCutConfig d hR q.r S.L q.r_pos (by
    have hp : 0≤(d.R*d.s)^2+2*(d.e*d.s/2) := by
      have he := d.e_pos; have hs := d.s_pos; positivity
    have hσ : (d.R*d.s)^2+2*(d.e*d.s/2)=sourceEnergy d := by
      dsimp [sourceEnergy]; ring
    have hs := S.source_lt
    have hL := S.L_pos
    have hs' : (d.R*d.s)^2+2*(d.e*d.s/2)<S.L^2 := by
      calc (d.R*d.s)^2+2*(d.e*d.s/2) = sourceEnergy d := hσ
           _ < S.L^2 := S.source_lt
    have hsqrt := Real.sq_sqrt hp
    nlinarith [Real.sqrt_nonneg ((d.R*d.s)^2+2*(d.e*d.s/2))]) S.radius_lt

include heq in
theorem actualConfig_support_lt :
    initialQuadraticBound d.δ (actualConfig hk d hR q S) S.depth q.δ<q.R₂^2 := by
  apply initialQuadraticBound_lt_of_original_margins d.δ d.δ_pos (actualConfig hk d hR q S)
    S.depth q.δ q.R₀ (by simpa only [actualConfig,originalCutConfig,heq] using q.big) q.R₂
  · change 2*d.δ+2*S.L^2+S.depth<q.R₂^2
    rw [heq]
    exact S.support_lt
  · have h02 := q.R₀_R₁.trans q.R₁_R₂
    have h2 := q.R₀_nonneg.trans_lt h02
    nlinarith [q.R₀_nonneg]

def actualCutHomeomorph :
    cutSource hk c d ≃ₜ initialCone hk c q.ε q.r q.δ q.R₀ q.R₁ :=
  (Homeomorph.setCongr (cutSource_eq_rectangle hk c d hR)).trans
    ((boundedModelInitialHomeomorph hk c d.δ d.δ_pos (actualConfig hk d hR q S)
      S.depth S.depth_pos q.δ q.R₀ q.R₁ q.δ_pos q.δ_lt q.R₀_R₁ q.R₀_nonneg
        (by simpa only [actualConfig,originalCutConfig,heq] using q.big)).trans (Homeomorph.setCongr (by rw [heq]; rfl)))

theorem actualCutHomeomorph_end_iff (z : cutSource hk c d) :
    (actualCutHomeomorph hk c d hR q S heq z).1.2=0 ↔ z.1.2=0 := by
  change (boundedModelInitialHomeomorph hk c d.δ d.δ_pos (actualConfig hk d hR q S)
    S.depth S.depth_pos q.δ q.R₀ q.R₁ q.δ_pos q.δ_lt q.R₀_R₁ q.R₀_nonneg
      (by simpa only [actualConfig,originalCutConfig,heq] using q.big) ⟨z.1,_⟩).1.2=0 ↔ _
  exact boundedModelInitial_end_iff hk c d.δ d.δ_pos (actualConfig hk d hR q S)
    S.depth S.depth_pos q.δ q.R₀ q.R₁ q.δ_pos q.δ_lt q.R₀_R₁ q.R₀_nonneg _ _

theorem actualCutHomeomorph_deep_fixed (α : ℝ) (hαD : S.depth≤2*α)
    (hαr : q.r^2+q.δ≤2*α) (z : cutSource hk c d)
    (ht : 0≤z.1.2) (hz : morseNormalForm hk c z.1.1+z.1.2≤c-d.δ-α) :
    (actualCutHomeomorph hk c d hR q S heq z).1=z.1 := by
  change (boundedModelInitialHomeomorph hk c d.δ d.δ_pos (actualConfig hk d hR q S)
    S.depth S.depth_pos q.δ q.R₀ q.R₁ q.δ_pos q.δ_lt q.R₀_R₁ q.R₀_nonneg
      (by simpa only [actualConfig,originalCutConfig,heq] using q.big) ⟨z.1,_⟩).1=z.1
  exact boundedModelInitial_deep_fixed hk c d.δ d.δ_pos (actualConfig hk d hR q S)
    S.depth S.depth_pos q.δ q.R₀ q.R₁ q.δ_pos q.δ_lt q.R₀_R₁ q.R₀_nonneg _ α hαD hαr _ ht hz

theorem actualCutHomeomorph_region_iff (z : cutSource hk c d) :
    (actualCutHomeomorph hk c d hR q S heq z).1∈EndLocalRounding.endRegion n q.R₂ ↔
      z.1∈EndLocalRounding.endRegion n q.R₂ := by
  change (boundedModelInitialHomeomorph hk c d.δ d.δ_pos (actualConfig hk d hR q S)
    S.depth S.depth_pos q.δ q.R₀ q.R₁ q.δ_pos q.δ_lt q.R₀_R₁ q.R₀_nonneg
      (by simpa only [actualConfig,originalCutConfig,heq] using q.big) ⟨z.1,_⟩).1∈_ ↔ _
  exact boundedModelInitial_endRegion_iff hk c d.δ d.δ_pos (actualConfig hk d hR q S)
    S.depth S.depth_pos q.δ q.R₀ q.R₁ q.δ_pos q.δ_lt q.R₀_R₁ q.R₀_nonneg _ q.R₂
      (actualConfig_support_lt hk d hR q S heq).le _

/-- No support radius or collar depth is input: they are the actual scalar
output, and their required inequalities have just been proved. -/
def actualCutPhysicalHomeomorph :
    {z : cutSource hk c d // z.1∈EndLocalRounding.endRegion n q.R₂} ≃ₜ
    {z : initialCone hk c q.ε q.r q.δ q.R₀ q.R₁ // z.1∈EndLocalRounding.endRegion n q.R₂} :=
  (actualCutHomeomorph hk c d hR q S heq).subtype fun z =>
    (actualCutHomeomorph_region_iff hk c d hR q S heq z).symm

include hR S heq in
/-- The physical restriction contains the ENTIRE original cut cap. It does
not replace or truncate the originally attached cell. -/
theorem cut_parameter_mem_region (x : Cell k (n-k)) :
    (modelHandleMap hk d.E d.R (parameters d x).1,d.e*((parameters d x).2:ℝ)/2)∈
      EndLocalRounding.endRegion n q.R₂ := by
  let w : MorseModel n×ℝ :=
    (modelHandleMap hk d.E d.R (parameters d x).1,d.e*((parameters d x).2:ℝ)/2)
  have hw : w∈rectangularCap hk d.δ (d.R*d.s) (d.e*d.s/2) := by
    rw [←range_original_parameters hk d hR]
    exact ⟨x,rfl⟩
  have hs := source_cap_size_lt hk d.δ (actualConfig hk d hR q S) S.depth S.depth_pos ⟨w,hw⟩
  have hb := actualConfig_support_lt hk d hR q S heq
  have hm : supportQuadraticBound d.δ (actualConfig hk d hR q S) S.depth≤
      initialQuadraticBound d.δ (actualConfig hk d hR q S) S.depth q.δ := le_max_left _ _
  exact ⟨hw.1,hs.le.trans (hm.trans hb.le)⟩

def cutCellPhysical (x : Cell k (n-k)) :
    {z : cutSource hk c d // z.1∈EndLocalRounding.endRegion n q.R₂} :=
  ⟨⟨_,Or.inr ⟨x,rfl⟩⟩,cut_parameter_mem_region hk d hR q S heq x⟩

/-- The comparison is exactly identity on and beyond the ORIGINAL R₂
physical boundary, which supplies the relative seam needed for chart pasting. -/
theorem actualCutHomeomorph_outer_fixed (z : cutSource hk c d)
    (hz : q.R₂^2≤morseNorm n z.1.1^2+2*z.1.2) :
    (actualCutHomeomorph hk c d hR q S heq z).1=z.1 := by
  by_contra hm
  change (boundedModelInitialHomeomorph hk c d.δ d.δ_pos (actualConfig hk d hR q S)
    S.depth S.depth_pos q.δ q.R₀ q.R₁ q.δ_pos q.δ_lt q.R₀_R₁ q.R₀_nonneg
      (by simpa only [actualConfig,originalCutConfig,heq] using q.big) ⟨z.1,_⟩).1≠z.1 at hm
  have hs := boundedModelInitial_moved_size_lt hk c d.δ d.δ_pos (actualConfig hk d hR q S)
    S.depth S.depth_pos q.δ q.R₀ q.R₁ q.δ_pos q.δ_lt q.R₀_R₁ q.R₀_nonneg _ _ hm
  exact not_lt_of_ge hz (hs.trans (actualConfig_support_lt hk d hR q S heq))

end Poincare4D.ActualBoundedEndPair
