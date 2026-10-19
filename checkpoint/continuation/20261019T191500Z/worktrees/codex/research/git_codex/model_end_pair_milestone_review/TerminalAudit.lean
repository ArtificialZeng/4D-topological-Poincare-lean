import OriginalCutInitialComparison

noncomputable section
set_option autoImplicit false
open Set Topology
open Poincare4D Poincare4D.EndRoundingSameCut Poincare4D.CommonEndCutProducer
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace ModelEndPairMilestoneReview

/-- Fresh explicit type check: the target is unfolded to the existing physical
family, and the source retains original parameter maps and time scaling. -/
example {n k : ℕ} (hk : k ≤ n) (c : ℝ) (d : CutData) (hRd : 0 < d.R)
    (r D δ R₀ R₁ : ℝ) (hr : 0 < r) (hδ : 0 < δ) (hδr : δ < r^2)
    (hRR : R₀ < R₁) (hR₀ : 0 ≤ R₀) (hbig : 2*(r^2+2*d.δ+δ) ≤ R₀^2) :
    ({z : MorseModel n × ℝ | 0 ≤ z.2 ∧
        morseNormalForm hk c z.1 + z.2 ≤ c-d.δ} ∪
      range (fun q : Cell k (n-k) =>
        (modelHandleMap hk d.E d.R (parameters d q).1,
          d.e * ((parameters d q).2 : ℝ) / 2)) : Set (MorseModel n × ℝ)) ≃ₜ
      ({z : MorseModel n × ℝ | 0 ≤ z.2 ∧
        EndLocalRounding.endFamily hk c d.δ r δ R₀ R₁ 0 z ≤ 0}) :=
  originalCutInitialHomeomorph hk c d hRd r D δ R₀ R₁ hr hδ hδr hRR hR₀ hbig

def sampleCut : CutData where
  E := 4
  R := 1
  e := 1
  δ := 1
  s := 1
  E_pos := by norm_num
  δ_pos := by norm_num
  δ_small := by norm_num
  s_pos := by norm_num
  s_le := by norm_num
  e_pos := by norm_num
  time_bound := by norm_num

/-- The two extreme four-dimensional indices require no nonempty sphere
premise. Cut one and smoothing width one half are deliberately distinct. -/
def zeroIndexExample :=
  originalCutInitialHomeomorph (by decide : 0 ≤ 4) 0 sampleCut
    (by norm_num [sampleCut]) 2 1 (1/2) 4 5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [sampleCut])

def topIndexExample :=
  originalCutInitialHomeomorph (by decide : 4 ≤ 4) 0 sampleCut
    (by norm_num [sampleCut]) 2 1 (1/2) 4 5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [sampleCut])

end ModelEndPairMilestoneReview

#check @originalCutInitialHomeomorph
#check @modelInitial_end_iff
#check @modelInitial_deep_fixed
#check @original_attaching_comparison
#check @boundary_representation
#check @DifferentialGeometry.Topology.adjunctionHomeomorphUnionImage
#check @DifferentialGeometry.Topology.adjunctionHomeoOfLowerEquiv

#print axioms originalCutInitialHomeomorph
#print axioms modelInitial_end_iff
#print axioms modelInitial_deep_fixed
#print axioms original_attaching_comparison
#print axioms ModelEndPairMilestoneReview.zeroIndexExample
#print axioms ModelEndPairMilestoneReview.topIndexExample
