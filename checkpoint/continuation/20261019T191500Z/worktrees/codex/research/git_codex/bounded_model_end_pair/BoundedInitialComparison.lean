import BoundedModelRelative
import OriginalCutInitialComparison

noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace Poincare4D.BoundedModelEndPair
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open PositiveConeGauge PositiveConeCompactCollar EndRoundingSameCut CompactLowerNormalExtension
open CommonEndCutProducer

variable {n k : ℕ} (hk : k≤n) (c ε : ℝ) (hε : 0<ε)
variable (C : Config) (D : ℝ) (hD : 0<D)
variable (δ R₀ R₁ : ℝ) (hδ : 0<δ) (hδr : δ<C.r₁^2)
variable (hRR : R₀<R₁) (hR₀ : 0≤R₀) (hbig : 2*(C.r₁^2+2*ε+δ)≤R₀^2)

/-- The existing physical s=0 rounded sublevel is reached from the literal
closed original cap union using the compact lower extension. -/
def boundedModelInitialHomeomorph :
    (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h : Set (MorseModel n × ℝ)) ≃ₜ
      (initialCone hk c ε C.r₁ δ R₀ R₁) :=
  (boundedModelEndPairHomeomorph hk c ε hε C D hD).trans
    ((Homeomorph.setCongr (lower_union_halfEllipsoid hk c ε C.r₁)).trans
      (initialConeHomeomorph hk c ε C.r₁ δ R₀ R₁ hε hδ hδr hRR hR₀ hbig))

theorem boundedModelInitial_apply
    (z : (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h : Set (MorseModel n × ℝ))) :
    (boundedModelInitialHomeomorph hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig z).1 =
      coneRound hk ε C.r₁ δ (boundedModelEndPairHomeomorph hk c ε hε C D hD z).1 := rfl

theorem boundedModelInitial_end_iff
    (z : (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h : Set (MorseModel n × ℝ))) :
    (boundedModelInitialHomeomorph hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig z).1.2=0 ↔
      z.1.2=0 := by
  change (coneRound hk ε C.r₁ δ
    (boundedModelEndPairHomeomorph hk c ε hε C D hD z).1).2=0 ↔ _
  rw [coneRound_boundary_iff hk ε C.r₁ δ hδ hδr,
    boundedModelEndPair_end_iff hk c ε hε C D hD z]

theorem boundedModelInitial_deep_fixed (η : ℝ) (hηD : D≤2*η)
    (hηr : C.r₁^2+δ≤2*η)
    (z : (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h : Set (MorseModel n × ℝ)))
    (ht : 0≤z.1.2) (hz : morseNormalForm hk c z.1.1+z.1.2≤c-ε-η) :
    (boundedModelInitialHomeomorph hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig z).1=z.1 := by
  rw [boundedModelInitial_apply,
    boundedModelEndPair_deep_fixed hk c ε hε C D hD z ht (by linarith)]
  exact coneRound_deep_fixed hk c ε C.r₁ δ hδ η hηr z.1 ht hz

/-- The Config is constructed from the literal original CutData dimensions;
the two extra bounds only choose the localization radius, not a pair map. -/
def originalCutConfig (d : CutData) (hRd : 0<d.R) (r L : ℝ) (hr : 0<r)
    (hs : Real.sqrt ((d.R*d.s)^2+2*(d.e*d.s/2))<L) (hrL : r<L) : Config where
  r₀ := d.R*d.s
  h := d.e*d.s/2
  r₁ := r
  outer := L
  r₀_pos := mul_pos hRd d.s_pos
  h_pos := by have he := d.e_pos; have hs := d.s_pos; positivity
  r₁_pos := hr
  source_lt_outer := hs
  target_lt_outer := hrL

/-- Actual original common-cut parameter source, with all original
parameters/modelHandleMap values retained. No pair homeomorphism is input. -/
def boundedOriginalCutInitialHomeomorph (d : CutData) (hRd : 0<d.R)
    (r L D δ R₀ R₁ : ℝ) (hr : 0<r) (hD : 0<D)
    (hs : Real.sqrt ((d.R*d.s)^2+2*(d.e*d.s/2))<L) (hrL : r<L)
    (hδ : 0<δ) (hδr : δ<r^2) (hRR : R₀<R₁) (hR₀ : 0≤R₀)
    (hbig : 2*(r^2+2*d.δ+δ)≤R₀^2) :
    (lowerCone hk c d.δ ∪ range (fun q : Cell k (n-k) =>
      (modelHandleMap hk d.E d.R (parameters d q).1,d.e*((parameters d q).2:ℝ)/2)) :
      Set (MorseModel n × ℝ)) ≃ₜ (initialCone hk c d.δ r δ R₀ R₁) :=
  (Homeomorph.setCongr (by rw [range_original_parameters hk d hRd]; rfl)).trans
    (boundedModelInitialHomeomorph hk c d.δ d.δ_pos (originalCutConfig d hRd r L hr hs hrL)
      D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig)

end Poincare4D.BoundedModelEndPair
