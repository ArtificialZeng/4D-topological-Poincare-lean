import BoundedModelSupport

noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace Poincare4D.BoundedModelEndPair
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open PositiveConeGauge PositiveConeCompactCollar EndRoundingSameCut CompactLowerNormalExtension
open EndLocalRounding

variable {n k : ℕ} (hk : k≤n) (c ε : ℝ) (hε : 0<ε)
variable (C : Config) (D : ℝ) (hD : 0<D)

theorem boundedModelEndPair_endRegion_iff (R : ℝ)
    (hB : supportQuadraticBound ε C D≤R^2)
    (z : (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h : Set (MorseModel n × ℝ))) :
    (boundedModelEndPairHomeomorph hk c ε hε C D hD z).1∈endRegion n R ↔
      z.1∈endRegion n R := by
  by_cases hm : (boundedModelEndPairHomeomorph hk c ε hε C D hD z).1=z.1
  · rw [hm]
  · have hs := boundedModelEndPair_moved_size_lt hk c ε hε C D hD z hm
    have hi := boundedModelEndPair_moved_image_size_lt hk c ε hε C D hD z hm
    have ht : 0≤z.1.2 := by rcases z.2 with h|h; exact h.1; exact h.1
    have hti : 0≤(boundedModelEndPairHomeomorph hk c ε hε C D hD z).1.2 := by
      rcases (boundedModelEndPairHomeomorph hk c ε hε C D hD z).2 with h|h
      · exact h.1
      · exact h.1
    exact iff_of_true ⟨hti,hi.le.trans hB⟩ ⟨ht,hs.le.trans hB⟩

/-- Restriction inside the ORIGINAL compact physical quadratic region. The
region preservation follows from the proved two-sided support estimates. -/
def boundedModelPhysicalHomeomorph (R : ℝ) (hB : supportQuadraticBound ε C D≤R^2) :
    {z : (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h : Set (MorseModel n × ℝ)) //
      z.1∈endRegion n R} ≃ₜ
    {z : (lowerCone hk c ε ∪ halfEllipsoid hk ε C.r₁ : Set (MorseModel n × ℝ)) //
      z.1∈endRegion n R} :=
  (boundedModelEndPairHomeomorph hk c ε hε C D hD).subtype fun z =>
    (boundedModelEndPair_endRegion_iff hk c ε hε C D hD R hB z).symm

variable (δ R₀ R₁ : ℝ) (hδ : 0<δ) (hδr : δ<C.r₁^2)
variable (hRR : R₀<R₁) (hR₀ : 0≤R₀) (hbig : 2*(C.r₁^2+2*ε+δ)≤R₀^2)

include hε hbig in
theorem initialQuadraticBound_lt_of_original_margins (R : ℝ)
    (hB : supportQuadraticBound ε C D<R^2) (hR : R₀^2<R^2) :
    initialQuadraticBound ε C D δ<R^2 := by
  apply max_lt_iff.mpr
  refine ⟨hB,?_⟩
  have hb : 2*ε+2*C.r₁^2+2*δ≤R₀^2 := by linarith only [hbig,hε]
  exact hb.trans_lt hR

theorem boundedModelInitial_endRegion_iff (R : ℝ)
    (hB : initialQuadraticBound ε C D δ≤R^2)
    (z : (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h : Set (MorseModel n × ℝ))) :
    (boundedModelInitialHomeomorph hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig z).1∈
        endRegion n R ↔ z.1∈endRegion n R := by
  let e := boundedModelInitialHomeomorph hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig
  by_cases hm : (e z).1=z.1
  · change (e z).1∈_ ↔ _
    rw [hm]
  · have hs := boundedModelInitial_moved_size_lt hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig z hm
    have hi := boundedModelInitial_moved_image_size_lt hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig z hm
    have ht : 0≤z.1.2 := by rcases z.2 with h|h; exact h.1; exact h.1
    have hti : 0≤(e z).1.2 := (e z).2.1
    exact iff_of_true ⟨hti,hi.le.trans hB⟩ ⟨ht,hs.le.trans hB⟩

def boundedInitialPhysicalHomeomorph (R : ℝ) (hB : initialQuadraticBound ε C D δ≤R^2) :
    {z : (lowerCone hk c ε ∪ rectangularCap hk ε C.r₀ C.h : Set (MorseModel n × ℝ)) //
      z.1∈endRegion n R} ≃ₜ
    {z : initialCone hk c ε C.r₁ δ R₀ R₁ // z.1∈endRegion n R} :=
  (boundedModelInitialHomeomorph hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig).subtype
    fun z => (boundedModelInitial_endRegion_iff hk c ε hε C D hD δ R₀ R₁ hδ hδr hRR hR₀ hbig R hB z).symm

end Poincare4D.BoundedModelEndPair
