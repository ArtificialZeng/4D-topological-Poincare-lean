import ModelEndPairRelative

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.EndRoundingSameCut
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open CommonEndCutProducer

variable {n k : ℕ} (hk : k≤n) (c ε R h r D δ R₀ R₁ : ℝ)
variable (hε : 0<ε) (hR : 0<R) (hh : 0<h) (hr : 0<r)
variable (hδ : 0<δ) (hδr : δ<r^2) (hRR : R₀<R₁) (hR₀ : 0≤R₀)
variable (hbig : 2*(r^2+2*ε+δ)≤R₀^2)

def initialCone : Set (MorseModel n × ℝ) :=
  {z | 0≤z.2 ∧ EndLocalRounding.endFamily hk c ε r δ R₀ R₁ 0 z≤0}

def initialConeHomeomorph : (sharpCone hk ε r) ≃ₜ (initialCone hk c ε r δ R₀ R₁) :=
  (coneRoundingHomeomorph hk ε r δ hδ hδr).subtype fun z =>
    (coneRound_initial_iff hk c ε r δ R₀ R₁ hε.le hδ hδr hRR hR₀ hbig z).symm

/-- Actual s=0 comparison from the literal common-cut rectangular half-cap
union, produced without any assumed desired comparison. The separate support
collar is still needed to localize this raw model homeomorphism in D.χ. -/
def modelInitialHomeomorph :
    (lowerCone hk c ε ∪ rectangularCap hk ε R h : Set (MorseModel n × ℝ)) ≃ₜ
      (initialCone hk c ε r δ R₀ R₁) :=
  (modelEndPairHomeomorph hk c ε R h r D hε hR hh hr).trans
    ((Homeomorph.setCongr (lower_union_halfEllipsoid hk c ε r)).trans
      (initialConeHomeomorph hk c ε r δ R₀ R₁ hε hδ hδr hRR hR₀ hbig))

theorem modelInitial_end_iff
    (z : (lowerCone hk c ε ∪ rectangularCap hk ε R h : Set (MorseModel n × ℝ))) :
    (modelInitialHomeomorph hk c ε R h r D δ R₀ R₁ hε hR hh hr hδ hδr hRR hR₀ hbig z).1.2=0 ↔
      z.1.2=0 := by
  change (coneRound hk ε r δ
    (modelEndPairHomeomorph hk c ε R h r D hε hR hh hr z).1).2=0 ↔ _
  rw [coneRound_boundary_iff hk ε r δ hδ hδr,
    modelEndPair_end_iff hk c ε R h r D hε hR hh hr z]

theorem modelInitial_deep_fixed (hD : 0<D) (η : ℝ) (hηD : D≤2*η)
    (hηr : r^2+δ≤2*η)
    (z : (lowerCone hk c ε ∪ rectangularCap hk ε R h : Set (MorseModel n × ℝ)))
    (ht : 0≤z.1.2) (hz : morseNormalForm hk c z.1.1+z.1.2≤c-ε-η) :
    (modelInitialHomeomorph hk c ε R h r D δ R₀ R₁ hε hR hh hr hδ hδr hRR hR₀ hbig z).1=z.1 := by
  change coneRound hk ε r δ (modelEndPairHomeomorph hk c ε R h r D hε hR hh hr z).1=z.1
  rw [modelEndPair_deep_fixed hk c ε R h r D hε hR hh hr hD z ht (by linarith)]
  exact coneRound_deep_fixed hk c ε r δ hδ η hηr z.1 ht hz

/-- Full original common-cut parameter union, before and after s=0 rounding.
The source uses the exact original `parameters` and `modelHandleMap`, not a
substitute cell. `range_original_parameters` is the proved bridge. -/
def originalCutInitialHomeomorph (d : CutData) (hRd : 0<d.R)
    (r D δ R₀ R₁ : ℝ) (hr : 0<r) (hδ : 0<δ) (hδr : δ<r^2)
    (hRR : R₀<R₁) (hR₀ : 0≤R₀) (hbig : 2*(r^2+2*d.δ+δ)≤R₀^2) :
    (lowerCone hk c d.δ ∪ range (fun q : Cell k (n-k) =>
      (modelHandleMap hk d.E d.R (parameters d q).1,d.e*((parameters d q).2:ℝ)/2)) :
      Set (MorseModel n × ℝ)) ≃ₜ (initialCone hk c d.δ r δ R₀ R₁) :=
  (Homeomorph.setCongr (by rw [range_original_parameters hk d hRd])).trans
    (modelInitialHomeomorph hk c d.δ (d.R*d.s) (d.e*d.s/2) r D δ R₀ R₁
      d.δ_pos (mul_pos hRd d.s_pos) (by have he:=d.e_pos; have hs:=d.s_pos; positivity)
      hr hδ hδr hRR hR₀ hbig)

end Poincare4D.EndRoundingSameCut
