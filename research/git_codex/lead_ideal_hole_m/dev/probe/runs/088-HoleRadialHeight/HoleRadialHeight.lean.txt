import StarLikeChart
import Mathlib.Topology.Order.Compact

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology

variable {Z : Type} [MetricSpace Z]

def radialHeight (E : Set (Z × ℝ)) (z : Z) : ℝ := sSup {t : ℝ | (z,t) ∈ E}

theorem greatest_radialHeight {E : Set (Z × ℝ)} (hE : IsCompact E)
    (hbound : ∀ p ∈ E, p.2 ∈ Icc (0 : ℝ) 1) (hz : ∀ z, (z,0) ∈ E) (z : Z) :
    IsGreatest {t : ℝ | (z,t) ∈ E} (radialHeight E z) := by
  have hc : IsCompact {t : ℝ | (z,t) ∈ E} := isCompact_Icc.of_isClosed_subset
    (hE.isClosed.preimage (continuous_const.prodMk continuous_id)) (fun t ht => hbound (z,t) ht)
  exact hc.isGreatest_sSup ⟨0,hz z⟩

theorem radialHeight_bounds {E : Set (Z × ℝ)} (hE : IsCompact E)
    (hbound : ∀ p ∈ E, p.2 ∈ Icc (0 : ℝ) 1) (hz : ∀ z, (z,0) ∈ E) (z : Z) :
    radialHeight E z ∈ Icc (0 : ℝ) 1 :=
  hbound (z,radialHeight E z) (greatest_radialHeight hE hbound hz z).1

theorem upperSemicontinuous_radialHeight {E : Set (Z × ℝ)} (hE : IsCompact E)
    (hbound : ∀ p ∈ E, p.2 ∈ Icc (0 : ℝ) 1) (hz : ∀ z, (z,0) ∈ E) :
    UpperSemicontinuous (radialHeight E) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro c
  have heq : (radialHeight E ⁻¹' Iio c)ᶜ = Prod.fst '' (E ∩ {p : Z × ℝ | c ≤ p.2}) := by
    ext z
    change (¬ radialHeight E z < c) ↔ _
    rw [not_lt]
    constructor
    · intro hc
      exact ⟨(z,radialHeight E z), ⟨(greatest_radialHeight hE hbound hz z).1,hc⟩,rfl⟩
    · rintro ⟨⟨z',t⟩, ⟨ht,hct⟩, he⟩
      change z' = z at he
      subst z'
      exact hct.trans ((greatest_radialHeight hE hbound hz z).2 ht)
  apply isClosed_compl_iff.mp
  rw [heq]
  exact ((hE.inter_right (isClosed_le continuous_const continuous_snd)).image continuous_fst).isClosed

theorem mem_radialHeight_iff {E : Set (Z × ℝ)} (hE : IsCompact E)
    (hbound : ∀ p ∈ E, p.2 ∈ Icc (0 : ℝ) 1) (hz : ∀ z, (z,0) ∈ E)
    (hdown : ∀ z t, (z,t) ∈ E → ∀ s, 0 ≤ s → s ≤ t → (z,s) ∈ E) (z : Z) (t : ℝ) :
    (z,t) ∈ E ↔ 0 ≤ t ∧ t ≤ radialHeight E z := by
  constructor
  · intro ht
    exact ⟨(hbound (z,t) ht).1, (greatest_radialHeight hE hbound hz z).2 ht⟩
  · rintro ⟨ht,ht'⟩
    exact hdown z _ (greatest_radialHeight hE hbound hz z).1 t ht ht'

end Poincare4D.IdealDesign.HoleParam
