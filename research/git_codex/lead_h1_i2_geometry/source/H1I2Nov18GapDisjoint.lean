import H1I2Nov18Transverse

noncomputable section
open Set Filter Function Topology
namespace Poincare4D.H1.Handle.H1I2

/-- If adjoining exterior gaps shared a hit, the scalar level would have a
local maximum there. Transversality excludes this. -/
theorem disjoint_closed_frontier_gaps {K : Set ℝ} (f : ℝ → ℝ) (c : ℝ)
    (a b d e : K) (h0 : FrontierGap K a b) (h1 : FrontierGap K d e)
    (hne : (a,b) ≠ (d,e))
    (hlevel : ∀ x : K, f x.val ≥ c) (hb : f b.val = c) (he : f e.val = c)
    (hout : ∀ x ∈ Ioo a.val b.val, f x < c)
    (hout' : ∀ x ∈ Ioo d.val e.val, f x < c)
    (hreg : ∀ x : K, f x.val = c → deriv f x.val ≠ 0) :
    Disjoint (Icc a.val b.val) (Icc d.val e.val) := by
  have noTouch (u v y z : ℝ) (huv : u < v) (hyz : y < z) (hvy : v = y)
      (hv : c ≤ f v) (hreg' : f v = c → deriv f v ≠ 0)
      (hleft : ∀ x ∈ Ioo u v, f x < c) (hright : ∀ x ∈ Ioo y z, f x < c)
      (hfv : f v = c) : False := by
    have hm : IsLocalMax f v := by
      filter_upwards [Ioo_mem_nhds huv (hvy.symm ▸ hyz)] with x hx
      rcases lt_trichotomy x v with hlt | he | hgt
      · exact (hleft x ⟨hx.1,hlt⟩).le.trans hv
      · exact he ▸ le_rfl
      · exact (hright x ⟨hvy ▸ hgt,hx.2⟩).le.trans hv
    exact hreg' hfv hm.deriv_eq_zero
  have strict (u v y z : K) (h : FrontierGap K u v) (h' : FrontierGap K y z)
      (hord : u.val < y.val) (hL : ∀ x ∈ Ioo u.val v.val, f x < c)
      (hR : ∀ x ∈ Ioo y.val z.val, f x < c)
      (hboundary : f v.val = c) : v.val < y.val := by
    have hle : v.val ≤ y.val := le_of_not_gt (fun hlt =>
      Set.disjoint_left.mp h.2 ⟨hord,hlt⟩ y.property)
    exact hle.lt_of_ne (fun he => noTouch _ _ _ _ h.1 h'.1 he (hlevel v)
      (hreg v) hL hR hboundary)
  by_cases heq : a.val = d.val
  · have had : a = d := Subtype.ext heq
    subst d
    have hbe : b.val = e.val := by
      apply le_antisymm
      · apply le_of_not_gt
        intro h
        exact Set.disjoint_left.mp h0.2 ⟨h1.1,h⟩ e.property
      · apply le_of_not_gt
        intro h
        exact Set.disjoint_left.mp h1.2 ⟨h0.1,h⟩ b.property
    exact False.elim (hne (Prod.ext rfl (Subtype.ext hbe)))
  · rcases lt_or_gt_of_ne heq with had | hda
    · have hlt := strict a b d e h0 h1 had hout hout' hb
      exact Set.disjoint_left.mpr fun _ h h' => (not_le_of_gt hlt) (h'.1.trans h.2)
    · have hlt := strict d e a b h1 h0 hda hout' hout he
      exact Set.disjoint_left.mpr fun _ h h' => (not_le_of_gt hlt) (h.1.trans h'.2)
end Poincare4D.H1.Handle.H1I2
