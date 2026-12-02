import H1I3NormalInterpolation

noncomputable section
open Set Filter Function Topology
namespace Poincare4D.H1.Handle.I3RelativeNormal

/-- Extend local good section germs along an interval, keeping the two given
ends. The local splice must preserve the full representatives at both ends. -/
theorem relative_interval_section {V : Type*} (Good : (ℝ → V) → ℝ → Prop)
    (locality : ∀ {f g : ℝ → V} {x : ℝ}, f =ᶠ[𝓝 x] g → Good f x → Good g x)
    {l a b r : ℝ} (hla : l < a) (hab : a < b) (hbr : b < r)
    (available : ∀ x ∈ Ioo a b, ∃ f, Good f x)
    (splice : ∀ x ∈ Ioo a b, ∀ f g, Good f x → Good g x →
      ∀ d > 0, ∃ e > 0, e < d ∧ ∃ h,
        (∀ t ∈ Icc (x-e) (x+e), Good h t) ∧
        EqOn h f (Iic (x-e)) ∧ EqOn h g (Ici (x+e)))
    (goodOpen : ∀ f, IsOpen {x | Good f x})
    (left right : ℝ → V)
    (leftGood : ∃ c ∈ Ioo a b, ∀ x ∈ Ioo l c, Good left x)
    (rightGood : ∃ c ∈ Ioo a b, ∀ x ∈ Ioo c r, Good right x) :
    ∃ h : ℝ → V, (∀ x ∈ Ioo l r, Good h x) ∧ EqOn h left (Iic a) ∧ EqOn h right (Ici b) := by
  obtain ⟨c₁,hc₁,hleft⟩ := leftGood
  obtain ⟨c₂,hc₂,hright⟩ := rightGood
  have join {u v y : ℝ} (hy : y ∈ Ioo a b) (hyu : y < u) (hyv : y < v)
      {w : ℝ} (hwy : w < y)
      {f g : ℝ → V} (hf : ∀ t ∈ Ioo l u, Good f t)
      (hg : ∀ t ∈ Ioo w v, Good g t) (hLeft : EqOn f left (Iic a)) :
      ∀ B > y, ∃ h, (∀ t ∈ Ioo l v, Good h t) ∧ EqOn h left (Iic a) ∧ EqOn h g (Ici B) := by
    intro B hB
    let d := min (y-a) (min (B-y) (y-w))
    have hd : 0 < d := lt_min (sub_pos.mpr hy.1) (lt_min (sub_pos.mpr hB) (sub_pos.mpr hwy))
    obtain ⟨e,_,hed,h,hh,hf',hg'⟩ := splice y hy f g (hf _ ⟨hla.trans hy.1,hyu⟩)
      (hg _ ⟨hwy,hyv⟩) d hd
    have ha : a < y-e := by
      have := hed.trans_le (min_le_left (y-a) (min (B-y) (y-w)))
      linarith
    have hb : y+e < B := by
      have := hed.trans_le ((min_le_right (y-a) (min (B-y) (y-w))).trans
        (min_le_left (B-y) (y-w)))
      linarith
    have hw : w < y+e := by
      have := hed.trans_le ((min_le_right (y-a) (min (B-y) (y-w))).trans
        (min_le_right (B-y) (y-w)))
      linarith
    refine ⟨h,?_,fun t ht => (hf' (ht.trans ha.le)).trans (hLeft ht),fun t ht => hg' (hb.le.trans ht)⟩
    intro t ht
    by_cases ht₁ : t < y-e
    · have hhf : f =ᶠ[𝓝 t] h := by
        filter_upwards [Iio_mem_nhds ht₁] with z hz
        exact (hf' (show z ∈ Iic (y-e) from (show z < y-e from hz).le)).symm
      exact locality hhf (hf t ⟨ht.1,by linarith⟩)
    by_cases ht₂ : y+e < t
    · have hhg : g =ᶠ[𝓝 t] h := by
        filter_upwards [Ioi_mem_nhds ht₂] with z hz
        exact (hg' (show z ∈ Ici (y+e) from (show y+e < z from hz).le)).symm
      exact locality hhg (hg t ⟨hw.trans ht₂,ht.2⟩)
    exact hh t ⟨le_of_not_gt ht₁,le_of_not_gt ht₂⟩
  let S := {x : ℝ | x ∈ Icc a b ∧
    ∃ f : ℝ → V, (∀ t ∈ Ioo l x, Good f t) ∧ EqOn f left (Iic a)}
  have hS : BddAbove S := ⟨b,fun _ ht => ht.1.2⟩
  have hcS : c₁ ∈ S := ⟨⟨hc₁.1.le,hc₁.2.le⟩,left,hleft,fun _ _ => rfl⟩
  have hne : S.Nonempty := ⟨c₁,hcS⟩
  let c := sSup S
  have hac : a < c := hc₁.1.trans_le (le_csSup hS hcS)
  have hcb : c ≤ b := csSup_le hne (fun _ hx => hx.1.2)
  have hEq : c = b := by
    by_contra hneq
    have hlt := lt_of_le_of_ne hcb hneq
    obtain ⟨g,hg⟩ := available c ⟨hac,hlt⟩
    obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp ((goodOpen g).mem_nhds hg)
    let w := max a (c-ε)
    have hwc : w < c := max_lt hac (by linarith)
    obtain ⟨u,hu,hu'⟩ := exists_lt_of_lt_csSup hne hwc
    have huc : u ≤ c := le_csSup hS hu
    have huw : w < u := hu'
    let y := (w+u)/2
    let v := min b (c+ε/2)
    have hyv : y < v := lt_min (by dsimp [y]; linarith) (by dsimp [y]; linarith)
    have hhy : y ∈ Ioo a b :=
      ⟨(le_max_left a (c-ε)).trans_lt (by dsimp [y]; linarith),hyv.trans_le (min_le_left ..)⟩
    have hg' : ∀ t ∈ Ioo w v, Good g t := by
      intro t ht
      apply hB
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by have hh := (le_max_right a (c-ε)).trans_lt ht.1; linarith,
        by have hh := ht.2.trans_le (min_le_right b (c+ε/2)); linarith⟩
    obtain ⟨f,hf,hleft'⟩ := hu.2
    obtain ⟨h,hh,hfix,_⟩ := join hhy (show y < u by dsimp [y]; linarith) hyv
      (show w < y by dsimp [y]; linarith) hf hg' hleft' v hyv
    have hv : v ∈ S := ⟨⟨hhy.1.le.trans hyv.le,min_le_left ..⟩,h,hh,hfix⟩
    have hl : c < v := lt_min hlt (by linarith)
    exact hl.not_ge (le_csSup hS hv)
  have hc₂c : c₂ < c := hEq ▸ hc₂.2
  obtain ⟨u,hu,hu'⟩ := exists_lt_of_lt_csSup hne hc₂c
  let y := (c₂+u)/2
  have hhy : y ∈ Ioo a b :=
    ⟨hc₂.1.trans (show c₂ < y by dsimp [y]; linarith),
      (show y < u by dsimp [y]; linarith).trans_le hu.1.2⟩
  obtain ⟨f,hf,hleft'⟩ := hu.2
  exact join hhy (show y < u by dsimp [y]; linarith) (hhy.2.trans hbr)
    (show c₂ < y by dsimp [y]; linarith) hf hright hleft' b hhy.2

end Poincare4D.H1.Handle.I3RelativeNormal
