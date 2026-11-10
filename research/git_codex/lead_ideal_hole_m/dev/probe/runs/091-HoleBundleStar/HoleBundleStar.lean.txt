import HoleBundleRadial
import HoleRadialHeight

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead

def bundlePolar (H : ℝ × ℝ → ℝ) (j : ℝ) (p : BundleBase H j × ℝ) : Bundle :=
  bundleFlow H (nonnegTime (max p.2 0) (le_max_right _ _)) p.1.val

theorem continuous_bundlePolar {H : ℝ × ℝ → ℝ} (hH : Continuous H) (j : ℝ) :
    Continuous (bundlePolar H j) := by
  have ht : Continuous (fun p : BundleBase H j × ℝ => nonnegTime (max p.2 0) (le_max_right _ _)) :=
    (continuous_snd.max continuous_const).subtype_mk _
  exact (continuous_bundleFlow hH).comp (ht.prodMk (continuous_subtype_val.comp continuous_fst))

theorem radius_bundlePolar (H : ℝ × ℝ → ℝ) (j : ℝ) (z : BundleBase H j) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 9/8) : bundleRadius H j (bundlePolar H j (z,r)) = r := by
  change bundleRadius H j (bundleFlow H (nonnegTime (max r 0) _) z.val) = r
  rw [bundleRadius_flow_of_radius H j _ _ (by
    change max r 0 * bundleRadius H j z.val < 9/8
    rw [z.property,mul_one,max_eq_left hr]
    exact hr')]
  change max r 0 * bundleRadius H j z.val = r
  rw [z.property,mul_one,max_eq_left hr]

def bundleRadialSet (H : ℝ × ℝ → ℝ) (j m : ℝ) : Set (BundleBase H j × ℝ) :=
  {p | p.2 ∈ Icc (0 : ℝ) 1 ∧ (p.2 = 0 ∨ bundlePolar H j p ∈ bundleHole (m-j) (m+j))}

theorem compact_bundleRadialSet {H : ℝ × ℝ → ℝ} (hH : Continuous H) {j : ℝ} (hj : 0 < j) (m : ℝ) :
    IsCompact (bundleRadialSet H j m) := by
  let : CompactSpace (BundleBase H j) := isCompact_iff_compactSpace.mp (compact_bundleBase hH hj)
  have hC : IsClosed {p : BundleBase H j × ℝ | p.2 = 0 ∨ bundlePolar H j p ∈ bundleHole (m-j) (m+j)} :=
    (isClosed_eq continuous_snd continuous_const).union
      ((compact_bundleHole _ _).isClosed.preimage (continuous_bundlePolar hH j))
  have hc := (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).inter_right hC
  convert hc using 1
  ext p
  simp [bundleRadialSet]

theorem bundleRadialSet_zero (H : ℝ × ℝ → ℝ) (j m : ℝ) (z : BundleBase H j) :
    (z,0) ∈ bundleRadialSet H j m := ⟨by norm_num,Or.inl rfl⟩

theorem bundleRadialSet_down {H : ℝ × ℝ → ℝ} {j m : ℝ} (hj : 0 < j)
    (hH : ∀ p ∈ truncEdge 2, H p = m) (z : BundleBase H j) (r : ℝ)
    (hr : (z,r) ∈ bundleRadialSet H j m) (s : ℝ) (hs : 0 ≤ s) (hsr : s ≤ r) :
    (z,s) ∈ bundleRadialSet H j m := by
  refine ⟨⟨hs,hsr.trans hr.1.2⟩,?_⟩
  by_cases hs0 : s = 0
  · exact Or.inl hs0
  have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  have hrpos : 0 < r := hspos.trans_le hsr
  have hh : bundlePolar H j (z,r) ∈ bundleHole (m-j) (m+j) := hr.2.resolve_left hrpos.ne'
  let t := nonnegTime (s/r) (div_nonneg hs hrpos.le)
  have ht : t.val ≤ 1 := (div_le_one hrpos).mpr hsr
  have hrad := bundleHole_radial hj hH t ht hh
  have he : bundleFlow H t (bundlePolar H j (z,r)) = bundlePolar H j (z,s) := by
    have htime : timeMul t (nonnegTime r hrpos.le) = nonnegTime s hs := by
      apply Subtype.ext
      change s/r*r = s
      field_simp
    change bundleFlow H t (bundleFlow H (nonnegTime (max r 0) _) z.val) =
      bundleFlow H (nonnegTime (max s 0) _) z.val
    simp only [max_eq_left hrpos.le,max_eq_left hs]
    rw [bundleFlow_comp_radius H j t (nonnegTime r hrpos.le) z.val hrpos
      (by rw [z.property,mul_one]; exact hr.1.2.trans_lt (by norm_num))
      (by change (t.val*r)*bundleRadius H j z.val < 9/8
          rw [z.property,mul_one]
          have hm : t.val*r=s := by change s/r*r=s; field_simp
          rw [hm]
          exact (hsr.trans hr.1.2).trans_lt (by norm_num)),htime]
  exact Or.inr (he ▸ hrad)

def bundleHoleHeight (H : ℝ × ℝ → ℝ) (j m : ℝ) : BundleBase H j → ℝ :=
  radialHeight (bundleRadialSet H j m)

theorem bundleHoleHeight_spec {H : ℝ × ℝ → ℝ} (hH : Continuous H) {j m : ℝ} (hj : 0 < j)
    (hEdge : ∀ p ∈ truncEdge 2, H p = m) :
    UpperSemicontinuous (bundleHoleHeight H j m) ∧
      (∀ z, bundleHoleHeight H j m z ∈ Icc (0 : ℝ) 1) ∧
      (∀ (z : BundleBase H j) (r : ℝ), (z,r) ∈ bundleRadialSet H j m ↔
        0 ≤ r ∧ r ≤ bundleHoleHeight H j m z) := by
  have hc := compact_bundleRadialSet hH hj m
  have hb : ∀ p ∈ bundleRadialSet H j m, p.2 ∈ Icc (0 : ℝ) 1 := fun _ h => h.1
  have hz := bundleRadialSet_zero H j m
  exact ⟨upperSemicontinuous_radialHeight hc hb hz,
    radialHeight_bounds hc hb hz,mem_radialHeight_iff hc hb hz (bundleRadialSet_down hj hEdge)⟩

end Poincare4D.IdealDesign.HoleParam
