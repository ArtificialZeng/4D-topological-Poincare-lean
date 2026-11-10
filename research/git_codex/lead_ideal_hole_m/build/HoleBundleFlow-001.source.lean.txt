import HoleBundleGauge
import HolePlanarFlowLaws

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead

abbrev Nonneg := Set.Ici (0 : ℝ)

def bundleFlow (H : ℝ × ℝ → ℝ) (t : Nonneg) (b : Bundle) : Bundle :=
  (planarFlow (t, b.1), (anchorHeight H b + t.val * (b.2.1 - anchorHeight H b), t.val * b.2.2))

theorem continuous_bundleFlow {H : ℝ × ℝ → ℝ} (hH : Continuous H) :
    Continuous (fun q : Nonneg × Bundle => bundleFlow H q.1 q.2) := by
  have hp : Continuous (fun q : Nonneg × Bundle => planarFlow (q.1, q.2.1)) :=
    continuous_planarFlow.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have ht : Continuous (fun q : Nonneg × Bundle => q.1.val) := continuous_subtype_val.comp continuous_fst
  have hA : Continuous (fun q : Nonneg × Bundle => anchorHeight H q.2) := (continuous_anchorHeight hH).comp continuous_snd
  have hh : Continuous (fun q : Nonneg × Bundle => q.2.2.1) := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hn : Continuous (fun q : Nonneg × Bundle => q.2.2.2) := continuous_snd.comp (continuous_snd.comp continuous_snd)
  exact hp.prodMk ((hA.add (ht.mul (hh.sub hA))).prodMk (ht.mul hn))

theorem anchorHeight_bundleFlow (H : ℝ × ℝ → ℝ) (t : Nonneg) (b : Bundle) :
    anchorHeight H (bundleFlow H t b) = anchorHeight H b := by
  exact congrArg H (anchor_planarFlowRaw (t, b.1))

theorem normalScale_bundleFlow (H : ℝ × ℝ → ℝ) (t : Nonneg) (b : Bundle) :
    normalScale (bundleFlow H t b) = normalScale b := by
  unfold normalScale
  rw [show planarAnchor (bundleFlow H t b).1.val = planarAnchor b.1.val from anchor_planarFlowRaw (t, b.1)]

theorem bundleFlow_one (H : ℝ × ℝ → ℝ) (b : Bundle) (ha : planarOutward b.1.val < 9 / 2) :
    bundleFlow H ⟨1, by norm_num⟩ b = b := by
  have hp : planarFlow (⟨1, by norm_num⟩, b.1) = b.1 := Subtype.ext (planarFlowRaw_one b.1 ha)
  apply Prod.ext
  · exact hp
  apply Prod.ext
  · change anchorHeight H b + 1 * (b.2.1 - anchorHeight H b) = b.2.1
    ring
  · change 1 * b.2.2 = b.2.2
    ring

theorem bundleFlow_comp (H : ℝ × ℝ → ℝ) (s t : Nonneg) (b : Bundle) (ht : 0 < t.val)
    (hfirst : t.val * planarOutward b.1.val < 9 / 2)
    (hfinal : (s.val * t.val) * planarOutward b.1.val < 9 / 2) :
    bundleFlow H s (bundleFlow H t b) =
      bundleFlow H ⟨s.val * t.val, by change (0 : ℝ) ≤ s.val * t.val; exact mul_nonneg s.property t.property⟩ b := by
  apply Prod.ext
  · apply Subtype.ext
    exact planarFlow_comp s t b.1 ht hfirst hfinal
  apply Prod.ext
  · change anchorHeight H (bundleFlow H t b) + s.val * ((bundleFlow H t b).2.1 - anchorHeight H (bundleFlow H t b)) =
      anchorHeight H b + (s.val * t.val) * (b.2.1 - anchorHeight H b)
    rw [anchorHeight_bundleFlow]
    change anchorHeight H b + s.val * ((anchorHeight H b + t.val * (b.2.1 - anchorHeight H b)) - anchorHeight H b) = _
    ring
  · change s.val * (t.val * b.2.2) = (s.val * t.val) * b.2.2
    ring

theorem bundleRadius_flow (H : ℝ × ℝ → ℝ) (j : ℝ) (t : Nonneg) (b : Bundle)
    (ha : t.val * planarOutward b.1.val < 9 / 2) :
    bundleRadius H j (bundleFlow H t b) = t.val * bundleRadius H j b := by
  have ht : (0 : ℝ) ≤ t.val := t.property
  have hA : planarOutward (bundleFlow H t b).1.val = t.val * planarOutward b.1.val := by
    exact (outward_planarFlowRaw (t, b.1)).trans (min_eq_left ha.le)
  unfold bundleRadius
  rw [hA, normalScale_bundleFlow, anchorHeight_bundleFlow]
  change max ((t.val * planarOutward b.1.val) / 4)
      (max (|normalScale b * (t.val * b.2.2)| / 4)
        (|anchorHeight H b + t.val * (b.2.1 - anchorHeight H b) - anchorHeight H b| / j)) = _
  rw [show normalScale b * (t.val * b.2.2) = t.val * (normalScale b * b.2.2) by ring,
    show anchorHeight H b + t.val * (b.2.1 - anchorHeight H b) - anchorHeight H b = t.val * (b.2.1 - anchorHeight H b) by ring]
  simp only [abs_mul, abs_of_nonneg ht, mul_div_assoc,
    mul_max_of_nonneg _ _ ht]

theorem cutoff_inactive_of_radius (H : ℝ × ℝ → ℝ) (j : ℝ) (t : Nonneg) (b : Bundle)
    (ht : t.val * bundleRadius H j b < 9 / 8) : t.val * planarOutward b.1.val < 9 / 2 := by
  have ha := outward_le_bundleRadius H j b
  have hm := mul_nonneg t.property (sub_nonneg.mpr ha)
  nlinarith

theorem bundleRadius_flow_of_radius (H : ℝ × ℝ → ℝ) (j : ℝ) (t : Nonneg) (b : Bundle)
    (ht : t.val * bundleRadius H j b < 9 / 8) :
    bundleRadius H j (bundleFlow H t b) = t.val * bundleRadius H j b :=
  bundleRadius_flow H j t b (cutoff_inactive_of_radius H j t b ht)

end Poincare4D.IdealDesign.HoleParam
