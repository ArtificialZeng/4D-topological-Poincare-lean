import R11FPointwiseExitR3

noncomputable section

namespace Poincare4D.R11F.R3

open Set Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5PortBridge H3 H45 H456

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {R : OriginalRealization U}
  {O : H1.H1Output R} {B : BlueprintR21 O} (F : FlowExportR3 B)
  {w : W U} {sgn d k : ℝ}

/-- An allowed regular hit on the cut extends just within the germ of the
same flow. This is only used to make the hit stable in the starting point. -/
private theorem extend_hit
    (hdir : 0 < sgn*d) (dom : ∀ u : unitInterval, (u.val*d,w) ∈ F.flow.domain)
    (hcont : ContinuousOn (fun t => F.flow.height (F.flow.map t w))
      {t : ℝ | (t,w) ∈ F.flow.domain})
    (hstart : sgn * (F.flow.height (F.flow.map 0 w) - k) < 0)
    (hhit : F.flow.height (F.flow.map d w) = k) :
    ∃ e : ℝ, 0 < sgn*e ∧ (∀ u : unitInterval, (u.val*e,w) ∈ F.flow.domain) ∧
      0 < sgn * (F.flow.height (F.flow.map e w) - k) := by
  have hd : (d,w) ∈ F.flow.domain := by simpa using dom 1
  have hreg : w ∉ criticalSet B := by
    intro hc
    rw [F.critical_fixed _ hc _ hd] at hhit
    rw [F.critical_fixed _ hc 0 (F.domain_zero w),hhit,sub_self,mul_zero] at hstart
    exact (lt_irrefl _) hstart
  let L : OriginalSegmentBracket F (fun _ : Sphere2 => w) sgn Set.univ Set.univ :=
    { duration := ContinuousMap.const _ d
      direction := fun _ => hdir
      segment := fun t _ => dom t
      startRegular := fun _ => hreg
      levelHeight := k
      heightContinuous := hcont.comp_continuous ((continuous_subtype_val.comp continuous_fst).mul
        continuous_const) (fun p => dom p.1)
      zero_read := fun _ _ _ => mem_univ _
      ends := fun _ h => (h (mem_univ _)).elim }
  let q := F.flow.map d w
  have hrq : q ∉ criticalSet B := by
    have h := L.regular (1 : unitInterval)
    change ∀ _ : Sphere2, F.flow.map ((1 : unitInterval).val * d) w ∉ criticalSet B at h
    simpa [q] using h Classical.ofNonempty
  let τ := fun scale : ℝ => F.flow.map (scale*d) w
  have hτ : τ 1 = q := by simp [τ,q]
  have hmap : Continuous (fun scale : ℝ => (scale*d,w)) :=
    (continuous_id.mul continuous_const).prodMk continuous_const
  let D := (fun scale : ℝ => (scale*d,w)) ⁻¹' F.flow.domain
  have hD_one : (1 : ℝ) ∈ D := by
    change ((1 : ℝ)*d,w) ∈ F.flow.domain
    simpa only [one_mul] using hd
  have hD : D ∈ 𝓝 (1 : ℝ) := (F.flow.domain_open.preimage hmap).mem_nhds hD_one
  have hcOn : ContinuousOn τ D := F.flow.continuous.comp hmap.continuousOn (fun _ h => h)
  have hcτ : ContinuousAt τ 1 := (hcOn 1 hD_one).continuousAt hD
  have hfor : {scale : ℝ | (scale*d-d,q) ∈ F.flow.domain} ∈ 𝓝 1 :=
    (((continuous_id.mul continuous_const).sub continuous_const).prodMk continuous_const).continuousAt.tendsto
      (F.flow.domain_open.mem_nhds (by simpa using F.domain_zero q))
  have hback : {scale : ℝ | (d-scale*d,τ scale) ∈ F.flow.domain} ∈ 𝓝 1 :=
    ((continuous_const.sub (continuous_id.mul continuous_const)).continuousAt.prodMk hcτ).tendsto
      (F.flow.domain_open.mem_nhds (by simpa [hτ] using F.domain_zero q))
  obtain ⟨δ,hδ,hsmall⟩ := Metric.mem_nhds_iff.mp (inter_mem hD (inter_mem hfor hback))
  let scale : ℝ := 1+δ/2
  have hscale : 1 < scale := by dsimp [scale]; linarith
  have hscaleD : scale ∈ ball (1 : ℝ) δ := by
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hscale.le)]
    dsimp [scale]
    linarith
  let e := scale*d
  have he : 0 < sgn*e := by
    change 0 < sgn*(scale*d)
    rw [mul_left_comm]
    exact mul_pos (by linarith) hdir
  have hsegment (t : unitInterval) : (t.val*e,w) ∈ F.flow.domain := by
    let v := t.val*scale
    have hv0 : 0 ≤ v := mul_nonneg t.property.1 (by linarith)
    have hvscale : v ≤ scale := mul_le_of_le_one_left (by linarith) t.property.2
    change (t.val*(scale*d),w) ∈ _
    rw [← mul_assoc]
    change (v*d,w) ∈ _
    by_cases hv : v ≤ 1
    · exact dom ⟨v,hv0,hv⟩
    · apply (hsmall (show v ∈ ball (1 : ℝ) δ from ?_)).1
      rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hv))]
      dsimp [scale] at hvscale
      linarith
  obtain ⟨hed,hab,hba⟩ := hsmall hscaleD
  have heD : (e,w) ∈ F.flow.domain := hed
  refine ⟨e,he,hsegment,?_⟩
  change 0 < sgn * (F.flow.height (τ scale) - k)
  have hqk : F.flow.height q = k := hhit
  rw [← hqk]
  rcases mul_pos_iff.mp hdir with ⟨hs,hpos⟩ | ⟨hs,hneg⟩
  · have hde : d < e := by
      change d < scale*d
      exact lt_mul_of_one_lt_left hpos hscale
    have eq := F.flow.add (e-d) d w hd hab (by rw [sub_add_cancel]; exact heD)
    rw [sub_add_cancel] at eq
    change τ scale = F.flow.map (e-d) q at eq
    rw [eq]
    exact mul_pos hs (sub_pos.mpr (F.strict _ _ hab (sub_pos.mpr hde) hrq))
  · have hed' : e < d := by
      change scale*d < d
      simpa using mul_lt_mul_of_neg_right hscale hneg
    have eq := F.flow.add (d-e) e w heD hba (by rw [sub_add_cancel]; exact hd)
    rw [sub_add_cancel] at eq
    change q = F.flow.map (d-e) (τ scale) at eq
    have hr' : τ scale ∉ criticalSet B := by
      intro h
      have heq : q = τ scale := eq.trans (F.critical_fixed _ h (d-e) hba)
      exact hrq (heq.symm ▸ h)
    have h := F.strict _ _ hba (sub_pos.mpr hed') hr'
    rw [← eq] at h
    exact mul_pos_of_neg_of_neg hs (sub_neg.mpr h)

/-- A finite allowed hit at the common section is enough. The clock
compiler uses a short extension of the flow near that regular hit, while
the belt uses exactly the first hit. -/
theorem pointwiseExit_of_finiteLevelHit {src : Sphere2 → W U} {level : Set (W U)} {k : ℝ}
    (hheight : ContinuousOn (fun p : ℝ × Sphere2 => F.flow.height (F.flow.map p.1 (src p.2)))
      (originalLiftDomain F src))
    (hfirst : ∀ x, sgn * (F.flow.height (F.flow.map 0 (src x)) - k) < 0)
    (hread : ∀ t x, (t,src x) ∈ F.flow.domain →
      sgn * (F.flow.height (F.flow.map t (src x)) - k) = 0 → F.flow.map t (src x) ∈ level)
    (hhit : ∀ x, ∃ d : ℝ, 0 < sgn*d ∧ (∀ u : unitInterval, (u.val*d,src x) ∈ F.flow.domain) ∧
      F.flow.height (F.flow.map d (src x)) = k) :
    Nonempty (PointwiseExitBracket F src sgn level) := by
  refine ⟨⟨k,hheight,hfirst,hread,?_⟩⟩
  intro x
  obtain ⟨d,hdir,hdom,hend⟩ := hhit x
  have hc : ContinuousOn (fun t => F.flow.height (F.flow.map t (src x)))
      {t : ℝ | (t,src x) ∈ F.flow.domain} :=
    hheight.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ht)
  exact extend_hit F hdir hdom hc (hfirst x) hend

end Poincare4D.R11F.R3
