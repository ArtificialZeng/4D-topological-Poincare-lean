import ARCTurn
noncomputable section
open Set Function Metric Filter
open scoped Topology ContDiff
set_option linter.unusedSectionVars false
namespace ARC
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [Nontrivial E] [FiniteDimensional ℝ E]

private theorem trans_derivative {O : Set E} {p : E} (f g : AmbientMove O p) (q w : E) :
    fderiv ℝ (f.trans g).homeo q w =
      fderiv ℝ g.homeo (f.homeo q) (fderiv ℝ f.homeo q w) := by
  have hd := ((g.smooth.differentiable (by simp)) (f.homeo q)).hasFDerivAt.comp q
    ((f.smooth.differentiable (by simp)) q).hasFDerivAt
  change fderiv ℝ (g.homeo ∘ f.homeo) q w = _
  rw [hd.fderiv]
  rfl

private theorem inverse_derivative {O : Set E} {p : E} (f : AmbientMove O p)
    (q w : E) (hf : f.homeo q = q) :
    fderiv ℝ f.homeo.symm q (fderiv ℝ f.homeo q w) = w := by
  have hd := ((f.smooth_symm.differentiable (by simp)) (f.homeo q)).hasFDerivAt.comp q
    ((f.smooth.differentiable (by simp)) q).hasFDerivAt
  have hi : HasFDerivAt (f.homeo.symm ∘ f.homeo) (ContinuousLinearMap.id ℝ E) q := by
    convert hasFDerivAt_id q using 1
    funext z
    exact f.homeo.symm_apply_apply z
  have heq := hd.unique hi
  have hh := congrArg (fun L : E →L[ℝ] E => L w) heq
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hf] using hh

/-- The derivative orbit of w at the fixed terminal point q. -/
def tangentReachable (O : Set E) (p q w : E) : Set E :=
  {v | ∃ f : AmbientMove O p, f.homeo q = q ∧ fderiv ℝ f.homeo q w = v}

/-- Dimension at least two makes the nonzero tangent space connected. Local
small tangent changes therefore reach any prescribed nonzero terminal velocity. -/
theorem terminal_tangent_move (hdim : 2 ≤ Module.finrank ℝ E)
    {O : Set E} (hO : IsOpen O) (p q w v : E) (hq : q ∈ O)
    (hqp : q ≠ p) (hw : w ≠ 0) (hv : v ≠ 0) :
    ∃ f : AmbientMove O p, f.homeo q = q ∧ fderiv ℝ f.homeo q w = v := by
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ E by omega)
  have hlocal : ∀ x ∈ ({0}ᶜ : Set E), ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ ball x δ,
      y ∈ ({0}ᶜ : Set E) →
      (x ∈ tangentReachable O p q w ↔ y ∈ tangentReachable O p q w) := by
    intro x hx
    obtain ⟨δ, hδ, hmove⟩ := local_tangent_move hO p q x hq hqp hx
    refine ⟨δ, hδ, ?_⟩
    intro y hy _
    obtain ⟨f, hfq, hfd⟩ := hmove y hy
    constructor
    · rintro ⟨g, hgq, hgd⟩
      refine ⟨g.trans f, ?_, ?_⟩
      · change f.homeo (g.homeo q) = q
        rw [hgq, hfq]
      · rw [trans_derivative, hgq, hgd, hfd]
    · rintro ⟨g, hgq, hgd⟩
      refine ⟨g.trans f.symm, ?_, ?_⟩
      · change f.homeo.symm (g.homeo q) = q
        rw [hgq]
        apply f.homeo.injective
        rw [f.homeo.apply_symm_apply, hfq]
      · rw [trans_derivative, hgq, hgd]
        change fderiv ℝ f.homeo.symm q y = x
        rw [← hfd]
        exact inverse_derivative f q x hfq
  have hseed : w ∈ tangentReachable O p q w := by
    refine ⟨AmbientMove.refl O p, rfl, ?_⟩
    change fderiv ℝ id q w = w
    simp
  exact propagate (isConnected_compl_singleton_of_one_lt_rank hrank (0 : E)).isPreconnected
    hlocal hw hseed hv

/-- The frozen Euclidean target holds. The terminal velocity is in fact exactly v,
so the allowed positive terminal scalar d is chosen to be one. -/
theorem embeddedArcTarget_holds : embeddedArcTarget E := by
  intro hdim O hO p q hpq hjoin u v a ha hstart hend hu hv
  obtain ⟨γ, b, c, hb, hb1, hc, hγ, hγ0, hγ1, hinj, himm, himage, hgerm⟩ :=
    embedded_arc_start hdim hO p q u hu hpq hjoin
  obtain ⟨f, hfq, hfd⟩ := terminal_tangent_move hdim hO p q (deriv γ 1) v
    hjoin.target_mem hpq.symm (himm 1 ⟨zero_le_one, le_rfl⟩) hv
  have hcompd : ∀ t, HasDerivAt (f.homeo ∘ γ)
      (fderiv ℝ f.homeo (γ t) (deriv γ t)) t := by
    intro t
    exact ((f.smooth.differentiable (by simp)) (γ t)).hasFDerivAt.comp_hasDerivAt t
      ((hγ.differentiable (by simp)) t).hasDerivAt
  obtain ⟨ε, hε, hfix⟩ := f.germ
  have hnhds : γ ⁻¹' ball p ε ∈ 𝓝 (0 : ℝ) := by
    apply hγ.continuous.continuousAt.preimage_mem_nhds
    rw [hγ0]
    exact ball_mem_nhds p hε
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨f.homeo ∘ γ, min b (η / 2), c, 1, lt_min hb (half_pos hη),
    (min_le_left _ _).trans hb1, hc, zero_lt_one, f.smooth.comp hγ,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change f.homeo (γ 0) = p
    rw [hγ0, f.fixes]
  · change f.homeo (γ 1) = q
    rw [hγ1, hfq]
  · exact f.homeo.injective.injOn.comp hinj (mapsTo_univ _ _)
  · intro t ht hz
    rw [(hcompd t).deriv] at hz
    have hlin := homeomorph_fderiv_injective f.homeo f.smooth f.smooth_symm (γ t)
    exact himm t ht (hlin (hz.trans (map_zero _).symm))
  · rintro _ ⟨t, ht, rfl⟩
    exact f.mapsTo (himage ⟨t, ht, rfl⟩)
  · intro t ht
    change f.homeo (γ t) = p + (c * t) • u
    rw [hfix (γ t) (hηsub (show t ∈ ball (0 : ℝ) η from ?_))]
    · exact hgerm t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    · change dist t 0 < η
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt ((min_le_right b (η / 2)).trans_lt (half_lt_self hη))
  · rw [(hcompd 1).deriv, hγ1, hfd, one_smul]
end ARC
