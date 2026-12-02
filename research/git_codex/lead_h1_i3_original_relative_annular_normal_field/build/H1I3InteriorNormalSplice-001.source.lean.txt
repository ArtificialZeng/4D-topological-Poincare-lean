import H1I3InteriorNormalCoordinates

noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Function Topology TopologicalSpace Bundle
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I3RelativeNormal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ) I ∞ c)

private theorem smaller_coefficient_window {A : Set ℝ} (hA : IsOpen A) {x : ℝ} (hx : x ∈ A)
    {a : ℝ → E} (ha : ContinuousOn a A) (hax : a x ≠ 0) :
    ∃ (B : Set ℝ) (ℓ : E →L[ℝ] ℝ), IsOpen B ∧ x ∈ B ∧ B ⊆ A ∧
      ∀ t ∈ B, ℓ (a t) ≠ 0 := by
  obtain ⟨ℓ,_,hℓ⟩ := exists_dual_vector ℝ (a x) (norm_ne_zero_iff.mpr hax)
  let B := A ∩ (ℓ ∘ a) ⁻¹' ({0}ᶜ : Set ℝ)
  refine ⟨B,ℓ,(ℓ.continuous.continuousOn.comp ha (fun _ _ => mem_univ _))
    |>.isOpen_inter_preimage hA isOpen_compl_singleton,?_,inter_subset_left,fun _ h => h.2⟩
  refine ⟨hx,?_⟩
  change ℓ (a x) ≠ 0
  rw [hℓ]
  exact norm_ne_zero_iff.mpr hax

include hc

private theorem interior_chart_window {x : ℝ} (hi : I.IsInteriorPoint (c x))
    {A : Set ℝ} (hA : IsOpen A) (hx : x ∈ A) :
    ∃ (d : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞) (B : Set ℝ), IsOpen B ∧ x ∈ B ∧ B ⊆ A ∧
      MapsTo c B d.source := by
  obtain ⟨d,hd,_,_,_⟩ := DifferentialGeometry.Topology.Manifold.exists_interior_coordinates hi
  exact ⟨d,A ∩ c ⁻¹' d.source,hA.inter (d.open_source.preimage hc.continuous),⟨hx,hd⟩,
    inter_subset_left,fun _ hz => hz.2⟩

theorem goodNormalGerm_of_interior (hDim : 3 ≤ Module.finrank ℝ E) {x : ℝ}
    (hi : I.IsInteriorPoint (c x)) (hInj : Injective (mfderiv 𝓘(ℝ) I c x)) :
    ∃ v, GoodNormalGerm (I := I) c v x := by
  obtain ⟨d,A,hA,hx,_,hmap⟩ := interior_chart_window hc hi isOpen_univ (mem_univ x)
  obtain ⟨hTan,_,_,_,hNonzero⟩ := partial_chart_normal_coordinates d hc hA hmap
  let tangent (t : ℝ) := deriv (d ∘ c) t
  obtain ⟨B,ℓ,hB,hxB,hBA,hℓ⟩ := smaller_coefficient_window hA hx hTan.continuousOn
    (hNonzero x hx hInj)
  have hD : 2 ≤ Module.finrank ℝ (LinearMap.ker ℓ.toLinearMap) := by
    have hℓne : ℓ.toLinearMap ≠ 0 := by
      intro e
      exact hℓ x hxB (congrArg (fun L : E →ₗ[ℝ] ℝ => L (tangent x)) e)
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hℓne
    omega
  have hz : 0 < Module.finrank ℝ (LinearMap.ker ℓ.toLinearMap) :=
    (by decide : 0 < 2).trans_le hD
  have : Nontrivial (LinearMap.ker ℓ.toLinearMap) := Module.nontrivial_of_finrank_pos hz
  obtain ⟨w,hw⟩ := exists_ne (0 : LinearMap.ker ℓ.toLinearMap)
  obtain ⟨_,_,_,hLift,_⟩ := partial_chart_normal_coordinates d hc hB
    (fun _ ht => hmap (hBA ht))
  refine ⟨(fun t => mfderiv 𝓘(ℝ,E) I d.symm (d (c t)) (w:E)),
    B,hB,hxB,hLift (fun _ => (w:E)) contDiffOn_const ?_⟩
  intro t ht h
  apply hw
  exact (normalProjection_split ℓ (hℓ t ht) w).symm.trans
    ((normalProjection_eq_zero_iff ℓ (hℓ t ht) _).mpr h)

theorem splice_goodNormalGerm_of_interior (hDim : 3 ≤ Module.finrank ℝ E) {x : ℝ}
    (hi : I.IsInteriorPoint (c x)) (hInj : Injective (mfderiv 𝓘(ℝ) I c x))
    {f g : ℝ → E} (hf : GoodNormalGerm (I := I) c f x) (hg : GoodNormalGerm (I := I) c g x)
    {d₀ : ℝ} (hd₀ : 0 < d₀) :
    ∃ e > 0, e < d₀ ∧ ∃ h : ℝ → E,
      (∀ t ∈ Icc (x-e) (x+e), GoodNormalGerm (I := I) c h t) ∧
      EqOn h f (Iic (x-e)) ∧ EqOn h g (Ici (x+e)) := by
  obtain ⟨S,hS,hxS,hf⟩ := hf
  obtain ⟨T,hT,hxT,hg⟩ := hg
  obtain ⟨d,A,hA,hx,hAS,hmap⟩ := interior_chart_window hc hi (hS.inter hT) ⟨hxS,hxT⟩
  obtain ⟨hTan,_,_,_,hNonzero⟩ := partial_chart_normal_coordinates d hc hA hmap
  obtain ⟨B,ℓ,hB,hxB,hBA,hℓ⟩ := smaller_coefficient_window hA hx hTan.continuousOn
    (hNonzero x hx hInj)
  obtain ⟨hTanB,hInv,hRead,hLift,_⟩ := partial_chart_normal_coordinates d hc hB
    (fun _ ht => hmap (hBA ht))
  have restrict {v : ℝ → E} {Q : Set ℝ} (hv : SmoothTransverseOn (I := I) c v Q)
      (hBQ : B ⊆ Q) : SmoothTransverseOn (I := I) c v B :=
    ⟨hv.1.mono hBQ,fun _ ht => hv.2 _ (hBQ ht)⟩
  obtain ⟨hf',hfn⟩ := hRead f (restrict hf (fun _ ht => (hAS (hBA ht)).1))
  obtain ⟨hg',hgn⟩ := hRead g (restrict hg (fun _ ht => (hAS (hBA ht)).2))
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds hxB)
  let e := min (r/2) (d₀/2)
  have he : 0 < e := lt_min (half_pos hr) (half_pos hd₀)
  have her : e < r := (min_le_left ..).trans_lt (half_lt_self hr)
  have hed : e < d₀ := (min_le_right ..).trans_lt (half_lt_self hd₀)
  obtain ⟨v,hvs,hvn,hvf,hvg⟩ := splice_transverse_to_variable_line hDim hB hxB ℓ hℓ
    (hTanB.continuousOn.continuousAt (hB.mem_nhds hxB)) hf' hg' hfn hgn (e/2) (half_pos he)
  let u (t : ℝ) : E := mfderiv 𝓘(ℝ,E) I d.symm (d (c t)) (v t)
  have hu : SmoothTransverseOn (I := I) c u B := hLift v hvs hvn
  let h (t : ℝ) : E := if t ≤ x-e then f t else if x+e ≤ t then g t else u t
  refine ⟨e,he,hed,h,?_,?_,?_⟩
  · intro t ht
    have hmem : t ∈ B := by
      apply hrB
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have heq : EqOn h u B := by
      intro y hy
      rcases le_or_gt y (x-e) with hy₁ | hy₁
      · have h₁ : y ≤ x-e/2 := by linarith
        have e' := hvf (show y ∈ Iic (x-e/2) from h₁)
        have e'' := (hInv y hy).1 (f y)
        dsimp only [h,u]
        rw [ite_eq_left hy₁,e']
        exact e''.symm
      rcases le_or_gt (x+e) y with hy₂ | hy₂
      · have h₂ : x+e/2 ≤ y := by linarith
        have e' := hvg (show y ∈ Ici (x+e/2) from h₂)
        have e'' := (hInv y hy).1 (g y)
        calc
          h y = g y := (ite_eq_right hy₁.not_ge).trans (ite_eq_left hy₂)
          _ = u y := e''.symm.trans (congrArg
            (fun w : E => (mfderiv 𝓘(ℝ,E) I d.symm (d (c y))) w) e'.symm)
      · exact ite_eq_right hy₁.not_ge |>.trans (ite_eq_right hy₂.not_ge)
    exact goodNormalGerm_locality c
      (Filter.mem_of_superset (hB.mem_nhds hmem) (fun _ hz => (heq hz).symm)) ⟨B,hB,hmem,hu⟩
  · intro t ht
    exact ite_eq_left (show t ≤ x-e from ht)
  · intro t ht
    have h' : ¬t ≤ x-e := by linarith [show x+e ≤ t from ht]
    exact (ite_eq_right h').trans (ite_eq_left (show x+e ≤ t from ht))

end Poincare4D.H1.Handle.I3RelativeNormal
