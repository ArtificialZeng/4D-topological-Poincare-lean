import A3RChartChamfer
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open DifferentialGeometry.Topology

/-- Full rank is open in the actual manifold charts, including
near the half-space boundary. -/
theorem chamfer_rank_open {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ,F) ∞ f) :
    IsOpen {x | Surjective (mfderiv I 𝓘(ℝ,F) f x)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let A : M → E →L[ℝ] F :=
    inTangentCoordinates I 𝓘(ℝ,F) id f (mfderiv I 𝓘(ℝ,F) f) x
  have hA : ContinuousAt A x :=
    ((hf x).mfderiv_const (by simp : (0 : ℕ∞ω) + 1 ≤ ∞)).continuousAt
  have hA₀ : A x = mfderiv I 𝓘(ℝ,F) f x := by
    dsimp only [A]
    erw [inTangentCoordinates_eq_mfderiv_comp_abuse (f := id)
      (g := f) (x₀ := x) (x := x) (mem_chart_source H x) (mem_chart_source F (f x))]
    simp only [mfderiv_extChartAt_self, mfderivWithin_range_extChartAt_symm]
    ext v
    rfl
  have hAsurj : Surjective (A x) := hA₀.symm ▸ hx
  let hsplit := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hAsurj
  let R := hsplit.rightInverse
  have hAR : (A x).comp R = ContinuousLinearMap.id ℝ F := by
    ext v
    exact hsplit.rightInverse_rightInverse v
  have hnear : ∀ᶠ y in 𝓝 x, ((A y).comp R).IsInvertible := by
    change (fun y => (A y).comp R) ⁻¹' {L : F →L[ℝ] F | L.IsInvertible} ∈ 𝓝 x
    apply (hA.clm_comp (continuousAt_const (y := R))).preimage_mem_nhds
    apply ContinuousLinearEquiv.isOpen.mem_nhds
    rw [hAR]
    exact ⟨ContinuousLinearEquiv.refl ℝ F,rfl⟩
  have hsource : ∀ᶠ y in 𝓝 x, y ∈ (chartAt H x).source :=
    (chartAt H x).open_source.mem_nhds (mem_chart_source H x)
  have htarget : ∀ᶠ y in 𝓝 x, f y ∈ (chartAt F (f x)).source :=
    hf.continuous.continuousAt
      ((chartAt F (f x)).open_source.mem_nhds (mem_chart_source F (f x)))
  filter_upwards [hnear,hsource,htarget] with y hy hys hyt
  have hsurj : Surjective (A y) := by
    intro v
    obtain ⟨w,hw⟩ := hy.surjective v
    exact ⟨R w,hw⟩
  dsimp only [A] at hsurj
  erw [inTangentCoordinates_eq_mfderiv_comp (f := id)
    (g := f) (x₀ := x) (x := y) hys hyt] at hsurj
  let L := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) (extChartAt 𝓘(ℝ,F) (f x)) (f y)
  have hL : L.IsInvertible := isInvertible_mfderiv_extChartAt
    (by simpa only [extChartAt_source] using hyt)
  intro v
  obtain ⟨w,hw⟩ := hsurj (L v)
  refine ⟨mfderivWithin 𝓘(ℝ,E) I (extChartAt I x).symm (range I) (extChartAt I x y) w,?_⟩
  exact hL.injective hw

/-- A single width works over the entire compact ridge. Away from its open
neighbourhood, the maximum of the two nonnegative depths has a positive
minimum on the remaining compact carrier. -/
theorem chamfer_uniform_width {M : Type*} [TopologicalSpace M]
    {S G : Set M} (hS : IsCompact S) (hG : IsOpen G) {f g : M → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hpos : ∀ x ∈ S, 0 ≤ f x ∧ 0 ≤ g x)
    (hcorner : ∀ x ∈ S, f x = 0 → g x = 0 → x ∈ G) :
    ∃ ε > (0 : ℝ), ∀ x ∈ S, f x < 2 * ε → g x < 2 * ε → x ∈ G := by
  have hK : IsCompact (S \ G) := hS.diff hG
  rcases (S \ G).eq_empty_or_nonempty with h | h
  · refine ⟨1,zero_lt_one,fun x hx _ _ => ?_⟩
    by_contra hxG
    have hm : x ∈ S \ G := ⟨hx,hxG⟩
    rwa [h,mem_empty_iff_false] at hm
  · obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn h (hf.max hg).continuousOn
    have hval : 0 < max (f x) (g x) := by
      by_contra! hmax
      exact hx.2 (hcorner x hx.1
        ((le_max_left _ _).trans hmax |>.antisymm (hpos x hx.1).1)
        ((le_max_right _ _).trans hmax |>.antisymm (hpos x hx.1).2))
    refine ⟨max (f x) (g x) / 2,by linarith,fun y hy hy₁ hy₂ => ?_⟩
    by_contra hyG
    have hxy : max (f x) (g x) ≤ max (f y) (g y) := hmin ⟨hy,hyG⟩
    exact (not_lt_of_ge hxy) (max_lt (by linarith) (by linarith))

/-- If a chamfer point of level zero is outside the corner square, the
smaller coordinate is on its original face and the gap is strict. -/
theorem chamfer_zero_off_square {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ)
    (hz : chamfer ε p = 0) (hlarge : 2 * ε ≤ p.1 ∨ 2 * ε ≤ p.2) :
    (p.1 = 0 ∧ ε < p.2 - p.1) ∨ (p.2 = 0 ∧ ε < p.1 - p.2) := by
  have hpos := (chamfer_quadrant hε p hlarge).1 hz.ge
  have hd : ε ≤ |p.1 - p.2| := by
    by_contra! hn
    have h₁ := le_abs_self (p.1 - p.2)
    have h₂ := neg_le_abs (p.1 - p.2)
    have hmin : ε ≤ min p.1 p.2 := by
      rcases hlarge with hl | hl <;> exact le_min (by linarith) (by linarith)
    have h := min_sub_le_chamfer hε.le p
    linarith
  have hm : min p.1 p.2 = 0 := (chamfer_eq_min hε p hd).symm.trans hz
  rcases hlarge with hl | hl
  · right
    have hp : 0 < p.1 := by linarith
    have hp' : p.2 = 0 := by
      rcases le_total p.1 p.2 with h | h
      · rw [min_eq_left h] at hm
        linarith
      · simpa only [min_eq_right h] using hm
    exact ⟨hp',by linarith⟩
  · left
    have hp : 0 < p.2 := by linarith
    have hp' : p.1 = 0 := by
      rcases le_total p.1 p.2 with h | h
      · simpa only [min_eq_left h] using hm
      · rw [min_eq_right h] at hm
        linarith
    exact ⟨hp',by linarith⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  {f g : M → ℝ}

private theorem chamfer_regular_of_germ {r s : M → ℝ} {x : M}
    (he : r =ᶠ[𝓝 x] s) (hs : ¬ Morse.IsCriticalPointAt I s x) :
    ¬ Morse.IsCriticalPointAt I r x := by
  intro hr
  apply hs
  unfold Morse.IsCriticalPointAt at *
  apply ContinuousLinearMap.ext
  intro v
  exact (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L v)
    (he.mfderiv_eq (I := I) (I' := 𝓘(ℝ)))).symm.trans
    (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L v) hr)

def chamferCarrier (ε : ℝ) (f g : M → ℝ) : Set M :=
  {x | 0 ≤ chamfer ε (f x,g x)}

/-- Patch all the local chamfers using the same two global defining
functions. Compactness makes the size uniform, so the germs match on
overlaps without a partition-of-unity change to the rounded level. -/
theorem chamfer_patch (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    {S G : Set M} (hS : IsCompact S) (hG : IsOpen G)
    (hS_eq : ∀ x, x ∈ S ↔ 0 ≤ f x ∧ 0 ≤ g x)
    (hcorners : ∀ x ∈ S, f x = 0 → g x = 0 → x ∈ G)
    (hfreg : ∀ x ∈ S, f x = 0 → ¬ Morse.IsCriticalPointAt I f x)
    (hgreg : ∀ x ∈ S, g x = 0 → ¬ Morse.IsCriticalPointAt I g x)
    (hpair : ∀ x ∈ S, f x = 0 → g x = 0 →
      Surjective (mfderiv I 𝓘(ℝ,ℝ × ℝ) (fun y => (f y,g y)) x))
    (p : M) (hpf : 0 < f p) (hpg : 0 < g p) :
    ∃ ε > (0 : ℝ),
      IsCompact (chamferCarrier ε f g) ∧ p ∈ interior (chamferCarrier ε f g) ∧
      chamferCarrier ε f g ⊆ S ∧ S \ G ⊆ chamferCarrier ε f g ∧
      ContMDiff I 𝓘(ℝ) ∞ (fun x => chamfer ε (f x,g x)) ∧
      (∀ x, chamfer ε (f x,g x) = 0 →
        ¬ Morse.IsCriticalPointAt I (fun y => chamfer ε (f y,g y)) x) ∧
      (∀ x ∈ S, f x = 0 → g x = 0 → x ∉ chamferCarrier ε f g) := by
  let F : M → ℝ × ℝ := fun y => (f y,g y)
  have hF : ContMDiff I 𝓘(ℝ,ℝ × ℝ) ∞ F := hf.prodMk_space hg
  let R := {x | Surjective (mfderiv I 𝓘(ℝ,ℝ × ℝ) F x)}
  have hR : IsOpen R := chamfer_rank_open hF
  obtain ⟨δ,hδ,hwidth⟩ := chamfer_uniform_width hS (hG.inter hR) hf.continuous hg.continuous
    (fun x hx => (hS_eq x).1 hx)
    (fun x hx h₁ h₂ => ⟨hcorners x hx h₁ h₂,hpair x hx h₁ h₂⟩)
  let ε := min δ (min (f p) (g p))
  have hε : 0 < ε := lt_min hδ (lt_min hpf hpg)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hsmall (x : M) (hx : x ∈ S) (h₁ : f x < 2*ε) (h₂ : g x < 2*ε) : x ∈ G ∩ R :=
    hwidth x hx (by linarith) (by linarith)
  have hCS : chamferCarrier ε f g ⊆ S := by
    intro x hx
    exact (hS_eq x).2 ⟨hx.trans (chamfer_le_depths ε (F x)).1,
      hx.trans (chamfer_le_depths ε (F x)).2⟩
  have hm : ContMDiff I 𝓘(ℝ) ∞ (chamfer ε ∘ F) :=
    (chamfer_smooth hε).contMDiff.comp hF
  refine ⟨ε,hε,hS.of_isClosed_subset (isClosed_le continuous_const hm.continuous) hCS,
    ?_,hCS,?_,hm,?_,?_⟩
  · have hpos := min_sub_le_chamfer hε.le (F p)
    have hεp : ε ≤ min (f p) (g p) := min_le_right _ _
    have hp : 0 < chamfer ε (F p) := by change min (f p) (g p) - ε/2 ≤ _ at hpos; linarith
    apply mem_interior_iff_mem_nhds.mpr
    have hpos : {x | 0 < chamfer ε (F x)} ∈ 𝓝 p :=
      (isOpen_lt continuous_const hm.continuous).mem_nhds hp
    exact mem_of_superset hpos fun x hx => (show 0 < chamfer ε (F x) from hx).le
  · rintro x ⟨hx,hxG⟩
    have hlarge : 2 * ε ≤ f x ∨ 2 * ε ≤ g x := by
      by_contra! hn
      exact hxG (hsmall x hx hn.1 hn.2).1
    exact (chamfer_quadrant hε (F x) hlarge).2 ((hS_eq x).1 hx)
  · intro x hx
    have hxS : x ∈ S := hCS (show x ∈ chamferCarrier ε f g from hx.ge)
    by_cases hl : 2 * ε ≤ f x ∨ 2 * ε ≤ g x
    · rcases chamfer_zero_off_square hε (F x) hx hl with ⟨hf0,hgap⟩ | ⟨hg0,hgap⟩
      · apply chamfer_regular_of_germ (s := f) _ (hfreg x hxS hf0)
        have hh : ∀ᶠ y in 𝓝 x, ε < g y - f y :=
          (isOpen_lt continuous_const (hg.continuous.sub hf.continuous)).mem_nhds hgap
        filter_upwards [hh] with y hy
        have h' : f y ≤ g y := by linarith
        rw [chamfer_eq_min hε _ (by change ε ≤ |f y - g y|; rw [abs_of_nonpos (sub_nonpos.2 h')]; linarith)]
        exact min_eq_left h'
      · apply chamfer_regular_of_germ (s := g) _ (hgreg x hxS hg0)
        have hh : ∀ᶠ y in 𝓝 x, ε < f y - g y :=
          (isOpen_lt continuous_const (hf.continuous.sub hg.continuous)).mem_nhds hgap
        filter_upwards [hh] with y hy
        have h' : g y ≤ f y := by linarith
        rw [chamfer_eq_min hε _ ((le_of_lt hy).trans (le_abs_self _))]
        exact min_eq_right h'
    · push Not at hl
      exact chamfer_comp_regular hε (hF.mdifferentiableAt (by simp)) (hsmall x hxS hl.1 hl.2).2
  · intro x _ h₁ h₂ hx
    change 0 ≤ chamfer ε (f x,g x) at hx
    rw [h₁,h₂] at hx
    exact (not_lt_of_ge hx) (chamfer_local hε).2.2.1

end Poincare4D.H2F
