import CircularStationaryBand

/-! Whole stationary range recognition for a genuinely constructed boundary
chart.  The chart is restricted using the actual closed original map and
its complete central fibers.  This lemma is consumed by the curved-band
construction; it does not assume the desired neighborhood membership iff. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.WhitneyBoundaryRealization
open Set Filter Metric Topology Function CleanArcRealization
open CoreReembedding.ActualArcWholeMove
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

theorem clean_stationary_chart_from_fibers
    {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ Plane H}
    (f : N → FourSpace) (hf : IsClosedMap f)
    (a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    (δ S : Plane → FourSpace)
    (D₀ : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞)
    (hcentral₀ : ∀ t∈Icc (-1 : ℝ) 1,boundaryAxis t∈D₀.source)
    (hzero₀ : ∀ z : Plane,D₀ (z,0)=δ (UpperArc.radial z))
    (hsheet₀ : ∀ t v : ℝ,S (t : Plane)=δ (UpperArc.circle t) →
      D₀ ((t : Plane),(v : Plane)*Complex.I)=S (⟨t,v⟩ : Plane))
    (htarget : ∀ t∈Icc (-1 : ℝ) 1,(t : Plane)∈a.target)
    (hformula : ∀ u∈a.target,S u=f (a.symm u))
    (J : Set ℝ) (hJ : IsOpen J) (hIJ : Icc (-1 : ℝ) 1⊆J)
    (hshared : ∀ t∈J,S (t : Plane)=δ (UpperArc.circle t))
    (hfull : ∀ t∈Icc (-1 : ℝ) 1,∀ x : N,f x=δ (UpperArc.circle t) →
      x∈a.source ∧ a x=(t : Plane)) :
    ∃ D : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞,
    ∃ ε : ℝ,0<ε ∧
      (D : FourSpace → FourSpace)=D₀ ∧
      (∀ z : Plane,D (z,0)=δ (UpperArc.radial z)) ∧
      (∀ t∈Icc (-1 : ℝ) 1,∀ v : ℝ,∀ w : Plane,
        max |v| ‖w‖≤ε → ((⟨t,v⟩ : Plane),w)∈D.source) ∧
      (∀ p∈D.source,D p∈range f ↔ Complex.normSq (UpperArc.radial p.1)=1 ∧ p.2.re=0) := by
  let V : Set FourSpace := stationaryRead ⁻¹' a.target ∩
    ({p | -1<p.1.im} ∩ {p | p.1.re∈J})
  have hV : IsOpen V := (a.open_target.preimage stationaryRead.continuous).inter
    ((isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).inter
      (hJ.preimage (Complex.continuous_re.comp continuous_fst)))
  let D₁ := (ambientWindow D₀.symm V hV).symm
  have hD₁ (p : FourSpace) : D₁ p=D₀ p := rfl
  have hcentral (t : ℝ) (ht : t∈Icc (-1 : ℝ) 1) : boundaryAxis t∈D₁.source := by
    refine ⟨hcentral₀ t ht,?_,?_,?_⟩
    · change (t : Plane)∈a.target
      exact htarget t ht
    · simp [boundaryAxis]
    · exact hIJ ht
  let U : Set N := a.source ∩ a ⁻¹' (stationaryLift ⁻¹' D₁.source)
  have hU : IsOpen U := a.contMDiffOn.continuousOn.isOpen_inter_preimage a.open_source
    (D₁.open_source.preimage stationaryLift.continuous)
  let A : Set FourSpace := (fun t : ℝ => δ (UpperArc.circle t)) '' Icc (-1 : ℝ) 1
  have hpre : f ⁻¹' A⊆U := by
    rintro x ⟨t,ht,he⟩
    obtain ⟨hx,hax⟩ := hfull t ht x he.symm
    refine ⟨hx,?_⟩
    change stationaryLift (a x)∈D₁.source
    rw [hax,stationaryLift_real]
    exact hcentral t ht
  obtain ⟨W,hW,hAW,hWU⟩ := CoreReembedding.StraightArcWholeMove.exists_clean_neighborhood f hf hU hpre
  let D := ambientWindow D₁ W hW
  have hD (p : FourSpace) : D p=D₀ p := rfl
  let K : Set FourSpace := boundaryAxis '' Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image (Complex.continuous_ofReal.prodMk continuous_const)
  have hKD : K⊆D.source := by
    rintro p ⟨t,ht,rfl⟩
    refine ⟨hcentral t ht,?_⟩
    change D₁ (boundaryAxis t)∈W
    rw [hD₁]
    have he : D₀ (boundaryAxis t)=δ (UpperArc.circle t) := by
      simpa only [boundaryAxis,UpperArc.radial_real] using hzero₀ (t : Plane)
    rw [he]
    exact hAW ⟨t,ht,rfl⟩
  obtain ⟨ε,hε,hεD⟩ := hK.exists_cthickening_subset_open D.open_source hKD
  refine ⟨D,ε,hε,funext hD,?_,?_,?_⟩
  · intro z;rw [hD];exact hzero₀ z
  · intro t ht v w hvw
    apply hεD
    apply mem_cthickening_of_dist_le ((⟨t,v⟩ : Plane),w) (boundaryAxis t) ε K ⟨t,ht,rfl⟩
    have hh : (⟨t,v⟩ : Plane)-(t : Plane)=(v : Plane)*Complex.I := by
      apply Complex.ext <;> simp
    simpa [boundaryAxis,dist_eq_norm,Prod.norm_def,hh,norm_mul,Complex.norm_real,Complex.norm_I,
      Real.norm_eq_abs] using hvw
  · intro p hp
    have hp₁ : p∈D₁.source := hp.1
    have hread : stationaryRead p∈a.target := hp₁.2.1
    have hside : -1<p.1.im := hp₁.2.2.1
    rw [UpperArc.radial_circle_iff hside]
    constructor
    · rintro ⟨x,hx⟩
      have hxU : x∈U := hWU (by change f x∈W;rw [hx];exact hp.2)
      have hax : a x∈a.target := a.map_source hxU.1
      have hpx : D₁ (stationaryLift (a x))=f x := by
        rw [hD₁]
        have hh := hsheet₀ (a x).re (a x).im
        have hs : S ((a x).re : Plane)=δ (UpperArc.circle (a x).re) := by
          apply hshared
          have hz : stationaryLift (a x)∈D₁.source := hxU.2
          have hj := hz.2.2.2
          change (stationaryLift (a x)).1.re∈J at hj
          simpa only [stationaryLift_apply,Complex.ofReal_re] using hj
        have heq : D₀ (stationaryLift (a x))=S (a x) := by
          simpa only [stationaryLift_apply] using hh hs
        exact heq.trans ((hformula (a x) hax).trans (congrArg f (a.left_inv hxU.1)))
      have he : p=stationaryLift (a x) := D₁.injOn hp₁ hxU.2 (hx.symm.trans hpx.symm)
      rw [he]
      simp
    · rintro ⟨hpi,hw⟩
      have he := stationaryLift_read hpi hw
      have hm : D p=S (stationaryRead p) := by
        calc
          D p=D₀ (stationaryLift (stationaryRead p)) := by
            rw [he,hD]
          _=S (stationaryRead p) := by
            simpa only [stationaryLift_apply,stationaryRead_apply] using
              hsheet₀ p.1.re p.2.im (hshared p.1.re hp₁.2.2.2)
      exact ⟨a.symm (stationaryRead p),(hformula _ hread).symm.trans hm.symm⟩


end Poincare4D.WhitneyBoundaryRealization
