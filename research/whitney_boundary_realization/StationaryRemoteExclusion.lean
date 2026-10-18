import StationaryBoundaryChart
import ActualArcWholeMove

/-! Closedness of the original stationary map removes every remote sheet,
not just the two local formula sheets. The only fiber hypotheses concern the
actual compact boundary arc, before a neighborhood is chosen. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.WhitneyBoundaryRealization
open Set Filter Metric Topology Function CleanArcRealization
open CoreReembedding.ActualArcWholeMove
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

def stationaryLift : Plane →L[ℝ] FourSpace :=
  (Complex.ofRealCLM.comp Complex.reCLM).prod
    (Complex.imCLM.smulRight Complex.I)

def stationaryRead : FourSpace →L[ℝ] Plane :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((Complex.reCLM.comp (.fst ℝ Plane Plane)).prod
      (Complex.imCLM.comp (.snd ℝ Plane Plane)))

@[simp] theorem stationaryLift_apply (z : Plane) :
    stationaryLift z=((z.re : Plane),(z.im : Plane)*Complex.I) := by
  apply Prod.ext
  · rfl
  · simp [stationaryLift,Complex.real_smul]

@[simp] theorem stationaryRead_apply (p : FourSpace) :
    stationaryRead p=(⟨p.1.re,p.2.im⟩ : Plane) := by
  apply Complex.ext <;> simp [stationaryRead,Complex.equivRealProdCLM_symm_apply]

@[simp] theorem stationaryLift_real (t : ℝ) : stationaryLift (t : Plane)=boundaryAxis t := by
  simp only [stationaryLift_apply,Complex.ofReal_re,Complex.ofReal_im,Complex.ofReal_zero,zero_mul]
  rfl

theorem stationaryLift_read {p : FourSpace} (hp : p.1.im=0) (hw : p.2.re=0) :
    stationaryLift (stationaryRead p)=p := by
  apply Prod.ext
  · apply Complex.ext <;> simp [hp]
  · apply Complex.ext <;> simp [hw]

/-- The entire original stationary range has exactly the model inverse
image throughout the constructed arc chart. Remote sheets are excluded by
closedness and the literal central fibers, rather than by a neighborhood
cleanliness assumption. -/
theorem exists_clean_stationary_boundary_chart
    {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ Plane H}
    (f : N → FourSpace) (hf : IsClosedMap f)
    (a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    {δ S : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hS : ContDiff ℝ ∞ S)
    (hinj : InjOn (fun t : ℝ => δ (UpperArc.circle t)) (Icc (-1 : ℝ) 1))
    (hclean : ∀ t∈Icc (-1 : ℝ) 1,
      LinearIndependent ℝ (boundaryColumns (δ ∘ UpperArc.radial) S t))
    (htarget : ∀ t∈Icc (-1 : ℝ) 1,(t : Plane)∈a.target)
    (hformula : ∀ u∈a.target,S u=f (a.symm u))
    (J : Set ℝ) (hJ : IsOpen J) (hIJ : Icc (-1 : ℝ) 1⊆J)
    (hshared : ∀ t∈J,S (t : Plane)=δ (UpperArc.circle t))
    (hfull : ∀ t∈Icc (-1 : ℝ) 1,∀ x : N,f x=δ (UpperArc.circle t) →
      x∈a.source ∧ a x=(t : Plane)) :
    ∃ D : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞,
    ∃ ε : ℝ,0<ε ∧
      (D : FourSpace → FourSpace)=stationaryBoundaryMap δ S ∧
      (∀ z : Plane,D (z,0)=δ (UpperArc.radial z)) ∧
      (∀ t∈Icc (-1 : ℝ) 1,∀ v : ℝ,∀ w : Plane,
        max |v| ‖w‖≤ε → ((⟨t,v⟩ : Plane),w)∈D.source) ∧
      (∀ p∈D.source,D p∈range f ↔ Complex.normSq (UpperArc.radial p.1)=1 ∧ p.2.re=0) := by
  obtain ⟨D₀,ε₀,hε₀,hD₀,hzero₀,hsheet₀,hbox₀⟩ :=
    exists_stationary_boundary_chart hδ hS hinj hclean
  let V : Set FourSpace := stationaryRead ⁻¹' a.target ∩
    ({p | -1<p.1.im} ∩ {p | p.1.re∈J})
  have hV : IsOpen V := (a.open_target.preimage stationaryRead.continuous).inter
    ((isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).inter
      (hJ.preimage (Complex.continuous_re.comp continuous_fst)))
  let D₁ := (ambientWindow D₀.symm V hV).symm
  have hD₁ (p : FourSpace) : D₁ p=D₀ p := rfl
  have hcentral (t : ℝ) (ht : t∈Icc (-1 : ℝ) 1) : boundaryAxis t∈D₁.source := by
    refine ⟨hbox₀ t ht 0 0 (by simpa using hε₀.le),?_,?_,?_⟩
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
  have hD (p : FourSpace) : D p=stationaryBoundaryMap δ S p := by
    change D₁ p=stationaryBoundaryMap δ S p
    exact (hD₁ p).trans (congrFun hD₀ p)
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
  · intro z;rw [hD];exact stationaryBoundaryMap_zero δ S z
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
        rw [hD₁,hD₀]
        have hh := stationaryBoundaryMap_sheet δ S (a x).re (a x).im
        have hs : S ((a x).re : Plane)=δ (UpperArc.circle (a x).re) := by
          apply hshared
          have hz : stationaryLift (a x)∈D₁.source := hxU.2
          have hj := hz.2.2.2
          change (stationaryLift (a x)).1.re∈J at hj
          simpa only [stationaryLift_apply,Complex.ofReal_re] using hj
        have heq : stationaryBoundaryMap δ S (stationaryLift (a x))=S (a x) := by
          simpa only [stationaryLift_apply] using hh hs
        exact heq.trans ((hformula (a x) hax).trans (congrArg f (a.left_inv hxU.1)))
      have he : p=stationaryLift (a x) := D₁.injOn hp₁ hxU.2 (hx.symm.trans hpx.symm)
      rw [he]
      simp
    · rintro ⟨hpi,hw⟩
      have he := stationaryLift_read hpi hw
      have hm : D p=S (stationaryRead p) := by
        calc
          D p=stationaryBoundaryMap δ S (stationaryLift (stationaryRead p)) := by
            rw [he,hD]
          _=S (stationaryRead p) := by
            simpa only [stationaryLift_apply,stationaryRead_apply] using
              stationaryBoundaryMap_sheet δ S p.1.re p.2.im (hshared p.1.re hp₁.2.2.2)
      exact ⟨a.symm (stationaryRead p),(hformula _ hread).symm.trans hm.symm⟩

end Poincare4D.WhitneyBoundaryRealization
