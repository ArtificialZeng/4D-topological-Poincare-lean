import WholePatchTransition
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology unitInterval
open scoped Classical ContDiff
namespace Poincare4D.ActualWholePatchQuotient
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFramingObstruction ActualNegativeLocalWinding

def contraction (τ r : ℝ) (p : I×Circle) : Plane := smallParameter τ ((1-(p.1:ℝ))*r) p.2

theorem contraction_formula (τ r : ℝ) (p : I×Circle) :
    contraction τ r p=(1-(p.1:ℝ)) • smallParameter τ r p.2+(p.1:ℝ) • (τ,1/4) := by
  ext <;> simp [contraction,smallParameter,smul_eq_mul] <;> ring

theorem global_local_loops (τ : ℝ) (h0 : 1/4<τ) (h1 : τ<3/4)
    (ht : flatTime τ=1/4) (hp : 0<deriv flatTime τ) :
  ∃ ε : ℝ, 0<ε ∧ ∀ r : ℝ, 0<r → r<ε →
    (∀ z : Circle, smallParameter τ r z∈interior rectangle ∧ aCoeff (smallParameter τ r z)≠0) ∧
    ∃ c : C(Circle,Punctured),
      (∀ z, (c z).val=globalReading (smallParameter τ r z) ClosedBoundaryTwistPatch.e1) ∧
      (∃ l : C(Circle,Punctured),
        (∀ z, (l z).val=complexify (sectionReading (smallParameter τ r z))) ∧
        c.Homotopic l ∧ integerWinding l= -1) ∧ integerWinding c= -1 := by
  obtain ⟨_horient,_hquot,δ,hδ,hloops⟩ := negativePatchCircleTarget_holds τ h0 h1 ht hp
  obtain ⟨η,hη,hroom,_hcont⟩ := patch_neighborhood h0 h1 ht
  let ε : ℝ := min δ η/2
  have hepos : 0<ε := by dsimp [ε]; exact div_pos (lt_min hδ hη) (by norm_num)
  refine ⟨ε,hepos,?_⟩
  intro r hr hre
  have hrd : r<δ := by have := min_le_left δ η; dsimp [ε] at hre; linarith
  have hrη : r<η := by have := min_le_right δ η; dsimp [ε] at hre; linarith
  obtain ⟨hcircle,l,hl,hw⟩ := hloops r hr hrd
  have hpath : Continuous (contraction τ r) := by unfold contraction smallParameter; fun_prop
  have hdom : ∀ p : I×Circle, contraction τ r p∈interior rectangle ∧ aCoeff (contraction τ r p)≠0 := by
    intro p
    have hnon : 0≤(1-(p.1:ℝ))*r := mul_nonneg (sub_nonneg.mpr p.1.property.2) hr.le
    have hle : (1-(p.1:ℝ))*r≤r := by nlinarith [p.1.property.1]
    have hin : center τ+(((1-(p.1:ℝ))*r : ℝ):ℂ)*(p.2:ℂ)∈ball (center τ) η := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnon]
      simpa using hle.trans_lt hrη
    have hh := hroom _ hin
    change Complex.equivRealProdCLM (center τ+(((1-(p.1:ℝ))*r : ℝ):ℂ)*(p.2:ℂ))∈interior rectangle ∧
      aCoeff (Complex.equivRealProdCLM (center τ+(((1-(p.1:ℝ))*r : ℝ):ℂ)*(p.2:ℂ)))≠0 at hh
    rw [parameter_coordinates] at hh
    exact hh
  have hL : Continuous (fun p : I×Circle=>transition globalReading (contraction τ r p)) :=
    transition_continuous.comp_continuous hpath (fun p=>interior_subset (hdom p).1)
  have hv : Continuous (fun p : I×Circle=>transition globalReading (contraction τ r p) (l p.2).val) :=
    hL.clm_apply ((continuous_subtype_val.comp l.continuous).comp continuous_snd)
  have hn : ∀ p : I×Circle, transition globalReading (contraction τ r p) (l p.2).val≠0 := by
    intro p hz
    have hq := interior_subset (hdom p).1
    exact (l p.2).property ((transition_bijective _ hq.2.1 (hdom p).2).injective
      (hz.trans (map_zero (transition globalReading (contraction τ r p))).symm))
  let c : C(Circle,Punctured) := ⟨fun z=>⟨transition globalReading (contraction τ r (0,z)) (l z).val,hn (0,z)⟩,
    (hv.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let H : c.Homotopy l := {
    toFun := fun p=>⟨transition globalReading (contraction τ r p) (l p.2).val,hn p⟩
    continuous_toFun := hv.subtype_mk _
    map_zero_left := fun _=>rfl
    map_one_left := by
      intro z
      apply Subtype.ext
      change transition globalReading (contraction τ r (1,z)) (l z).val=(l z).val
      have he : contraction τ r (1,z)=(τ,1/4) := by simp [contraction,smallParameter]
      rw [he,transition_center ht]
      rfl }
  have hh : c.Homotopic l := ⟨H⟩
  refine ⟨hcircle,c,?_,⟨l,hl,hh,hw⟩,(integerWinding_homotopy hh).trans hw⟩
  intro z
  have he : contraction τ r (0,z)=smallParameter τ r z := by simp [contraction]
  change transition globalReading (contraction τ r (0,z)) (l z).val= _
  rw [he,hl z,←reading_e1]
  exact (actual_transition _ (interior_subset (hcircle z).1).2.1 (hcircle z).2 ClosedBoundaryTwistPatch.e1).symm
end Poincare4D.ActualWholePatchQuotient
