import LocalCircularBandTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualLocalCircularBandPair
open CleanArcRealization WhitneyBoundaryRealization

/-- Keep every literal function argument used by the moving sheet formula
inside the open region where the extension equals the original function. -/
def movingReadDomain (Vδ Vχ : Set Plane) : Set FourSpace :=
  {p | p.1 ∈ Vδ ∧ (⟨p.1.re,p.2.re⟩ : Plane) ∈ Vχ ∧ (p.1.re : Plane) ∈ Vχ}

/-- Native stationary coordinates use the imaginary normal parameter. -/
def stationaryReadDomain (Vδ Vσ : Set Plane) : Set FourSpace :=
  {p | UpperArc.radial p.1 ∈ Vδ ∧
    (⟨p.1.re,p.2.im⟩ : Plane) ∈ Vσ ∧ (p.1.re : Plane) ∈ Vσ}

theorem isOpen_movingReadDomain {Vδ Vχ : Set Plane}
    (hδ : IsOpen Vδ) (hχ : IsOpen Vχ) : IsOpen (movingReadDomain Vδ Vχ) := by
  have hc : Continuous (fun p : FourSpace => (⟨p.1.re,p.2.re⟩ : Plane)) := by
    convert Complex.equivRealProdCLM.symm.continuous.comp
      ((Complex.continuous_re.comp continuous_fst).prodMk
        (Complex.continuous_re.comp continuous_snd)) using 1
    funext p
    apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
  exact (hδ.preimage continuous_fst).inter
    ((hχ.preimage hc).inter (hχ.preimage (by fun_prop)))

theorem isOpen_stationaryReadDomain {Vδ Vσ : Set Plane}
    (hδ : IsOpen Vδ) (hσ : IsOpen Vσ) : IsOpen (stationaryReadDomain Vδ Vσ) := by
  have hc : Continuous (fun p : FourSpace => (⟨p.1.re,p.2.im⟩ : Plane)) := by
    convert Complex.equivRealProdCLM.symm.continuous.comp
      ((Complex.continuous_re.comp continuous_fst).prodMk
        (Complex.continuous_im.comp continuous_snd)) using 1
    funext p
    apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
  exact (hδ.preimage (UpperArc.contDiff_radial.continuous.comp continuous_fst)).inter
    ((hσ.preimage hc).inter (hσ.preimage (by fun_prop)))

theorem movingZero_subset_movingReadDomain {Vδ Vχ : Set Plane}
    (hδ : ∀ t ∈ Icc (-1 : ℝ) 1, (t : Plane) ∈ Vδ)
    (hχ : ∀ t ∈ Icc (-1 : ℝ) 1, (t : Plane) ∈ Vχ) :
    movingZero ⊆ movingReadDomain Vδ Vχ := by
  rintro p ⟨t,ht,rfl⟩
  exact ⟨hδ t ht,hχ t ht,hχ t ht⟩

theorem movingZero_subset_stationaryReadDomain {Vδ Vσ : Set Plane}
    (hδ : ∀ t ∈ Icc (-1 : ℝ) 1, UpperArc.circle t ∈ Vδ)
    (hσ : ∀ t ∈ Icc (-1 : ℝ) 1, (t : Plane) ∈ Vσ) :
    movingZero ⊆ stationaryReadDomain Vδ Vσ := by
  rintro p ⟨t,ht,rfl⟩
  exact ⟨by simpa only [boundaryAxis,UpperArc.radial_real] using hδ t ht,
    hσ t ht,hσ t ht⟩

theorem movingBoundaryMap_eq_on_sheet
    {δ χ δ' χ' : Plane → FourSpace} {Vδ Vχ : Set Plane}
    (hδ : EqOn δ' δ Vδ) (hχ : EqOn χ' χ Vχ)
    {p : FourSpace} (hp : p ∈ movingReadDomain Vδ Vχ) (hz : p.2.im = 0) :
    movingBoundaryMap δ' χ' p = movingBoundaryMap δ χ p := by
  simp only [movingBoundaryMap,hz,zero_smul,add_zero]
  rw [hδ hp.1,hχ hp.2.1,hχ hp.2.2]

theorem stationaryBoundaryMap_eq_on_sheet
    {δ σ δ' σ' : Plane → FourSpace} {Vδ Vσ : Set Plane}
    (hδ : EqOn δ' δ Vδ) (hσ : EqOn σ' σ Vσ)
    {p : FourSpace} (hp : p ∈ stationaryReadDomain Vδ Vσ) (hz : p.2.re = 0) :
    stationaryBoundaryMap δ' σ' p = stationaryBoundaryMap δ σ p := by
  simp only [stationaryBoundaryMap,movingBoundaryMap,swapBoundary_apply,
    swapNormal_apply,Function.comp_apply,hz,neg_zero,zero_smul,add_zero]
  rw [hδ hp.1,hσ hp.2.1,hσ hp.2.2]

end Poincare4D.ActualLocalCircularBandPair
