import TwoDimensionalSourceArcsMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
open scoped Manifold ContDiff
namespace Poincare4D.ActualTwoDimensionalSourceArcs
open CleanSphereArcs SmoothDisjointSphereArcs
open CoreReembedding.GeometricDualMeridian CoreReembedding.NormalCrossingMeridians
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

/-- A nonempty one-pair resident on the actual two-dimensional sphere.
The normal disk has radius one, and its original literal ambient chart is an
actual product of the complex plane with a stereographic inverse chart. -/
theorem standard_sphere_normal_disk_inputs :
    ∃ (e : Unit ⊕ Unit → SphereTwo) (p : SphereTwo)
      (a : Radius (2:ℝ)) (σ : C(Disk a.val,SphereTwo))
      (dual : C(SphereTwo,ℂ × SphereTwo))
      (c : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × SphereTwo)),
      a.val = 1 ∧ Injective e ∧ p ∉ range e ∧ Injective σ ∧
      σ (diskCenter a.property.1) = p ∧
      (∀ w, dual (σ w) = c (0,(w:ℂ))) := by
  classical
  let _ : Infinite SphereTwo := sphereTwo_infinite
  let q : SphereTwo := Classical.arbitrary SphereTwo
  let ν : ℂ → SphereTwo := sphereChartInverse q ∘ Complex.equivRealProdCLM
  have hν : Injective ν := (sphereChartInverse_injective q).comp
    Complex.equivRealProdCLM.injective
  have hνcont : Continuous ν := (sphereChartInverse_smooth q).continuous.comp
    Complex.equivRealProdCLM.continuous
  let e : Unit ⊕ Unit → SphereTwo := Sum.elim (fun _ => ν 2) (fun _ => ν 3)
  have he : Injective e := by
    intro z w h
    rcases z with z | z <;> rcases w with w | w <;>
      cases z <;> cases w <;> simp_all [e, hν.eq_iff]
  have hp : ν 0 ∉ range e := by
    rintro ⟨z,hz⟩
    rcases z with z | z <;> have hh := hν hz <;> norm_num [e] at hh
  let a : Radius (2:ℝ) := ⟨1,by norm_num,by norm_num⟩
  let σ : C(Disk a.val,SphereTwo) :=
    ⟨fun w => ν (w:ℂ),hνcont.comp continuous_subtype_val⟩
  let dual : C(SphereTwo,ℂ × SphereTwo) :=
    ⟨fun x => (0,x),continuous_const.prodMk continuous_id⟩
  let L : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    Complex.equivRealProdCLM.toHomeomorph.trans euclideanPlaneEquiv.symm.toHomeomorph
  let v : OpenPartialHomeomorph ℂ SphereTwo :=
    L.toOpenPartialHomeomorph.trans (stereographic' 2 q).symm
  let c : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × SphereTwo) :=
    (OpenPartialHomeomorph.refl ℂ).prod v
  refine ⟨e,ν 0,a,σ,dual,c,rfl,he,hp,hν.comp Subtype.val_injective,rfl,?_⟩
  intro w
  rfl

/-- Apply the proved producer to the nonempty actual-sphere resident. -/
theorem standard_sphere_protected_arc_exists :
    ∃ (γ : Unit → ℝ → SphereTwo) (a' : Radius (2:ℝ))
      (σ' : C(Disk a'.val,SphereTwo)),
      (∀ i, ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) ∞ (γ i)) ∧
      (∀ i, Injective (γ i)) ∧ Injective σ' ∧
      (∀ i, Disjoint (γ i '' Icc (0:ℝ) 1) (range σ')) := by
  obtain ⟨e,p,a,σ,dual,c,_ha,he,hp,hσ,hcenter,hpatch⟩ := standard_sphere_normal_disk_inputs
  obtain ⟨γ,hsm,_hreg,hinj,_hzero,_hone,_hdisj,_hp,a',_hle,σ',_hr,hσ',
    _hc,_hf,_hK,_hσK,_hclosed,havoid,_hb⟩ :=
    twoDimensionalSourceArcsTarget_holds e he p hp 2 a σ hσ hcenter dual c hpatch
  exact ⟨γ,a',σ',hsm,hinj,hσ',havoid⟩

end Poincare4D.ActualTwoDimensionalSourceArcs

#print axioms Poincare4D.ActualTwoDimensionalSourceArcs.standard_sphere_normal_disk_inputs
#print axioms Poincare4D.ActualTwoDimensionalSourceArcs.standard_sphere_protected_arc_exists
