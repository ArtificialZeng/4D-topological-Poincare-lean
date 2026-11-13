import SBA5R4ShapeNormal
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set
namespace Poincare4D.SBA5.R4
open SmoothStageLead ThreeStageSmoothAtlas
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
variable {n : ℕ} {sign : Fin n → Bool}

theorem plumbing_standard_at_boundary (e : SBase.Chart sign) (k : Fin n) (σ α β η : ℝ)
    (hη : 0 < η)
    (he : SBase.Formula sign (SBase.plumbingDomain σ η) (SBase.plumbingCoord α β) (SBase.LocalRep sign k) e)
    (x : SBase.Block sign) (hx : x ∈ e.source) (hb : x ∈ FiniteKinkBoundary.boundarySet sign) :
    ∃ i : SBase.BaseIndex sign, x ∈ (SBase.baseChart sign i).source ∧ Compat e (SBase.baseChart sign i) := by
  let u := e x
  have hu : u ∈ SBase.plumbingDomain σ η := he.1 ▸ e.map_source hx
  have hz : u.val 0 = 0 := (he.2.2.1 x hx).mp hb
  have h1 := hu.2.2.2.2.2.1
  have h2 := hu.2.2.2.2.2.2.2
  change collarRadius1 (u.val 0) (u.val 1) < portRadius at h1
  change collarRadius2 (u.val 0) (u.val 1) < portRadius at h2
  simp only [collarRadius1,collarRadius2,hz,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero,Real.sqrt_sq_eq_abs,sub_zero] at h1 h2
  have hσ : |u.val 1| < portRadius-normalRadius := by
    by_cases hs : 0 ≤ u.val 1
    · rw [abs_of_nonneg hs] at h1 ⊢
      apply (lt_sub_iff_add_lt).mpr
      convert h1 using 1 <;> ring
    · rw [abs_of_nonpos (le_of_not_ge hs)] at h2 ⊢
      apply (lt_sub_iff_add_lt).mpr
      convert h2 using 1 <;> ring
  obtain ⟨r,hr,hrη,hrd⟩ := window_radius hη (abs_nonneg (u.val 1-σ)) hu.2.1
  let f := SBase.plumbingChart sign k (u.val 1) r α β hσ hr
  have ht := SBase.plumbingChart_topology sign k (u.val 1) r α β hσ hr
  have hf : SBase.Formula sign (SBase.plumbingDomain (u.val 1) r)
      (SBase.plumbingCoord α β) (SBase.LocalRep sign k) f :=
    ⟨ht.1,ht.2,SBase.plumbingChart_good sign k (u.val 1) r α β hσ hr⟩
  have hsub : SBase.plumbingDomain (u.val 1) r ⊆ SBase.plumbingDomain σ η := by
    intro v hv
    refine ⟨hv.1.trans hrη,?_,hv.2.2⟩
    exact (abs_sub_le (v.val 1) (u.val 1) σ).trans_lt (by linarith [hv.2.1])
  have hw : u ∈ SBase.plumbingDomain (u.val 1) r := by
    refine ⟨by rw [hz]; exact hr,?_,hu.2.2⟩
    simpa using hr
  have huniq : ∀ v ∈ SBase.plumbingDomain (u.val 1) r, ∀ y y',
      SBase.LocalRep sign k (SBase.plumbingCoord α β v) y → SBase.LocalRep sign k (SBase.plumbingCoord α β v) y' → y = y' := by
    intro v hv y y' hy hy'
    exact localRep_unique k hy hy'
  refine ⟨.plumbing k (u.val 1) r α β hσ hr,?_,?_⟩
  · exact formula_nested_source _ _ _ _ e f he hf hsub huniq x hx hw
  · exact formula_nested_compat _ _ _ _ e f he hf hsub huniq
end Poincare4D.SBA5.R4
