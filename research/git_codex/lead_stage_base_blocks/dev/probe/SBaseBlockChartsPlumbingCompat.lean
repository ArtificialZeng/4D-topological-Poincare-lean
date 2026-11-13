import SBaseBlockChartsPlumbingChart
import SBaseBlockChartsRimCompat

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.SBase
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open SmoothStageLead (H4 Compat argNear)
open InteriorHalfSpace (E4)
variable {n : ℕ}

theorem plumbing_transition_coordinates (σ η α β γ δ : ℝ) (u : plumbingDomain σ η) :
    plumbingGE γ δ (plumbingFE α β u.val.val)=rimTransition α β γ δ u.val.val := by
  ext i
  fin_cases i
  · have h := congrArg (fun z : E4 => z 0) (plumbingGE_FE σ η α β u)
    change (ThreeStageSmoothAtlas.collarRadialInv ‖(plumbingFE α β u.val.val).1‖ ‖(plumbingFE α β u.val.val).2‖).2=u.val.val 0
    exact h
  · have h := congrArg (fun z : E4 => z 1) (plumbingGE_FE σ η α β u)
    change (ThreeStageSmoothAtlas.collarRadialInv ‖(plumbingFE α β u.val.val).1‖ ‖(plumbingFE α β u.val.val).2‖).1=u.val.val 1
    exact h
  · change argNear γ (ThreeStageSmoothAtlas.collarRadius1 (u.val.val 0) (u.val.val 1) • ThreeStageSmoothAtlas.expI (α+u.val.val 2))-γ=_
    rw [argNear_smul_pos γ u.property.2.2.2.2.1]
    rfl
  · change argNear δ (ThreeStageSmoothAtlas.collarRadius2 (u.val.val 0) (u.val.val 1) • ThreeStageSmoothAtlas.expI (β+u.val.val 3))-δ=_
    rw [argNear_smul_pos δ u.property.2.2.2.2.2.2.1]
    rfl

theorem plumbing_pair_transition (sign : Fin n → Bool) (k : Fin n) (σ τ η κ α β γ δ : ℝ)
    (hσ : |σ|<portRadius-normalRadius) (hτ : |τ|<portRadius-normalRadius) (hη : 0<η) (hκ : 0<κ) :
    ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ ((plumbingChart sign k σ η α β hσ hη).symm ≫ₕ plumbingChart sign k τ κ γ δ hτ hκ) ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' ((plumbingChart sign k σ η α β hσ hη).symm ≫ₕ plumbingChart sign k τ κ γ δ hτ hκ).source ∩ range (𝓡∂ 4)) := by
  let e := plumbingChart sign k σ η α β hσ hη
  let e' := plumbingChart sign k τ κ γ δ hτ hκ
  let S := (𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ e').source ∩ range (𝓡∂ 4)
  have info (y : E4) (hy : y∈S) :
      ((𝓡∂ 4) ∘ (e.symm ≫ₕ e') ∘ (𝓡∂ 4).symm) y=rimTransition α β γ δ y ∧
      ContDiffAt ℝ ∞ (rimTransition α β γ δ) y := by
    have hu := hy.1
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu
    have hyv : ((𝓡∂ 4).symm y).val=y := (𝓡∂ 4).right_inv hy.2
    let u : plumbingDomain σ η := ⟨(𝓡∂ 4).symm y,by rw [← (plumbingChart_topology sign k σ η α β hσ hη).1];exact hu.1⟩
    have hex : e.symm ((𝓡∂ 4).symm y)=plumbingBlock sign k σ η α β u := plumbingChart_symm sign k σ η α β hσ hη u
    have hs := hu.2
    change e.symm ((𝓡∂ 4).symm y)∈e'.source at hs
    rw [hex,plumbingChart_source] at hs
    obtain ⟨v,hv⟩ := hs
    have hloc := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign k).injective hv
    have hcoords := congrArg (fun q : GlobalSelfPlumbing.LocalPatch (sign k) => (ThreeStageSmoothAtlas.homeo sign k q : Ambient)) hloc
    dsimp only [plumbingLocal] at hcoords
    simp only [Homeomorph.apply_symm_apply] at hcoords
    change plumbingFE γ δ v.val.val=plumbingFE α β u.val.val at hcoords
    have hslit1 : (plumbingFE α β u.val.val).1*(Circle.exp (-γ):ℂ)∈Complex.slitPlane := by
      rw [← hcoords]
      exact polar_slit v.property.2.2.2.2.1 (by simpa using v.property.2.2.1)
    have hslit2 : (plumbingFE α β u.val.val).2*(Circle.exp (-δ):ℂ)∈Complex.slitPlane := by
      rw [← hcoords]
      exact polar_slit v.property.2.2.2.2.2.2.1 (by simpa using v.property.2.2.2.1)
    have hunit1 : ThreeStageSmoothAtlas.expI (α+y 2)*(Circle.exp (-γ):ℂ)∈Complex.slitPlane := by
      change (ThreeStageSmoothAtlas.collarRadius1 (u.val.val 0) (u.val.val 1) • ThreeStageSmoothAtlas.expI (α+u.val.val 2))*(Circle.exp (-γ):ℂ)∈_ at hslit1
      rw [smul_mul_assoc,smul_slit_iff u.property.2.2.2.2.1] at hslit1
      simpa only [u,hyv] using hslit1
    have hunit2 : ThreeStageSmoothAtlas.expI (β+y 3)*(Circle.exp (-δ):ℂ)∈Complex.slitPlane := by
      change (ThreeStageSmoothAtlas.collarRadius2 (u.val.val 0) (u.val.val 1) • ThreeStageSmoothAtlas.expI (β+u.val.val 3))*(Circle.exp (-δ):ℂ)∈_ at hslit2
      rw [smul_mul_assoc,smul_slit_iff u.property.2.2.2.2.2.2.1] at hslit2
      simpa only [u,hyv] using hslit2
    refine ⟨?_,?_⟩
    · have hG : plumbingGE γ δ (plumbingFE α β u.val.val)=v.val.val := by
        rw [← hcoords];exact plumbingGE_FE τ κ γ δ v
      have ht := plumbing_transition_coordinates σ η α β γ δ u
      rw [hG] at ht
      change (e' (e.symm ((𝓡∂ 4).symm y))).val=_
      rw [hex,← hv,plumbingChart_apply]
      simpa only [u,hyv] using ht
    · have hE1 : ContDiffAt ℝ ∞ (fun y : E4 => ThreeStageSmoothAtlas.expI (α+y 2)) y :=
        ThreeStageSmoothAtlas.contDiff_expI.contDiffAt.comp y (by fun_prop)
      have hE2 : ContDiffAt ℝ ∞ (fun y : E4 => ThreeStageSmoothAtlas.expI (β+y 3)) y :=
        ThreeStageSmoothAtlas.contDiff_expI.contDiffAt.comp y (by fun_prop)
      have ha := (ThreeStageSmoothAtlas.cda_argAt γ hunit1).comp y hE1
      have hb := (ThreeStageSmoothAtlas.cda_argAt δ hunit2).comp y hE2
      apply (contDiffAt_piLp 2).mpr
      intro i
      fin_cases i
      · change ContDiffAt ℝ ∞ (fun y : E4 => y 0) y
        fun_prop
      · change ContDiffAt ℝ ∞ (fun y : E4 => y 1) y
        fun_prop
      · exact ha.sub contDiffAt_const
      · exact hb.sub contDiffAt_const
  have hs : ContDiffOn ℝ ∞ (rimTransition α β γ δ) S := fun y hy => (info y hy).2.contDiffWithinAt
  exact hs.congr (fun y hy => (info y hy).1)

theorem plumbingChart_same_compat (sign : Fin n → Bool) (k : Fin n) (σ τ η κ α β γ δ : ℝ)
    (hσ : |σ|<portRadius-normalRadius) (hτ : |τ|<portRadius-normalRadius) (hη : 0<η) (hκ : 0<κ) :
    Compat (plumbingChart sign k σ η α β hσ hη) (plumbingChart sign k τ κ γ δ hτ hκ) := by
  refine mem_groupoid_of_pregroupoid.mpr ⟨plumbing_pair_transition sign k σ τ η κ α β γ δ hσ hτ hη hκ,?_⟩
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm]
  exact plumbing_pair_transition sign k τ σ κ η γ δ α β hτ hσ hκ hη

theorem plumbingChart_disjoint (sign : Fin n → Bool) (k l : Fin n) (hkl : k≠l) (σ τ η κ α β γ δ : ℝ)
    (hσ : |σ|<portRadius-normalRadius) (hτ : |τ|<portRadius-normalRadius) (hη : 0<η) (hκ : 0<κ) :
    Disjoint (plumbingChart sign k σ η α β hσ hη).source (plumbingChart sign l τ κ γ δ hτ hκ).source := by
  rw [disjoint_left]
  intro x hx hx'
  rw [plumbingChart_source] at hx hx'
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hx'
  have he := (FiniteKinkPlumbing.isClosedEmbedding_localsInclusion sign).injective (hu.trans hv.symm)
  exact hkl (congrArg Sigma.fst he)

theorem plumbingChart_compat (sign : Fin n → Bool) (k l : Fin n) (σ τ η κ α β γ δ : ℝ)
    (hσ : |σ|<portRadius-normalRadius) (hτ : |τ|<portRadius-normalRadius) (hη : 0<η) (hκ : 0<κ) :
    Compat (plumbingChart sign k σ η α β hσ hη) (plumbingChart sign l τ κ γ δ hτ hκ) := by
  by_cases h : k=l
  · subst l;exact plumbingChart_same_compat sign k σ τ η κ α β γ δ hσ hτ hη hκ
  · exact SmoothStageLead.compat_of_disjoint (plumbingChart_disjoint sign k l h σ τ η κ α β γ δ hσ hτ hη hκ)
end Poincare4D.SBase
