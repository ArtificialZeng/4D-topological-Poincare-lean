import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A7_Interface5D
import Mathlib.Geometry.Manifold.Instances.Sphere

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A7 Non-Vacuity Witness (`step3GeometricDualPackage_A7_nonvacuous`)

Per Lead Decision 8, this module constructs an explicit, concrete, nontrivial inhabitant of
`Step3GeometricDualPackage_A7` on the smooth 4-manifold `S² × S²` (`SphereS2 × SphereS2`),
with TWO spheres (`belt : Unit → ...`, `att : Unit → ...`, cores `S² × {N}` and `{N} × S²`,
intersecting transversely at `(N, N)`) and ONE framed geometric dual sphere each
(`{S} × S²` for `belt ()` and `S² × {S}` for `att ()`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContinuousMap ContDiff Manifold RealInnerProductSpace

section NonVacuityS2xS2

private local instance fact_finrank_euc3_A7 : Fact (Module.finrank ℝ (Euc 3) = 2 + 1) :=
  ⟨by simp [Euc]⟩

private local instance instChartedSpaceSphereS2_A7 : ChartedSpace (Euc 2) SphereS2 :=
  EuclideanSpace.instChartedSpaceSphere (E := Euc 3) (n := 2)

private local instance instIsManifoldSphereS2_A7 : IsManifold (𝓡 2) ω SphereS2 :=
  EuclideanSpace.instIsManifoldSphere (E := Euc 3) (n := 2)

private def euc2ProdToEuc4CLM_A7 : (Euc 2 × Euc 2) →L[ℝ] Euc4 :=
  LinearMap.toContinuousLinearMap
    { toFun := euc2ProdToEuc4
      map_add' := fun p q => by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      map_smul' := fun c p => by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4] }

private def euc4ToEuc2ProdCLM_A7 : Euc4 →L[ℝ] (Euc 2 × Euc 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := euc4ToEuc2Prod
      map_add' := fun x y => by
        refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod])
      map_smul' := fun c x => by
        refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod]) }

private def euc2ProdHomeo4D_A7 : Euc 2 × Euc 2 ≃ₜ Euc4 where
  toFun := euc2ProdToEuc4
  invFun := euc4ToEuc2Prod
  left_inv := euc4ToEuc2Prod_euc2ProdToEuc4
  right_inv := euc2ProdToEuc4_euc4ToEuc2Prod
  continuous_toFun := euc2ProdToEuc4CLM_A7.continuous
  continuous_invFun := euc4ToEuc2ProdCLM_A7.continuous

@[instance_reducible]
def chartedSpaceS2xS2_A7 : ChartedSpace Euc4 (SphereS2 × SphereS2) where
  atlas := {e | ∃ v₁ v₂ : SphereS2,
    e = ((stereographic' 2 v₁).prod (stereographic' 2 v₂)).transHomeomorph euc2ProdHomeo4D_A7}
  chartAt p :=
    ((stereographic' 2 (-p.1)).prod (stereographic' 2 (-p.2))).transHomeomorph euc2ProdHomeo4D_A7
  mem_chart_source p := ⟨by simpa using ne_neg_of_mem_unit_sphere ℝ p.1,
    by simpa using ne_neg_of_mem_unit_sphere ℝ p.2⟩
  chart_mem_atlas p := ⟨-p.1, -p.2, rfl⟩

lemma isManifoldS2xS2_A7 :
    letI : ChartedSpace Euc4 (SphereS2 × SphereS2) := chartedSpaceS2xS2_A7
    IsManifold 𝓘(ℝ, Euc4) ∞ (SphereS2 × SphereS2) := by
  let : ChartedSpace Euc4 (SphereS2 × SphereS2) := chartedSpaceS2xS2_A7
  refine isManifold_of_contDiffOn 𝓘(ℝ, Euc4) ∞ (SphereS2 × SphereS2) ?_
  rintro _ _ ⟨v₁, v₂, rfl⟩ ⟨w₁, w₂, rfl⟩
  have hcd_stereo : ∀ (v w : SphereS2),
      ContDiffOn ℝ ∞ (stereographic' 2 w ∘ (stereographic' 2 v).symm)
        ((stereographic' 2 v).symm ≫ₕ stereographic' 2 w).source := fun v w => by
    let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
      (ne_zero_of_mem_unit_sphere v)).repr
    let U' := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
      (ne_zero_of_mem_unit_sphere w)).repr
    have H₁ : ContDiffOn ℝ ∞ (fun x : Euc 3 => U' (stereoToFun (w : Euc 3) x))
        {x : Euc 3 | innerSL ℝ (w : Euc 3) x ≠ 1} :=
      U'.contDiff.comp_contDiffOn (contDiffOn_stereoToFun (n := ∞))
    have H₂ : ContDiff ℝ ∞ (fun z : Euc 2 => stereoInvFunAux (v : Euc 3) ((U.symm z : (ℝ ∙ (v : Euc 3))ᗮ) : Euc 3)) :=
      (contDiff_stereoInvFunAux (m := ∞)).comp ((ℝ ∙ (v : Euc 3))ᗮ.subtypeL.contDiff.comp U.symm.contDiff)
    refine (H₁.comp H₂.contDiffOn ?_).congr fun _ _ => rfl
    intro z hz
    have hne : (stereographic' 2 v).symm z ≠ w := by
      simpa [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        stereographic'_source, stereographic'_target] using hz
    change innerSL ℝ (w : Euc 3) (((stereographic' 2 v).symm z : SphereS2) : Euc 3) ≠ 1
    intro hEq
    exact hne (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere w)
      (norm_eq_of_mem_sphere ((stereographic' 2 v).symm z))).mp hEq).symm)
  have hcd1 := hcd_stereo v₁ w₁
  have hcd2 := hcd_stereo v₂ w₂
  have hprod : ContDiffOn ℝ ∞
      (fun p : Euc 2 × Euc 2 =>
        (stereographic' 2 w₁ ((stereographic' 2 v₁).symm p.1),
         stereographic' 2 w₂ ((stereographic' 2 v₂).symm p.2)))
      (((stereographic' 2 v₁).symm ≫ₕ stereographic' 2 w₁).source ×ˢ
       ((stereographic' 2 v₂).symm ≫ₕ stereographic' 2 w₂).source) :=
    (hcd1.comp contDiff_fst.contDiffOn fun _ hp => (by exact hp.1)).prodMk
      (hcd2.comp contDiff_snd.contDiffOn fun _ hp => (by exact hp.2))
  have hcomp : ContDiffOn ℝ ∞
      (fun z : Euc4 => euc2ProdToEuc4
        (stereographic' 2 w₁ ((stereographic' 2 v₁).symm (euc4ToEuc2Prod z).1),
         stereographic' 2 w₂ ((stereographic' 2 v₂).symm (euc4ToEuc2Prod z).2)))
      (euc4ToEuc2Prod ⁻¹' (((stereographic' 2 v₁).symm ≫ₕ stereographic' 2 w₁).source ×ˢ
        ((stereographic' 2 v₂).symm ≫ₕ stereographic' 2 w₂).source)) :=
    euc2ProdToEuc4CLM_A7.contDiff.comp_contDiffOn
      (hprod.comp euc4ToEuc2ProdCLM_A7.contDiff.contDiffOn (mapsTo_preimage _ _))
  refine (hcomp.congr fun _ _ => rfl).mono ?_
  intro z hz
  simpa [OpenPartialHomeomorph.transHomeomorph, euc2ProdHomeo4D_A7,
    OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    OpenPartialHomeomorph.prod_source, OpenPartialHomeomorph.prod_symm] using hz

lemma contMDiffOn_S2xS2_of_euc3_A7 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f₁ f₂ : E → Euc 3}
    (hf₁ : ContDiffOn ℝ ∞ f₁ s) (hf₂ : ContDiffOn ℝ ∞ f₂ s)
    (hm₁ : ∀ x ∈ s, f₁ x ∈ SphereS2) (hm₂ : ∀ x ∈ s, f₂ x ∈ SphereS2)
    (g : E → SphereS2 × SphereS2)
    (hg : ∀ x ∈ s, (g x).1.1 = f₁ x ∧ (g x).2.1 = f₂ x) :
    letI : ChartedSpace Euc4 (SphereS2 × SphereS2) := chartedSpaceS2xS2_A7
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Euc4) ∞ g s := by
  let : ChartedSpace Euc4 (SphereS2 × SphereS2) := chartedSpaceS2xS2_A7
  let : IsManifold 𝓘(ℝ, Euc4) ∞ (SphereS2 × SphereS2) := isManifoldS2xS2_A7
  rw [contMDiffOn_iff]
  refine ⟨?_, ?_⟩
  · have hg1 : ContinuousOn (fun x => (g x).1) s :=
      continuousOn_iff_continuous_domRestrict.mpr
        (Continuous.subtype_mk ((hf₁.continuousOn.congr fun x hx => (hg x hx).1).domRestrict) _)
    have hg2 : ContinuousOn (fun x => (g x).2) s :=
      continuousOn_iff_continuous_domRestrict.mpr
        (Continuous.subtype_mk ((hf₂.continuousOn.congr fun x hx => (hg x hx).2).domRestrict) _)
    exact hg1.prodMk hg2
  · intro x y
    simp only [mfld_simps]
    change ContDiffOn ℝ ∞ (chartAt Euc4 y ∘ g) (s ∩ g ⁻¹' (chartAt Euc4 y).source)
    let U₁ := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
      (ne_zero_of_mem_unit_sphere (-y.1))).repr
    let U₂ := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
      (ne_zero_of_mem_unit_sphere (-y.2))).repr
    have h1 : ContDiffOn ℝ ∞ (fun z => U₁ (stereoToFun (-y.1 : Euc 3) (f₁ z)))
        (s ∩ g ⁻¹' (chartAt Euc4 y).source) := by
      refine U₁.contDiff.comp_contDiffOn (contDiffOn_stereoToFun.comp (hf₁.mono inter_subset_left) ?_)
      intro z ⟨hzs, hzsrc⟩
      have hne : (g z).1 ≠ -y.1 := by
        have hsrc' : (g z).1 ∈ (stereographic' 2 (-y.1)).source ∧
            (g z).2 ∈ (stereographic' 2 (-y.2)).source := hzsrc
        simpa [stereographic'_source] using hsrc'.1
      change innerSL ℝ (-y.1 : Euc 3) (f₁ z) ≠ 1
      intro hEq
      have h1_norm : ‖f₁ z‖ = 1 := mem_sphere_zero_iff_norm.mp (hm₁ z hzs)
      have h2_norm : ‖(-y.1 : Euc 3)‖ = 1 := norm_eq_of_mem_sphere (-y.1)
      have hvec : (-y.1 : Euc 3) = f₁ z :=
        (inner_eq_one_iff_of_norm_eq_one h2_norm h1_norm).mp hEq
      exact hne (Subtype.ext ((hg z hzs).1.trans hvec.symm))
    have h2 : ContDiffOn ℝ ∞ (fun z => U₂ (stereoToFun (-y.2 : Euc 3) (f₂ z)))
        (s ∩ g ⁻¹' (chartAt Euc4 y).source) := by
      refine U₂.contDiff.comp_contDiffOn (contDiffOn_stereoToFun.comp (hf₂.mono inter_subset_left) ?_)
      intro z ⟨hzs, hzsrc⟩
      have hne : (g z).2 ≠ -y.2 := by
        have hsrc' : (g z).1 ∈ (stereographic' 2 (-y.1)).source ∧
            (g z).2 ∈ (stereographic' 2 (-y.2)).source := hzsrc
        simpa [stereographic'_source] using hsrc'.2
      change innerSL ℝ (-y.2 : Euc 3) (f₂ z) ≠ 1
      intro hEq
      have h1_norm : ‖f₂ z‖ = 1 := mem_sphere_zero_iff_norm.mp (hm₂ z hzs)
      have h2_norm : ‖(-y.2 : Euc 3)‖ = 1 := norm_eq_of_mem_sphere (-y.2)
      have hvec : (-y.2 : Euc 3) = f₂ z :=
        (inner_eq_one_iff_of_norm_eq_one h2_norm h1_norm).mp hEq
      exact hne (Subtype.ext ((hg z hzs).2.trans hvec.symm))
    refine (euc2ProdToEuc4CLM_A7.contDiff.comp_contDiffOn (h1.prodMk h2)).congr ?_
    intro z ⟨hzs, _⟩
    change euc2ProdToEuc4 (U₁ (stereoToFun (-y.1 : Euc 3) (g z).1.1),
      U₂ (stereoToFun (-y.2 : Euc 3) (g z).2.1)) =
      euc2ProdToEuc4 (U₁ (stereoToFun (-y.1 : Euc 3) (f₁ z)),
        U₂ (stereoToFun (-y.2 : Euc 3) (f₂ z)))
    rw [(hg z hzs).1, (hg z hzs).2]

def southPoleS2_A7 : SphereS2 := -Core.northPoleS2

lemma southPoleS2_A7_ne_north : southPoleS2_A7 ≠ Core.northPoleS2 := by
  intro h
  have h2 : southPoleS2_A7.1 2 = Core.northPoleS2.1 2 := congrArg (fun x : SphereS2 => x.1 2) h
  change -(Core.northPoleS2.1 2) = Core.northPoleS2.1 2 at h2
  have h1 : Core.northPoleS2.1 2 = 1 := rfl
  linarith

private lemma sphereS2HemispherePlus_zero_A7 :
    (⟨sphereS2HemispherePlus 0, sphereS2HemispherePlus_mem_sphere 0⟩ : SphereS2) = Core.northPoleS2 := by
  apply Subtype.ext; ext i; fin_cases i
  · change 2 * (0 : ℝ) / (1 + 0 ^ 2 + 0 ^ 2) = 0; norm_num
  · change 2 * (0 : ℝ) / (1 + 0 ^ 2 + 0 ^ 2) = 0; norm_num
  · change (1 - (0 : ℝ) ^ 2 - 0 ^ 2) / (1 + 0 ^ 2 + 0 ^ 2) = 1; norm_num

private lemma sphereS2HemisphereMinus_zero_A7 :
    (⟨sphereS2HemisphereMinus 0, sphereS2HemisphereMinus_mem_sphere 0⟩ : SphereS2) = southPoleS2_A7 := by
  apply Subtype.ext; ext i; fin_cases i
  · change 2 * (0 : ℝ) / (1 + 0 ^ 2 + 0 ^ 2) = -0; norm_num
  · change 2 * (0 : ℝ) / (1 + 0 ^ 2 + 0 ^ 2) = -0; norm_num
  · change ((0 : ℝ) ^ 2 + 0 ^ 2 - 1) / (1 + 0 ^ 2 + 0 ^ 2) = -1; norm_num

private lemma sphereS2HemispherePlus_inj_A7 : Function.Injective sphereS2HemispherePlus := by
  intro u v h
  have hstU : 0 < stereoDenom u := by unfold stereoDenom; positivity
  have hstV : 0 < stereoDenom v := by unfold stereoDenom; positivity
  have h1z : ∀ w : Euc 2, 1 + sphereS2HemispherePlus w 2 = 2 / stereoDenom w := fun w => by
    change 1 + (1 - w 0 ^ 2 - w 1 ^ 2) / (1 + w 0 ^ 2 + w 1 ^ 2) = 2 / (1 + w 0 ^ 2 + w 1 ^ 2)
    have hst : 1 + w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by positivity
    field_simp [hst]; ring
  have h2eq : 1 + sphereS2HemispherePlus u 2 = 1 + sphereS2HemispherePlus v 2 := by rw [h]
  rw [h1z u, h1z v] at h2eq
  have hst_eq : stereoDenom u = stereoDenom v := by
    have := (div_eq_div_iff hstU.ne' hstV.ne').mp h2eq
    linarith
  ext i; fin_cases i
  · have h0 : sphereS2HemispherePlus u 0 = sphereS2HemispherePlus v 0 := congrArg (fun x => x 0) h
    change 2 * u 0 / stereoDenom u = 2 * v 0 / stereoDenom v at h0
    rw [hst_eq] at h0
    have h0' := (div_left_inj' hstV.ne').mp h0
    change u 0 = v 0; linarith
  · have h1 : sphereS2HemispherePlus u 1 = sphereS2HemispherePlus v 1 := congrArg (fun x => x 1) h
    change 2 * u 1 / stereoDenom u = 2 * v 1 / stereoDenom v at h1
    rw [hst_eq] at h1
    have h1' := (div_left_inj' hstV.ne').mp h1
    change u 1 = v 1; linarith

private lemma sphereS2HemisphereMinus_inj_A7 : Function.Injective sphereS2HemisphereMinus := by
  intro u v h
  have hstU : 0 < stereoDenom u := by unfold stereoDenom; positivity
  have hstV : 0 < stereoDenom v := by unfold stereoDenom; positivity
  have h1z : ∀ w : Euc 2, 1 - sphereS2HemisphereMinus w 2 = 2 / stereoDenom w := fun w => by
    change 1 - (w 0 ^ 2 + w 1 ^ 2 - 1) / (1 + w 0 ^ 2 + w 1 ^ 2) = 2 / (1 + w 0 ^ 2 + w 1 ^ 2)
    have hst : 1 + w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by positivity
    field_simp [hst]; ring
  have h2eq : 1 - sphereS2HemisphereMinus u 2 = 1 - sphereS2HemisphereMinus v 2 := by rw [h]
  rw [h1z u, h1z v] at h2eq
  have hst_eq : stereoDenom u = stereoDenom v := by
    have := (div_eq_div_iff hstU.ne' hstV.ne').mp h2eq
    linarith
  ext i; fin_cases i
  · have h0 : sphereS2HemisphereMinus u 0 = sphereS2HemisphereMinus v 0 := congrArg (fun x => x 0) h
    change 2 * u 0 / stereoDenom u = 2 * v 0 / stereoDenom v at h0
    rw [hst_eq] at h0
    have h0' := (div_left_inj' hstV.ne').mp h0
    change u 0 = v 0; linarith
  · have h1 : sphereS2HemisphereMinus u 1 = sphereS2HemisphereMinus v 1 := congrArg (fun x => x 1) h
    change 2 * u 1 / stereoDenom u = 2 * v 1 / stereoDenom v at h1
    rw [hst_eq] at h1
    have h1' := (div_left_inj' hstV.ne').mp h1
    change u 1 = v 1; linarith

private lemma radNorm_mem_sphere_A7 {x : Euc 3} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ SphereS2 := by
  rw [SphereS2, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (norm_pos_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma contDiffOn_radNorm_A7 :
    ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 => ‖p.1‖⁻¹ • p.1) annularSphereDomain := by
  intro p hp
  have hxne : p.1 ≠ 0 := hp.1
  have hnorm : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => ‖q.1‖) p :=
    (contDiffAt_norm ℝ hxne).comp p contDiffAt_fst
  have hinv : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => ‖q.1‖⁻¹) p :=
    (contDiffAt_inv (𝕜 := ℝ) (norm_ne_zero_iff.mpr hxne)).comp p hnorm
  exact (hinv.smul contDiffAt_fst).contDiffWithinAt

def mkFactorSphere_A7 (swap : Bool) (useMinus : Bool) :
    letI : ChartedSpace Euc4 (SphereS2 × SphereS2) := chartedSpaceS2xS2_A7
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) := isManifoldS2xS2_A7
    AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅ :=
  letI : ChartedSpace Euc4 (SphereS2 × SphereS2) := chartedSpaceS2xS2_A7
  letI : IsManifold (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) := isManifoldS2xS2_A7
  let hemi : Euc 2 → Euc 3 := if useMinus then sphereS2HemisphereMinus else sphereS2HemispherePlus
  have hhemi_mem : ∀ v : Euc 2, hemi v ∈ SphereS2 := fun v => by
    dsimp only [hemi]; split_ifs
    · exact sphereS2HemisphereMinus_mem_sphere v
    · exact sphereS2HemispherePlus_mem_sphere v
  have hhemi_cd : ContDiff ℝ ∞ hemi := by
    dsimp only [hemi]; split_ifs
    · exact contDiff_sphereS2HemisphereMinus
    · exact contDiff_sphereS2HemispherePlus
  have hhemi_inj : Function.Injective hemi := by
    dsimp only [hemi]; split_ifs
    · exact sphereS2HemisphereMinus_inj_A7
    · exact sphereS2HemispherePlus_inj_A7
  let frm : SphereS2 × ClosedD2 → SphereS2 × SphereS2 := fun p =>
    let q : SphereS2 := ⟨hemi p.2.1, hhemi_mem p.2.1⟩
    if swap then (q, p.1) else (p.1, q)
  have hfrm_cont : Continuous frm := by
    have hq : Continuous (fun p : SphereS2 × ClosedD2 => (⟨hemi p.2.1, hhemi_mem p.2.1⟩ : SphereS2)) :=
      Continuous.subtype_mk (hhemi_cd.continuous.comp (continuous_subtype_val.comp continuous_snd)) _
    dsimp only [frm]; split_ifs
    · exact hq.prodMk continuous_fst
    · exact continuous_fst.prodMk hq
  have hfrm_inj : Function.Injective frm := by
    rintro ⟨x₁, v₁⟩ ⟨x₂, v₂⟩ hEq
    dsimp only [frm] at hEq
    split_ifs at hEq
    · have h1 := congrArg (fun p : SphereS2 × SphereS2 => p.1.1) hEq
      have h2 := congrArg Prod.snd hEq
      exact Prod.ext h2 (Subtype.ext (hhemi_inj h1))
    · have h1 := congrArg Prod.fst hEq
      have h2 := congrArg (fun p : SphereS2 × SphereS2 => p.2.1) hEq
      exact Prod.ext h1 (Subtype.ext (hhemi_inj h2))
  let ext : Euc 3 × Euc 2 → SphereS2 × SphereS2 := fun p =>
    if hx : p.1 ≠ 0 then
      let s1 : SphereS2 := ⟨‖p.1‖⁻¹ • p.1, radNorm_mem_sphere_A7 hx⟩
      let s2 : SphereS2 := ⟨hemi p.2, hhemi_mem p.2⟩
      if swap then (s2, s1) else (s1, s2)
    else (Core.northPoleS2, Core.northPoleS2)
  { framing := ⟨frm, hfrm_cont⟩
    disjoint_K := Set.disjoint_empty _
    locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun a _ b _ h => hfrm_inj h⟩
    extMap := ext
    contMDiffOn_extMap := by
      cases swap
      · exact contMDiffOn_S2xS2_of_euc3_A7 contDiffOn_radNorm_A7
          (hhemi_cd.comp contDiff_snd).contDiffOn
          (fun p hp => radNorm_mem_sphere_A7 hp.1) (fun p _ => hhemi_mem p.2) ext
          (fun p hp => by have hne : p.1 ≠ 0 := hp.1; dsimp only [ext]; rw [dite_eq_left hne]; exact ⟨rfl, rfl⟩)
      · exact contMDiffOn_S2xS2_of_euc3_A7
          (hhemi_cd.comp contDiff_snd).contDiffOn contDiffOn_radNorm_A7
          (fun p _ => hhemi_mem p.2) (fun p hp => radNorm_mem_sphere_A7 hp.1) ext
          (fun p hp => by have hne : p.1 ≠ 0 := hp.1; dsimp only [ext]; rw [dite_eq_left hne]; exact ⟨rfl, rfl⟩)
    extMap_eq := fun x v => by
      have hx : x.1 ≠ 0 := by
        intro h0; have h1 := mem_sphere_zero_iff_norm.mp x.2; rw [h0, norm_zero] at h1; norm_num at h1
      have hnorm : ‖x.1‖⁻¹ • x.1 = x.1 := by rw [mem_sphere_zero_iff_norm.mp x.2, inv_one, one_smul]
      dsimp only [ext, frm]; rw [dite_eq_left hx]
      cases swap <;> simp }

def beltS_A7 :
    letI : ChartedSpace Euc4 (SphereS2 × SphereS2) := chartedSpaceS2xS2_A7
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) := isManifoldS2xS2_A7
    AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅ :=
  mkFactorSphere_A7 false false

def attS_A7 :
    letI : ChartedSpace Euc4 (SphereS2 × SphereS2) := chartedSpaceS2xS2_A7
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) := isManifoldS2xS2_A7
    AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅ :=
  mkFactorSphere_A7 true false

def dualBelt_A7 :
    letI : ChartedSpace Euc4 (SphereS2 × SphereS2) := chartedSpaceS2xS2_A7
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) := isManifoldS2xS2_A7
    AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅ :=
  mkFactorSphere_A7 true true

def dualAtt_A7 :
    letI : ChartedSpace Euc4 (SphereS2 × SphereS2) := chartedSpaceS2xS2_A7
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) := isManifoldS2xS2_A7
    AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅ :=
  mkFactorSphere_A7 false true

lemma beltS_A7_core (x : SphereS2) : beltS_A7.core x = (x, Core.northPoleS2) := by
  change (x, ⟨sphereS2HemispherePlus 0, _⟩) = (x, Core.northPoleS2)
  rw [sphereS2HemispherePlus_zero_A7]

lemma attS_A7_core (x : SphereS2) : attS_A7.core x = (Core.northPoleS2, x) := by
  change (⟨sphereS2HemispherePlus 0, _⟩, x) = (Core.northPoleS2, x)
  rw [sphereS2HemispherePlus_zero_A7]

lemma dualBelt_A7_core (x : SphereS2) : dualBelt_A7.core x = (southPoleS2_A7, x) := by
  change (⟨sphereS2HemisphereMinus 0, _⟩, x) = (southPoleS2_A7, x)
  rw [sphereS2HemisphereMinus_zero_A7]

lemma dualAtt_A7_core (x : SphereS2) : dualAtt_A7.core x = (x, southPoleS2_A7) := by
  change (x, ⟨sphereS2HemisphereMinus 0, _⟩) = (x, southPoleS2_A7)
  rw [sphereS2HemisphereMinus_zero_A7]

lemma mkFactorSphere_A7_framing_inj (swap useMinus : Bool) :
    Function.Injective (mkFactorSphere_A7 swap useMinus).framing := by
  rintro ⟨x₁, v₁⟩ ⟨x₂, v₂⟩ hEq
  have h0 := ((mkFactorSphere_A7 swap useMinus).locally_injective (x₁, v₁))
  cases swap <;> cases useMinus
  · have h1 : x₁ = x₂ := congrArg Prod.fst hEq
    have h2 : sphereS2HemispherePlus v₁.1 = sphereS2HemispherePlus v₂.1 :=
      congrArg (fun p : SphereS2 × SphereS2 => p.2.1) hEq
    exact Prod.ext h1 (Subtype.ext (sphereS2HemispherePlus_inj_A7 h2))
  · have h1 : x₁ = x₂ := congrArg Prod.fst hEq
    have h2 : sphereS2HemisphereMinus v₁.1 = sphereS2HemisphereMinus v₂.1 :=
      congrArg (fun p : SphereS2 × SphereS2 => p.2.1) hEq
    exact Prod.ext h1 (Subtype.ext (sphereS2HemisphereMinus_inj_A7 h2))
  · have h1 : sphereS2HemispherePlus v₁.1 = sphereS2HemispherePlus v₂.1 :=
      congrArg (fun p : SphereS2 × SphereS2 => p.1.1) hEq
    have h2 : x₁ = x₂ := congrArg Prod.snd hEq
    exact Prod.ext h2 (Subtype.ext (sphereS2HemispherePlus_inj_A7 h1))
  · have h1 : sphereS2HemisphereMinus v₁.1 = sphereS2HemisphereMinus v₂.1 :=
      congrArg (fun p : SphereS2 × SphereS2 => p.1.1) hEq
    have h2 : x₁ = x₂ := congrArg Prod.snd hEq
    exact Prod.ext h2 (Subtype.ext (sphereS2HemisphereMinus_inj_A7 h1))

private lemma bijective_fderiv_stereo_comp_euc2_A7
    (p₀ : SphereS2) (u₀ : Euc 2) (φ : Euc 2 → Euc 3) (ψ : Euc 3 → Euc 2)
    (hφ_cd : ContDiffAt ℝ ∞ φ u₀)
    (hφ_mem : ∀ u, φ u ∈ SphereS2)
    (hφ_p0 : φ u₀ = p₀.1)
    (hψ_cd : ContDiffAt ℝ ∞ ψ p₀.1)
    (hleft : ∀ᶠ u in 𝓝 u₀, ψ (φ u) = u) :
    Function.Bijective (fderiv ℝ (fun u : Euc 2 =>
      stereographic' 2 (-p₀) ⟨φ u, hφ_mem u⟩) u₀) := by
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (ne_zero_of_mem_unit_sphere (-p₀))).repr
  let f : Euc 2 → Euc 2 := fun u => stereographic' 2 (-p₀) ⟨φ u, hφ_mem u⟩
  let g : Euc 2 → Euc 2 := fun y => ψ ((stereographic' 2 (-p₀)).symm y : Euc 3)
  have hf_eq : ∀ᶠ u in 𝓝 u₀, f u = U (stereoToFun (-p₀ : Euc 3) (φ u)) :=
    Filter.Eventually.of_forall fun _ => rfl
  have hf_diff : DifferentiableAt ℝ f u₀ := by
    have hst : ContDiffAt ℝ ∞ (stereoToFun (-p₀ : Euc 3)) (φ u₀) := by
      refine (contDiffOn_stereoToFun (n := ∞)).contDiffAt (isOpen_ne.preimage (innerSL ℝ (-p₀ : Euc 3)).continuous |>.mem_nhds ?_)
      rw [hφ_p0]
      change inner ℝ (-p₀ : Euc 3) (p₀ : Euc 3) ≠ 1
      rw [inner_neg_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp p₀.2]
      norm_num
    exact (U.contDiff.contDiffAt.comp _ (hst.comp u₀ hφ_cd)).differentiableAt (by simp)
  have hf0 : f u₀ = 0 := by
    have hp : (⟨φ u₀, hφ_mem u₀⟩ : SphereS2) = p₀ := Subtype.ext hφ_p0
    change stereographic' 2 (-p₀) ⟨φ u₀, hφ_mem u₀⟩ = 0
    rw [hp]; dsimp only [stereographic']
    rw [OpenPartialHomeomorph.trans_apply, stereographic_neg_apply]
    exact U.map_zero
  have hg_diff : DifferentiableAt ℝ g (f u₀) := by
    rw [hf0]
    have hsym : ContDiffAt ℝ ∞ (fun y : Euc 2 => ((stereographic' 2 (-p₀)).symm y : Euc 3)) 0 :=
      ((contDiff_stereoInvFunAux (m := ∞)).comp ((ℝ ∙ (-p₀ : Euc 3))ᗮ.subtypeL.contDiff.comp U.symm.contDiff)).contDiffAt
    have hsym0 : ((stereographic' 2 (-p₀)).symm 0 : Euc 3) = p₀.1 := by
      have h1 : (stereographic' 2 (-p₀)).symm (stereographic' 2 (-p₀) p₀) = p₀ :=
        (stereographic' 2 (-p₀)).left_inv (by simpa using ne_neg_of_mem_unit_sphere ℝ p₀)
      have h2 : stereographic' 2 (-p₀) p₀ = 0 := by
        dsimp only [stereographic']; rw [OpenPartialHomeomorph.trans_apply, stereographic_neg_apply]; exact U.map_zero
      rw [h2] at h1; exact congrArg Subtype.val h1
    have hψ_at : ContDiffAt ℝ ∞ ψ ((stereographic' 2 (-p₀)).symm 0 : Euc 3) := by
      rw [hsym0]; exact hψ_cd
    exact (hψ_at.comp (0 : Euc 2) hsym).differentiableAt (by simp)
  have hcomp_ev : (g ∘ f) =ᶠ[𝓝 u₀] id := by
    have hne_ev : ∀ᶠ u in 𝓝 u₀, φ u ≠ (-p₀ : Euc 3) :=
      hφ_cd.continuousAt.eventually (isOpen_ne.mem_nhds (by
        rw [hφ_p0]; exact fun h => ne_neg_of_mem_unit_sphere ℝ p₀ (Subtype.ext h)))
    filter_upwards [hleft, hne_ev] with u hu hne
    have hne' : (⟨φ u, hφ_mem u⟩ : SphereS2) ≠ -p₀ := fun h => hne (congrArg Subtype.val h)
    change ψ (((stereographic' 2 (-p₀)).symm (stereographic' 2 (-p₀) ⟨φ u, hφ_mem u⟩) : SphereS2) : Euc 3) = u
    rw [(stereographic' 2 (-p₀)).left_inv (by simpa [stereographic'_source] using hne')]
    exact hu
  have hfd_comp : (fderiv ℝ g (f u₀)).comp (fderiv ℝ f u₀) = ContinuousLinearMap.id ℝ (Euc 2) := by
    rw [← (hg_diff.hasFDerivAt.comp u₀ hf_diff.hasFDerivAt).fderiv, hcomp_ev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ f u₀) := fun a b hab => by
    have ha := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a) hfd_comp
    have hb := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L b) hfd_comp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, ← hb, hab]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma mkFactorSphere_A7_bijective_fderiv (swap useMinus : Bool) (x : SphereS2) (v : ClosedD2) :
    letI : ChartedSpace Euc4 (SphereS2 × SphereS2) := chartedSpaceS2xS2_A7
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) := isManifoldS2xS2_A7
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((mkFactorSphere_A7 swap useMinus).framing (x, v)) ∘
        annularSphereLocalFramedMap4D (mkFactorSphere_A7 swap useMinus) x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  let : ChartedSpace Euc4 (SphereS2 × SphereS2) := chartedSpaceS2xS2_A7
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) := isManifoldS2xS2_A7
  let hemi : Euc 2 → Euc 3 := if useMinus then sphereS2HemisphereMinus else sphereS2HemispherePlus
  have hhemi_mem : ∀ w : Euc 2, hemi w ∈ SphereS2 := fun w => by
    dsimp only [hemi]; split_ifs
    · exact sphereS2HemisphereMinus_mem_sphere w
    · exact sphereS2HemispherePlus_mem_sphere w
  have hhemi_cd : ContDiff ℝ ∞ hemi := by
    dsimp only [hemi]; split_ifs
    · exact contDiff_sphereS2HemisphereMinus
    · exact contDiff_sphereS2HemispherePlus
  let q : SphereS2 := ⟨hemi v.1, hhemi_mem v.1⟩
  have hsq : ∀ y : SphereS2, y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 = 1 := fun y => by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp y.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  -- Left inverse `ψ_plus` for `sphereS2HemispherePlus` and `ψ_minus` for `sphereS2HemisphereMinus`
  let ψPlus : Euc 3 → Euc 2 := fun y => WithLp.toLp 2 ![y 0 / (1 + y 2), y 1 / (1 + y 2)]
  let ψMinus : Euc 3 → Euc 2 := fun y => WithLp.toLp 2 ![y 0 / (1 - y 2), y 1 / (1 - y 2)]
  let ψMinusOr : Euc 3 → Euc 2 := fun y => WithLp.toLp 2 ![y 0 / (1 - y 2), -(y 1 / (1 - y 2))]
  have hψPlus_cd : ∀ y : Euc 3, 1 + y 2 ≠ 0 → ContDiffAt ℝ ∞ ψPlus y := fun y hy => by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun k => ?_)
    fin_cases k
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.div
        (contDiffAt_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hy
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.div
        (contDiffAt_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hy
  have hψMinus_cd : ∀ y : Euc 3, 1 - y 2 ≠ 0 → ContDiffAt ℝ ∞ ψMinus y := fun y hy => by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun k => ?_)
    fin_cases k
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.div
        (contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hy
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.div
        (contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hy
  have hψMinusOr_cd : ∀ y : Euc 3, 1 - y 2 ≠ 0 → ContDiffAt ℝ ∞ ψMinusOr y := fun y hy => by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun k => ?_)
    fin_cases k
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.div
        (contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hy
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.div
        (contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hy).neg
  have hψPlus_left : ∀ u : Euc 2, ψPlus (sphereS2HemispherePlus u) = u := fun u => by
    have hst : 0 < stereoDenom u := by unfold stereoDenom; positivity
    have h1z : 1 + sphereS2HemispherePlus u 2 = 2 / stereoDenom u := by
      change 1 + (1 - u 0 ^ 2 - u 1 ^ 2) / (1 + u 0 ^ 2 + u 1 ^ 2) = 2 / (1 + u 0 ^ 2 + u 1 ^ 2)
      have hst' : 1 + u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by positivity
      field_simp [hst']; ring
    ext i; fin_cases i
    · change sphereS2HemispherePlus u 0 / (1 + sphereS2HemispherePlus u 2) = u 0
      rw [h1z]; change (2 * u 0 / stereoDenom u) / (2 / stereoDenom u) = u 0; field_simp [hst.ne']
    · change sphereS2HemispherePlus u 1 / (1 + sphereS2HemispherePlus u 2) = u 1
      rw [h1z]; change (2 * u 1 / stereoDenom u) / (2 / stereoDenom u) = u 1; field_simp [hst.ne']
  have hψMinus_left : ∀ u : Euc 2, ψMinus (sphereS2HemisphereMinus u) = u := fun u => by
    have hst : 0 < stereoDenom u := by unfold stereoDenom; positivity
    have h1z : 1 - sphereS2HemisphereMinus u 2 = 2 / stereoDenom u := by
      change 1 - (u 0 ^ 2 + u 1 ^ 2 - 1) / (1 + u 0 ^ 2 + u 1 ^ 2) = 2 / (1 + u 0 ^ 2 + u 1 ^ 2)
      have hst' : 1 + u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by positivity
      field_simp [hst']; ring
    ext i; fin_cases i
    · change sphereS2HemisphereMinus u 0 / (1 - sphereS2HemisphereMinus u 2) = u 0
      rw [h1z]; change (2 * u 0 / stereoDenom u) / (2 / stereoDenom u) = u 0; field_simp [hst.ne']
    · change sphereS2HemisphereMinus u 1 / (1 - sphereS2HemisphereMinus u 2) = u 1
      rw [h1z]; change (2 * u 1 / stereoDenom u) / (2 / stereoDenom u) = u 1; field_simp [hst.ne']
  have hbij1 : Function.Bijective (fderiv ℝ (fun u : Euc 2 =>
      stereographic' 2 (-x) ⟨sphereLocalParam4D x u, sphereLocalParam4D_mem_sphere x u⟩) (sphereLocalCoord4D x)) := by
    by_cases h0 : 0 ≤ x.1 2
    · have hparam : sphereLocalParam4D x = sphereS2HemispherePlus := by
        funext u; simp [sphereLocalParam4D, h0]
      exact bijective_fderiv_stereo_comp_euc2_A7 x (sphereLocalCoord4D x)
        (sphereLocalParam4D x) ψPlus (by rw [hparam]; exact contDiff_sphereS2HemispherePlus.contDiffAt)
        (sphereLocalParam4D_mem_sphere x) (sphereLocalParam4D_apply_coord x)
        (hψPlus_cd x.1 (by linarith)) (Filter.Eventually.of_forall fun u => by rw [hparam]; exact hψPlus_left u)
    · push Not at h0
      have hparam : sphereLocalParam4D x = sphereS2HemisphereMinusOriented := by
        funext u; simp [sphereLocalParam4D, h0.not_ge]
      have hcd_m : ContDiff ℝ ∞ sphereS2HemisphereMinusOriented := by
        refine contDiff_sphereS2HemisphereMinus.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_))
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg
      exact bijective_fderiv_stereo_comp_euc2_A7 x (sphereLocalCoord4D x)
        (sphereLocalParam4D x) ψMinusOr (by rw [hparam]; exact hcd_m.contDiffAt)
        (sphereLocalParam4D_mem_sphere x) (sphereLocalParam4D_apply_coord x)
        (hψMinusOr_cd x.1 (by linarith)) (Filter.Eventually.of_forall fun u => by
          rw [hparam]
          have h1 := hψMinus_left (WithLp.toLp 2 ![u 0, -u 1])
          ext i; fin_cases i
          · change sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 0 /
              (1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 2) = u 0
            exact congrArg (fun w : Euc 2 => w 0) h1
          · have h2 := congrArg (fun w : Euc 2 => w 1) h1
            change -(sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 1 /
              (1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 2)) = u 1
            change sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 1 /
              (1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 2) = -u 1 at h2
            linarith)
  have hbij2 : Function.Bijective (fderiv ℝ (fun w : Euc 2 =>
      stereographic' 2 (-q) ⟨hemi w, hhemi_mem w⟩) v.1) := by
    cases useMinus
    · have hst : 0 < stereoDenom v.1 := by unfold stereoDenom; positivity
      have hden : 1 + q.1 2 ≠ 0 := by
        change 1 + (1 - v.1 0 ^ 2 - v.1 1 ^ 2) / stereoDenom v.1 ≠ 0
        have : 1 + (1 - v.1 0 ^ 2 - v.1 1 ^ 2) / stereoDenom v.1 = 2 / stereoDenom v.1 := by
          unfold stereoDenom; field_simp [hst.ne']; ring
        rw [this]; positivity
      exact bijective_fderiv_stereo_comp_euc2_A7 q v.1 hemi ψPlus hhemi_cd.contDiffAt hhemi_mem rfl
        (hψPlus_cd q.1 hden) (Filter.Eventually.of_forall hψPlus_left)
    · have hst : 0 < stereoDenom v.1 := by unfold stereoDenom; positivity
      have hden : 1 - q.1 2 ≠ 0 := by
        change 1 - (v.1 0 ^ 2 + v.1 1 ^ 2 - 1) / stereoDenom v.1 ≠ 0
        have : 1 - (v.1 0 ^ 2 + v.1 1 ^ 2 - 1) / stereoDenom v.1 = 2 / stereoDenom v.1 := by
          unfold stereoDenom; field_simp [hst.ne']; ring
        rw [this]; positivity
      exact bijective_fderiv_stereo_comp_euc2_A7 q v.1 hemi ψMinus hhemi_cd.contDiffAt hhemi_mem rfl
        (hψMinus_cd q.1 hden) (Filter.Eventually.of_forall hψMinus_left)
  let f₁ : Euc 2 → Euc 2 := fun u => stereographic' 2 (-x) ⟨sphereLocalParam4D x u, sphereLocalParam4D_mem_sphere x u⟩
  let f₂ : Euc 2 → Euc 2 := fun w => stereographic' 2 (-q) ⟨hemi w, hhemi_mem w⟩
  have hf1_diff : DifferentiableAt ℝ f₁ (sphereLocalCoord4D x) := by
    have hcd1 : ContDiffAt ℝ ∞ (sphereLocalParam4D x) (sphereLocalCoord4D x) := by
      unfold sphereLocalParam4D; split_ifs
      · exact contDiff_sphereS2HemispherePlus.contDiffAt
      · refine (contDiff_sphereS2HemisphereMinus.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_))).contDiffAt
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg
    let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 (ne_zero_of_mem_unit_sphere (-x))).repr
    have hst : ContDiffAt ℝ ∞ (stereoToFun (-x : Euc 3)) (sphereLocalParam4D x (sphereLocalCoord4D x)) := by
      refine (contDiffOn_stereoToFun (n := ∞)).contDiffAt (isOpen_ne.preimage (innerSL ℝ (-x : Euc 3)).continuous |>.mem_nhds ?_)
      rw [sphereLocalParam4D_apply_coord x]
      change inner ℝ (-x : Euc 3) (x : Euc 3) ≠ 1
      rw [inner_neg_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.2]; norm_num
    exact (U.contDiff.contDiffAt.comp _ (hst.comp _ hcd1)).differentiableAt (by simp)
  have hf2_diff : DifferentiableAt ℝ f₂ v.1 := by
    let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 (ne_zero_of_mem_unit_sphere (-q))).repr
    have hst : ContDiffAt ℝ ∞ (stereoToFun (-q : Euc 3)) (hemi v.1) := by
      refine (contDiffOn_stereoToFun (n := ∞)).contDiffAt (isOpen_ne.preimage (innerSL ℝ (-q : Euc 3)).continuous |>.mem_nhds ?_)
      change inner ℝ (-q : Euc 3) (q : Euc 3) ≠ 1
      rw [inner_neg_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp q.2]; norm_num
    exact (U.contDiff.contDiffAt.comp _ (hst.comp _ hhemi_cd.contDiffAt)).differentiableAt (by simp)
  have hcomp_eq : (chartAt Euc4 ((mkFactorSphere_A7 swap useMinus).framing (x, v)) ∘
      annularSphereLocalFramedMap4D (mkFactorSphere_A7 swap useMinus) x) =
      fun z : Euc4 =>
        let p := euc4ToEuc2Prod z
        euc2ProdToEuc4 (if swap then (f₂ p.2, f₁ p.1) else (f₁ p.1, f₂ p.2)) := by
    funext z
    have hne : sphereLocalParam4D x (euc4ToEuc2Prod z).1 ≠ 0 := by
      intro h0
      have h1 := mem_sphere_zero_iff_norm.mp (sphereLocalParam4D_mem_sphere x (euc4ToEuc2Prod z).1)
      rw [h0, norm_zero] at h1; norm_num at h1
    have hnorm : ‖sphereLocalParam4D x (euc4ToEuc2Prod z).1‖⁻¹ • sphereLocalParam4D x (euc4ToEuc2Prod z).1 =
        sphereLocalParam4D x (euc4ToEuc2Prod z).1 := by
      rw [mem_sphere_zero_iff_norm.mp (sphereLocalParam4D_mem_sphere x (euc4ToEuc2Prod z).1), inv_one, one_smul]
    change (chartAt Euc4 ((mkFactorSphere_A7 swap useMinus).framing (x, v)))
      ((mkFactorSphere_A7 swap useMinus).extMap (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) = _
    cases swap <;> (simp [mkFactorSphere_A7, chartedSpaceS2xS2_A7, euc2ProdHomeo4D_A7, hne, hnorm, hemi, q, f₁, f₂]; rfl)
  rw [hcomp_eq]
  let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
  have hz₀ : euc4ToEuc2Prod z₀ = (sphereLocalCoord4D x, v.1) := euc4ToEuc2Prod_euc2ProdToEuc4 _
  let L₁ : Euc 2 →L[ℝ] Euc 2 := fderiv ℝ f₁ (sphereLocalCoord4D x)
  let L₂ : Euc 2 →L[ℝ] Euc 2 := fderiv ℝ f₂ v.1
  have he4_bij : Function.Bijective euc2ProdToEuc4CLM_A7 :=
    ⟨Function.LeftInverse.injective euc4ToEuc2Prod_euc2ProdToEuc4,
     Function.RightInverse.surjective euc2ProdToEuc4_euc4ToEuc2Prod⟩
  have he2_bij : Function.Bijective euc4ToEuc2ProdCLM_A7 :=
    ⟨Function.LeftInverse.injective euc2ProdToEuc4_euc4ToEuc2Prod,
     Function.RightInverse.surjective euc4ToEuc2Prod_euc2ProdToEuc4⟩
  cases swap
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hfd : HasFDerivAt (fun z : Euc4 => euc2ProdToEuc4 (f₁ (euc4ToEuc2Prod z).1, f₂ (euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4CLM_A7.comp ((L₁.prodMap L₂).comp euc4ToEuc2ProdCLM_A7)) z₀ := by
      have h1 : HasFDerivAt (fun p : Euc 2 × Euc 2 => (f₁ p.1, f₂ p.2)) (L₁.prodMap L₂) (euc4ToEuc2Prod z₀) := by
        rw [hz₀]; exact HasFDerivAt.prodMap (sphereLocalCoord4D x, v.1) hf1_diff.hasFDerivAt hf2_diff.hasFDerivAt
      exact euc2ProdToEuc4CLM_A7.hasFDerivAt.comp z₀ (h1.comp z₀ euc4ToEuc2ProdCLM_A7.hasFDerivAt)
    rw [hfd.fderiv]
    have hprod_bij : Function.Bijective (L₁.prodMap L₂) :=
      ⟨fun a b hab => Prod.ext (hbij1.1 (congrArg Prod.fst hab)) (hbij2.1 (congrArg Prod.snd hab)),
       fun y => by obtain ⟨a, ha⟩ := hbij1.2 y.1; obtain ⟨b, hb⟩ := hbij2.2 y.2; exact ⟨(a, b), Prod.ext ha hb⟩⟩
    exact he4_bij.comp (hprod_bij.comp he2_bij)
  · simp only [↓reduceIte]
    let swapCLM : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2) :=
      (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).prod (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))
    have hswap_bij : Function.Bijective swapCLM :=
      ⟨fun a b hab => Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab),
       fun y => ⟨(y.2, y.1), rfl⟩⟩
    have hfd : HasFDerivAt (fun z : Euc4 => euc2ProdToEuc4 (f₂ (euc4ToEuc2Prod z).2, f₁ (euc4ToEuc2Prod z).1))
        (euc2ProdToEuc4CLM_A7.comp (swapCLM.comp ((L₁.prodMap L₂).comp euc4ToEuc2ProdCLM_A7))) z₀ := by
      have h1 : HasFDerivAt (fun p : Euc 2 × Euc 2 => (f₁ p.1, f₂ p.2)) (L₁.prodMap L₂) (euc4ToEuc2Prod z₀) := by
        rw [hz₀]; exact HasFDerivAt.prodMap (sphereLocalCoord4D x, v.1) hf1_diff.hasFDerivAt hf2_diff.hasFDerivAt
      exact euc2ProdToEuc4CLM_A7.hasFDerivAt.comp z₀
        (swapCLM.hasFDerivAt.comp z₀ (h1.comp z₀ euc4ToEuc2ProdCLM_A7.hasFDerivAt))
    rw [hfd.fderiv]
    have hprod_bij : Function.Bijective (L₁.prodMap L₂) :=
      ⟨fun a b hab => Prod.ext (hbij1.1 (congrArg Prod.fst hab)) (hbij2.1 (congrArg Prod.snd hab)),
       fun y => by obtain ⟨a, ha⟩ := hbij1.2 y.1; obtain ⟨b, hb⟩ := hbij2.2 y.2; exact ⟨(a, b), Prod.ext ha hb⟩⟩
    exact he4_bij.comp (hswap_bij.comp (hprod_bij.comp he2_bij))

private lemma sphereReflectTo_southPole_A7 (v : Euc 3) :
    sphereReflectTo southPoleS2_A7 v = WithLp.toLp 2 ![v 0, v 1, -v 2] := by
  have hne : southPoleS2_A7.1 ≠ Core.northPoleS2.1 := fun h => southPoleS2_A7_ne_north (Subtype.ext h)
  unfold sphereReflectTo; rw [ite_eq_right hne]
  have hw0 : (southPoleS2_A7.1 - Core.northPoleS2.1) 0 = 0 := by
    change -(0 : ℝ) - 0 = 0; norm_num
  have hw1 : (southPoleS2_A7.1 - Core.northPoleS2.1) 1 = 0 := by
    change -(0 : ℝ) - 0 = 0; norm_num
  have hw2 : (southPoleS2_A7.1 - Core.northPoleS2.1) 2 = -2 := by
    change -(1 : ℝ) - 1 = -2; norm_num
  have hwnorm : ‖southPoleS2_A7.1 - Core.northPoleS2.1‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, hw0, hw1, hw2]; norm_num
  have hinner : inner ℝ v (southPoleS2_A7.1 - Core.northPoleS2.1) = -2 * v 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [star_trivial, hw0, hw1, hw2]; ring
  ext i; fin_cases i
  · change v 0 - (2 * inner ℝ v (southPoleS2_A7.1 - Core.northPoleS2.1) /
      ‖southPoleS2_A7.1 - Core.northPoleS2.1‖ ^ 2) * (southPoleS2_A7.1 - Core.northPoleS2.1) 0 = v 0
    rw [hw0]; ring
  · change v 1 - (2 * inner ℝ v (southPoleS2_A7.1 - Core.northPoleS2.1) /
      ‖southPoleS2_A7.1 - Core.northPoleS2.1‖ ^ 2) * (southPoleS2_A7.1 - Core.northPoleS2.1) 1 = v 1
    rw [hw1]; ring
  · change v 2 - (2 * inner ℝ v (southPoleS2_A7.1 - Core.northPoleS2.1) /
      ‖southPoleS2_A7.1 - Core.northPoleS2.1‖ ^ 2) * (southPoleS2_A7.1 - Core.northPoleS2.1) 2 = -v 2
    rw [hw2, hinner, hwnorm]; ring

private def embXY_A7 (vPole : Euc 3) (hv0 : vPole 0 = 0) (hv1 : vPole 1 = 0) :
    Euc 2 →L[ℝ] (ℝ ∙ vPole)ᗮ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => ⟨WithLp.toLp 2 ![2 * u 0, 2 * u 1, 0], by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp only [star_trivial]
        change vPole 0 * (2 * u 0) + vPole 1 * (2 * u 1) + vPole 2 * 0 = 0
        rw [hv0, hv1]; ring⟩
      map_add' := fun u w => by
        apply Subtype.ext; ext i; fin_cases i
        · change 2 * (u 0 + w 0) = 2 * u 0 + 2 * w 0; ring
        · change 2 * (u 1 + w 1) = 2 * u 1 + 2 * w 1; ring
        · change (0 : ℝ) = 0 + 0; ring
      map_smul' := fun c u => by
        apply Subtype.ext; ext i; fin_cases i
        · change 2 * (c * u 0) = c * (2 * u 0); ring
        · change 2 * (c * u 1) = c * (2 * u 1); ring
        · change (0 : ℝ) = c * 0; ring }

private lemma surjective_embXY_A7 (vPole : Euc 3) (hv0 : vPole 0 = 0) (hv1 : vPole 1 = 0)
    (hv2 : vPole 2 ≠ 0) : Function.Surjective (embXY_A7 vPole hv0 hv1) := by
  intro w
  refine ⟨WithLp.toLp 2 ![w.1 0 / 2, w.1 1 / 2], Subtype.ext ?_⟩
  have hw2 : w.1 2 = 0 := by
    have h0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h0
    simp only [star_trivial, hv0, hv1, zero_mul, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_left hv2
  ext i; fin_cases i
  · change 2 * (w.1 0 / 2) = w.1 0; ring
  · change 2 * (w.1 1 / 2) = w.1 1; ring
  · change (0 : ℝ) = w.1 2; exact hw2.symm

private lemma stereoToFun_north_reflect_south_A7 (u : Euc 2) :
    stereoToFun Core.northPoleS2.1 (sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus u)) =
      embXY_A7 Core.northPoleS2.1 rfl rfl u := by
  have hst : 0 < stereoDenom u := by unfold stereoDenom; positivity
  let y := sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus u)
  have hy0 : y 0 = 2 * u 0 / stereoDenom u := by
    dsimp only [y]; rw [sphereReflectTo_southPole_A7]; rfl
  have hy1 : y 1 = 2 * u 1 / stereoDenom u := by
    dsimp only [y]; rw [sphereReflectTo_southPole_A7]; rfl
  have hy2 : y 2 = -((1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u) := by
    dsimp only [y]; rw [sphereReflectTo_southPole_A7]; rfl
  have hinner : innerSL ℝ Core.northPoleS2.1 y = y 2 := by
    change inner ℝ Core.northPoleS2.1 y = y 2
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [star_trivial]
    change y 0 * 0 + y 1 * 0 + y 2 * 1 = y 2; ring
  have hden : 1 - innerSL ℝ Core.northPoleS2.1 y = 2 / stereoDenom u := by
    rw [hinner, hy2]; unfold stereoDenom; field_simp [hst.ne']; ring
  have hproj : ((ℝ ∙ Core.northPoleS2.1)ᗮ.orthogonalProjectionOnto y : Euc 3) =
      WithLp.toLp 2 ![y 0, y 1, 0] := by
    have hsplit := (ℝ ∙ Core.northPoleS2.1).starProjection_add_starProjection_orthogonal y
    have hpar : ((ℝ ∙ Core.northPoleS2.1).starProjection y : Euc 3) =
        y 2 • Core.northPoleS2.1 := by
      rw [Submodule.starProjection_unit_singleton ℝ (mem_sphere_zero_iff_norm.mp Core.northPoleS2.2) y]
      have : inner ℝ Core.northPoleS2.1 y = y 2 := hinner
      rw [this]
    have horth : ((ℝ ∙ Core.northPoleS2.1)ᗮ.orthogonalProjectionOnto y : Euc 3) =
        y - y 2 • Core.northPoleS2.1 := by
      have : ((ℝ ∙ Core.northPoleS2.1)ᗮ.orthogonalProjectionOnto y : Euc 3) =
          (ℝ ∙ Core.northPoleS2.1)ᗮ.starProjection y := rfl
      rw [this, ← hpar]
      exact eq_sub_of_add_eq' hsplit
    rw [horth]
    ext i; fin_cases i
    · change y 0 - y 2 * 0 = y 0; ring
    · change y 1 - y 2 * 0 = y 1; ring
    · change y 2 - y 2 * 1 = 0; ring
  apply Subtype.ext
  change (2 / (1 - innerSL ℝ Core.northPoleS2.1 y)) •
    ((ℝ ∙ Core.northPoleS2.1)ᗮ.orthogonalProjectionOnto y : Euc 3) = WithLp.toLp 2 ![2 * u 0, 2 * u 1, 0]
  rw [hden, hproj]
  ext i; fin_cases i
  · change (2 / (2 / stereoDenom u)) * y 0 = 2 * u 0
    rw [hy0]; field_simp [hst.ne']
  · change (2 / (2 / stereoDenom u)) * y 1 = 2 * u 1
    rw [hy1]; field_simp [hst.ne']
  · change (2 / (2 / stereoDenom u)) * 0 = 0; ring

private lemma stereoToFun_south_reflect_north_A7 (v : Euc 2) :
    stereoToFun southPoleS2_A7.1 (sphereReflectTo Core.northPoleS2 (sphereS2HemispherePlus v)) =
      embXY_A7 southPoleS2_A7.1 (by change -(0 : ℝ) = 0; norm_num)
        (by change -(0 : ℝ) = 0; norm_num) v := by
  have hst : 0 < stereoDenom v := by unfold stereoDenom; positivity
  have hrefl : sphereReflectTo Core.northPoleS2 (sphereS2HemispherePlus v) = sphereS2HemispherePlus v := by
    unfold sphereReflectTo; simp
  rw [hrefl]
  let y := sphereS2HemispherePlus v
  have hy0 : y 0 = 2 * v 0 / stereoDenom v := rfl
  have hy1 : y 1 = 2 * v 1 / stereoDenom v := rfl
  have hy2 : y 2 = (1 - v 0 ^ 2 - v 1 ^ 2) / stereoDenom v := rfl
  have hinner : innerSL ℝ southPoleS2_A7.1 y = -y 2 := by
    change inner ℝ southPoleS2_A7.1 y = -y 2
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [star_trivial]
    change y 0 * (-(0 : ℝ)) + y 1 * (-(0 : ℝ)) + y 2 * (-(1 : ℝ)) = -y 2; ring
  have hden : 1 - innerSL ℝ southPoleS2_A7.1 y = 2 / stereoDenom v := by
    rw [hinner, hy2]; unfold stereoDenom; field_simp [hst.ne']; ring
  have hproj : ((ℝ ∙ southPoleS2_A7.1)ᗮ.orthogonalProjectionOnto y : Euc 3) =
      WithLp.toLp 2 ![y 0, y 1, 0] := by
    have hsplit := (ℝ ∙ southPoleS2_A7.1).starProjection_add_starProjection_orthogonal y
    have hpar : ((ℝ ∙ southPoleS2_A7.1).starProjection y : Euc 3) =
        (-y 2) • southPoleS2_A7.1 := by
      rw [Submodule.starProjection_unit_singleton ℝ (mem_sphere_zero_iff_norm.mp southPoleS2_A7.2) y]
      have : inner ℝ southPoleS2_A7.1 y = -y 2 := hinner
      rw [this]
    have horth : ((ℝ ∙ southPoleS2_A7.1)ᗮ.orthogonalProjectionOnto y : Euc 3) =
        y - (-y 2) • southPoleS2_A7.1 := by
      have : ((ℝ ∙ southPoleS2_A7.1)ᗮ.orthogonalProjectionOnto y : Euc 3) =
          (ℝ ∙ southPoleS2_A7.1)ᗮ.starProjection y := rfl
      rw [this, ← hpar]
      exact eq_sub_of_add_eq' hsplit
    rw [horth]
    ext i; fin_cases i
    · change y 0 - (-y 2) * (-(0 : ℝ)) = y 0; ring
    · change y 1 - (-y 2) * (-(0 : ℝ)) = y 1; ring
    · change y 2 - (-y 2) * (-(1 : ℝ)) = 0; ring
  apply Subtype.ext
  change (2 / (1 - innerSL ℝ southPoleS2_A7.1 y)) •
    ((ℝ ∙ southPoleS2_A7.1)ᗮ.orthogonalProjectionOnto y : Euc 3) = WithLp.toLp 2 ![2 * v 0, 2 * v 1, 0]
  rw [hden, hproj]
  ext i; fin_cases i
  · change (2 / (2 / stereoDenom v)) * y 0 = 2 * v 0
    rw [hy0]; field_simp [hst.ne']
  · change (2 / (2 / stereoDenom v)) * y 1 = 2 * v 1
    rw [hy1]; field_simp [hst.ne']
  · change (2 / (2 / stereoDenom v)) * 0 = 0; ring

/-- **Non-Vacuity Witness for `Step3GeometricDualPackage_A7` (Lead Decision 8)**:
Explicit inhabitant on `M = S² × S²` with two spheres (`belt () = S² × {N}`,
`att () = {N} × S²`, nonempty index types `ι = Unit`, `κ = Unit`) and one framed
transverse geometric dual sphere each (`{S} × S²` and `S² × {S}`). -/
theorem step3GeometricDualPackage_A7_nonvacuous :
    letI : ChartedSpace Euc4 (SphereS2 × SphereS2) := chartedSpaceS2xS2_A7
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) := isManifoldS2xS2_A7
    ∃ (belt : Unit → AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅)
      (att : Unit → AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅),
      Nonempty (Step3GeometricDualPackage_A7 belt att) := by
  let : ChartedSpace Euc4 (SphereS2 × SphereS2) := chartedSpaceS2xS2_A7
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) := isManifoldS2xS2_A7
  let beltS : AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅ := mkFactorSphere_A7 false false
  let attS : AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅ := mkFactorSphere_A7 true false
  let dualBelt : AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅ := mkFactorSphere_A7 true true
  let dualAtt : AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅ := mkFactorSphere_A7 false true
  let belt : Unit → AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅ := fun _ => beltS
  let att : Unit → AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅ := fun _ => attS
  have hbelt_core : ∀ x : SphereS2, beltS.core x = (x, Core.northPoleS2) := fun x => by
    change (x, ⟨sphereS2HemispherePlus 0, _⟩) = (x, Core.northPoleS2)
    rw [sphereS2HemispherePlus_zero_A7]
  have hatt_core : ∀ x : SphereS2, attS.core x = (Core.northPoleS2, x) := fun x => by
    change (⟨sphereS2HemispherePlus 0, _⟩, x) = (Core.northPoleS2, x)
    rw [sphereS2HemispherePlus_zero_A7]
  have hdualBelt_core : ∀ x : SphereS2, dualBelt.core x = (southPoleS2_A7, x) := fun x => by
    change (⟨sphereS2HemisphereMinus 0, _⟩, x) = (southPoleS2_A7, x)
    rw [sphereS2HemisphereMinus_zero_A7]
  have hdualAtt_core : ∀ x : SphereS2, dualAtt.core x = (x, southPoleS2_A7) := fun x => by
    change (x, ⟨sphereS2HemisphereMinus 0, _⟩) = (x, southPoleS2_A7)
    rw [sphereS2HemisphereMinus_zero_A7]
  have hbelt_ext : ∀ (y : SphereS2), beltS.extMap (y.1, 0) = (y, Core.northPoleS2) := fun y => by
    have h0 := beltS.extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩
    exact h0.trans (hbelt_core y)
  have hatt_ext : ∀ (y : SphereS2), attS.extMap (y.1, 0) = (Core.northPoleS2, y) := fun y => by
    have h0 := attS.extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩
    exact h0.trans (hatt_core y)
  have hdualBelt_ext : ∀ (y : SphereS2), dualBelt.extMap (y.1, 0) = (southPoleS2_A7, y) := fun y => by
    have h0 := dualBelt.extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩
    exact h0.trans (hdualBelt_core y)
  have hdualAtt_ext : ∀ (y : SphereS2), dualAtt.extMap (y.1, 0) = (y, southPoleS2_A7) := fun y => by
    have h0 := dualAtt.extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩
    exact h0.trans (hdualAtt_core y)
  -- Linear maps for the two transverse directions in `chartAt Euc4 (S, N)` and `chartAt Euc4 (N, S)`
  let UN := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (ne_zero_of_mem_unit_sphere (-southPoleS2_A7))).repr
  let US := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (ne_zero_of_mem_unit_sphere (-Core.northPoleS2))).repr
  have hnegS : (-southPoleS2_A7 : SphereS2) = Core.northPoleS2 := neg_neg Core.northPoleS2
  let LN : Euc 2 →L[ℝ] Euc 2 :=
    UN.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((LinearIsometryEquiv.ofEq _ _ (by rw [hnegS])).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (embXY_A7 Core.northPoleS2.1 rfl rfl))
  let LS : Euc 2 →L[ℝ] Euc 2 :=
    US.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (embXY_A7 southPoleS2_A7.1 (by change -(0 : ℝ) = 0; norm_num)
        (by change -(0 : ℝ) = 0; norm_num))
  have hLN_surj : Function.Surjective LN :=
    UN.surjective.comp ((LinearIsometryEquiv.ofEq _ _ (by rw [hnegS])).surjective.comp
      (surjective_embXY_A7 Core.northPoleS2.1 rfl rfl (by change (1 : ℝ) ≠ 0; norm_num)))
  have hLS_surj : Function.Surjective LS :=
    US.surjective.comp (surjective_embXY_A7 southPoleS2_A7.1
      (by change -(0 : ℝ) = 0; norm_num) (by change -(0 : ℝ) = 0; norm_num)
      (by change -(1 : ℝ) ≠ 0; norm_num))
  have hchart_LN : ∀ u : Euc 2,
      stereographic' 2 (-southPoleS2_A7)
        ⟨sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus u),
          sphereReflectTo_mem_sphere southPoleS2_A7 (sphereS2HemispherePlus_mem_sphere u)⟩ = LN u := fun u => by
    change UN (stereoToFun (-southPoleS2_A7 : Euc 3)
      (sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus u))) =
      UN ((LinearIsometryEquiv.ofEq _ _ (by rw [hnegS])) (embXY_A7 Core.northPoleS2.1 rfl rfl u))
    congr 1; apply Subtype.ext
    have hcoe : (-southPoleS2_A7 : Euc 3) = Core.northPoleS2.1 := congrArg Subtype.val hnegS
    have h1 := congrArg Subtype.val (stereoToFun_north_reflect_south_A7 u)
    change (stereoToFun (-southPoleS2_A7 : Euc 3)
      (sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus u)) : Euc 3) =
      ((embXY_A7 Core.northPoleS2.1 rfl rfl u) : Euc 3)
    rw [hcoe]; exact h1
  have hchart_LS : ∀ v : Euc 2,
      stereographic' 2 (-Core.northPoleS2)
        ⟨sphereReflectTo Core.northPoleS2 (sphereS2HemispherePlus v),
          sphereReflectTo_mem_sphere Core.northPoleS2 (sphereS2HemispherePlus_mem_sphere v)⟩ = LS v := fun v => by
    change US (stereoToFun (-Core.northPoleS2 : Euc 3)
      (sphereReflectTo Core.northPoleS2 (sphereS2HemispherePlus v))) =
      US (embXY_A7 southPoleS2_A7.1 _ _ v)
    congr 1; exact stereoToFun_south_reflect_north_A7 v
  have hrefl_S0 : sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus 0) = southPoleS2_A7.1 := by
    rw [show sphereS2HemispherePlus 0 = Core.northPoleS2.1 from
      congrArg Subtype.val sphereS2HemispherePlus_zero_A7]
    exact sphereReflectTo_northPole southPoleS2_A7
  refine ⟨belt, att, ⟨{
    dual := Sum.elim (fun _ => dualBelt) (fun _ => dualAtt)
    s_dual := fun _ => southPoleS2_A7
    pole := fun _ => Core.northPoleS2
    hit := fun i => by
      cases i with
      | inl u => exact (hbelt_core southPoleS2_A7).trans (hdualBelt_core Core.northPoleS2).symm
      | inr u => exact (hatt_core southPoleS2_A7).trans (hdualAtt_core Core.northPoleS2).symm
    hit_out_sph := fun i hmem => by
      rcases mem_iUnion₂.mp hmem with ⟨j, hjne, ⟨x, hx⟩⟩
      cases i with
      | inl u =>
        cases j with
        | inl u' => exact hjne (by cases u; cases u'; rfl)
        | inr u' =>
          change attS.core x = beltS.core southPoleS2_A7 at hx
          rw [hatt_core, hbelt_core] at hx
          exact southPoleS2_A7_ne_north (congrArg Prod.fst hx).symm
      | inr u =>
        cases j with
        | inl u' =>
          change beltS.core x = attS.core southPoleS2_A7 at hx
          rw [hbelt_core, hatt_core] at hx
          exact southPoleS2_A7_ne_north (congrArg Prod.snd hx).symm
        | inr u' => exact hjne (by cases u; cases u'; rfl)
    unique_hit_sph := fun i x hmem => by
      rcases mem_iUnion.mp hmem with ⟨j, ⟨y, hy⟩⟩
      cases i with
      | inl u =>
        cases j with
        | inl u' =>
          change beltS.core y = dualBelt.core x at hy
          rw [hbelt_core, hdualBelt_core] at hy
          exact (congrArg Prod.snd hy).symm
        | inr u' =>
          change attS.core y = dualBelt.core x at hy
          rw [hatt_core, hdualBelt_core] at hy
          exact False.elim (southPoleS2_A7_ne_north (congrArg Prod.fst hy).symm)
      | inr u =>
        cases j with
        | inl u' =>
          change beltS.core y = dualAtt.core x at hy
          rw [hbelt_core, hdualAtt_core] at hy
          exact False.elim (southPoleS2_A7_ne_north (congrArg Prod.snd hy).symm)
        | inr u' =>
          change attS.core y = dualAtt.core x at hy
          rw [hatt_core, hdualAtt_core] at hy
          exact (congrArg Prod.fst hy).symm
    transverse := fun i => by
      cases i with
      | inl u =>
        intro _
        have hpt : beltS.extMap (sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus 0), 0) =
            (southPoleS2_A7, Core.northPoleS2) := by
          rw [hrefl_S0]; exact hbelt_ext southPoleS2_A7
        let A₁ : Euc 2 →L[ℝ] Euc4 :=
          euc2ProdToEuc4CLM_A7.comp (LN.prod (0 : Euc 2 →L[ℝ] Euc 2))
        let B₁ : Euc 2 →L[ℝ] Euc4 :=
          euc2ProdToEuc4CLM_A7.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod LS)
        have hfA : (chartAt Euc4 (southPoleS2_A7, Core.northPoleS2) ∘
            fun t : Euc 2 => beltS.extMap (sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus t), 0)) = A₁ := by
          funext t
          have hx := hbelt_ext ⟨sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus t),
            sphereReflectTo_mem_sphere southPoleS2_A7 (sphereS2HemispherePlus_mem_sphere t)⟩
          dsimp only at hx ⊢
          change (chartAt Euc4 (southPoleS2_A7, Core.northPoleS2))
            (beltS.extMap (sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus t), 0)) = euc2ProdToEuc4 (LN t, 0)
          rw [hx]
          change euc2ProdToEuc4 (stereographic' 2 (-southPoleS2_A7) _,
            stereographic' 2 (-Core.northPoleS2) Core.northPoleS2) = _
          rw [hchart_LN t]
          congr 1; exact Prod.ext rfl (by
            dsimp only [stereographic']
            rw [OpenPartialHomeomorph.trans_apply, stereographic_neg_apply]
            exact US.map_zero)
        have hfB : (chartAt Euc4 (southPoleS2_A7, Core.northPoleS2) ∘
            fun t : Euc 2 => dualBelt.extMap (sphereReflectTo Core.northPoleS2 (sphereS2HemispherePlus t), 0)) = B₁ := by
          funext t
          have hx := hdualBelt_ext ⟨sphereReflectTo Core.northPoleS2 (sphereS2HemispherePlus t),
            sphereReflectTo_mem_sphere Core.northPoleS2 (sphereS2HemispherePlus_mem_sphere t)⟩
          dsimp only at hx ⊢
          change (chartAt Euc4 (southPoleS2_A7, Core.northPoleS2))
            (dualBelt.extMap (sphereReflectTo Core.northPoleS2 (sphereS2HemispherePlus t), 0)) = euc2ProdToEuc4 (0, LS t)
          rw [hx]
          change euc2ProdToEuc4 (stereographic' 2 (-southPoleS2_A7) southPoleS2_A7,
            stereographic' 2 (-Core.northPoleS2) _) = _
          rw [hchart_LS t]
          congr 1; refine Prod.ext ?_ rfl
          dsimp only [stereographic']
          rw [OpenPartialHomeomorph.trans_apply, stereographic_neg_apply]
          exact UN.map_zero
        dsimp only [SmoothOuterCollarSystem.sph, Sum.elim]
        rw [hpt, hfA, hfB, A₁.fderiv, B₁.fderiv]
        rw [eq_top_iff]; intro z _
        obtain ⟨a, ha⟩ := hLN_surj (euc4ToEuc2Prod z).1
        obtain ⟨b, hb⟩ := hLS_surj (euc4ToEuc2Prod z).2
        have hsum : A₁ a + B₁ b = z := by
          change euc2ProdToEuc4CLM_A7 (LN a, 0) + euc2ProdToEuc4CLM_A7 (0, LS b) = z
          rw [← euc2ProdToEuc4CLM_A7.map_add]
          change euc2ProdToEuc4 (LN a + 0, 0 + LS b) = z
          rw [add_zero, zero_add, ha, hb, euc2ProdToEuc4_euc4ToEuc2Prod]
        rw [← hsum]
        exact Submodule.add_mem_sup ⟨a, rfl⟩ ⟨b, rfl⟩
      | inr u =>
        intro _
        have hpt : attS.extMap (sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus 0), 0) =
            (Core.northPoleS2, southPoleS2_A7) := by
          rw [hrefl_S0]; exact hatt_ext southPoleS2_A7
        let A₂ : Euc 2 →L[ℝ] Euc4 :=
          euc2ProdToEuc4CLM_A7.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod LN)
        let B₂ : Euc 2 →L[ℝ] Euc4 :=
          euc2ProdToEuc4CLM_A7.comp (LS.prod (0 : Euc 2 →L[ℝ] Euc 2))
        have hfA : (chartAt Euc4 (Core.northPoleS2, southPoleS2_A7) ∘
            fun t : Euc 2 => attS.extMap (sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus t), 0)) = A₂ := by
          funext t
          have hx := hatt_ext ⟨sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus t),
            sphereReflectTo_mem_sphere southPoleS2_A7 (sphereS2HemispherePlus_mem_sphere t)⟩
          dsimp only at hx ⊢
          change (chartAt Euc4 (Core.northPoleS2, southPoleS2_A7))
            (attS.extMap (sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus t), 0)) = euc2ProdToEuc4 (0, LN t)
          rw [hx]
          change euc2ProdToEuc4 (stereographic' 2 (-Core.northPoleS2) Core.northPoleS2,
            stereographic' 2 (-southPoleS2_A7) _) = _
          rw [hchart_LN t]
          congr 1; refine Prod.ext ?_ rfl
          dsimp only [stereographic']
          rw [OpenPartialHomeomorph.trans_apply, stereographic_neg_apply]
          exact US.map_zero
        have hfB : (chartAt Euc4 (Core.northPoleS2, southPoleS2_A7) ∘
            fun t : Euc 2 => dualAtt.extMap (sphereReflectTo Core.northPoleS2 (sphereS2HemispherePlus t), 0)) = B₂ := by
          funext t
          have hx := hdualAtt_ext ⟨sphereReflectTo Core.northPoleS2 (sphereS2HemispherePlus t),
            sphereReflectTo_mem_sphere Core.northPoleS2 (sphereS2HemispherePlus_mem_sphere t)⟩
          dsimp only at hx ⊢
          change (chartAt Euc4 (Core.northPoleS2, southPoleS2_A7))
            (dualAtt.extMap (sphereReflectTo Core.northPoleS2 (sphereS2HemispherePlus t), 0)) = euc2ProdToEuc4 (LS t, 0)
          rw [hx]
          change euc2ProdToEuc4 (stereographic' 2 (-Core.northPoleS2) _,
            stereographic' 2 (-southPoleS2_A7) southPoleS2_A7) = _
          rw [hchart_LS t]
          congr 1; exact Prod.ext rfl (by
            dsimp only [stereographic']
            rw [OpenPartialHomeomorph.trans_apply, stereographic_neg_apply]
            exact UN.map_zero)
        dsimp only [SmoothOuterCollarSystem.sph, Sum.elim]
        rw [hpt, hfA, hfB, A₂.fderiv, B₂.fderiv]
        rw [eq_top_iff]; intro z _
        obtain ⟨b, hb⟩ := hLS_surj (euc4ToEuc2Prod z).1
        obtain ⟨a, ha⟩ := hLN_surj (euc4ToEuc2Prod z).2
        have hsum : A₂ a + B₂ b = z := by
          change euc2ProdToEuc4CLM_A7 (0, LN a) + euc2ProdToEuc4CLM_A7 (LS b, 0) = z
          rw [← euc2ProdToEuc4CLM_A7.map_add]
          change euc2ProdToEuc4 (0 + LS b, LN a + 0) = z
          rw [add_zero, zero_add, ha, hb, euc2ProdToEuc4_euc4ToEuc2Prod]
        rw [← hsum]
        exact Submodule.add_mem_sup ⟨a, rfl⟩ ⟨b, rfl⟩
    sph_framing_lf := locallyFinite_of_finite _
    dual_framing_lf := locallyFinite_of_finite _ }⟩⟩

end NonVacuityS2xS2

#print axioms step3GeometricDualPackage_A7_nonvacuous
#print axioms mkFactorSphere_A7_bijective_fderiv

end Poincare4DModern.Outer
