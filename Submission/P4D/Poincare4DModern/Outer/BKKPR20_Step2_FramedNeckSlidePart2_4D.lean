import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_FramedNeckSlidePart1_4D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_CobordismSlide5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingBirthLift5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Ch. 20 Step 2C (Part 2) — Upper-Half Reparametrization, Extended Belt Chart, & Local Straightening
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold InnerProductSpace
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ## Part 2A — Upper-Half Reparametrization, Smooth Manifold Diffeotopy Lifting, & Extended Belt Chart -/

section Part2AUpperHalfAndExtendedBelt

lemma contDiffAt_neckSlideSphereLocalInv4D {θ₀ : SphereS2} {w : Euc 3}
    (hw : if 0 ≤ θ₀.1 2 then -1 < w 2 else w 2 < 1) :
    ContDiffAt ℝ ∞ (sphereLocalInv4D θ₀) w := by
  have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun x : Euc 3 => x j) w := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  unfold sphereLocalInv4D
  split_ifs with h
  · rw [ite_eq_left h] at hw
    have hd : (1 : ℝ) + w 2 ≠ 0 := by linarith
    have h0 := (hc 0).div (contDiffAt_const.add (hc 2)) hd
    have h1 := (hc 1).div (contDiffAt_const.add (hc 2)) hd
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp w
      (contDiffAt_pi.mpr fun i => by fin_cases i; exact h0; exact h1)
  · rw [ite_eq_right h] at hw
    have hd : (1 : ℝ) - w 2 ≠ 0 := by linarith
    have h0 := (hc 0).div (contDiffAt_const.sub (hc 2)) hd
    have h1 := ((hc 1).div (contDiffAt_const.sub (hc 2)) hd).neg
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp w
      (contDiffAt_pi.mpr fun i => by fin_cases i; exact h0; exact h1)


set_option maxHeartbeats 800000 in
/-- **Simultaneous Upper-Half Sphere Reparametrization (`reparamUpperHalf_5d`)**:
Precomposes every handle `j : κ`'s attaching tube `H.hiTube j (θ, w)` by `φ j θ` simultaneously
on a `RegularUpper3Half5D`, keeping `H.hi.collarHi`, `H.hi.H3`, `H.hi.C`, `H.hi.botEmb`, and
`H.hi.collarHiHomeo` **100% IDENTICAL**! -/
def reparamUpperHalf_5d
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (φ : κ → (unitSphere 3 ≃ₜ unitSphere 3)) :
    RegularUpper3Half5D W_hi M_mid M₁ κ :=
  let eH3 : ∀ j : κ, ModelH3 ≃ₜ ModelH3 := fun j => reparamModelH3 (H.hi_r₀_pos j) (φ j)
  let eAtt3 : ∀ j : κ, ModelAttach3 ≃ₜ ModelAttach3 := fun j => reparamModelAttach3 (H.hi_r₀_pos j) (φ j)
  let eBelt3 : ∀ j : κ, ModelBelt3 ≃ₜ ModelBelt3 := fun j => reparamModelBelt3 (H.hi_r₀_pos j) (φ j)
  let hi' : Upper3HandleCobordism5D W_hi M_mid M₁ κ :=
    { collarHi := H.hi.collarHi
      isClosed_collarHi := H.hi.isClosed_collarHi
      collarHiHomeo := H.hi.collarHiHomeo
      H3 := H.hi.H3
      isClosed_H3 := H.hi.isClosed_H3
      disjoint_H3 := H.hi.disjoint_H3
      locallyFinite_H3 := H.hi.locallyFinite_H3
      h3Chart := fun j => (H.hi.h3Chart j).trans (eH3 j).symm
      cover_hi := H.hi.cover_hi
      C := H.hi.C
      isClosed_C := H.hi.isClosed_C
      disjoint_C := H.hi.disjoint_C
      locallyFinite_C := H.hi.locallyFinite_C
      attach3 := fun j => (eAtt3 j).trans (H.hi.attach3 j)
      botEmb := H.hi.botEmb
      continuous_botEmb := H.hi.continuous_botEmb
      botEmb_attach3 := fun j q => by
        change H.hi.botEmb (H.hi.attach3 j (eAtt3 j q)).1 = ((H.hi.h3Chart j).symm (eH3 j ⟨q.1, q.2.1⟩)).1
        exact H.hi.botEmb_attach3 j (eAtt3 j q) }
  let hiBelt3' : κ → ModelBelt3 → M₁ := fun j q => H.hiBelt3 j (eBelt3 j q)
  have hDomA_eq :
      ((⋃ j, (fun q : ModelAttach3 => (hi'.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) =
      ((⋃ j, (fun q : ModelAttach3 => (H.hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) := by
    ext m
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨j, q, hnot, hEq⟩
      exact ⟨j, eAtt3 j q, fun hB => hnot ((reparamModelH3_mem_ModelBelt3 (H.hi_r₀_pos j) (φ j) ⟨q.1, q.2.1⟩).mp hB), hEq⟩
    · rintro ⟨j, q, hnot, hEq⟩
      refine ⟨j, (eAtt3 j).symm q, fun hB => hnot ?_, ?_⟩
      · have h1 := (reparamModelH3_mem_ModelBelt3 (H.hi_r₀_pos j) (φ j) ⟨((eAtt3 j).symm q).1, ((eAtt3 j).symm q).2.1⟩).mpr hB
        have h2 : (reparamModelH3 (H.hi_r₀_pos j) (φ j) ⟨((eAtt3 j).symm q).1, ((eAtt3 j).symm q).2.1⟩).1 = q.1 := by
          rw [← reparamModelAttach3_apply_val (H.hi_r₀_pos j) (φ j) ((eAtt3 j).symm q)]
          exact congrArg Subtype.val ((eAtt3 j).apply_symm_apply q)
        rwa [h2] at h1
      · change (H.hi.attach3 j (eAtt3 j ((eAtt3 j).symm q))).1 = m
        rw [(eAtt3 j).apply_symm_apply]; exact hEq
  have hDomB_eq :
      ((⋃ j, hiBelt3' j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁) =
      ((⋃ j, H.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁) := by
    ext m
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨j, q, hnot, hEq⟩
      exact ⟨j, eBelt3 j q, fun hA => hnot ((reparamModelH3_mem_ModelAttach3 (H.hi_r₀_pos j) (φ j) ⟨q.1, q.2.1⟩).mp hA), hEq⟩
    · rintro ⟨j, q, hnot, hEq⟩
      refine ⟨j, (eBelt3 j).symm q, fun hA => hnot ?_, ?_⟩
      · have h1 := (reparamModelH3_mem_ModelAttach3 (H.hi_r₀_pos j) (φ j) ⟨((eBelt3 j).symm q).1, ((eBelt3 j).symm q).2.1⟩).mpr hA
        have h2 : (reparamModelH3 (H.hi_r₀_pos j) (φ j) ⟨((eBelt3 j).symm q).1, ((eBelt3 j).symm q).2.1⟩).1 = q.1 := by
          rw [← reparamModelBelt3_apply_val (H.hi_r₀_pos j) (φ j) ((eBelt3 j).symm q)]
          exact congrArg Subtype.val ((eBelt3 j).apply_symm_apply q)
        rwa [h2] at h1
      · change H.hiBelt3 j (eBelt3 j ((eBelt3 j).symm q)) = m
        rw [(eBelt3 j).apply_symm_apply]; exact hEq
  let eDomA := Homeomorph.setCongr hDomA_eq
  let eDomB := Homeomorph.setCongr hDomB_eq.symm
  { hi := hi'
    hiBelt3 := hiBelt3'
    continuous_hiBelt3 := fun j => (H.continuous_hiBelt3 j).comp (eBelt3 j).continuous
    injective_hiBelt3 := fun j => (H.injective_hiBelt3 j).comp (eBelt3 j).injective
    disjoint_hiBelt3 := fun j₁ j₂ hne =>
      (H.disjoint_hiBelt3 hne).mono
        (by rintro _ ⟨q, rfl⟩; exact ⟨eBelt3 j₁ q, rfl⟩)
        (by rintro _ ⟨q, rfl⟩; exact ⟨eBelt3 j₂ q, rfl⟩)
    locallyFinite_hiBelt3 := H.locallyFinite_hiBelt3.subset fun j => by
      rintro _ ⟨q, rfl⟩; exact ⟨eBelt3 j q, rfl⟩
    hiBelt3_collar := fun j q => by
      change (H.hi.collarHiHomeo.symm (H.hiBelt3 j (eBelt3 j q), 0)).1 =
        ((H.hi.h3Chart j).symm (eH3 j ⟨q.1, q.2.1⟩)).1
      exact H.hiBelt3_collar j (eBelt3 j q)
    hiFlow := (eDomA.trans H.hiFlow).trans eDomB
    hiFlow_collar := fun m => H.hiFlow_collar (eDomA m)
    hiFlow_corner := fun j q hB hm => by
      have hB' : (eAtt3 j q).1 ∈ ModelBelt3 := by
        rw [reparamModelAttach3_apply_val]
        exact (reparamModelH3_mem_ModelBelt3 (H.hi_r₀_pos j) (φ j) ⟨q.1, q.2.1⟩).mpr hB
      have hm' : (H.hi.attach3 j (eAtt3 j q)).1 ∈ _ := hDomA_eq ▸ hm
      exact H.hiFlow_corner j (eAtt3 j q) hB' hm'
    hi_inter_collar_H3 := fun j m₁ s q hEq => by
      change (H.hi.collarHiHomeo.symm (m₁, s)).1 = ((H.hi.h3Chart j).symm (eH3 j q)).1 at hEq
      obtain ⟨hB, hs, hm₁⟩ := H.hi_inter_collar_H3 j m₁ s (eH3 j q) hEq
      have hB' : q.1 ∈ ModelBelt3 := (reparamModelH3_mem_ModelBelt3 (H.hi_r₀_pos j) (φ j) q).mp hB
      have heqB : (⟨(eH3 j q).1, hB⟩ : ModelBelt3) = eBelt3 j ⟨q.1, hB'⟩ :=
        Subtype.ext (reparamModelBelt3_apply_val (H.hi_r₀_pos j) (φ j) ⟨q.1, hB'⟩).symm
      exact ⟨hB', hs, by rw [hm₁, heqB]⟩
    hi_inter_bot_collar := fun m m₁ s hEq => by
      obtain ⟨hs, hm, hm₁⟩ := H.hi_inter_bot_collar m m₁ s hEq
      exact ⟨hs, hDomA_eq.symm ▸ hm, hm₁⟩
    hi_inter_bot_H3 := fun j m q hEq => by
      change H.hi.botEmb m = ((H.hi.h3Chart j).symm (eH3 j q)).1 at hEq
      obtain ⟨hA, hm⟩ := H.hi_inter_bot_H3 j m (eH3 j q) hEq
      have hA' : q.1 ∈ ModelAttach3 := (reparamModelH3_mem_ModelAttach3 (H.hi_r₀_pos j) (φ j) q).mp hA
      have heqA : (⟨(eH3 j q).1, hA⟩ : ModelAttach3) = eAtt3 j ⟨q.1, hA'⟩ :=
        Subtype.ext (reparamModelAttach3_apply_val (H.hi_r₀_pos j) (φ j) ⟨q.1, hA'⟩).symm
      exact ⟨hA', by rw [hm, heqA]; rfl⟩
    hiTube := fun j p => H.hiTube j (φ j p.1, p.2)
    continuous_hiTube := fun j =>
      (H.continuous_hiTube j).comp (((φ j).continuous.comp continuous_fst).prodMk continuous_snd)
    injective_hiTube := fun j p₁ p₂ h => by
      have h' := H.injective_hiTube j h
      exact Prod.ext ((φ j).injective (Prod.mk.inj h').1) (Prod.mk.inj h').2
    disjoint_hiTube := fun j₁ j₂ hne =>
      (H.disjoint_hiTube hne).mono
        (by rintro _ ⟨⟨θ, w⟩, rfl⟩; exact ⟨(φ j₁ θ, w), rfl⟩)
        (by rintro _ ⟨⟨θ, w⟩, rfl⟩; exact ⟨(φ j₂ θ, w), rfl⟩)
    locallyFinite_hiTube := H.locallyFinite_hiTube.subset fun j => by
      rintro _ ⟨⟨θ, w⟩, rfl⟩; exact ⟨(φ j θ, w), rfl⟩
    hi_r₀ := H.hi_r₀
    hi_r₀_pos := H.hi_r₀_pos
    hiAtt_eq_hiTube := fun j q => by
      change (H.hi.attach3 j (eAtt3 j q)).1 = _
      rw [H.hiAtt_eq_hiTube j (eAtt3 j q)]
      congr 1; apply Prod.ext <;> apply Subtype.ext
      · change (modelH3ToDiskCap (H.hi_r₀_pos j) ⟨(eAtt3 j q).1, (eAtt3 j q).2.1⟩).1.1 =
          (φ j ⟨(modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).1.1, _⟩).1
        have heq : (⟨(eAtt3 j q).1, (eAtt3 j q).2.1⟩ : ModelH3) = eH3 j ⟨q.1, q.2.1⟩ :=
          Subtype.ext (reparamModelAttach3_apply_val (H.hi_r₀_pos j) (φ j) q)
        rw [heq]
        have hfst : (modelH3ToDiskCap (H.hi_r₀_pos j) (eH3 j ⟨q.1, q.2.1⟩)).1 =
            coneDisk3Fun (φ j) (modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).1 := by
          simp only [eH3, reparamModelH3, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]; rfl
        rw [hfst]
        have hnorm1 : ‖(modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).1.1‖ = 1 :=
          mem_sphere_zero_iff_norm.mp ((modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mpr q.2)
        have hne : (modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).1.1 ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hnorm1; norm_num at hnorm1
        unfold coneDisk3Fun
        simp only [hne, ↓reduceDIte, hnorm1, inv_one, one_smul]
      · change (modelH3ToDiskCap (H.hi_r₀_pos j) ⟨(eAtt3 j q).1, (eAtt3 j q).2.1⟩).2.1 =
          (modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).2.1
        have heq : (⟨(eAtt3 j q).1, (eAtt3 j q).2.1⟩ : ModelH3) = eH3 j ⟨q.1, q.2.1⟩ :=
          Subtype.ext (reparamModelAttach3_apply_val (H.hi_r₀_pos j) (φ j) q)
        rw [heq]
        have hsnd : (modelH3ToDiskCap (H.hi_r₀_pos j) (eH3 j ⟨q.1, q.2.1⟩)).2 =
            (modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).2 := by
          simp only [eH3, reparamModelH3, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]; rfl
        exact congrArg Subtype.val hsnd }

lemma reparamUpperHalf_5d_botEmb
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (φ : κ → (unitSphere 3 ≃ₜ unitSphere 3)) :
    (reparamUpperHalf_5d H φ).hi.botEmb = H.hi.botEmb := rfl

lemma reparamUpperHalf_5d_collarHiHomeo
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (φ : κ → (unitSphere 3 ≃ₜ unitSphere 3)) :
    (reparamUpperHalf_5d H φ).hi.collarHiHomeo = H.hi.collarHiHomeo := rfl

lemma reparamUpperHalf_5d_hiTube
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (φ : κ → (unitSphere 3 ≃ₜ unitSphere 3)) (j : κ)
    (p : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) :
    (reparamUpperHalf_5d H φ).hiTube j p = H.hiTube j (φ j p.1, p.2) := rfl

/-- **Smooth 4-Manifold Ambient Diffeotopy (`ManifoldSmoothIsotopy4D`)**:
A `GlobalIsotopy M` whose time-1 homeomorphism and its inverse are BOTH `C^∞` manifold maps! -/
structure ManifoldSmoothIsotopy4D (M : Type) [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] where
  toGlobal : GlobalIsotopy M
  contMDiff_one : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (toGlobal.homeo 1)
  contMDiff_one_symm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (toGlobal.homeo 1).symm

def ManifoldSmoothIsotopy4D.refl (M : Type) [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] : ManifoldSmoothIsotopy4D M where
  toGlobal :=
    { homeo := fun _ => Homeomorph.refl M
      homeo_zero := rfl
      continuous_fwd := continuous_snd
      continuous_bwd := continuous_snd }
  contMDiff_one := contMDiff_id
  contMDiff_one_symm := contMDiff_id

def ManifoldSmoothIsotopy4D.trans {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F G : ManifoldSmoothIsotopy4D M) : ManifoldSmoothIsotopy4D M where
  toGlobal := F.toGlobal.trans G.toGlobal
  contMDiff_one := G.contMDiff_one.comp F.contMDiff_one
  contMDiff_one_symm := F.contMDiff_one_symm.comp G.contMDiff_one_symm

/-- Lift ANY `SmoothAmbientIsotopy4D U` across ANY maximal-atlas chart `e : OpenPartialHomeomorph M Euc4`
with `U ⊆ e.target` to a `ManifoldSmoothIsotopy4D M` fixing `(e.symm '' U)ᶜ` pointwise! -/
def SmoothAmbientIsotopy4D.liftToManifold
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (e : OpenPartialHomeomorph M Euc4)
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {U : Set Euc4} (hU : U ⊆ e.target)
    (A : SmoothAmbientIsotopy4D U) : ManifoldSmoothIsotopy4D M := by
  let G : GlobalIsotopy M := DiffTop.extendIsotopyOfChart e hU A.toAmbient
  have hK_spec := A.toAmbient.exists_compact_support.choose_spec
  let K : Set Euc4 := A.toAmbient.exists_compact_support.choose
  have hKU : K ⊆ U := hK_spec.1
  have hKT : K ⊆ e.target := hKU.trans hU
  have hKc : IsCompact K := hK_spec.2.1
  have hKfix : ∀ t x, x ∉ K → A.toAmbient.homeo t x = x := hK_spec.2.2
  have hK_img_cl : IsClosed (e.symm '' K) :=
    (hKc.image_of_continuousOn (e.continuousOn_symm.mono hKT)).isClosed
  have hG_fix_out : ∀ y ∈ (e.symm '' K)ᶜ, G.homeo 1 y = y := fun y hy => by
    have hK' : (Subtype.val : e.target → Euc4) ⁻¹' K ⊆ Set.univ := Set.subset_univ _
    by_cases hys : y ∈ e.source
    · rw [DiffTop.extendIsotopyOfChart_apply_source e hU A.toAmbient 1 hys]
      have hnotK : e y ∉ K := fun hK => hy ⟨e y, hK, e.left_inv hys⟩
      change e.symm (A.toAmbient.homeo 1 (e y)) = y
      rw [hKfix 1 (e y) hnotK, e.left_inv hys]
    · exact DiffTop.extendIsotopyOfChart_apply_outside e hU A.toAmbient 1 fun ⟨x, hxU, hxy⟩ =>
        hys (hxy ▸ e.map_target (hU hxU))
  have hGinv_fix_out : ∀ y ∈ (e.symm '' K)ᶜ, (G.homeo 1).symm y = y := fun y hy => by
    apply (G.homeo 1).injective; rw [(G.homeo 1).apply_symm_apply, hG_fix_out y hy]
  have hA1_symm_cd : ContDiff ℝ ∞ (A.toAmbient.homeo 1).symm := A.inv.contDiff_one
  refine
    { toGlobal := G
      contMDiff_one := fun y => ?_
      contMDiff_one_symm := fun y => ?_ }
  · by_cases hys : y ∈ e.source
    · have hev : (G.homeo 1 : M → M) =ᶠ[𝓝 y] fun z => e.symm (A.toAmbient.homeo 1 (e z)) :=
        Filter.eventually_of_mem (e.open_source.mem_nhds hys) fun z hz =>
          DiffTop.extendIsotopyOfChart_apply_source e hU A.toAmbient 1 hz
      have hmem : A.toAmbient.homeo 1 (e y) ∈ e.target := by
        by_cases hK : e y ∈ K
        · by_contra hnot
          have hnotK : A.toAmbient.homeo 1 (e y) ∉ K := fun h => hnot (hKT h)
          have hfx := hKfix 1 (A.toAmbient.homeo 1 (e y)) hnotK
          have heq := (A.toAmbient.homeo 1).injective hfx
          exact hnotK (heq.symm ▸ hK)
        · rw [hKfix 1 (e y) hK]; exact e.map_source hys
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun z => A.toAmbient.homeo 1 (e z)) y :=
        A.contDiff_one.contDiffAt.contMDiffAt.comp y
          ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hys))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun z => e.symm (A.toAmbient.homeo 1 (e z))) y :=
        ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds hmem)).comp y h1
      exact h2.congr_of_eventuallyEq hev
    · have hy_out : y ∈ (e.symm '' K)ᶜ := fun ⟨x, hxK, hxy⟩ => hys (hxy ▸ e.map_target (hKT hxK))
      have hev : (G.homeo 1 : M → M) =ᶠ[𝓝 y] id :=
        Filter.eventually_of_mem (hK_img_cl.isOpen_compl.mem_nhds hy_out) hG_fix_out
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  · by_cases hys : y ∈ e.source
    · have hmem : (A.toAmbient.homeo 1).symm (e y) ∈ e.target := by
        by_cases hK : e y ∈ K
        · by_contra hnot
          have hnotK : (A.toAmbient.homeo 1).symm (e y) ∉ K := fun h => hnot (hKT h)
          have hfx := hKfix 1 ((A.toAmbient.homeo 1).symm (e y)) hnotK
          rw [(A.toAmbient.homeo 1).apply_symm_apply] at hfx
          exact hnotK (hfx ▸ hK)
        · have hfx := hKfix 1 (e y) hK
          have hinv : (A.toAmbient.homeo 1).symm (e y) = e y :=
            (A.toAmbient.homeo 1).injective (by rw [(A.toAmbient.homeo 1).apply_symm_apply, hfx])
          rw [hinv]; exact e.map_source hys
      have hev : ((G.homeo 1).symm : M → M) =ᶠ[𝓝 y] fun z => e.symm ((A.toAmbient.homeo 1).symm (e z)) := by
        filter_upwards [e.open_source.mem_nhds hys] with z hz
        apply (G.homeo 1).injective
        rw [(G.homeo 1).apply_symm_apply]
        have hmem_z : (A.toAmbient.homeo 1).symm (e z) ∈ e.target := by
          by_cases hK : e z ∈ K
          · by_contra hnot
            have hnotK : (A.toAmbient.homeo 1).symm (e z) ∉ K := fun h => hnot (hKT h)
            have hfx := hKfix 1 ((A.toAmbient.homeo 1).symm (e z)) hnotK
            rw [(A.toAmbient.homeo 1).apply_symm_apply] at hfx
            exact hnotK (hfx ▸ hK)
          · have hfx := hKfix 1 (e z) hK
            have hinv : (A.toAmbient.homeo 1).symm (e z) = e z :=
              (A.toAmbient.homeo 1).injective (by rw [(A.toAmbient.homeo 1).apply_symm_apply, hfx])
            rw [hinv]; exact e.map_source hz
        rw [DiffTop.extendIsotopyOfChart_apply_chart e hU A.toAmbient 1 hmem_z]
        change z = e.symm (A.toAmbient.homeo 1 ((A.toAmbient.homeo 1).symm (e z)))
        rw [(A.toAmbient.homeo 1).apply_symm_apply, e.left_inv hz]
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun z => (A.toAmbient.homeo 1).symm (e z)) y :=
        hA1_symm_cd.contDiffAt.contMDiffAt.comp y
          ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hys))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun z => e.symm ((A.toAmbient.homeo 1).symm (e z))) y :=
        ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds hmem)).comp y h1
      exact h2.congr_of_eventuallyEq hev
    · have hy_out : y ∈ (e.symm '' K)ᶜ := fun ⟨x, hxK, hxy⟩ => hys (hxy ▸ e.map_target (hKT hxK))
      have hev : ((G.homeo 1).symm : M → M) =ᶠ[𝓝 y] id :=
        Filter.eventually_of_mem (hK_img_cl.isOpen_compl.mem_nhds hy_out) hGinv_fix_out
      exact contMDiffAt_id.congr_of_eventuallyEq hev

/-- **Extended Belt Chart into `UpperHalfPeeledSlice H S_active` (`extendedBeltChartUpperHalfPeeled`)**:
Given an inactive handle `b ∉ S_active` whose attaching tube `H.hiTube b (θ, w)` equals
`att_b.framing (θ, cT_b • w)` with `4 * cT_b ≤ 1` (and `Set.range att_b.framing` disjoint from all
other inactive `H.hi.C k`, `k ≠ b`), glues `beltChartUpperHalfPeeled` on `‖Y‖ < 1` (at `2 • Y`) with
`botEmbUpperHalfPeeled (att_b.framing (‖Y‖⁻¹ • Y, (2 * cT_b * ‖Y‖) • u))` on `1/2 ≤ ‖Y‖ < 2` into
a single **open embedding** `Metric.ball (0 : Euc 3) 2 × unitSphere 2 → UpperHalfPeeledSlice H S_active`! -/
def extendedBeltChartUpperHalfPeeled
    {W_hi M₁ κ : Type*} {M_mid : Type}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S_active : Set κ)
    {b : κ} (hb : b ∉ S_active)
    (att_b : AnnularCInfFramedSphere M_mid ∅)
    (hatt_inj : Function.Injective att_b.framing)
    {cT_b : ℝ} (hcT_pos : 0 < cT_b) (hcT4 : 4 * cT_b ≤ 1)
    (hTube_b : ∀ (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
      H.hiTube b (θ, w) = att_b.framing (θ, ⟨cT_b • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hcT_pos]
        nlinarith [mem_closedBall_zero_iff.mp w.2]⟩))
    (hDisj_C : ∀ k : κ, k ∉ S_active → k ≠ b → Disjoint (Set.range att_b.framing) (H.hi.C k))
    (p : Metric.ball (0 : Euc 3) 2 × unitSphere 2) :
    UpperHalfPeeledSlice H S_active := by
  classical
  exact
  if h1 : ‖p.1.1‖ < 1 then
    beltChartUpperHalfPeeled H S_active hb
      (⟨(2 : ℝ) • p.1.1, by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩, p.2)
  else
    have hp_ge1 : 1 ≤ ‖p.1.1‖ := not_lt.mp h1
    have hp_pos : 0 < ‖p.1.1‖ := by linarith
    have hp_lt2 : ‖p.1.1‖ < 2 := mem_ball_zero_iff.mp p.1.2
    let θ : SphereS2 := ⟨‖p.1.1‖⁻¹ • p.1.1, by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']⟩
    let v : ClosedD2 := ⟨(2 * cT_b * ‖p.1.1‖) • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), mem_sphere_zero_iff_norm.mp p.2.2, mul_one]
      nlinarith⟩
    botEmbUpperHalfPeeled H S_active ⟨att_b.framing (θ, v), fun hmem => by
      rcases mem_iUnion.mp hmem with ⟨⟨k, hk⟩, hC⟩
      by_cases hkb : k = b
      · subst hkb
        set q := (H.hi.attach3 k).symm ⟨att_b.framing (θ, v), hC⟩
        have hqEq : (H.hi.attach3 k q).1 = att_b.framing (θ, v) :=
          congrArg Subtype.val ((H.hi.attach3 k).apply_symm_apply ⟨att_b.framing (θ, v), hC⟩)
        rw [H.hiAtt_eq_hiTube k q] at hqEq
        erw [hTube_b] at hqEq
        have hv_eq := congrArg (fun z : SphereS2 × ClosedD2 => ‖z.2.1‖) (hatt_inj hqEq)
        have hnorm_v : ‖v.1‖ = 2 * cT_b * ‖p.1.1‖ := by
          change ‖(2 * cT_b * ‖p.1.1‖) • p.2.1‖ = _
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mem_sphere_zero_iff_norm.mp p.2.2, mul_one]
        have hnorm_q : ‖cT_b • (modelH3ToDiskCap (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩).2.1‖ ≤ cT_b := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcT_pos]
          nlinarith [mem_closedBall_zero_iff.mp (modelH3ToDiskCap (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩).2.2]
        dsimp only at hv_eq; rw [hnorm_v] at hv_eq
        nlinarith
      · exact Set.disjoint_left.mp (hDisj_C k hk hkb) ⟨(θ, v), rfl⟩ hC⟩

lemma extendedBeltChartUpperHalfPeeled_lt_one
    {W_hi M₁ κ : Type*} {M_mid : Type}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S_active : Set κ)
    {b : κ} (hb : b ∉ S_active)
    (att_b : AnnularCInfFramedSphere M_mid ∅) (hatt_inj : Function.Injective att_b.framing)
    {cT_b : ℝ} (hcT_pos : 0 < cT_b) (hcT4 : 4 * cT_b ≤ 1)
    (hTube_b : ∀ (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
      H.hiTube b (θ, w) = att_b.framing (θ, ⟨cT_b • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hcT_pos]
        nlinarith [mem_closedBall_zero_iff.mp w.2]⟩))
    (hDisj_C : ∀ k : κ, k ∉ S_active → k ≠ b → Disjoint (Set.range att_b.framing) (H.hi.C k))
    (p : Metric.ball (0 : Euc 3) 2 × unitSphere 2) (h1 : ‖p.1.1‖ < 1) :
    extendedBeltChartUpperHalfPeeled H S_active hb att_b hatt_inj hcT_pos hcT4 hTube_b hDisj_C p =
      beltChartUpperHalfPeeled H S_active hb
        (⟨(2 : ℝ) • p.1.1, by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩, p.2) := by
  classical
  unfold extendedBeltChartUpperHalfPeeled; rw [dite_eq_left h1]

lemma extendedBeltChartUpperHalfPeeled_gt_half
    {W_hi M₁ κ : Type*} {M_mid : Type}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S_active : Set κ)
    {b : κ} (hb : b ∉ S_active)
    (att_b : AnnularCInfFramedSphere M_mid ∅) (hatt_inj : Function.Injective att_b.framing)
    {cT_b : ℝ} (hcT_pos : 0 < cT_b) (hcT4 : 4 * cT_b ≤ 1)
    (hTube_b : ∀ (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
      H.hiTube b (θ, w) = att_b.framing (θ, ⟨cT_b • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hcT_pos]
        nlinarith [mem_closedBall_zero_iff.mp w.2]⟩))
    (hDisj_C : ∀ k : κ, k ∉ S_active → k ≠ b → Disjoint (Set.range att_b.framing) (H.hi.C k))
    (p : Metric.ball (0 : Euc 3) 2 × unitSphere 2) (hhalf : (1 / 2 : ℝ) < ‖p.1.1‖) :
    have hp_pos : 0 < ‖p.1.1‖ := by linarith
    have hp_lt2 : ‖p.1.1‖ < 2 := mem_ball_zero_iff.mp p.1.2
    let θ : SphereS2 := ⟨‖p.1.1‖⁻¹ • p.1.1, by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']⟩
    let v : ClosedD2 := ⟨(2 * cT_b * ‖p.1.1‖) • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), mem_sphere_zero_iff_norm.mp p.2.2, mul_one]
      nlinarith⟩
    (extendedBeltChartUpperHalfPeeled H S_active hb att_b hatt_inj hcT_pos hcT4 hTube_b hDisj_C p).1 =
      H.hi.botEmb (att_b.framing (θ, v)) := by
  classical
  intro hp_pos hp_lt2 θ v
  unfold extendedBeltChartUpperHalfPeeled; split_ifs with h1
  · let x2 : Metric.ball (0 : Euc 3) 2 := ⟨(2 : ℝ) • p.1.1, by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩
    have hx2_norm : ‖x2.1‖ = 2 * ‖p.1.1‖ := by
      change ‖(2 : ℝ) • p.1.1‖ = _; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    rw [beltChartUpperHalfPeeled_on_annulus H S_active hb x2 (by rw [hx2_norm]; linarith) p.2]
    erw [hTube_b]
    congr 2; apply Prod.ext <;> apply Subtype.ext
    · change ‖x2.1‖⁻¹ • ((2 : ℝ) • p.1.1) = ‖p.1.1‖⁻¹ • p.1.1
      rw [hx2_norm, smul_smul]; congr 1; field_simp [hp_pos.ne']
    · change cT_b • (‖x2.1‖ • p.2.1) = (2 * cT_b * ‖p.1.1‖) • p.2.1
      rw [hx2_norm, smul_smul]; congr 1; ring
  · rfl

set_option maxHeartbeats 800000 in
/-- Open embedding of the extended belt chart `ball (0 : Euc 3) 2 × unitSphere 2` into
`UpperHalfPeeledSlice H S_active` (glued along the overlap `1/2 < ‖Y‖ < 1`!). -/
lemma isOpenEmbedding_extendedBeltChartUpperHalfPeeled
    {W_hi M₁ κ : Type*} {M_mid : Type}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S_active : Set κ)
    {b : κ} (hb : b ∉ S_active)
    (att_b : AnnularCInfFramedSphere M_mid ∅) (hatt_inj : Function.Injective att_b.framing)
    (_hatt_reg : att_b.IsRegular)
    {cT_b : ℝ} (hcT_pos : 0 < cT_b) (hcT4 : 4 * cT_b ≤ 1)
    (hTube_b : ∀ (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
      H.hiTube b (θ, w) = att_b.framing (θ, ⟨cT_b • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hcT_pos]
        nlinarith [mem_closedBall_zero_iff.mp w.2]⟩))
    (hDisj_C : ∀ k : κ, k ∉ S_active → k ≠ b → Disjoint (Set.range att_b.framing) (H.hi.C k)) :
    Topology.IsOpenEmbedding
      (extendedBeltChartUpperHalfPeeled H S_active hb att_b hatt_inj hcT_pos hcT4 hTube_b hDisj_C) := by
  let f := extendedBeltChartUpperHalfPeeled H S_active hb att_b hatt_inj hcT_pos hcT4 hTube_b hDisj_C
  -- 1. Open embedding on `U₁ := {p | ‖p.1.1‖ < 1}` via `beltChartUpperHalfPeeled`:
  let U₁ : Set (Metric.ball (0 : Euc 3) 2 × unitSphere 2) := {p | ‖p.1.1‖ < 1}
  have hU₁_open : IsOpen U₁ := isOpen_lt (continuous_subtype_val.comp continuous_fst).norm continuous_const
  let scale2 : U₁ ≃ₜ (Metric.ball (0 : Euc 3) 2 × unitSphere 2) :=
    { toFun := fun p => (⟨(2 : ℝ) • p.1.1.1, by
        have hp1 : ‖p.1.1.1‖ < 1 := p.2
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩, p.1.2)
      invFun := fun q => ⟨(⟨(1 / 2 : ℝ) • q.1.1, by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        linarith [mem_ball_zero_iff.mp q.1.2]⟩, q.2), by
        change ‖(1 / 2 : ℝ) • q.1.1‖ < 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        linarith [mem_ball_zero_iff.mp q.1.2]⟩
      left_inv := fun p => Subtype.ext (Prod.ext (Subtype.ext (by
        change (1 / 2 : ℝ) • ((2 : ℝ) • p.1.1.1) = p.1.1.1; rw [smul_smul]; norm_num)) rfl)
      right_inv := fun q => Prod.ext (Subtype.ext (by
        change (2 : ℝ) • ((1 / 2 : ℝ) • q.1.1) = q.1.1; rw [smul_smul]; norm_num)) rfl
      continuous_toFun := by
        have h : Continuous (fun p : U₁ => p.1.1.1) :=
          continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
        exact ((continuous_const (y := (2 : ℝ))).smul h |>.subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val)
      continuous_invFun := by
        have h : Continuous (fun q : Metric.ball (0 : Euc 3) 2 × unitSphere 2 => q.1.1) :=
          continuous_subtype_val.comp continuous_fst
        have hnorm : ∀ (q : Metric.ball (0 : Euc 3) 2 × unitSphere 2), ‖(1 / 2 : ℝ) • q.1.1‖ < 1 := by
          intro q
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
          linarith [mem_ball_zero_iff.mp q.1.2]
        let g : Metric.ball (0 : Euc 3) 2 × unitSphere 2 → Metric.ball (0 : Euc 3) 2 :=
          fun q => ⟨(1 / 2 : ℝ) • q.1.1, mem_ball_zero_iff.mpr (lt_trans (hnorm q) (by norm_num))⟩
        have hg : Continuous g :=
          ((continuous_const (y := (1 / 2 : ℝ))).smul h).subtype_mk _
        exact (hg.prodMk continuous_snd).subtype_mk (fun q => hnorm q) }
  have hf_U₁ : Topology.IsOpenEmbedding (f ∘ (Subtype.val : U₁ → _)) := by
    have heq : f ∘ (Subtype.val : U₁ → _) = (beltChartUpperHalfPeeled H S_active hb) ∘ scale2 := by
      funext p; exact extendedBeltChartUpperHalfPeeled_lt_one H S_active hb att_b hatt_inj hcT_pos hcT4 hTube_b hDisj_C p.1 p.2
    rw [heq]; exact (isOpenEmbedding_beltChartUpperHalfPeeled H S_active hb).comp scale2.isOpenEmbedding
  -- 2. Open embedding on `U₂ := {p | 1/2 < ‖p.1.1‖}` via `botEmbUpperHalfPeeled` + `att_b.framing`!
  let U₂ : Set (Metric.ball (0 : Euc 3) 2 × unitSphere 2) := {p | (1 / 2 : ℝ) < ‖p.1.1‖}
  have hU₂_open : IsOpen U₂ := isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst).norm
  -- Map `U₂` into `SphereS2 × ClosedD2` onto `SphereS2 × {v | cT_b < ‖v‖ < 4 * cT_b}` (open in `S² × D²(1)`!):
  let polar : U₂ → SphereS2 × ClosedD2 := fun p =>
    have hp_pos : 0 < ‖p.1.1.1‖ := by linarith [show (1 / 2 : ℝ) < ‖p.1.1.1‖ from p.2]
    have hp_lt2 : ‖p.1.1.1‖ < 2 := mem_ball_zero_iff.mp p.1.1.2
    (⟨‖p.1.1.1‖⁻¹ • p.1.1.1, by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']⟩,
     ⟨(2 * cT_b * ‖p.1.1.1‖) • p.1.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        mem_sphere_zero_iff_norm.mp p.1.2.2, mul_one]; nlinarith⟩)
  let AnnD2 : Set (SphereS2 × ClosedD2) := {q | cT_b < ‖q.2.1‖ ∧ ‖q.2.1‖ < 4 * cT_b}
  have hAnn_open : IsOpen AnnD2 :=
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd).norm).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd).norm continuous_const)
  let ePolar : U₂ ≃ₜ AnnD2 :=
    { toFun := fun p => ⟨polar p, by
        have hp_pos : 0 < ‖p.1.1.1‖ := by linarith [show (1 / 2 : ℝ) < ‖p.1.1.1‖ from p.2]
        have hp_lt2 : ‖p.1.1.1‖ < 2 := mem_ball_zero_iff.mp p.1.1.2
        have hnv : ‖(polar p).2.1‖ = 2 * cT_b * ‖p.1.1.1‖ := by
          change ‖(2 * cT_b * ‖p.1.1.1‖) • p.1.2.1‖ = _
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mem_sphere_zero_iff_norm.mp p.1.2.2, mul_one]
        change cT_b < ‖(polar p).2.1‖ ∧ ‖(polar p).2.1‖ < 4 * cT_b
        rw [hnv]; constructor <;> nlinarith [show (1 / 2 : ℝ) < ‖p.1.1.1‖ from p.2]⟩
      invFun := fun q =>
        have hq_pos : 0 < ‖q.1.2.1‖ := by linarith [q.2.1]
        let r : ℝ := ‖q.1.2.1‖ / (2 * cT_b)
        have hr_gt : 1 / 2 < r := by
          dsimp only [r]; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith [q.2.1]
        have hr_lt : r < 2 := by
          dsimp only [r]; rw [div_lt_iff₀ (by positivity)]; nlinarith [q.2.2]
        have hr_pos : 0 < r := by linarith
        ⟨(⟨r • q.1.1.1, by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos,
              mem_sphere_zero_iff_norm.mp q.1.1.2, mul_one]; exact hr_lt⟩,
          ⟨‖q.1.2.1‖⁻¹ • q.1.2.1, by
            change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
              abs_inv, abs_of_pos hq_pos, inv_mul_cancel₀ hq_pos.ne']⟩), by
          change (1 / 2 : ℝ) < ‖r • q.1.1.1‖
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mem_sphere_zero_iff_norm.mp q.1.1.2, mul_one]
          exact hr_gt⟩
      left_inv := fun p => by
        have hp_pos : 0 < ‖p.1.1.1‖ := by linarith [show (1 / 2 : ℝ) < ‖p.1.1.1‖ from p.2]
        have hnv : ‖(polar p).2.1‖ = 2 * cT_b * ‖p.1.1.1‖ := by
          change ‖(2 * cT_b * ‖p.1.1.1‖) • p.1.2.1‖ = _
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mem_sphere_zero_iff_norm.mp p.1.2.2, mul_one]
        apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
        · change (‖(polar p).2.1‖ / (2 * cT_b)) • (‖p.1.1.1‖⁻¹ • p.1.1.1) = p.1.1.1
          rw [hnv, smul_smul, show 2 * cT_b * ‖p.1.1.1‖ / (2 * cT_b) * ‖p.1.1.1‖⁻¹ = 1 by
            field_simp [hcT_pos.ne', hp_pos.ne'], one_smul]
        · change ‖(polar p).2.1‖⁻¹ • ((2 * cT_b * ‖p.1.1.1‖) • p.1.2.1) = p.1.2.1
          rw [hnv, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      right_inv := fun q => by
        have hq_pos : 0 < ‖q.1.2.1‖ := by linarith [q.2.1]
        let r : ℝ := ‖q.1.2.1‖ / (2 * cT_b)
        have hr_pos : 0 < r := div_pos hq_pos (by positivity)
        have hnr : ‖r • q.1.1.1‖ = r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mem_sphere_zero_iff_norm.mp q.1.1.2, mul_one]
        apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
        · change ‖r • q.1.1.1‖⁻¹ • (r • q.1.1.1) = q.1.1.1
          rw [hnr, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
        · change (2 * cT_b * ‖r • q.1.1.1‖) • (‖q.1.2.1‖⁻¹ • q.1.2.1) = q.1.2.1
          rw [hnr, smul_smul]
          have h1 : 2 * cT_b * r * ‖q.1.2.1‖⁻¹ = 1 := by
            dsimp only [r]; field_simp [hcT_pos.ne', hq_pos.ne']
          rw [h1, one_smul]
      continuous_toFun := by
        have hnorm_ne : ∀ p : U₂, ‖p.1.1.1‖ ≠ 0 := fun p => by linarith [show (1 / 2 : ℝ) < ‖p.1.1.1‖ from p.2]
        have h1 : Continuous (fun p : U₂ => (‖p.1.1.1‖⁻¹ • p.1.1.1)) :=
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm.inv₀ hnorm_ne).smul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
        have h2 : Continuous (fun p : U₂ => (2 * cT_b * ‖p.1.1.1‖) • p.1.2.1) :=
          (continuous_const.mul (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm).smul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
        exact ((h1.subtype_mk _).prodMk (h2.subtype_mk _)).subtype_mk _
      continuous_invFun := by
        have hq_ne : ∀ q : AnnD2, ‖q.1.2.1‖ ≠ 0 := fun q => by linarith [q.2.1]
        have h1 : Continuous (fun q : AnnD2 => (‖q.1.2.1‖ / (2 * cT_b)) • q.1.1.1) :=
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).norm.div_const _).smul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
        have h2 : Continuous (fun q : AnnD2 => ‖q.1.2.1‖⁻¹ • q.1.2.1) :=
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).norm.inv₀ hq_ne).smul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
        exact (((h1.subtype_mk _).prodMk (h2.subtype_mk _)).subtype_mk _) }
  -- `att_b.framing` restricted to `AnnD2` is an open embedding into `M_mid` by 4D Invariance of Domain!
  have hAnn_sub_open : IsOpen (att_b.framing '' AnnD2) := by
    let f_ext : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 → M_mid := fun p =>
      att_b.framing (p.1, ⟨(2 * cT_b) • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
    have hf_ext_cont : Continuous f_ext := by
      have h : Continuous (fun p : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 => p.2.1) :=
        continuous_subtype_val.comp continuous_snd
      exact att_b.framing.continuous.comp (continuous_fst.prodMk
        (((continuous_const (y := (2 * cT_b : ℝ))).smul h).subtype_mk _))
    have hf_ext_inj : Function.Injective f_ext := fun p₁ p₂ hEq => by
      have h := hatt_inj hEq
      have h1 := congrArg (fun q : SphereS2 × ClosedD2 => q.1) h
      have h2 : (2 * cT_b) • p₁.2.1 = (2 * cT_b) • p₂.2.1 := congrArg (fun z : SphereS2 × ClosedD2 => z.2.1) h
      exact Prod.ext h1 (Subtype.ext (smul_right_injective (Euc 2) (by positivity) h2))
    have hO4 : IsOpen (f_ext '' {q | ‖q.2.1‖ < 2}) := isOpen_hiTube_interior_4d f_ext hf_ext_cont hf_ext_inj
    have hK1_cl : IsClosed (att_b.framing '' {q : SphereS2 × ClosedD2 | ‖q.2.1‖ ≤ cT_b}) := by
      have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
      have hcomp : IsCompact ({q : SphereS2 × ClosedD2 | ‖q.2.1‖ ≤ cT_b} : Set (SphereS2 × ClosedD2)) :=
        (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const).isCompact
      exact (hcomp.image att_b.framing.continuous).isClosed
    have hEq_set : att_b.framing '' AnnD2 = (f_ext '' {q | ‖q.2.1‖ < 2}) \
        (att_b.framing '' {q : SphereS2 × ClosedD2 | ‖q.2.1‖ ≤ cT_b}) := by
      ext m; constructor
      · rintro ⟨⟨θ, v⟩, ⟨hv_gt, hv_lt⟩, rfl⟩
        refine ⟨⟨(θ, ⟨(2 * cT_b)⁻¹ • v.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
            have hpos : (0 : ℝ) < 2 * cT_b := by positivity
            rw [inv_mul_le_iff₀ hpos]; linarith⟩), ?_, ?_⟩, ?_⟩
        · change ‖(2 * cT_b)⁻¹ • v.1‖ < 2
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
          have hpos : (0 : ℝ) < 2 * cT_b := by positivity
          rw [inv_mul_lt_iff₀ hpos]; linarith
        · change att_b.framing (θ, ⟨(2 * cT_b) • ((2 * cT_b)⁻¹ • v.1), _⟩) = att_b.framing (θ, v)
          congr 1; apply Prod.ext; · rfl
          apply Subtype.ext
          change (2 * cT_b) • ((2 * cT_b)⁻¹ • v.1) = v.1
          rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
        · rintro ⟨⟨θ', v'⟩, hv'_le, hEq⟩
          have h := hatt_inj hEq
          have hv_eq : v'.1 = v.1 := congrArg (fun z : SphereS2 × ClosedD2 => z.2.1) h
          have hv'_le' : ‖v'.1‖ ≤ cT_b := hv'_le
          rw [hv_eq] at hv'_le'; linarith
      · rintro ⟨⟨⟨θ, w⟩, hw_lt, rfl⟩, hnotK⟩
        let v : ClosedD2 := ⟨(2 * cT_b) • w.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          nlinarith [mem_closedBall_zero_iff.mp w.2]⟩
        refine ⟨(θ, v), ⟨?_, ?_⟩, rfl⟩
        · by_contra hle; push Not at hle
          exact hnotK ⟨(θ, v), hle, rfl⟩
        · change ‖(2 * cT_b) • w.1‖ < 4 * cT_b
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          have hw_lt' : ‖w.1‖ < 2 := hw_lt
          nlinarith
    rw [hEq_set]; exact hO4.sdiff hK1_cl
  have hAnn_not_C : ∀ q : AnnD2, att_b.framing q.1 ∈ ((⋃ k : {k : κ // k ∉ S_active}, H.hi.C k.1)ᶜ : Set M_mid) := by
    intro q hmem
    rcases mem_iUnion.mp hmem with ⟨⟨k, hk⟩, hC⟩
    by_cases hkb : k = b
    · subst hkb
      set r := (H.hi.attach3 k).symm ⟨att_b.framing q.1, hC⟩
      have hrEq : (H.hi.attach3 k r).1 = att_b.framing q.1 :=
        congrArg Subtype.val ((H.hi.attach3 k).apply_symm_apply ⟨att_b.framing q.1, hC⟩)
      rw [H.hiAtt_eq_hiTube k r] at hrEq
      erw [hTube_b] at hrEq
      have hv_eq := congrArg (fun z : SphereS2 × ClosedD2 => ‖z.2.1‖) (hatt_inj hrEq)
      have hnorm_r : ‖cT_b • (modelH3ToDiskCap (H.hi_r₀_pos k) ⟨r.1, r.2.1⟩).2.1‖ ≤ cT_b := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcT_pos]
        nlinarith [mem_closedBall_zero_iff.mp (modelH3ToDiskCap (H.hi_r₀_pos k) ⟨r.1, r.2.1⟩).2.2]
      dsimp only at hv_eq; linarith [show cT_b < ‖q.1.2.1‖ from q.2.1]
    · exact Set.disjoint_left.mp (hDisj_C k hk hkb) ⟨q.1, rfl⟩ hC
  have hatt_emb : Topology.IsEmbedding att_b.framing := by
    have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    let eF : (SphereS2 × ClosedD2) ≃ₜ Set.range att_b.framing :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective att_b.framing hatt_inj)
        (att_b.framing.continuous.subtype_mk _)
    exact (Topology.IsEmbedding.subtypeVal (p := (· ∈ Set.range att_b.framing))).comp eF.isEmbedding
  have hAnn_openEmb : Topology.IsOpenEmbedding
      (fun q : AnnD2 => (⟨att_b.framing q.1, hAnn_not_C q⟩ : ((⋃ k : {k : κ // k ∉ S_active}, H.hi.C k.1)ᶜ : Set M_mid))) := by
    have hemb_val : Topology.IsEmbedding (fun q : AnnD2 => att_b.framing q.1) :=
      hatt_emb.comp Topology.IsEmbedding.subtypeVal
    have hemb : Topology.IsEmbedding
        (fun q : AnnD2 => (⟨att_b.framing q.1, hAnn_not_C q⟩ : ((⋃ k : {k : κ // k ∉ S_active}, H.hi.C k.1)ᶜ : Set M_mid))) :=
      (Topology.IsEmbedding.subtypeVal.of_comp_iff).mp hemb_val
    refine ⟨hemb, ?_⟩
    have hrng : Set.range (fun q : AnnD2 => (⟨att_b.framing q.1, hAnn_not_C q⟩ :
        ((⋃ k : {k : κ // k ∉ S_active}, H.hi.C k.1)ᶜ : Set M_mid))) =
        Subtype.val ⁻¹' (att_b.framing '' AnnD2) := by
      ext m; constructor
      · rintro ⟨q, rfl⟩; exact ⟨q.1, q.2, rfl⟩
      · rintro ⟨q, hq, hEq⟩; exact ⟨⟨q, hq⟩, Subtype.ext hEq⟩
    rw [hrng]; exact hAnn_sub_open.preimage continuous_subtype_val
  have hf_U₂ : Topology.IsOpenEmbedding (f ∘ (Subtype.val : U₂ → _)) := by
    have heq : f ∘ (Subtype.val : U₂ → _) =
        (botEmbUpperHalfPeeled H S_active) ∘
          (fun q : AnnD2 => (⟨att_b.framing q.1, hAnn_not_C q⟩ : ((⋃ k : {k : κ // k ∉ S_active}, H.hi.C k.1)ᶜ : Set M_mid))) ∘
          ePolar := by
      funext p
      apply Subtype.ext
      exact extendedBeltChartUpperHalfPeeled_gt_half H S_active hb att_b hatt_inj hcT_pos hcT4 hTube_b hDisj_C p.1 p.2
    rw [heq]
    exact (isOpenEmbedding_botEmbUpperHalfPeeled H S_active).comp (hAnn_openEmb.comp ePolar.isOpenEmbedding)
  -- 3. Combine `hf_U₁` and `hf_U₂` into global open embedding of `f`!
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases h1 : ‖p.1.1‖ < 1
    · exact (continuousOn_iff_continuous_domRestrict.mpr hf_U₁.continuous).continuousAt (hU₁_open.mem_nhds h1)
    · have h2 : (1 / 2 : ℝ) < ‖p.1.1‖ := by linarith [not_lt.mp h1]
      exact (continuousOn_iff_continuous_domRestrict.mpr hf_U₂.continuous).continuousAt (hU₂_open.mem_nhds h2)
  have hf_open : IsOpenMap f := by
    intro W hW
    have hW_eq : W = (W ∩ U₁) ∪ (W ∩ U₂) := by
      ext p; simp only [mem_union, mem_inter_iff]; constructor
      · intro hp
        by_cases h1 : ‖p.1.1‖ < 1
        · exact Or.inl ⟨hp, h1⟩
        · exact Or.inr ⟨hp, show (1 / 2 : ℝ) < ‖p.1.1‖ by linarith [not_lt.mp h1]⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    rw [hW_eq, Set.image_union]
    have h1 : IsOpen (f '' (W ∩ U₁)) := by
      have heq : f '' (W ∩ U₁) = (f ∘ (Subtype.val : U₁ → _)) '' (Subtype.val ⁻¹' W) := by
        ext y; simp only [Set.mem_image, Set.mem_inter_iff, Function.comp_apply, mem_preimage, Subtype.exists]
        constructor
        · rintro ⟨p, ⟨hpW, hp1⟩, rfl⟩; exact ⟨p, hp1, hpW, rfl⟩
        · rintro ⟨p, hp1, hpW, rfl⟩; exact ⟨p, ⟨hpW, hp1⟩, rfl⟩
      rw [heq]; exact hf_U₁.isOpenMap _ (hW.preimage continuous_subtype_val)
    have h2 : IsOpen (f '' (W ∩ U₂)) := by
      have heq : f '' (W ∩ U₂) = (f ∘ (Subtype.val : U₂ → _)) '' (Subtype.val ⁻¹' W) := by
        ext y; simp only [Set.mem_image, Set.mem_inter_iff, Function.comp_apply, mem_preimage, Subtype.exists]
        constructor
        · rintro ⟨p, ⟨hpW, hp2⟩, rfl⟩; exact ⟨p, hp2, hpW, rfl⟩
        · rintro ⟨p, hp2, hpW, rfl⟩; exact ⟨p, ⟨hpW, hp2⟩, rfl⟩
      rw [heq]; exact hf_U₂.isOpenMap _ (hW.preimage continuous_subtype_val)
    exact h1.union h2
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ hEq
    by_cases h1 : ‖p₁.1.1‖ < 1
    · by_cases h2 : ‖p₂.1.1‖ < 1
      · exact congrArg Subtype.val (hf_U₁.injective (show (f ∘ Subtype.val) ⟨p₁, h1⟩ = (f ∘ Subtype.val) ⟨p₂, h2⟩ from hEq))
      · by_cases h1' : (1 / 2 : ℝ) < ‖p₁.1.1‖
        · exact congrArg Subtype.val (hf_U₂.injective (show (f ∘ Subtype.val) ⟨p₁, h1'⟩ =
            (f ∘ Subtype.val) ⟨p₂, show (1 / 2 : ℝ) < ‖p₂.1.1‖ by linarith [not_lt.mp h2]⟩ from hEq))
        · -- `‖p₁‖ ≤ 1/2` and `‖p₂‖ ≥ 1`: `f p₁` is `collarZero (topSliceUpperHalf H b (2•p₁, u₁))` with `‖2•p₁‖ ≤ 1`,
          -- while `f p₂` is `botEmb (att_b.framing (θ₂, v₂))` with `‖v₂‖ = 2 * cT_b * ‖p₂‖ ≥ 2 * cT_b > cT_b`!
          exfalso
          have hp₁_le : ‖p₁.1.1‖ ≤ 1 / 2 := not_lt.mp h1'
          have hp₂_ge : 1 ≤ ‖p₂.1.1‖ := not_lt.mp h2
          have hEq_val : (f p₁).1 = (f p₂).1 := congrArg Subtype.val hEq
          dsimp only [f] at hEq_val
          rw [extendedBeltChartUpperHalfPeeled_lt_one H S_active hb att_b hatt_inj hcT_pos hcT4 hTube_b hDisj_C p₁ h1,
            extendedBeltChartUpperHalfPeeled_gt_half H S_active hb att_b hatt_inj hcT_pos hcT4 hTube_b hDisj_C p₂ (by linarith)] at hEq_val
          let x1 : Metric.closedBall (0 : Euc 3) 2 := ⟨(2 : ℝ) • p₁.1.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩
          have hx1_le : ‖x1.1‖ ≤ 1 := by
            change ‖(2 : ℝ) • p₁.1.1‖ ≤ 1; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
          change (H.hi.collarHiHomeo.symm (topSliceUpperHalf H b (x1, p₁.2), 0)).1 = _ at hEq_val
          rw [topSliceUpperHalf_le_one H b (x1, p₁.2) hx1_le] at hEq_val
          -- `hiBelt3DiskCap H b` lies in `Set.range (H.hiBelt3 b)`:
          let d2 : unitDisk 2 := ⟨p₁.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p₁.2.2))⟩
          let qH3 := (modelH3ToDiskCap (H.hi_r₀_pos b)).symm (⟨x1.1, mem_closedBall_zero_iff.mpr hx1_le⟩, d2)
          have hB : qH3.1 ∈ ModelBelt3 := by
            rw [← modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos b), (modelH3ToDiskCap (H.hi_r₀_pos b)).apply_symm_apply]
            exact p₁.2.2
          have hBelt_eq : hiBelt3DiskCap H b (⟨x1.1, mem_closedBall_zero_iff.mpr hx1_le⟩, p₁.2) =
              H.hiBelt3 b ⟨qH3.1, hB⟩ := rfl
          rw [hBelt_eq, H.hiBelt3_collar b ⟨qH3.1, hB⟩] at hEq_val
          obtain ⟨hA, hmEq⟩ := H.hi_inter_bot_H3 b _ ⟨qH3.1, hB.1⟩ hEq_val.symm
          rw [H.hiAtt_eq_hiTube b ⟨qH3.1, hA⟩] at hmEq
          erw [hTube_b] at hmEq
          have hv_eq := congrArg (fun z : SphereS2 × ClosedD2 => ‖z.2.1‖) (hatt_inj hmEq)
          have hnorm_v2 : ‖(2 * cT_b * ‖p₂.1.1‖) • p₂.2.1‖ = 2 * cT_b * ‖p₂.1.1‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mem_sphere_zero_iff_norm.mp p₂.2.2, mul_one]
          have hnorm_q : ‖cT_b • (modelH3ToDiskCap (H.hi_r₀_pos b) ⟨qH3.1, hA.1⟩).2.1‖ ≤ cT_b := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcT_pos]
            nlinarith [mem_closedBall_zero_iff.mp (modelH3ToDiskCap (H.hi_r₀_pos b) ⟨qH3.1, hA.1⟩).2.2]
          dsimp only at hv_eq; rw [hnorm_v2] at hv_eq; nlinarith
    · by_cases h2 : ‖p₂.1.1‖ < 1
      · by_cases h2' : (1 / 2 : ℝ) < ‖p₂.1.1‖
        · exact congrArg Subtype.val (hf_U₂.injective (show (f ∘ Subtype.val) ⟨p₁, show (1 / 2 : ℝ) < ‖p₁.1.1‖ by linarith [not_lt.mp h1]⟩ =
            (f ∘ Subtype.val) ⟨p₂, h2'⟩ from hEq))
        · exfalso
          have hp₂_le : ‖p₂.1.1‖ ≤ 1 / 2 := not_lt.mp h2'
          have hp₁_ge : 1 ≤ ‖p₁.1.1‖ := not_lt.mp h1
          have hEq_val : (f p₂).1 = (f p₁).1 := (congrArg Subtype.val hEq).symm
          dsimp only [f] at hEq_val
          rw [extendedBeltChartUpperHalfPeeled_lt_one H S_active hb att_b hatt_inj hcT_pos hcT4 hTube_b hDisj_C p₂ h2,
            extendedBeltChartUpperHalfPeeled_gt_half H S_active hb att_b hatt_inj hcT_pos hcT4 hTube_b hDisj_C p₁ (by linarith)] at hEq_val
          let x2 : Metric.closedBall (0 : Euc 3) 2 := ⟨(2 : ℝ) • p₂.1.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩
          have hx2_le : ‖x2.1‖ ≤ 1 := by
            change ‖(2 : ℝ) • p₂.1.1‖ ≤ 1; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
          change (H.hi.collarHiHomeo.symm (topSliceUpperHalf H b (x2, p₂.2), 0)).1 = _ at hEq_val
          rw [topSliceUpperHalf_le_one H b (x2, p₂.2) hx2_le] at hEq_val
          let d2 : unitDisk 2 := ⟨p₂.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p₂.2.2))⟩
          let qH3 := (modelH3ToDiskCap (H.hi_r₀_pos b)).symm (⟨x2.1, mem_closedBall_zero_iff.mpr hx2_le⟩, d2)
          have hB : qH3.1 ∈ ModelBelt3 := by
            rw [← modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos b), (modelH3ToDiskCap (H.hi_r₀_pos b)).apply_symm_apply]
            exact p₂.2.2
          have hBelt_eq : hiBelt3DiskCap H b (⟨x2.1, mem_closedBall_zero_iff.mpr hx2_le⟩, p₂.2) =
              H.hiBelt3 b ⟨qH3.1, hB⟩ := rfl
          rw [hBelt_eq, H.hiBelt3_collar b ⟨qH3.1, hB⟩] at hEq_val
          obtain ⟨hA, hmEq⟩ := H.hi_inter_bot_H3 b _ ⟨qH3.1, hB.1⟩ hEq_val.symm
          rw [H.hiAtt_eq_hiTube b ⟨qH3.1, hA⟩] at hmEq
          erw [hTube_b] at hmEq
          have hv_eq := congrArg (fun z : SphereS2 × ClosedD2 => ‖z.2.1‖) (hatt_inj hmEq)
          have hnorm_v1 : ‖(2 * cT_b * ‖p₁.1.1‖) • p₁.2.1‖ = 2 * cT_b * ‖p₁.1.1‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mem_sphere_zero_iff_norm.mp p₁.2.2, mul_one]
          have hnorm_q : ‖cT_b • (modelH3ToDiskCap (H.hi_r₀_pos b) ⟨qH3.1, hA.1⟩).2.1‖ ≤ cT_b := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcT_pos]
            nlinarith [mem_closedBall_zero_iff.mp (modelH3ToDiskCap (H.hi_r₀_pos b) ⟨qH3.1, hA.1⟩).2.2]
          dsimp only at hv_eq; rw [hnorm_v1] at hv_eq; nlinarith
      · exact congrArg Subtype.val (hf_U₂.injective (show (f ∘ Subtype.val) ⟨p₁, show (1 / 2 : ℝ) < ‖p₁.1.1‖ by linarith [not_lt.mp h1]⟩ =
          (f ∘ Subtype.val) ⟨p₂, show (1 / 2 : ℝ) < ‖p₂.1.1‖ by linarith [not_lt.mp h2]⟩ from hEq))
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hf_cont hf_inj hf_open

/-- **Lift Any Compactly Supported `AmbientIsotopy 4 U` on an Open Embedding `φ : V → X` (`extendIsotopyOfOpenEmbEuc4`)**:
Purely topological extension of an `AmbientIsotopy 4 U` (`U ⊆ V`, `IsOpen V`, `Topology.IsOpenEmbedding φ`)
to a `GlobalIsotopy X` fixing `(φ '' (Subtype.val ⁻¹' U))ᶜ` pointwise for all `t ∈ [0, 1]`! -/
def extendIsotopyOfOpenEmbEuc4 {X : Type*} [TopologicalSpace X] [T2Space X]
    {V U : Set Euc4} (_hV : IsOpen V) (hUV : U ⊆ V)
    (φ : V → X) (hφ : Topology.IsOpenEmbedding φ)
    (A : AmbientIsotopy 4 U) : GlobalIsotopy X := by
  classical
  let K : Set Euc4 := A.exists_compact_support.choose
  have hKU : K ⊆ U := A.exists_compact_support.choose_spec.1
  have hKV : K ⊆ V := hKU.trans hUV
  have hKc : IsCompact K := A.exists_compact_support.choose_spec.2.1
  have hKfix : ∀ t x, x ∉ K → A.homeo t x = x := A.exists_compact_support.choose_spec.2.2
  have hKfix_symm : ∀ t x, x ∉ K → (A.homeo t).symm x = x := fun t x hx => by
    calc (A.homeo t).symm x = (A.homeo t).symm (A.homeo t x) := by rw [hKfix t x hx]
      _ = x := (A.homeo t).symm_apply_apply x
  let K' : Set V := Subtype.val ⁻¹' K
  have hK'c : IsCompact K' := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have himg : (Subtype.val : V → Euc4) '' K' = K := by
      ext x; constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hx; exact ⟨⟨x, hKV hx⟩, hx, rfl⟩
    rwa [himg]
  have hmaps_V : ∀ (t : ℝ) (z : V), A.homeo t z.1 ∈ V := fun t z => by
    by_cases hz : z.1 ∈ K
    · by_contra hnot
      have hnotK : A.homeo t z.1 ∉ K := fun h => hnot (hKV h)
      have heq := (A.homeo t).injective (hKfix t (A.homeo t z.1) hnotK)
      exact hnotK (heq.symm ▸ hz)
    · rw [hKfix t z.1 hz]; exact z.2
  have hmaps_V_symm : ∀ (t : ℝ) (z : V), (A.homeo t).symm z.1 ∈ V := fun t z => by
    by_cases hz : z.1 ∈ K
    · by_contra hnot
      have hnotK : (A.homeo t).symm z.1 ∉ K := fun h => hnot (hKV h)
      have hfx := hKfix t ((A.homeo t).symm z.1) hnotK
      rw [(A.homeo t).apply_symm_apply] at hfx
      exact hnotK (hfx ▸ hz)
    · rw [hKfix_symm t z.1 hz]; exact z.2
  let g_fwd : unitInterval → (V ≃ₜ V) := fun t =>
    { toFun := fun z => ⟨A.homeo t.1 z.1, hmaps_V t.1 z⟩
      invFun := fun z => ⟨(A.homeo t.1).symm z.1, hmaps_V_symm t.1 z⟩
      left_inv := fun z => Subtype.ext ((A.homeo t.1).symm_apply_apply z.1)
      right_inv := fun z => Subtype.ext ((A.homeo t.1).apply_symm_apply z.1)
      continuous_toFun := ((A.homeo t.1).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((A.homeo t.1).symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hg_fix : ∀ (t : unitInterval) (z : V), z ∉ K' → g_fwd t z = z := fun t z hz =>
    Subtype.ext (hKfix t.1 z.1 hz)
  have hg_fix_symm : ∀ (t : unitInterval) (z : V), z ∉ K' → (g_fwd t).symm z = z := fun t z hz =>
    Subtype.ext (hKfix_symm t.1 z.1 hz)
  let h : unitInterval → (X ≃ₜ X) := fun t =>
    DiffTop.extendHomeoOfOpenEmbedding hφ (g_fwd t) hK'c (hg_fix t)
  have hcont_joint : ∀ (g : unitInterval → (V ≃ₜ V))
      (hg_cont : Continuous (fun p : unitInterval × V => g p.1 p.2))
      (hgf : ∀ t z, z ∉ K' → g t z = z),
      Continuous (fun p : unitInterval × X =>
        DiffTop.extendHomeoOfOpenEmbedding hφ (g p.1) hK'c (hgf p.1) p.2) := by
    intro g hg_cont hgf
    rw [continuous_iff_continuousAt]
    rintro ⟨t, y⟩
    by_cases hy : y ∈ Set.range φ
    · rcases hy with ⟨z, rfl⟩
      let eR : V ≃ₜ Set.range φ := hφ.isEmbedding.toHomeomorph
      have heR_eq : ∀ w : Set.range φ, φ (eR.symm w) = w.1 := fun w => by
        rw [← hφ.isEmbedding.toHomeomorph_apply_coe (eR.symm w)]
        exact congrArg Subtype.val (eR.apply_symm_apply w)
      have hopen : IsOpen ((Set.univ : Set unitInterval) ×ˢ Set.range φ) :=
        isOpen_univ.prod hφ.isOpen_range
      have hcontOn : ContinuousOn
          (fun p : unitInterval × X => DiffTop.extendHomeoOfOpenEmbedding hφ (g p.1) hK'c (hgf p.1) p.2)
          ((Set.univ : Set unitInterval) ×ˢ Set.range φ) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hcomp : Continuous (fun q : ((Set.univ : Set unitInterval) ×ˢ Set.range φ) =>
            φ (g q.1.1 (eR.symm ⟨q.1.2, q.2.2⟩))) :=
          hφ.continuous.comp (hg_cont.comp ((continuous_fst.comp continuous_subtype_val).prodMk
            (eR.symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk fun q => q.2.2))))
        refine hcomp.congr fun q => ?_
        have hq_eq : q.1.2 = φ (eR.symm ⟨q.1.2, q.2.2⟩) := (heR_eq ⟨q.1.2, q.2.2⟩).symm
        exact (DiffTop.extendHomeoOfOpenEmbedding_apply_chart hφ (g q.1.1) hK'c (hgf q.1.1)
          (eR.symm ⟨q.1.2, q.2.2⟩)).symm.trans (congrArg _ hq_eq.symm)
      exact hcontOn.continuousAt (hopen.mem_nhds ⟨trivial, ⟨z, rfl⟩⟩)
    · have hclosed : IsClosed (φ '' K') := (hK'c.image hφ.continuous).isClosed
      have hopen : IsOpen ((Set.univ : Set unitInterval) ×ˢ (φ '' K')ᶜ) := isOpen_univ.prod hclosed.isOpen_compl
      have hy_compl : y ∈ (φ '' K')ᶜ := fun ⟨z, _, hzy⟩ => hy ⟨z, hzy⟩
      have hev : (fun p : unitInterval × X => DiffTop.extendHomeoOfOpenEmbedding hφ (g p.1) hK'c (hgf p.1) p.2) =ᶠ[𝓝 (t, y)]
          (fun p : unitInterval × X => p.2) :=
        Filter.eventually_of_mem (hopen.mem_nhds ⟨trivial, hy_compl⟩) fun p hp =>
          DiffTop.extendHomeoOfOpenEmbedding_apply_outside hφ (g p.1) hK'c (hgf p.1) hp.2
      exact continuous_snd.continuousAt.congr hev.symm
  refine
    { homeo := h
      homeo_zero := by
        ext y
        change DiffTop.extendHomeoOfOpenEmbedding hφ (g_fwd 0) hK'c (hg_fix 0) y = y
        by_cases hy : y ∈ Set.range φ
        · rcases hy with ⟨z, rfl⟩
          rw [DiffTop.extendHomeoOfOpenEmbedding_apply_chart]
          have h0 : g_fwd 0 z = z := Subtype.ext (by change A.homeo 0 z.1 = z.1; rw [A.homeo_zero]; rfl)
          rw [h0]
        · exact DiffTop.extendHomeoOfOpenEmbedding_apply_outside hφ (g_fwd 0) hK'c (hg_fix 0)
            (fun ⟨z, _, hzy⟩ => hy ⟨z, hzy⟩)
      continuous_fwd := hcont_joint g_fwd
        ((A.continuous_apply.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _) hg_fix
      continuous_bwd := by
        have hsymm_eq : ∀ t : unitInterval, (h t).symm =
            DiffTop.extendHomeoOfOpenEmbedding hφ (g_fwd t).symm hK'c (hg_fix_symm t) := fun t => by
          ext y; apply (h t).injective; rw [(h t).apply_symm_apply]
          by_cases hy : y ∈ Set.range φ
          · rcases hy with ⟨z, rfl⟩
            symm
            change DiffTop.extendHomeoOfOpenEmbedding hφ (g_fwd t) hK'c (hg_fix t)
              (DiffTop.extendHomeoOfOpenEmbedding hφ (g_fwd t).symm hK'c (hg_fix_symm t) (φ z)) = φ z
            rw [DiffTop.extendHomeoOfOpenEmbedding_apply_chart, DiffTop.extendHomeoOfOpenEmbedding_apply_chart,
              (g_fwd t).apply_symm_apply]
          · have hnot : y ∉ φ '' K' := fun ⟨z, _, hzy⟩ => hy ⟨z, hzy⟩
            symm
            change DiffTop.extendHomeoOfOpenEmbedding hφ (g_fwd t) hK'c (hg_fix t)
              (DiffTop.extendHomeoOfOpenEmbedding hφ (g_fwd t).symm hK'c (hg_fix_symm t) y) = y
            rw [DiffTop.extendHomeoOfOpenEmbedding_apply_outside hφ _ hK'c _ hnot,
              DiffTop.extendHomeoOfOpenEmbedding_apply_outside hφ _ hK'c _ hnot]
        have hfun : (fun p : unitInterval × X => (h p.1).symm p.2) =
            (fun p : unitInterval × X =>
              DiffTop.extendHomeoOfOpenEmbedding hφ (g_fwd p.1).symm hK'c (hg_fix_symm p.1) p.2) := by
          funext p; rw [hsymm_eq p.1]
        rw [hfun]
        exact hcont_joint (fun t => (g_fwd t).symm)
          ((A.continuous_symm_apply.comp ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd))).subtype_mk _) hg_fix_symm }

lemma extendIsotopyOfOpenEmbEuc4_apply_chart {X : Type*} [TopologicalSpace X] [T2Space X]
    {V U : Set Euc4} (hV : IsOpen V) (hUV : U ⊆ V)
    (φ : V → X) (hφ : Topology.IsOpenEmbedding φ)
    (A : AmbientIsotopy 4 U) (t : unitInterval) (z : V) :
    (extendIsotopyOfOpenEmbEuc4 hV hUV φ hφ A).homeo t (φ z) =
      φ ⟨A.homeo t.1 z.1, by
        by_cases hz : z.1 ∈ A.exists_compact_support.choose
        · by_contra hnot
          have hnotK : A.homeo t.1 z.1 ∉ A.exists_compact_support.choose :=
            fun h => hnot (hUV (A.exists_compact_support.choose_spec.1 h))
          have heq := (A.homeo t.1).injective (A.exists_compact_support.choose_spec.2.2 t.1 _ hnotK)
          exact hnotK (heq.symm ▸ hz)
        · rw [A.exists_compact_support.choose_spec.2.2 t.1 z.1 hz]; exact z.2⟩ := by
  unfold extendIsotopyOfOpenEmbEuc4; dsimp only
  exact DiffTop.extendHomeoOfOpenEmbedding_apply_chart hφ _ _ _ z

lemma extendIsotopyOfOpenEmbEuc4_apply_outside {X : Type*} [TopologicalSpace X] [T2Space X]
    {V U : Set Euc4} (hV : IsOpen V) (hUV : U ⊆ V)
    (φ : V → X) (hφ : Topology.IsOpenEmbedding φ)
    (A : AmbientIsotopy 4 U) (t : unitInterval) {y : X}
    (hy : y ∉ φ '' (Subtype.val ⁻¹' U)) :
    (extendIsotopyOfOpenEmbEuc4 hV hUV φ hφ A).homeo t y = y := by
  unfold extendIsotopyOfOpenEmbEuc4; dsimp only
  refine DiffTop.extendHomeoOfOpenEmbedding_apply_outside hφ _ _ _ ?_
  rintro ⟨z, hzK, rfl⟩
  exact hy ⟨z, A.exists_compact_support.choose_spec.1 hzK, rfl⟩

/-- Euclidean domain `beltEucDom := {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 4 ∧ |x 3| < π / 2}`
and its open embedding into `Metric.ball (0 : Euc 3) 2 × unitSphere 2` via `(Y, α) ↦ (Y, (cos α, sin α))`! -/
def beltEucDom : Set Euc4 :=
  {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 4 ∧ |x 3| < Real.pi / 2}

lemma isOpen_beltEucDom : IsOpen beltEucDom :=
  (isOpen_lt ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).add
      ((PiLp.continuous_apply 2 _ 2).pow 2)) continuous_const).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ 3).abs continuous_const)

def beltEucToBallSphere (z : beltEucDom) : Metric.ball (0 : Euc 3) 2 × unitSphere 2 :=
  (⟨WithLp.toLp 2 ![z.1 0, z.1 1, z.1 2], by
      rw [mem_ball_zero_iff]
      have hsq : ‖(WithLp.toLp 2 ![z.1 0, z.1 1, z.1 2] : Euc 3)‖ ^ 2 = z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![z.1 0, z.1 1, z.1 2] : Euc 3), z.2.1]⟩,
   ⟨WithLp.toLp 2 ![Real.cos (z.1 3), Real.sin (z.1 3)], by
      change _ ∈ Metric.sphere (0 : Euc 2) 1
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![Real.cos (z.1 3), Real.sin (z.1 3)] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (z.1 3), Real.sin (z.1 3)] : Euc 2)]⟩)

lemma isOpenEmbedding_beltEucToBallSphere : Topology.IsOpenEmbedding beltEucToBallSphere := by
  let U_rng : Set (Metric.ball (0 : Euc 3) 2 × unitSphere 2) := {p | 0 < p.2.1 0}
  have hU_open : IsOpen U_rng :=
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd))
  let e : beltEucDom ≃ₜ U_rng :=
    { toFun := fun z => ⟨beltEucToBallSphere z, by
        change 0 < Real.cos (z.1 3)
        exact Real.cos_pos_of_mem_Ioo (abs_lt.mp z.2.2)⟩
      invFun := fun p => ⟨WithLp.toLp 2 ![p.1.1.1 0, p.1.1.1 1, p.1.1.1 2, Real.arcsin (p.1.2.1 1)], by
        have hsq : p.1.1.1 0 ^ 2 + p.1.1.1 1 ^ 2 + p.1.1.1 2 ^ 2 = ‖p.1.1.1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
        have h1 : p.1.1.1 0 ^ 2 + p.1.1.1 1 ^ 2 + p.1.1.1 2 ^ 2 < 4 := by
          rw [hsq]; nlinarith [norm_nonneg p.1.1.1, mem_ball_zero_iff.mp p.1.1.2]
        have hu_sq : p.1.2.1 0 ^ 2 + p.1.2.1 1 ^ 2 = 1 := by
          have := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp p.1.2.2)
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
          simpa [Real.norm_eq_abs, sq_abs] using this
        have hpos0 : 0 < p.1.2.1 0 := p.2
        have hlt1 : |p.1.2.1 1| < 1 := by
          have : (p.1.2.1 1) ^ 2 < 1 := by nlinarith
          exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
        have h2 : |Real.arcsin (p.1.2.1 1)| < Real.pi / 2 := by
          rw [abs_lt]
          have hmem : p.1.2.1 1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨(abs_lt.mp hlt1).1.le, (abs_lt.mp hlt1).2.le⟩
          exact ⟨by
            have h1 := Real.strictMonoOn_arcsin (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1) hmem (abs_lt.mp hlt1).1
            rwa [Real.arcsin_neg_one] at h1,
            by
            have h1 := Real.strictMonoOn_arcsin hmem (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1) (abs_lt.mp hlt1).2
            rwa [Real.arcsin_one] at h1⟩
        exact ⟨h1, h2⟩⟩
      left_inv := fun z => by
        apply Subtype.ext; ext i; fin_cases i <;> simp [beltEucToBallSphere]
        exact Real.arcsin_sin (abs_lt.mp z.2.2).1.le (abs_lt.mp z.2.2).2.le
      right_inv := fun p => by
        apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> ext i <;> fin_cases i
        · simp [beltEucToBallSphere]
        · simp [beltEucToBallSphere]
        · simp [beltEucToBallSphere]
        · change Real.cos (Real.arcsin (p.1.2.1 1)) = p.1.2.1 0
          rw [Real.cos_arcsin]
          have hu_sq : p.1.2.1 0 ^ 2 + p.1.2.1 1 ^ 2 = 1 := by
            have := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp p.1.2.2)
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
            simpa [Real.norm_eq_abs, sq_abs] using this
          have h1 : 1 - (p.1.2.1 1) ^ 2 = (p.1.2.1 0) ^ 2 := by linarith
          rw [h1, Real.sqrt_sq (le_of_lt p.2)]
        · simp only [beltEucToBallSphere, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          have hu_sq : p.1.2.1 0 ^ 2 + p.1.2.1 1 ^ 2 = 1 := by
            have := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp p.1.2.2)
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
            simpa [Real.norm_eq_abs, sq_abs] using this
          exact Real.sin_arcsin (by nlinarith [sq_nonneg (p.1.2.1 0)]) (by nlinarith [sq_nonneg (p.1.2.1 0)])
      continuous_toFun := by
        have h1 : Continuous (fun z : beltEucDom => (WithLp.toLp 2 ![z.1 0, z.1 1, z.1 2] : Euc 3)) :=
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp
            (continuous_pi fun i => by fin_cases i <;> exact (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val)
        have h2 : Continuous (fun z : beltEucDom => (WithLp.toLp 2 ![Real.cos (z.1 3), Real.sin (z.1 3)] : Euc 2)) :=
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp
            (continuous_pi fun i => by
              fin_cases i
              · exact Real.continuous_cos.comp ((PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val)
              · exact Real.continuous_sin.comp ((PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val))
        exact ((h1.subtype_mk _).prodMk (h2.subtype_mk _)).subtype_mk _
      continuous_invFun := by
        refine ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp
          (continuous_pi fun i => ?_)).subtype_mk _
        fin_cases i
        · exact (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
        · exact (PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
        · exact (PiLp.continuous_apply 2 _ 2).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
        · exact Real.continuous_arcsin.comp
            ((PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))) }
  have heq : beltEucToBallSphere = Subtype.val ∘ e := rfl
  rw [heq]
  exact hU_open.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

end Part2AUpperHalfAndExtendedBelt

/-! ## Part 2B — Polar Concentration, Global Pushoff Persistence, & Single Annular Handle Slide -/

section Part2BSingleAnnularHandleSlide

/-- Inverse of an `OrientationPreservingS2Diffeo` (`det > 0` via inverse function derivative `det(A⁻¹) = det(A)⁻¹ > 0`!). -/
def OrientationPreservingS2Diffeo.symm (φ : OrientationPreservingS2Diffeo) :
    OrientationPreservingS2Diffeo where
  toHomeo := φ.toHomeo.symm
  extFun := φ.extInv
  extInv := φ.extFun
  contDiffOn_extFun := φ.contDiffOn_extInv
  contDiffOn_extInv := φ.contDiffOn_extFun
  maps_ne_zero := φ.inv_maps_ne_zero
  inv_maps_ne_zero := φ.maps_ne_zero
  extFun_eq := φ.extInv_eq
  extInv_eq := φ.extFun_eq
  det_pos := fun w => by
    let w₀ : SphereS2 := φ.toHomeo.symm w
    have hw₀ : φ.toHomeo w₀ = w := φ.toHomeo.apply_symm_apply w
    let f : Euc 2 → Euc 2 := fun u => sphereLocalInv4D w (φ.extFun (sphereLocalParam4D w₀ u))
    let g : Euc 2 → Euc 2 := fun u => sphereLocalInv4D w₀ (φ.extInv (sphereLocalParam4D w u))
    have hf_at : f (sphereLocalCoord4D w₀) = sphereLocalCoord4D w := by
      dsimp only [f]; rw [sphereLocalParam4D_apply_coord, φ.extFun_eq, hw₀, sphereLocalInv4D_self]
    have hg_at : g (sphereLocalCoord4D w) = sphereLocalCoord4D w₀ := by
      dsimp only [g]; rw [sphereLocalParam4D_apply_coord, φ.extInv_eq, sphereLocalInv4D_self]
    have hparam_cd : ∀ θ : SphereS2, ContDiff ℝ ∞ (sphereLocalParam4D θ) := contDiff_sphereLocalParam4D
    have hinv_cd : ∀ θ : SphereS2, ContDiffAt ℝ ∞ (sphereLocalInv4D θ) θ.1 := contDiffAt_sphereLocalInv4D
    have hf_cd : ContDiffAt ℝ ∞ f (sphereLocalCoord4D w₀) := by
      have h1 : ContDiffAt ℝ ∞ (fun u => φ.extFun (sphereLocalParam4D w₀ u)) (sphereLocalCoord4D w₀) :=
        (φ.contDiffOn_extFun.contDiffAt (isOpen_ne.mem_nhds (by
          rw [sphereLocalParam4D_apply_coord]; exact (mem_annularSphereDomain_of_sphere w₀ 0).1))).comp
          (sphereLocalCoord4D w₀) (hparam_cd w₀).contDiffAt
      have hval : φ.extFun (sphereLocalParam4D w₀ (sphereLocalCoord4D w₀)) = w.1 := by
        rw [sphereLocalParam4D_apply_coord, φ.extFun_eq, hw₀]
      have h2 : ContDiffAt ℝ ∞ (sphereLocalInv4D w)
          (φ.extFun (sphereLocalParam4D w₀ (sphereLocalCoord4D w₀))) := by rw [hval]; exact hinv_cd w
      exact h2.comp (sphereLocalCoord4D w₀) h1
    have hg_cd : ContDiffAt ℝ ∞ g (sphereLocalCoord4D w) := by
      have h1 : ContDiffAt ℝ ∞ (fun u => φ.extInv (sphereLocalParam4D w u)) (sphereLocalCoord4D w) :=
        (φ.contDiffOn_extInv.contDiffAt (isOpen_ne.mem_nhds (by
          rw [sphereLocalParam4D_apply_coord]; exact (mem_annularSphereDomain_of_sphere w 0).1))).comp
          (sphereLocalCoord4D w) (hparam_cd w).contDiffAt
      have hval : φ.extInv (sphereLocalParam4D w (sphereLocalCoord4D w)) = w₀.1 := by
        rw [sphereLocalParam4D_apply_coord, φ.extInv_eq]
      have h2 : ContDiffAt ℝ ∞ (sphereLocalInv4D w₀)
          (φ.extInv (sphereLocalParam4D w (sphereLocalCoord4D w))) := by rw [hval]; exact hinv_cd w₀
      exact h2.comp (sphereLocalCoord4D w) h1
    -- Near `sphereLocalCoord4D w`, `f (g u) = u`!
    have hfg_ev : (f ∘ g) =ᶠ[𝓝 (sphereLocalCoord4D w)] id := by
      let H_w₀ : Set (Euc 3) := {x | if 0 ≤ w₀.1 2 then -1 / 2 < x 2 else x 2 < 1 / 2}
      have hHw₀_open : IsOpen H_w₀ := by
        dsimp only [H_w₀]; split_ifs
        · exact isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ 2)
        · exact isOpen_Iio.preimage (PiLp.continuous_apply 2 _ 2)
      have hw₀_H : w₀.1 ∈ H_w₀ := by
        change (if 0 ≤ w₀.1 2 then -1 / 2 < w₀.1 2 else w₀.1 2 < 1 / 2)
        split_ifs <;> linarith
      have h1_ev : ∀ᶠ u in 𝓝 (sphereLocalCoord4D w),
          φ.extInv (sphereLocalParam4D w u) ∈ H_w₀ := by
        have hcont : ContinuousAt (fun u => φ.extInv (sphereLocalParam4D w u)) (sphereLocalCoord4D w) :=
          ((φ.contDiffOn_extInv.contDiffAt (isOpen_ne.mem_nhds (by
            rw [sphereLocalParam4D_apply_coord]; exact (mem_annularSphereDomain_of_sphere w 0).1))).continuousAt).comp
            (hparam_cd w).continuous.continuousAt
        exact hcont.eventually (by
          dsimp only; rw [sphereLocalParam4D_apply_coord, φ.extInv_eq]
          exact hHw₀_open.mem_nhds hw₀_H)
      filter_upwards [h1_ev] with u hu
      let θ : SphereS2 := ⟨sphereLocalParam4D w u, sphereLocalParam4D_mem_sphere w u⟩
      have hinv_eq : φ.extInv (sphereLocalParam4D w u) = (φ.toHomeo.symm θ).1 := φ.extInv_eq θ
      have hparam_back : sphereLocalParam4D w₀ (g u) = (φ.toHomeo.symm θ).1 := by
        dsimp only [g]; rw [hinv_eq]
        exact sphereLocalParam4D_sphereLocalInv4D w₀ (φ.toHomeo.symm θ).2 (by
          rw [hinv_eq] at hu
          change (if 0 ≤ w₀.1 2 then -1 / 2 < (φ.toHomeo.symm θ).1 2 else (φ.toHomeo.symm θ).1 2 < 1 / 2) at hu
          split_ifs at hu ⊢ <;> linarith)
      change sphereLocalInv4D w (φ.extFun (sphereLocalParam4D w₀ (g u))) = u
      rw [hparam_back, φ.extFun_eq, φ.toHomeo.apply_symm_apply]
      -- `sphereLocalInv4D w (sphereLocalParam4D w u) = u` everywhere!
      change sphereLocalInv4D w (sphereLocalParam4D w u) = u
      unfold sphereLocalInv4D sphereLocalParam4D
      have hden_ne : (1 : ℝ) + u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by positivity
      split_ifs
      · refine PiLp.ext fun i => ?_; match i with
        | 0 =>
          simp only [sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          field_simp [hden_ne]; ring
        | 1 =>
          simp only [sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          field_simp [hden_ne]; ring
      · refine PiLp.ext fun i => ?_; match i with
        | 0 =>
          simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom, WithLp.ofLp_toLp,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          field_simp [hden_ne]; ring
        | 1 =>
          simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom, WithLp.ofLp_toLp,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          field_simp [hden_ne]; ring
    have hcomp_fd : (fderiv ℝ f (sphereLocalCoord4D w₀)).comp (fderiv ℝ g (sphereLocalCoord4D w)) =
        ContinuousLinearMap.id ℝ (Euc 2) := by
      have h1 := fderiv_comp (sphereLocalCoord4D w)
        (by rw [hg_at]; exact hf_cd.differentiableAt (by simp)) (hg_cd.differentiableAt (by simp))
      rw [hg_at] at h1
      rw [← h1, hfg_ev.fderiv_eq, (hasFDerivAt_id _).fderiv]
    have hdet_mul : LinearMap.det (fderiv ℝ f (sphereLocalCoord4D w₀)).toLinearMap *
        LinearMap.det (fderiv ℝ g (sphereLocalCoord4D w)).toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      change LinearMap.det ((fderiv ℝ f (sphereLocalCoord4D w₀)).comp (fderiv ℝ g (sphereLocalCoord4D w))).toLinearMap = 1
      rw [hcomp_fd]; exact LinearMap.det_id
    have hf_pos : 0 < LinearMap.det (fderiv ℝ f (sphereLocalCoord4D w₀)).toLinearMap := by
      have h := φ.det_pos w₀; rwa [hw₀] at h
    nlinarith

private lemma mobiusZFun_of_norm_eq_one_p2 {a : ℝ} {x : Euc 3} (hx : ‖x‖ = 1) :
    mobiusZFun a x =
      WithLp.toLp 2 ![Real.sqrt (1 - a ^ 2) * x 0 / (1 + a * x 2),
                      Real.sqrt (1 - a ^ 2) * x 1 / (1 + a * x 2),
                      (x 2 + a) / (1 + a * x 2)] := by
  simp [mobiusZFun, hx]

/-- **Polar Concentration of Any Finite Set on `S²` (`exists_orientPreservingS2_push_finite_south`)**:
Given ANY finite set `F ⊆ SphereS2` and any point `θ₀ ∉ F`, constructs an `OrientationPreservingS2Diffeo φ`
such that `φ.toHomeo northPoleS2 = θ₀` AND EVERY `w : SphereS2` with `φ.toHomeo w ∈ F` satisfies
**`w.1 2 < -7 / 8`**! -/
theorem exists_orientPreservingS2_push_finite_south {F : Set SphereS2} (hF : F.Finite)
    {θ₀ : SphereS2} (hθ₀ : θ₀ ∉ F) :
    ∃ φ : OrientationPreservingS2Diffeo,
      φ.toHomeo northPoleS2 = θ₀ ∧
      ∀ w : SphereS2, φ.toHomeo w ∈ F → w.1 2 < -(7 / 8 : ℝ) := by
  obtain ⟨φ_rot, hrot⟩ := exists_so3_map_to_northPole θ₀
  let S_img : Finset SphereS2 := (hF.image φ_rot.toHomeo).toFinset
  let M : ℝ := if hne : S_img.Nonempty then S_img.sup' hne (fun q => q.1 2) else 0
  have hM_lt1 : M < 1 := by
    dsimp only [M]; split_ifs with hne
    · rw [Finset.sup'_lt_iff hne]
      intro q hq
      rcases (hF.image φ_rot.toHomeo).mem_toFinset.mp hq with ⟨p, hpF, rfl⟩
      have hneN : φ_rot.toHomeo p ≠ northPoleS2 := fun hEq =>
        hθ₀ ((φ_rot.toHomeo.injective (hEq.trans hrot.symm)) ▸ hpF)
      have hsq : (φ_rot.toHomeo p).1 0 ^ 2 + (φ_rot.toHomeo p).1 1 ^ 2 + (φ_rot.toHomeo p).1 2 ^ 2 = 1 := by
        have h1 := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp (φ_rot.toHomeo p).2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      have hle1 : (φ_rot.toHomeo p).1 2 ≤ 1 := by
        nlinarith [sq_nonneg ((φ_rot.toHomeo p).1 0), sq_nonneg ((φ_rot.toHomeo p).1 1)]
      refine lt_of_le_of_ne hle1 fun hEq1 => hneN ?_
      apply Subtype.ext; ext i; fin_cases i
      · change (φ_rot.toHomeo p).1 0 = 0; nlinarith [sq_nonneg ((φ_rot.toHomeo p).1 0), sq_nonneg ((φ_rot.toHomeo p).1 1)]
      · change (φ_rot.toHomeo p).1 1 = 0; nlinarith [sq_nonneg ((φ_rot.toHomeo p).1 0), sq_nonneg ((φ_rot.toHomeo p).1 1)]
      · exact hEq1
    · exact zero_lt_one
  have hM_ge_neg1 : -1 ≤ M := by
    dsimp only [M]; split_ifs with hne
    · obtain ⟨q, hq⟩ := hne
      have hsq : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 = 1 := by
        have h1 := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp q.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      have hq_ge : -1 ≤ q.1 2 := by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)]
      exact le_trans hq_ge (Finset.le_sup' (fun q : SphereS2 => q.1 2) hq)
    · norm_num
  let δ : ℝ := (1 - M) / 32
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ_le : δ ≤ 1 / 16 := by dsimp only [δ]; linarith
  let a : ℝ := 1 - δ
  have ha : |a| < 1 := abs_lt.mpr ⟨by dsimp only [a]; linarith, by dsimp only [a]; linarith⟩
  let φ : OrientationPreservingS2Diffeo := φ_rot.symm.comp (mobiusZS2 a ha)
  refine ⟨φ, ?_, fun w hw => ?_⟩
  · have hmobN : (mobiusZS2 a ha).toHomeo northPoleS2 = northPoleS2 := by
      apply Subtype.ext
      change mobiusZFun a northPoleS2.1 = northPoleS2.1
      rw [mobiusZFun_of_norm_eq_one_p2 (mem_sphere_zero_iff_norm.mp northPoleS2.2)]
      ext i; fin_cases i <;> simp [northPoleS2]
      exact (show (1 : ℝ) + a ≠ 0 by dsimp only [a]; linarith)
    dsimp only [φ, OrientationPreservingS2Diffeo.comp, OrientationPreservingS2Diffeo.symm]
    change φ_rot.toHomeo.symm ((mobiusZS2 a ha).toHomeo northPoleS2) = θ₀
    rw [hmobN, ← hrot, φ_rot.toHomeo.symm_apply_apply]
  · have hmem : (mobiusZS2 a ha).toHomeo w ∈ S_img := by
      rw [(hF.image φ_rot.toHomeo).mem_toFinset]
      exact ⟨φ.toHomeo w, hw, by
        dsimp only [φ, OrientationPreservingS2Diffeo.comp, OrientationPreservingS2Diffeo.symm]
        exact φ_rot.toHomeo.apply_symm_apply _⟩
    have hleM : ((mobiusZS2 a ha).toHomeo w).1 2 ≤ M := by
      dsimp only [M]; rw [dite_eq_left ⟨_, hmem⟩]
      exact Finset.le_sup' (fun q : SphereS2 => q.1 2) hmem
    have hval : ((mobiusZS2 a ha).toHomeo w).1 2 = (w.1 2 + a) / (1 + a * w.1 2) := by
      change (mobiusZFun a w.1) 2 = _
      rw [mobiusZFun_of_norm_eq_one_p2 (mem_sphere_zero_iff_norm.mp w.2)]; rfl
    rw [hval] at hleM
    have hw_abs : |w.1 2| ≤ 1 := by
      have hsq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
        have h1 := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)],
        by nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]⟩
    have hden_pos : 0 < 1 + a * w.1 2 := by
      have ha1 := abs_lt.mp ha; have hw1 := abs_le.mp hw_abs; nlinarith
    rw [div_le_iff₀ hden_pos] at hleM
    by_contra hge; push Not at hge
    have hM_eq : M = 1 - 32 * δ := by dsimp only [δ]; ring
    have ha_eq : a = 1 - δ := rfl
    have hdiff : (w.1 2 + a) - M * (1 + a * w.1 2) = δ * (31 + 33 * w.1 2 - 32 * δ * w.1 2) := by
      rw [hM_eq, ha_eq]; ring
    have hpos_br : 0 < 31 + 33 * w.1 2 - 32 * δ * w.1 2 := by
      by_cases h0 : 0 ≤ w.1 2 <;> nlinarith
    have hpos : 0 < (w.1 2 + a) - M * (1 + a * w.1 2) := by rw [hdiff]; exact mul_pos hδ_pos hpos_br
    linarith

private lemma manifoldTransverseSign4D_swap_p2
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α β : Euc 2 → M} {x y : Euc 2} (hEq : α x = β y) :
    manifoldTransverseSign4D orient β α y x = manifoldTransverseSign4D orient α β x y := by
  unfold manifoldTransverseSign4D; rw [← hEq]; dsimp only; congr 1
  exact transverseSign_swap_4d ((chartAt Euc4 (α x)) ∘ α) ((chartAt Euc4 (α x)) ∘ β) x y

private def hemisphereOpen_p2 (x₀ : SphereS2) : Set SphereS2 :=
  if 0 ≤ x₀.1 2 then {x : SphereS2 | -1 / 2 < x.1 2} else {x : SphereS2 | x.1 2 < 1 / 2}

private def hemisphereInv_p2 (x₀ x : SphereS2) : Euc 2 :=
  if 0 ≤ x₀.1 2 then
    WithLp.toLp 2 ![x.1 0 / (1 + x.1 2), x.1 1 / (1 + x.1 2)]
  else
    WithLp.toLp 2 ![x.1 0 / (1 - x.1 2), -(x.1 1 / (1 - x.1 2))]

private lemma hemisphereOpen_p2_props (x₀ : SphereS2) :
    IsOpen (hemisphereOpen_p2 x₀) ∧
    x₀ ∈ hemisphereOpen_p2 x₀ ∧
    ContinuousOn (hemisphereInv_p2 x₀) (hemisphereOpen_p2 x₀) ∧
    hemisphereInv_p2 x₀ x₀ = sphereLocalCoord4D x₀ ∧
    (∀ x ∈ hemisphereOpen_p2 x₀, sphereLocalParam4D x₀ (hemisphereInv_p2 x₀ x) = x.1) ∧
    (∀ u : Euc 2, ∀ _hmem : (⟨sphereLocalParam4D x₀ u, sphereLocalParam4D_mem_sphere x₀ u⟩ : SphereS2) ∈
      hemisphereOpen_p2 x₀,
      hemisphereInv_p2 x₀ ⟨sphereLocalParam4D x₀ u, sphereLocalParam4D_mem_sphere x₀ u⟩ = u) := by
  have hcont2 : Continuous (fun x : SphereS2 => x.1 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val
  have hcont0 : Continuous (fun x : SphereS2 => x.1 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val
  have hcont1 : Continuous (fun x : SphereS2 => x.1 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp continuous_subtype_val
  by_cases hx0 : 0 ≤ x₀.1 2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hemisphereOpen_p2, hx0, ↓reduceIte]; exact isOpen_lt continuous_const hcont2
    · simp only [hemisphereOpen_p2, hx0, ↓reduceIte, mem_ofPred_eq]; linarith
    · simp only [hemisphereOpen_p2, hx0, ↓reduceIte]
      have hfun : hemisphereInv_p2 x₀ = fun x : SphereS2 =>
          WithLp.toLp 2 ![x.1 0 / (1 + x.1 2), x.1 1 / (1 + x.1 2)] := by
        funext x; simp [hemisphereInv_p2, hx0]
      rw [hfun]
      have hd : ∀ x ∈ {x : SphereS2 | -1 / 2 < x.1 2}, 1 + x.1 2 ≠ 0 := fun x hx => by
        have : -1 / 2 < x.1 2 := hx; linarith
      refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
      match i with
      | 0 => exact hcont0.continuousOn.div (continuousOn_const.add hcont2.continuousOn) hd
      | 1 => exact hcont1.continuousOn.div (continuousOn_const.add hcont2.continuousOn) hd
    · simp [hemisphereInv_p2, sphereLocalCoord4D, hx0]
    · intro x hx
      simp only [hemisphereOpen_p2, hx0, ↓reduceIte, mem_ofPred_eq] at hx
      have hd : 0 < 1 + x.1 2 := by linarith
      have hsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
        have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp x.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
      have hst : stereoDenom (hemisphereInv_p2 x₀ x) = 2 / (1 + x.1 2) := by
        simp only [stereoDenom, hemisphereInv_p2, hx0, ↓reduceIte, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hd.ne']; nlinarith
      refine PiLp.ext fun i => ?_; match i with
      | 0 =>
        simp only [sphereLocalParam4D, hx0, ↓reduceIte, sphereS2HemispherePlus, hst]
        simp only [hemisphereInv_p2, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero]
        field_simp [hd.ne']
      | 1 =>
        simp only [sphereLocalParam4D, hx0, ↓reduceIte, sphereS2HemispherePlus, hst]
        simp only [hemisphereInv_p2, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp [hd.ne']
      | 2 =>
        simp only [sphereLocalParam4D, hx0, ↓reduceIte, sphereS2HemispherePlus, hst]
        simp only [hemisphereInv_p2, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hd.ne']; nlinarith
    · intro u _
      have hst : 0 < stereoDenom u := stereoDenom_pos u
      have h1z : 1 + (sphereS2HemispherePlus u) 2 = 2 / stereoDenom u := by
        simp only [sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp [hst.ne']; ring
      refine PiLp.ext fun i => ?_; match i with
      | 0 =>
        simp only [hemisphereInv_p2, sphereLocalParam4D, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero]
        rw [h1z]; simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_zero]; field_simp [hst.ne']
      | 1 =>
        simp only [hemisphereInv_p2, sphereLocalParam4D, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [h1z]; simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hst.ne']
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hemisphereOpen_p2, hx0, ↓reduceIte]; exact isOpen_lt hcont2 continuous_const
    · simp only [hemisphereOpen_p2, hx0, ↓reduceIte, mem_ofPred_eq]; linarith
    · simp only [hemisphereOpen_p2, hx0, ↓reduceIte]
      have hfun : hemisphereInv_p2 x₀ = fun x : SphereS2 =>
          WithLp.toLp 2 ![x.1 0 / (1 - x.1 2), -(x.1 1 / (1 - x.1 2))] := by
        funext x; simp [hemisphereInv_p2, hx0]
      rw [hfun]
      have hd : ∀ x ∈ {x : SphereS2 | x.1 2 < 1 / 2}, 1 - x.1 2 ≠ 0 := fun x hx => by
        have : x.1 2 < 1 / 2 := hx; linarith
      refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
      match i with
      | 0 => exact hcont0.continuousOn.div (continuousOn_const.sub hcont2.continuousOn) hd
      | 1 => exact (hcont1.continuousOn.div (continuousOn_const.sub hcont2.continuousOn) hd).neg
    · simp [hemisphereInv_p2, sphereLocalCoord4D, hx0]
    · intro x hx
      simp only [hemisphereOpen_p2, hx0, ↓reduceIte, mem_ofPred_eq] at hx
      have hd : 0 < 1 - x.1 2 := by linarith
      have hsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
        have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp x.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
      have hst : stereoDenom (WithLp.toLp 2 ![(hemisphereInv_p2 x₀ x) 0, -(hemisphereInv_p2 x₀ x) 1]) =
          2 / (1 - x.1 2) := by
        simp only [stereoDenom, hemisphereInv_p2, hx0, ↓reduceIte, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg]
        field_simp [hd.ne']; nlinarith
      refine PiLp.ext fun i => ?_; match i with
      | 0 =>
        simp only [sphereLocalParam4D, hx0, ↓reduceIte, sphereS2HemisphereMinusOriented,
          sphereS2HemisphereMinus, hst]
        simp only [hemisphereInv_p2, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero]
        field_simp [hd.ne']
      | 1 =>
        simp only [sphereLocalParam4D, hx0, ↓reduceIte, sphereS2HemisphereMinusOriented,
          sphereS2HemisphereMinus, hst]
        simp only [hemisphereInv_p2, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one,
          Matrix.cons_val_zero, neg_neg]
        field_simp [hd.ne']
      | 2 =>
        simp only [sphereLocalParam4D, hx0, ↓reduceIte, sphereS2HemisphereMinusOriented,
          sphereS2HemisphereMinus, hst]
        simp only [hemisphereInv_p2, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg]
        field_simp [hd.ne']; nlinarith
    · intro u _
      have hst : 0 < stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := stereoDenom_pos _
      have h1z : 1 - (sphereS2HemisphereMinusOriented u) 2 = 2 / stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := by
        simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom, WithLp.ofLp_toLp,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hst.ne']; ring
      refine PiLp.ext fun i => ?_; match i with
      | 0 =>
        simp only [hemisphereInv_p2, sphereLocalParam4D, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero]
        rw [h1z]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, WithLp.ofLp_toLp,
          Matrix.cons_val_zero]; field_simp [hst.ne']
      | 1 =>
        simp only [hemisphereInv_p2, sphereLocalParam4D, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one]
        rw [h1z]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, WithLp.ofLp_toLp,
          Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hst.ne']

set_option maxHeartbeats 800000 in
/-- **Global Parallel-Pushoff Transversality, Algebraic Intersection, & Southern-Cap Persistence
(`exists_global_annular_pushoff_persistence_4d`)**:
Wraps `exists_local_transverse_persistence_6d` + compactness of `S² × S²`: given a regular embedded
`G : AnnularCInfFramedSphere M ∅` meeting finitely many `T : Fin m → AnnularCInfFramedSphere M ∅`
transversely (with all intersections of `G` in `{w | w.1 2 < -7 / 8}`), finds `ρ_tr > 0` such that
for **EVERY** `v : Euc 2` with `‖v‖ < ρ_tr` and `r > 0`, `‖v‖ + r ≤ 1`:
1. `(G.shiftFrameStep2 v r).IsRegular`,
2. Every coincidence of `(G.shiftFrameStep2 v r).core` with `(T i).core` lies in `{w | w.1 2 < -3 / 4}`,
3. `(T i).core` meets `(G.shiftFrameStep2 v r).core` transversely everywhere, and
4. `annularSphereAlgInter orient (T i) (G.shiftFrameStep2 v r) = annularSphereAlgInter orient (T i) G`! -/
theorem exists_global_annular_pushoff_persistence_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (G : AnnularCInfFramedSphere M ∅)
    (hG_reg : G.IsRegular)
    {m : ℕ} (T : Fin m → AnnularCInfFramedSphere M ∅)
    (hfin : ∀ b : Fin m, {p : SphereS2 × SphereS2 | (T b).core p.1 = G.core p.2}.Finite)
    (htr : ∀ (b : Fin m) (x y : SphereS2), (T b).core x = G.core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (T b) x) (annularLocalCoreMap4D G y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    (hsouth : ∀ (b : Fin m) (x y : SphereS2), (T b).core x = G.core y → y.1 2 < -(7 / 8 : ℝ)) :
    ∃ ρ_tr : ℝ, 0 < ρ_tr ∧
      ∀ (v : Euc 2) (_hv : ‖v‖ < ρ_tr) (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1),
        let gV := G.shiftFrameStep2 v r hr hb
        gV.IsRegular ∧
        ∀ b : Fin m,
          ∃ (hfinV : {p : SphereS2 × SphereS2 | (T b).core p.1 = gV.core p.2}.Finite),
            (∀ x y : SphereS2, (T b).core x = gV.core y → y.1 2 < -(3 / 4 : ℝ)) ∧
            (∀ x y : SphereS2, (T b).core x = gV.core y →
              manifoldTransverseSign4D orient (annularLocalCoreMap4D (T b) x) (annularLocalCoreMap4D gV y)
                (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
            annularSphereAlgInter orient (T b) gV hfinV = annularSphereAlgInter orient (T b) G (hfin b) := by
  classical
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  obtain ⟨ρ_reg, hρreg_pos, hρreg_spec⟩ := G.exists_small_shiftFrame_isRegularStep2 hG_reg
  have hρT_ex : ∀ b : Fin m, ∃ ρ > 0,
      ∀ (v : Euc 2) (_hv : ‖v‖ < ρ) (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1),
        let gV := G.shiftFrameStep2 v r hr hb
        ∃ (hfinV : {p : SphereS2 × SphereS2 | (T b).core p.1 = gV.core p.2}.Finite),
          (∀ x y : SphereS2, (T b).core x = gV.core y → y.1 2 < -(3 / 4 : ℝ)) ∧
          (∀ x y : SphereS2, (T b).core x = gV.core y →
            manifoldTransverseSign4D orient (annularLocalCoreMap4D (T b) x) (annularLocalCoreMap4D gV y)
              (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
          annularSphereAlgInter orient (T b) gV hfinV = annularSphereAlgInter orient (T b) G (hfin b) := fun b => by
    let S_pts : Finset (SphereS2 × SphereS2) := (hfin b).toFinset
    let pairs_ne : Finset ((SphereS2 × SphereS2) × (SphereS2 × SphereS2)) :=
      (S_pts ×ˢ S_pts).filter fun p => p.1 ≠ p.2
    let d_sep : ℝ := if h : pairs_ne.Nonempty then pairs_ne.inf' h (fun p => dist p.1 p.2) else 1
    have hd_sep_pos : 0 < d_sep := by
      dsimp only [d_sep]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).mpr fun p hp => dist_pos.mpr (Finset.mem_filter.mp hp).2
      · exact one_pos
    have hd_sep_le : ∀ q₁ ∈ S_pts, ∀ q₂ ∈ S_pts, q₁ ≠ q₂ → d_sep ≤ dist q₁ q₂ := fun q₁ hq₁ q₂ hq₂ hne => by
      have hmem : (q₁, q₂) ∈ pairs_ne := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq₁, hq₂⟩, hne⟩
      dsimp only [d_sep]; rw [dite_eq_left ⟨(q₁, q₂), hmem⟩]
      exact Finset.inf'_le (fun p : (SphereS2 × SphereS2) × (SphereS2 × SphereS2) => dist p.1 p.2) hmem
    let S_cap : Set SphereS2 := {y : SphereS2 | y.1 2 < -(3 / 4 : ℝ)}
    have hScap_open : IsOpen S_cap :=
      isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
    have hloc : ∀ q : SphereS2 × SphereS2, ∃ (W_x W_y : Set SphereS2) (r_q : ℝ),
        IsOpen W_x ∧ q.1 ∈ W_x ∧ W_x ⊆ Metric.ball q.1 (d_sep / 2) ∧
        IsOpen W_y ∧ q.2 ∈ W_y ∧ W_y ⊆ Metric.ball q.2 (d_sep / 2) ∧ 0 < r_q ∧
        (q ∈ S_pts →
          W_y ⊆ S_cap ∧
          ∀ (v : Euc 2) (_hv : ‖v‖ < r_q) (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1),
            (∃! p : SphereS2 × SphereS2, p.1 ∈ W_x ∧ p.2 ∈ W_y ∧ (T b).core p.1 = (G.shiftFrameStep2 v r hr hb).core p.2) ∧
            (∀ p : SphereS2 × SphereS2, p.1 ∈ W_x → p.2 ∈ W_y → (T b).core p.1 = (G.shiftFrameStep2 v r hr hb).core p.2 →
              manifoldTransverseSign4D orient (annularLocalCoreMap4D (T b) p.1)
                  (annularLocalCoreMap4D (G.shiftFrameStep2 v r hr hb) p.2) (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) =
                manifoldTransverseSign4D orient (annularLocalCoreMap4D (T b) q.1)
                  (annularLocalCoreMap4D G q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2))) := fun q => by
      by_cases hq : q ∈ S_pts
      · have hq_eq : (T b).core q.1 = G.core q.2 := (hfin b).mem_toFinset.mp hq
        have hq_tr := htr b q.1 q.2 hq_eq
        have hq_south : q.2 ∈ S_cap := by change q.2.1 2 < -(3 / 4); linarith [hsouth b q.1 q.2 hq_eq]
        obtain ⟨hHo, hq1_Ho, hHinv_c, hHinv_q1, hHinv_l, hHinv_r⟩ := hemisphereOpen_p2_props q.1
        have hparam_cd : ContDiff ℝ ∞ (sphereLocalParam4D q.1) := contDiff_sphereLocalParam4D q.1
        let pS2 : Euc 2 → SphereS2 := fun u => ⟨sphereLocalParam4D q.1 u, sphereLocalParam4D_mem_sphere q.1 u⟩
        have hpS2_cont : Continuous pS2 := Continuous.subtype_mk hparam_cd.continuous (fun u => sphereLocalParam4D_mem_sphere q.1 u)
        let U_loc : Set (Euc 2) := pS2 ⁻¹' (hemisphereOpen_p2 q.1 ∩ Metric.ball q.1 (d_sep / 2))
        have hUloc_o : IsOpen U_loc := (hHo.inter Metric.isOpen_ball).preimage hpS2_cont
        have ha₀_Uloc : sphereLocalCoord4D q.1 ∈ U_loc := by
          have hEq : pS2 (sphereLocalCoord4D q.1) = q.1 := Subtype.ext (sphereLocalParam4D_apply_coord q.1)
          change pS2 (sphereLocalCoord4D q.1) ∈ hemisphereOpen_p2 q.1 ∩ Metric.ball q.1 (d_sep / 2)
          rw [hEq]; exact ⟨hq1_Ho, Metric.mem_ball_self (half_pos hd_sep_pos)⟩
        obtain ⟨W_a, W_y, r_q, hWa_o, _, hWa_sub, hWy_o, hy_m, hWy_sub, hr_q_pos, _, hspec⟩ :=
          exists_local_transverse_persistence_6d orient G hUloc_o
            (contMDiff_annularSphereLocalCoreMap4D (T b) q.1).contMDiffOn ha₀_Uloc
            (Metric.isOpen_ball.inter hScap_open) q.2 ⟨Metric.mem_ball_self (half_pos hd_sep_pos), hq_south⟩
            (by rw [annularSphereLocalCoreMap4D_apply_coord]; exact hq_eq) hq_tr
        let W_x : Set SphereS2 := hemisphereOpen_p2 q.1 ∩ hemisphereInv_p2 q.1 ⁻¹' W_a
        have hWx_o : IsOpen W_x := hHinv_c.isOpen_inter_preimage hHo hWa_o
        have hq1_Wx : q.1 ∈ W_x := ⟨hq1_Ho, by show hemisphereInv_p2 q.1 q.1 ∈ W_a; rwa [hHinv_q1]⟩
        have hWx_sub : W_x ⊆ Metric.ball q.1 (d_sep / 2) := fun x hx => by
          have hmem := (hWa_sub hx.2).2
          have hEq : pS2 (hemisphereInv_p2 q.1 x) = x := Subtype.ext (hHinv_l x hx.1)
          rwa [hEq] at hmem
        refine ⟨W_x, W_y, r_q, hWx_o, hq1_Wx, hWx_sub, hWy_o, hy_m, hWy_sub.trans Set.inter_subset_left, hr_q_pos,
          fun _ => ⟨hWy_sub.trans Set.inter_subset_right, fun v hv r hr hb => ?_⟩⟩
        obtain ⟨⟨⟨a_s, y_s⟩, ⟨ha_s, hy_s, hhit_s⟩, huniq_s⟩, hsgn_s⟩ := hspec v hv r hr hb
        have hcore_T : ∀ x ∈ W_x, annularSphereLocalCoreMap4D (T b) q.1 (hemisphereInv_p2 q.1 x) = (T b).core x := fun x hx => by
          change (T b).extMap (sphereLocalParam4D q.1 (hemisphereInv_p2 q.1 x), 0) = (T b).core x
          rw [hHinv_l x hx.1]; exact (T b).extMap_eq x ⟨0, mem_closedBall_self zero_le_one⟩
        constructor
        · let x_s : SphereS2 := pS2 a_s
          have hx_s_Wx : x_s ∈ W_x := ⟨(hWa_sub ha_s).1, by
            show hemisphereInv_p2 q.1 x_s ∈ W_a; rwa [hHinv_r a_s (hWa_sub ha_s).1]⟩
          have hxs_hit : (T b).core x_s = (G.shiftFrameStep2 v r hr hb).core y_s := by
            rw [← hcore_T x_s hx_s_Wx, hHinv_r a_s (hWa_sub ha_s).1]; exact hhit_s
          refine ⟨(x_s, y_s), ⟨hx_s_Wx, hy_s, hxs_hit⟩, ?_⟩
          rintro ⟨x, y⟩ ⟨hx_W, hy_W, hxy⟩
          have heq_ay := huniq_s (hemisphereInv_p2 q.1 x, y) ⟨hx_W.2, hy_W, (hcore_T x hx_W).trans hxy⟩
          have ha_eq : hemisphereInv_p2 q.1 x = a_s := congrArg Prod.fst heq_ay
          have hy_eq : y = y_s := congrArg Prod.snd heq_ay
          exact Prod.ext (Subtype.ext (by rw [← hHinv_l x hx_W.1, ha_eq])) hy_eq
        · rintro ⟨x, y⟩ hx_W hy_W hxy
          have h1 := hsgn_s (hemisphereInv_p2 q.1 x, y) hx_W.2 hy_W ((hcore_T x hx_W).trans hxy)
          have hswap1 : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) q.1)
              (annularSphereLocalCoreMap4D (G.shiftFrameStep2 v r hr hb) y) (hemisphereInv_p2 q.1 x) (sphereLocalCoord4D y) =
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G.shiftFrameStep2 v r hr hb) y)
                (annularSphereLocalCoreMap4D (T b) q.1) (sphereLocalCoord4D y) (hemisphereInv_p2 q.1 x) :=
            manifoldTransverseSign4D_swap_p2 orient (by
              rw [hcore_T x hx_W, annularSphereLocalCoreMap4D_apply_coord]; exact hxy.symm)
          have hswap2 : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G.shiftFrameStep2 v r hr hb) y)
              (annularSphereLocalCoreMap4D (T b) x) (sphereLocalCoord4D y) (sphereLocalCoord4D x) =
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) x)
                (annularSphereLocalCoreMap4D (G.shiftFrameStep2 v r hr hb) y) (sphereLocalCoord4D x) (sphereLocalCoord4D y) :=
            manifoldTransverseSign4D_swap_p2 orient (by
              rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hxy)
          change manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) q.1)
            (annularSphereLocalCoreMap4D (G.shiftFrameStep2 v r hr hb) y) (hemisphereInv_p2 q.1 x) (sphereLocalCoord4D y) = _ at h1
          rw [hswap1, manifoldTransverseSign4D_annular_invariant_right orient (T b) (hHinv_l x hx_W.1), hswap2] at h1
          exact h1
      · exact ⟨Metric.ball q.1 (d_sep / 2), Metric.ball q.2 (d_sep / 2), 1,
          Metric.isOpen_ball, Metric.mem_ball_self (half_pos hd_sep_pos), Subset.rfl,
          Metric.isOpen_ball, Metric.mem_ball_self (half_pos hd_sep_pos), Subset.rfl, one_pos,
          fun h => False.elim (hq h)⟩
    choose Wx Wy rq hWx_o hWx_m hWx_sub hWy_o hWy_m hWy_sub hrq_pos hrq_spec using hloc
    let C_out : Set (SphereS2 × SphereS2) := (⋃ q ∈ S_pts, Wx q ×ˢ Wy q)ᶜ
    have hCout_cl : IsClosed C_out := (isOpen_biUnion fun q _ => (hWx_o q).prod (hWy_o q)).isClosed_compl
    have hCout_cpt : IsCompact C_out := hCout_cl.isCompact
    have hρ_out_ex : ∃ ρ_out > 0, ∀ (v : Euc 2), ‖v‖ < ρ_out → ∀ p ∈ C_out,
        ∀ (hv1 : ‖v‖ ≤ 1), (T b).core p.1 ≠ G.framing (p.2, ⟨v, mem_closedBall_zero_iff.mpr hv1⟩) := by
      by_cases hne : C_out.Nonempty
      · have hdist_cont : Continuous (fun p : SphereS2 × SphereS2 => dist ((T b).core p.1) (G.core p.2)) :=
          ((T b).core.continuous.comp continuous_fst).dist (G.core.continuous.comp continuous_snd)
        obtain ⟨p_min, hp_min, hp_le⟩ := hCout_cpt.exists_isMinOn hne hdist_cont.continuousOn
        have hη_pos : 0 < dist ((T b).core p_min.1) (G.core p_min.2) := by
          refine dist_pos.mpr fun hEq => ?_
          exact hp_min (mem_iUnion₂.mpr ⟨p_min, (hfin b).mem_toFinset.mpr hEq, hWx_m p_min, hWy_m p_min⟩)
        set η := dist ((T b).core p_min.1) (G.core p_min.2)
        have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
        rcases Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous G.framing.continuous)
          η hη_pos with ⟨δ, hδ_pos, hδ_spec⟩
        refine ⟨min δ 1, lt_min hδ_pos one_pos, fun v hv p hp hv1 hEq => ?_⟩
        have hclose : dist (G.framing (p.2, ⟨v, mem_closedBall_zero_iff.mpr hv1⟩)) (G.core p.2) < η := by
          apply hδ_spec; rw [Prod.dist_eq, dist_self, max_lt_iff]
          exact ⟨hδ_pos, by simpa [Subtype.dist_eq, dist_eq_norm] using lt_of_lt_of_le hv (min_le_left _ _)⟩
        rw [← hEq] at hclose
        have hmin_le : η ≤ dist ((T b).core p.1) (G.core p.2) := hp_le hp
        linarith
      · exact ⟨1, one_pos, fun _ _ p hp _ => False.elim (hne ⟨p, hp⟩)⟩
    obtain ⟨ρ_out, hρout_pos, hρout_spec⟩ := hρ_out_ex
    let ρ_loc : ℝ := if h : S_pts.Nonempty then S_pts.inf' h rq else 1
    have hρloc_pos : 0 < ρ_loc := by
      dsimp only [ρ_loc]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).mpr fun q _ => hrq_pos q
      · exact one_pos
    refine ⟨min ρ_out (min ρ_loc 1), lt_min hρout_pos (lt_min hρloc_pos one_pos), fun v hv r hr hb => ?_⟩
    let gV := G.shiftFrameStep2 v r hr hb
    have hv_out : ‖v‖ < ρ_out := lt_of_lt_of_le hv (min_le_left _ _)
    have hv_loc : ‖v‖ < ρ_loc := lt_of_lt_of_le hv ((min_le_right _ _).trans (min_le_left _ _))
    have hv_le1 : ‖v‖ ≤ 1 := by linarith
    have hdisj_boxes : ∀ q₁ ∈ S_pts, ∀ q₂ ∈ S_pts, q₁ ≠ q₂ →
        Disjoint (Wx q₁ ×ˢ Wy q₁) (Wx q₂ ×ˢ Wy q₂) := fun q₁ hq₁ q₂ hq₂ hne => by
      rw [Set.disjoint_left]; rintro p ⟨hp1x, hp1y⟩ ⟨hp2x, hp2y⟩
      have h1 : dist p q₁ < d_sep / 2 := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨Metric.mem_ball.mp (hWx_sub q₁ hp1x), Metric.mem_ball.mp (hWy_sub q₁ hp1y)⟩
      have h2 : dist p q₂ < d_sep / 2 := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨Metric.mem_ball.mp (hWx_sub q₂ hp2x), Metric.mem_ball.mp (hWy_sub q₂ hp2y)⟩
      have htr' := dist_triangle q₁ p q₂; rw [dist_comm q₁ p] at htr'
      linarith [hd_sep_le q₁ hq₁ q₂ hq₂ hne]
    have hcover_hit : ∀ p : SphereS2 × SphereS2, (T b).core p.1 = gV.core p.2 →
        ∃ q ∈ S_pts, p ∈ Wx q ×ˢ Wy q := fun p hp => by
      by_contra hnot
      have hpC : p ∈ C_out := fun hm => by rcases mem_iUnion₂.mp hm with ⟨q, hq, hpq⟩; exact hnot ⟨q, hq, hpq⟩
      have hcore_eq : gV.core p.2 = G.framing (p.2, ⟨v, mem_closedBall_zero_iff.mpr hv_le1⟩) := by
        change G.framing (p.2, ⟨v + r • 0, _⟩) = _; congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
      exact hρout_spec v hv_out p hpC hv_le1 (hp.trans hcore_eq)
    have hq_ex : ∀ q : {p : SphereS2 × SphereS2 | (T b).core p.1 = G.core p.2},
        ∃! p : SphereS2 × SphereS2, p.1 ∈ Wx q.1 ∧ p.2 ∈ Wy q.1 ∧ (T b).core p.1 = gV.core p.2 := fun q => by
      have hqS : q.1 ∈ S_pts := (hfin b).mem_toFinset.mpr q.2
      have hvq : ‖v‖ < rq q.1 := by
        have hle : ρ_loc ≤ rq q.1 := by dsimp only [ρ_loc]; rw [dite_eq_left ⟨q.1, hqS⟩]; exact Finset.inf'_le rq hqS
        linarith
      exact ((hrq_spec q.1 hqS).2 v hvq r hr hb).1
    choose toP htoP_mem htoP_uniq using hq_ex
    let eBij : ↥{p : SphereS2 × SphereS2 | (T b).core p.1 = G.core p.2} ≃
        ↥{p : SphereS2 × SphereS2 | (T b).core p.1 = gV.core p.2} :=
      { toFun := fun q => ⟨toP q, (htoP_mem q).2.2⟩
        invFun := fun p =>
          let q := Classical.choose (hcover_hit p.1 p.2)
          ⟨q, (hfin b).mem_toFinset.mp (Classical.choose_spec (hcover_hit p.1 p.2)).1⟩
        left_inv := fun q => by
          set q' := Classical.choose (hcover_hit (toP q) (htoP_mem q).2.2)
          have hq'S := (Classical.choose_spec (hcover_hit (toP q) (htoP_mem q).2.2)).1
          have hq'mem := (Classical.choose_spec (hcover_hit (toP q) (htoP_mem q).2.2)).2
          apply Subtype.ext; by_contra hne
          exact Set.disjoint_left.mp (hdisj_boxes q' hq'S q.1 ((hfin b).mem_toFinset.mpr q.2) hne)
            hq'mem ⟨(htoP_mem q).1, (htoP_mem q).2.1⟩
        right_inv := fun p => by
          set q := Classical.choose (hcover_hit p.1 p.2)
          have hqS := (Classical.choose_spec (hcover_hit p.1 p.2)).1
          have hqmem := (Classical.choose_spec (hcover_hit p.1 p.2)).2
          apply Subtype.ext
          exact (htoP_uniq ⟨q, (hfin b).mem_toFinset.mp hqS⟩ p.1 ⟨hqmem.1, hqmem.2, p.2⟩).symm }
    have : Finite ↥{p : SphereS2 × SphereS2 | (T b).core p.1 = G.core p.2} := (hfin b).to_subtype
    have hfinV : {p : SphereS2 × SphereS2 | (T b).core p.1 = gV.core p.2}.Finite :=
      Set.finite_coe_iff.mp (Finite.of_equiv _ eBij)
    have hsgn_eq : ∀ q : ↥{p : SphereS2 × SphereS2 | (T b).core p.1 = G.core p.2},
        manifoldTransverseSign4D orient (annularLocalCoreMap4D (T b) (eBij q).1.1)
            (annularLocalCoreMap4D gV (eBij q).1.2) (sphereLocalCoord4D (eBij q).1.1) (sphereLocalCoord4D (eBij q).1.2) =
          manifoldTransverseSign4D orient (annularLocalCoreMap4D (T b) q.1.1)
            (annularLocalCoreMap4D G q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2) := fun q => by
      have hqS : q.1 ∈ S_pts := (hfin b).mem_toFinset.mpr q.2
      have hvq : ‖v‖ < rq q.1 := by
        have hle : ρ_loc ≤ rq q.1 := by dsimp only [ρ_loc]; rw [dite_eq_left ⟨q.1, hqS⟩]; exact Finset.inf'_le rq hqS
        linarith
      exact ((hrq_spec q.1 hqS).2 v hvq r hr hb).2 (toP q) (htoP_mem q).1 (htoP_mem q).2.1 (htoP_mem q).2.2
    refine ⟨hfinV, fun x y hxy => ?_, fun x y hxy => ?_, ?_⟩
    · obtain ⟨q, hqS, hmem⟩ := hcover_hit (x, y) hxy
      exact (hrq_spec q hqS).1 hmem.2
    · let p : ↥{p : SphereS2 × SphereS2 | (T b).core p.1 = gV.core p.2} := ⟨(x, y), hxy⟩
      let q := eBij.symm p
      have hqp : eBij q = p := eBij.apply_symm_apply p
      have h1 := hsgn_eq q
      rw [hqp] at h1
      rw [h1]; exact htr b q.1.1 q.1.2 q.2
    · unfold annularSphereAlgInter
      let : Fintype ↥{p : SphereS2 × SphereS2 | (T b).core p.1 = gV.core p.2} := hfinV.fintype
      let : Fintype ↥{p : SphereS2 × SphereS2 | (T b).core p.1 = G.core p.2} := (hfin b).fintype
      rw [← Equiv.sum_comp eBij]
      exact Finset.sum_congr rfl fun q _ => hsgn_eq q
  choose ρT hρT_pos hρT_spec using hρT_ex
  let ρ_all : ℝ := if hne : (Finset.univ : Finset (Fin m)).Nonempty then
    min ρ_reg (Finset.univ.inf' hne ρT) else ρ_reg
  have hρall_pos : 0 < ρ_all := by
    dsimp only [ρ_all]; split_ifs with hne
    · exact lt_min hρreg_pos ((Finset.lt_inf'_iff hne).mpr fun b _ => hρT_pos b)
    · exact hρreg_pos
  refine ⟨ρ_all, hρall_pos, fun v hv r hr hb => ⟨hρreg_spec v r hr hb (by
    dsimp only [ρ_all] at hv; split_ifs at hv
    · exact lt_of_lt_of_le hv (min_le_left _ _)
    · exact hv), fun b => ?_⟩⟩
  have hv_b : ‖v‖ < ρT b := by
    dsimp only [ρ_all] at hv; rw [dite_eq_left ⟨b, Finset.mem_univ b⟩] at hv
    exact lt_of_lt_of_le hv ((min_le_right _ _).trans (Finset.inf'_le ρT (Finset.mem_univ b)))
  exact hρT_spec b v hv_b r hr hb

/-- Open annular Euclidean domain `beltAnnDomOf R := {x : Euc4 | 1/4 < x₀²+x₁²+x₂² < R² ∧ |x₃| < π/2}`. -/
def beltAnnDomOf (R : ℝ) : Set Euc4 :=
  {x : Euc4 | (1 / 4 : ℝ) < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∧
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < R ^ 2 ∧ |x 3| < Real.pi / 2}

lemma isOpen_beltAnnDomOf (R : ℝ) : IsOpen (beltAnnDomOf R) :=
  (isOpen_lt continuous_const ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.pow 2)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.pow 2))).inter
    ((isOpen_lt ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.pow 2)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.pow 2)) continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const))

/-- Open annular Euclidean domain `beltAnnDom := beltAnnDomOf 2 = {1/4 < x₀²+x₁²+x₂² < 4 ∧ |x₃| < π/2}`. -/
def beltAnnDom : Set Euc4 := beltAnnDomOf 2

lemma isOpen_beltAnnDom : IsOpen beltAnnDom := isOpen_beltAnnDomOf 2

set_option maxHeartbeats 800000 in
/-- **Maximal-Atlas Smooth Extended Belt Chart on `M_mid` (`exists_extendedBeltSmoothChart`)**:
Given a regular embedded `att_b : AnnularCInfFramedSphere M_mid ∅`, `R > 1/2`, and `cT_b > 0` with
`2 * cT_b * R ≤ 1` and `2 * cT_b * R < ρ_reg` (where every `att_b.shiftFrameStep2 v r` with `‖v‖ < ρ_reg`
is `IsRegular`), packages `(Y, α) ↦ att_b.extMap (‖Y‖⁻¹ • Y, (2 * cT_b * ‖Y‖) • (cos α, sin α))` on
`beltAnnDomOf R` as a genuine maximal-atlas chart `e : OpenPartialHomeomorph M_mid Euc4` with
`e.target = beltAnnDomOf R`! -/
theorem exists_extendedBeltSmoothChart
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (att_b : AnnularCInfFramedSphere M ∅) (hatt_inj : Function.Injective att_b.framing)
    {R cT_b ρ_reg : ℝ} (hR : (1 / 2 : ℝ) < R) (hcT_pos : 0 < cT_b)
    (hcT_le1 : 2 * cT_b * R ≤ 1) (hcT_reg : 2 * cT_b * R < ρ_reg)
    (hreg_shift : ∀ (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖v₀‖ + r₀ ≤ 1),
      ‖v₀‖ < ρ_reg → (att_b.shiftFrameStep2 v₀ r₀ hr₀ hball).IsRegular) :
    ∃ e : OpenPartialHomeomorph M Euc4,
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M ∧
      e.target = beltAnnDomOf R ∧
      ∀ (x : Euc4) (hx : x ∈ beltAnnDomOf R),
        let Y : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2]
        have hY_pos : 0 < ‖Y‖ := by
          have hsq : ‖Y‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Y, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg Y, hx.1]
        have hY_ltR : ‖Y‖ < R := by
          have hsq : ‖Y‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Y, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg Y, hx.2.1]
        let θ : SphereS2 := ⟨‖Y‖⁻¹ • Y, by
          change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos hY_pos, inv_mul_cancel₀ hY_pos.ne']⟩
        let v : ClosedD2 := ⟨(2 * cT_b * ‖Y‖) • WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)], by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          have hu1 : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ = 1 := by
            have hsq : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ ^ 2 = 1 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
            nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)]
          rw [hu1, mul_one]; nlinarith⟩
        e.symm x = att_b.framing (θ, v) := by
  classical
  let toY : Euc4 → Euc 3 := fun x => WithLp.toLp 2 ![x 0, x 1, x 2]
  have htoY_cd : ContDiff ℝ ∞ toY :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)
  have htoY_sq : ∀ x : Euc4, ‖toY x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [toY, Real.norm_eq_abs, sq_abs]
  let toU : Euc4 → Euc 2 := fun x => WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)]
  have htoU_cd : ContDiff ℝ ∞ toU :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
        · exact Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)
  have htoU_norm : ∀ x : Euc4, ‖toU x‖ = 1 := fun x => by
    have hsq : ‖toU x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [toU, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (toU x)]
  let E : Euc4 → M := fun x => att_b.extMap (‖toY x‖⁻¹ • toY x, (2 * cT_b * ‖toY x‖) • toU x)
  have hY_pos : ∀ {x : Euc4}, x ∈ beltAnnDomOf R → 0 < ‖toY x‖ := fun {x} hx => by
    nlinarith [norm_nonneg (toY x), htoY_sq x, hx.1]
  have hY_gt_half : ∀ {x : Euc4}, x ∈ beltAnnDomOf R → (1 / 2 : ℝ) < ‖toY x‖ := fun {x} hx => by
    nlinarith [norm_nonneg (toY x), htoY_sq x, hx.1]
  have hY_ltR : ∀ {x : Euc4}, x ∈ beltAnnDomOf R → ‖toY x‖ < R := fun {x} hx => by
    nlinarith [norm_nonneg (toY x), htoY_sq x, hx.2.1]
  have hE_eq_framing : ∀ (x : Euc4) (hx : x ∈ beltAnnDomOf R),
      E x = att_b.framing
        (⟨‖toY x‖⁻¹ • toY x, by
          change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos (hY_pos hx), inv_mul_cancel₀ (hY_pos hx).ne']⟩,
         ⟨(2 * cT_b * ‖toY x‖) • toU x, by
          have hYp := hY_pos hx
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
            htoU_norm x, mul_one]; nlinarith [hY_ltR hx]⟩) := fun x hx => by
    let θ : SphereS2 := ⟨‖toY x‖⁻¹ • toY x, by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos (hY_pos hx), inv_mul_cancel₀ (hY_pos hx).ne']⟩
    let v : ClosedD2 := ⟨(2 * cT_b * ‖toY x‖) • toU x, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (by positivity) (hY_pos hx)),
        htoU_norm x, mul_one]; nlinarith [hY_ltR hx]⟩
    exact att_b.extMap_eq θ v
  have hE_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E (beltAnnDomOf R) := by
    intro x hx
    have hYne : toY x ≠ 0 := by intro h0; have := hY_pos hx; rw [h0, norm_zero] at this; linarith
    have hnorm_cd : ContDiffAt ℝ ∞ (fun y : Euc4 => ‖toY y‖) x :=
      (contDiffAt_norm ℝ hYne).comp x htoY_cd.contDiffAt
    have hθ_cd : ContDiffAt ℝ ∞ (fun y : Euc4 => ‖toY y‖⁻¹ • toY y) x :=
      ((contDiffAt_inv (𝕜 := ℝ) (hY_pos hx).ne').comp x hnorm_cd).smul htoY_cd.contDiffAt
    have hv_cd : ContDiffAt ℝ ∞ (fun y : Euc4 => (2 * cT_b * ‖toY y‖) • toU y) x :=
      ((contDiffAt_const.mul hnorm_cd).smul htoU_cd.contDiffAt)
    have hdom_mem : (‖toY x‖⁻¹ • toY x, (2 * cT_b * ‖toY x‖) • toU x) ∈ annularSphereDomain := by
      refine ⟨?_, trivial⟩
      intro h0
      have h1 : ‖‖toY x‖⁻¹ • toY x‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hY_pos hx), inv_mul_cancel₀ (hY_pos hx).ne']
      change ‖toY x‖⁻¹ • toY x = 0 at h0
      rw [h0, norm_zero] at h1; exact zero_ne_one h1
    exact ((att_b.contMDiffOn_extMap.contMDiffAt (isOpen_annularSphereDomain.mem_nhds hdom_mem)).comp x
      (hθ_cd.prodMk hv_cd).contMDiffAt).contMDiffWithinAt
  have hE_inj : Set.InjOn E (beltAnnDomOf R) := fun x₁ hx₁ x₂ hx₂ hEq => by
    rw [hE_eq_framing x₁ hx₁, hE_eq_framing x₂ hx₂] at hEq
    have h := hatt_inj hEq
    have hθ_eq : ‖toY x₁‖⁻¹ • toY x₁ = ‖toY x₂‖⁻¹ • toY x₂ := congrArg (fun z : SphereS2 × ClosedD2 => z.1.1) h
    have hv_eq : (2 * cT_b * ‖toY x₁‖) • toU x₁ = (2 * cT_b * ‖toY x₂‖) • toU x₂ :=
      congrArg (fun z : SphereS2 × ClosedD2 => z.2.1) h
    have hnorm_eq : ‖toY x₁‖ = ‖toY x₂‖ := by
      have h1 := congrArg norm hv_eq
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos (by positivity) (hY_pos hx₁)),
        abs_of_pos (mul_pos (by positivity) (hY_pos hx₂)), htoU_norm x₁, htoU_norm x₂, mul_one, mul_one] at h1
      nlinarith
    have hY_eq : toY x₁ = toY x₂ := by
      rw [hnorm_eq] at hθ_eq
      exact smul_right_injective (Euc 3) (inv_ne_zero (hY_pos hx₂).ne') hθ_eq
    have hU_eq : toU x₁ = toU x₂ := by
      rw [hnorm_eq] at hv_eq
      exact smul_right_injective (Euc 2) (mul_pos (by positivity) (hY_pos hx₂)).ne' hv_eq
    have hsin : Real.sin (x₁ 3) = Real.sin (x₂ 3) := congrArg (fun u : Euc 2 => u 1) hU_eq
    have h3 : x₁ 3 = x₂ 3 := by
      have h1 := Real.arcsin_sin (abs_lt.mp hx₁.2.2).1.le (abs_lt.mp hx₁.2.2).2.le
      have h2 := Real.arcsin_sin (abs_lt.mp hx₂.2.2).1.le (abs_lt.mp hx₂.2.2).2.le
      rw [← h1, hsin, h2]
    ext i; fin_cases i
    · exact congrArg (fun y : Euc 3 => y 0) hY_eq
    · exact congrArg (fun y : Euc 3 => y 1) hY_eq
    · exact congrArg (fun y : Euc 3 => y 2) hY_eq
    · exact h3
  -- Prove bijective `fderiv ℝ (chartAt Euc4 (E x) ∘ E) x` for every `x ∈ beltAnnDomOf R` via `hreg_shift`!
  have hE_imm : ∀ x ∈ beltAnnDomOf R, Function.Bijective (fderiv ℝ (chartAt Euc4 (E x) ∘ E) x) := fun x hx => by
    let θ : SphereS2 := ⟨‖toY x‖⁻¹ • toY x, by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos (hY_pos hx), inv_mul_cancel₀ (hY_pos hx).ne']⟩
    let v₀ : Euc 2 := (2 * cT_b * ‖toY x‖) • toU x
    have hv₀_norm : ‖v₀‖ = 2 * cT_b * ‖toY x‖ := by
      dsimp only [v₀]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (by positivity) (hY_pos hx)), htoU_norm x, mul_one]
    have hv₀_lt : ‖v₀‖ < ρ_reg := by rw [hv₀_norm]; nlinarith [hY_ltR hx]
    have hv₀_lt1 : ‖v₀‖ < 1 := by rw [hv₀_norm]; nlinarith [hY_ltR hx]
    let r₀ : ℝ := (1 - ‖v₀‖) / 2
    have hr₀ : 0 < r₀ := by dsimp only [r₀]; linarith
    have hball : ‖v₀‖ + r₀ ≤ 1 := by dsimp only [r₀]; linarith
    have hbij_shift := hreg_shift v₀ r₀ hr₀ hball hv₀_lt θ
    -- Local polar change of coordinates `Ψ_pol : Euc4 → Euc4` near `x` sending `x ↦ z₀ = (sphereLocalCoord4D θ, 0)`!
    let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))
    let Ψ_pol : Euc4 → Euc4 := fun y =>
      euc2ProdToEuc4 (sphereLocalInv4D θ (‖toY y‖⁻¹ • toY y), r₀⁻¹ • ((2 * cT_b * ‖toY y‖) • toU y - v₀))
    let Ψ_inv : Euc4 → Euc4 := fun z =>
      let w := sphereLocalParam4D θ (euc4ToEuc2Prod z).1
      let v := v₀ + r₀ • (euc4ToEuc2Prod z).2
      let rY := ‖v‖ / (2 * cT_b)
      WithLp.toLp 2 ![(rY • w) 0, (rY • w) 1, (rY • w) 2, Real.arcsin (v 1 / ‖v‖)]
    have hΨ_pt : Ψ_pol x = z₀ := by
      simp only [Ψ_pol, z₀, v₀, sub_self, smul_zero]
      exact congrArg (fun a => euc2ProdToEuc4 (a, 0)) (sphereLocalInv4D_self θ)
    have hYne : toY x ≠ 0 := by intro h0; have := hY_pos hx; rw [h0, norm_zero] at this; linarith
    have hnorm_cd : ContDiffAt ℝ ∞ (fun y : Euc4 => ‖toY y‖) x :=
      (contDiffAt_norm ℝ hYne).comp x htoY_cd.contDiffAt
    have hθ_cd : ContDiffAt ℝ ∞ (fun y : Euc4 => ‖toY y‖⁻¹ • toY y) x :=
      ((contDiffAt_inv (𝕜 := ℝ) (hY_pos hx).ne').comp x hnorm_cd).smul htoY_cd.contDiffAt
    have hv_cd : ContDiffAt ℝ ∞ (fun y : Euc4 => (2 * cT_b * ‖toY y‖) • toU y) x :=
      (contDiffAt_const.mul hnorm_cd).smul htoU_cd.contDiffAt
    have hΨ_cd : ContDiffAt ℝ ∞ Ψ_pol x := by
      have houter : ContDiffAt ℝ ∞ (sphereLocalInv4D θ) (‖toY x‖⁻¹ • toY x) :=
        contDiffAt_neckSlideSphereLocalInv4D (θ₀ := θ) (w := ‖toY x‖⁻¹ • toY x)
          (by change (if 0 ≤ θ.1 2 then -1 < θ.1 2 else θ.1 2 < 1); split_ifs <;> linarith)
      have h1 : ContDiffAt ℝ ∞ (fun y => sphereLocalInv4D θ (‖toY y‖⁻¹ • toY y)) x := by
        change ContDiffAt ℝ ∞ (sphereLocalInv4D θ ∘ fun y => ‖toY y‖⁻¹ • toY y) x
        exact ContDiffAt.comp (g := sphereLocalInv4D θ) (f := fun y => ‖toY y‖⁻¹ • toY y) x houter hθ_cd
      have h2 : ContDiffAt ℝ ∞ (fun y => r₀⁻¹ • ((2 * cT_b * ‖toY y‖) • toU y - v₀)) x :=
        (hv_cd.sub contDiffAt_const).const_smul r₀⁻¹
      exact euc4ProdCLEStep2.symm.contDiff.contDiffAt.comp x (h1.prodMk h2)
    have hv₀_ne : v₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hv₀_norm; nlinarith [hY_pos hx]
    have hΨinv_cd : ContDiffAt ℝ ∞ Ψ_inv z₀ := by
      have hparam_cd : ContDiff ℝ ∞ (sphereLocalParam4D θ) := contDiff_sphereLocalParam4D θ
      have hw_cd : ContDiff ℝ ∞ (fun z : Euc4 => sphereLocalParam4D θ (euc4ToEuc2Prod z).1) :=
        hparam_cd.comp (contDiff_fst.comp euc4ProdCLEStep2.contDiff)
      have hvz_cd : ContDiff ℝ ∞ (fun z : Euc4 => v₀ + r₀ • (euc4ToEuc2Prod z).2) :=
        contDiff_const.add ((contDiff_snd.comp euc4ProdCLEStep2.contDiff).const_smul r₀)
      have hvz_at : v₀ + r₀ • (euc4ToEuc2Prod z₀).2 = v₀ := by
        simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hnv_cd : ContDiffAt ℝ ∞ (fun z : Euc4 => ‖v₀ + r₀ • (euc4ToEuc2Prod z).2‖) z₀ :=
        (contDiffAt_norm ℝ (by rw [hvz_at]; exact hv₀_ne)).comp z₀ hvz_cd.contDiffAt
      have hrY_cd : ContDiffAt ℝ ∞ (fun z : Euc4 => ‖v₀ + r₀ • (euc4ToEuc2Prod z).2‖ / (2 * cT_b)) z₀ :=
        hnv_cd.div_const _
      have hrYw_cd : ContDiffAt ℝ ∞ (fun z : Euc4 =>
          (‖v₀ + r₀ • (euc4ToEuc2Prod z).2‖ / (2 * cT_b)) • sphereLocalParam4D θ (euc4ToEuc2Prod z).1) z₀ :=
        hrY_cd.smul hw_cd.contDiffAt
      have hsin_lt : |v₀ 1 / ‖v₀‖| < 1 := by
        have hv1 : v₀ 1 / ‖v₀‖ = Real.sin (x 3) := by
          change ((2 * cT_b * ‖toY x‖) * Real.sin (x 3)) / ‖v₀‖ = Real.sin (x 3)
          rw [hv₀_norm]; field_simp [(mul_pos (by positivity : 0 < 2 * cT_b) (hY_pos hx)).ne']
        rw [hv1]
        have hcos : 0 < Real.cos (x 3) := Real.cos_pos_of_mem_Ioo (abs_lt.mp hx.2.2)
        have hsq : Real.sin (x 3) ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq (x 3)]
        exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
      have harcsin_cd : ContDiffAt ℝ ∞ (fun z : Euc4 =>
          Real.arcsin ((v₀ + r₀ • (euc4ToEuc2Prod z).2) 1 / ‖v₀ + r₀ • (euc4ToEuc2Prod z).2‖)) z₀ := by
        have harg_cd : ContDiffAt ℝ ∞ (fun z : Euc4 =>
            (v₀ + r₀ • (euc4ToEuc2Prod z).2) 1 / ‖v₀ + r₀ • (euc4ToEuc2Prod z).2‖) z₀ :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp z₀ hvz_cd.contDiffAt).div
            hnv_cd (by rw [hvz_at]; exact norm_ne_zero_iff.mpr hv₀_ne)
        have harc : ContDiffAt ℝ ∞ Real.arcsin (v₀ 1 / ‖v₀‖) := Real.contDiffAt_arcsin
          (by intro h; rw [h, abs_neg, abs_one] at hsin_lt; linarith)
          (by intro h; rw [h, abs_one] at hsin_lt; linarith)
        have harc' : ContDiffAt ℝ ∞ Real.arcsin
            ((v₀ + r₀ • (euc4ToEuc2Prod z₀).2) 1 / ‖v₀ + r₀ • (euc4ToEuc2Prod z₀).2‖) := by
          rw [hvz_at]; exact harc
        change ContDiffAt ℝ ∞ (Real.arcsin ∘ fun z : Euc4 =>
          (v₀ + r₀ • (euc4ToEuc2Prod z).2) 1 / ‖v₀ + r₀ • (euc4ToEuc2Prod z).2‖) z₀
        exact ContDiffAt.comp (g := Real.arcsin) (f := fun z : Euc4 =>
          (v₀ + r₀ • (euc4ToEuc2Prod z).2) 1 / ‖v₀ + r₀ • (euc4ToEuc2Prod z).2‖) z₀ harc' harg_cd
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.contDiffAt.comp z₀
        (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.comp z₀ hrYw_cd
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp z₀ hrYw_cd
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp z₀ hrYw_cd
      · exact harcsin_cd
    -- Near `x`, `Ψ_inv (Ψ_pol y) = y` and `E y = annularLocalFramedMap4D (att_b.shiftFrameStep2 v₀ r₀ hr₀ hball) θ (Ψ_pol y)`!
    let H_θ : Set (Euc 3) := {w | if 0 ≤ θ.1 2 then -1 / 2 < w 2 else w 2 < 1 / 2}
    have hHθ_open : IsOpen H_θ := by
      dsimp only [H_θ]; split_ifs
      · exact isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ 2)
      · exact isOpen_Iio.preimage (PiLp.continuous_apply 2 _ 2)
    have hθ_H : θ.1 ∈ H_θ := by change (if 0 ≤ θ.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2); split_ifs <;> linarith
    have hev_H : ∀ᶠ y in 𝓝 x, ‖toY y‖⁻¹ • toY y ∈ H_θ :=
      hθ_cd.continuousAt.eventually (hHθ_open.mem_nhds hθ_H)
    have hΨ_left : (Ψ_inv ∘ Ψ_pol) =ᶠ[𝓝 x] id := by
      filter_upwards [(isOpen_beltAnnDomOf R).mem_nhds hx, hev_H] with y hy hyH
      have hpy : 0 < ‖toY y‖ := hY_pos hy
      have hθy_sph : ‖toY y‖⁻¹ • toY y ∈ SphereS2 := by
        change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos hpy, inv_mul_cancel₀ hpy.ne']
      have hparam : sphereLocalParam4D θ (sphereLocalInv4D θ (‖toY y‖⁻¹ • toY y)) = ‖toY y‖⁻¹ • toY y :=
        sphereLocalParam4D_sphereLocalInv4D θ hθy_sph (by change (if 0 ≤ θ.1 2 then -1 / 2 < (‖toY y‖⁻¹ • toY y) 2 else (‖toY y‖⁻¹ • toY y) 2 < 1 / 2) at hyH; split_ifs at hyH ⊢ <;> linarith)
      have hv_back : v₀ + r₀ • (r₀⁻¹ • ((2 * cT_b * ‖toY y‖) • toU y - v₀)) = (2 * cT_b * ‖toY y‖) • toU y := by
        rw [smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul, add_sub_cancel]
      have hnv_back : ‖(2 * cT_b * ‖toY y‖) • toU y‖ = 2 * cT_b * ‖toY y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), htoU_norm y, mul_one]
      have hsc_back : (2 * cT_b * ‖toY y‖ / (2 * cT_b)) • (‖toY y‖⁻¹ • toY y) = toY y := by
        rw [smul_smul, show 2 * cT_b * ‖toY y‖ / (2 * cT_b) * ‖toY y‖⁻¹ = 1 by
          field_simp [hcT_pos.ne', hpy.ne'], one_smul]
      change Ψ_inv (Ψ_pol y) = y
      dsimp only [Ψ_inv, Ψ_pol]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hparam, hv_back, hnv_back, hsc_back]
      ext i; fin_cases i
      · rfl
      · rfl
      · rfl
      · change Real.arcsin (((2 * cT_b * ‖toY y‖) * Real.sin (y 3)) / (2 * cT_b * ‖toY y‖)) = y 3
        rw [mul_div_cancel_left₀ _ (by positivity)]
        exact Real.arcsin_sin (abs_lt.mp hy.2.2).1.le (abs_lt.mp hy.2.2).2.le
    have hΨ_bij : Function.Bijective (fderiv ℝ Ψ_pol x) := by
      have hcomp := fderiv_comp x (by rw [hΨ_pt]; exact hΨinv_cd.differentiableAt (by simp))
        (hΨ_cd.differentiableAt (by simp))
      have hid : fderiv ℝ (Ψ_inv ∘ Ψ_pol) x = ContinuousLinearMap.id ℝ Euc4 := by
        rw [hΨ_left.fderiv_eq, (hasFDerivAt_id x).fderiv]
      have hinj : Function.Injective (fderiv ℝ Ψ_pol x) := fun a b hEq => by
        have h1 := congrArg (fderiv ℝ Ψ_inv (Ψ_pol x)) hEq
        change ((fderiv ℝ Ψ_inv (Ψ_pol x)).comp (fderiv ℝ Ψ_pol x)) a =
          ((fderiv ℝ Ψ_inv (Ψ_pol x)).comp (fderiv ℝ Ψ_pol x)) b at h1
        rw [← hcomp, hid] at h1; exact h1
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hE_eq_shift : E =ᶠ[𝓝 x] (annularLocalFramedMap4D (att_b.shiftFrameStep2 v₀ r₀ hr₀ hball) θ) ∘ Ψ_pol := by
      filter_upwards [(isOpen_beltAnnDomOf R).mem_nhds hx, hev_H] with y hy hyH
      have hpy : 0 < ‖toY y‖ := hY_pos hy
      have hθy_sph : ‖toY y‖⁻¹ • toY y ∈ SphereS2 := by
        change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos hpy, inv_mul_cancel₀ hpy.ne']
      have hparam : sphereLocalParam4D θ (sphereLocalInv4D θ (‖toY y‖⁻¹ • toY y)) = ‖toY y‖⁻¹ • toY y :=
        sphereLocalParam4D_sphereLocalInv4D θ hθy_sph (by change (if 0 ≤ θ.1 2 then -1 / 2 < (‖toY y‖⁻¹ • toY y) 2 else (‖toY y‖⁻¹ • toY y) 2 < 1 / 2) at hyH; split_ifs at hyH ⊢ <;> linarith)
      have hv_back : v₀ + r₀ • (r₀⁻¹ • ((2 * cT_b * ‖toY y‖) • toU y - v₀)) = (2 * cT_b * ‖toY y‖) • toU y := by
        rw [smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul, add_sub_cancel]
      change E y = att_b.extMap (sphereLocalParam4D θ (euc4ToEuc2Prod (Ψ_pol y)).1,
        v₀ + r₀ • (euc4ToEuc2Prod (Ψ_pol y)).2)
      dsimp only [Ψ_pol]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hparam, hv_back]
    have hEx_core : E x = (att_b.shiftFrameStep2 v₀ r₀ hr₀ hball).core θ := by
      rw [hE_eq_framing x hx, att_b.shiftFrame_core_eq_parallelPushoffStep2]; rfl
    have hfd_eq : fderiv ℝ (chartAt Euc4 (E x) ∘ E) x =
        (fderiv ℝ (chartAt Euc4 ((att_b.shiftFrameStep2 v₀ r₀ hr₀ hball).core θ) ∘
          annularLocalFramedMap4D (att_b.shiftFrameStep2 v₀ r₀ hr₀ hball) θ) z₀).comp (fderiv ℝ Ψ_pol x) := by
      rw [(hE_eq_shift.fun_comp (chartAt Euc4 (E x))).fderiv_eq]
      have hdiff1 : DifferentiableAt ℝ (chartAt Euc4 (E x) ∘
          annularLocalFramedMap4D (att_b.shiftFrameStep2 v₀ r₀ hr₀ hball) θ) (Ψ_pol x) := by
        rw [hΨ_pt, hEx_core]
        exact (contDiffAt_chart_annularLocalFramedMap4D (att_b.shiftFrameStep2 v₀ r₀ hr₀ hball) θ).differentiableAt (by simp)
      have hcomp := fderiv_comp x hdiff1 (hΨ_cd.differentiableAt (by simp))
      rw [hΨ_pt, hEx_core] at hcomp; rw [hEx_core]; exact hcomp
    rw [hfd_eq]
    exact hbij_shift.comp hΨ_bij
  -- Now construct `e : OpenPartialHomeomorph M Euc4` via IFT at each `x ∈ beltAnnDom` + `mem_maximalAtlas_of_contMDiffOn`!
  have hloc : ∀ z ∈ beltAnnDomOf R, ∃ U_z : Set Euc4, IsOpen U_z ∧ z ∈ U_z ∧ U_z ⊆ beltAnnDomOf R ∧
      IsOpen (E '' U_z) ∧
      (∃ inv_z : M → Euc4, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_z (E '' U_z) ∧
        ∀ w ∈ U_z, inv_z (E w) = w) := by
    intro z hz
    let ch := chartAt Euc4 (E z)
    have hch_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (E z)
    have hz_src : E z ∈ ch.source := mem_chart_source Euc4 (E z)
    let Ω_z : Set Euc4 := beltAnnDomOf R ∩ E ⁻¹' ch.source
    have hΩz_open : IsOpen Ω_z := hE_sm.continuousOn.isOpen_inter_preimage (isOpen_beltAnnDomOf R) ch.open_source
    have hz_Ωz : z ∈ Ω_z := ⟨hz, hz_src⟩
    have hcomp_cd : ContDiffOn ℝ ∞ (ch ∘ E) Ω_z :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas hch_max).comp (hE_sm.mono Set.inter_subset_left) Set.inter_subset_right)
    have hcomp_at : ContDiffAt ℝ ∞ (ch ∘ E) z := hcomp_cd.contDiffAt (hΩz_open.mem_nhds hz_Ωz)
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (ch ∘ E) z).toLinearMap (hE_imm z hz)).toContinuousLinearEquiv
    have hfd : HasFDerivAt (ch ∘ E) (L : Euc4 →L[ℝ] Euc4) z := by
      have hLeq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (ch ∘ E) z := ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]; exact (hcomp_at.differentiableAt (by simp)).hasFDerivAt
    let ph₀ := hcomp_at.toOpenPartialHomeomorph (ch ∘ E) hfd (by simp)
    have hph₀_src : z ∈ ph₀.source := hcomp_at.mem_toOpenPartialHomeomorph_source hfd (by simp)
    let V_euc : Set Euc4 := (ph₀.target ∩ ph₀.symm ⁻¹' Ω_z) ∩ ch.target
    have hVeuc_open : IsOpen V_euc :=
      (ph₀.continuousOn_symm.isOpen_inter_preimage ph₀.open_target hΩz_open).inter ch.open_target
    let U_z : Set Euc4 := ph₀.source ∩ ph₀ ⁻¹' V_euc
    have hUz_open : IsOpen U_z :=
      ph₀.continuousOn.isOpen_inter_preimage ph₀.open_source hVeuc_open
    have hz_Uz : z ∈ U_z := by
      refine ⟨hph₀_src, ⟨ph₀.map_source hph₀_src, ?_⟩, ch.map_source hz_src⟩
      change ph₀.symm (ph₀ z) ∈ Ω_z; rw [ph₀.left_inv hph₀_src]; exact hz_Ωz
    have hUz_sub_Ωz : U_z ⊆ Ω_z := fun w hw => by
      have h := hw.2.1.2; change ph₀.symm (ph₀ w) ∈ Ω_z at h
      rwa [ph₀.left_inv hw.1] at h
    have hdf_cont : ContinuousOn (fderiv ℝ (ch ∘ E)) Ω_z :=
      (hcomp_cd.fderiv_of_isOpen hΩz_open (m := 0) (by simp)).continuousOn
    let U_reg : Set Euc4 := {w ∈ Ω_z | Function.Bijective (fderiv ℝ (ch ∘ E) w)}
    have hUreg_open : IsOpen U_reg := isOpen_bijective_clm_on hΩz_open hdf_cont
    let U_z' : Set Euc4 := U_z ∩ U_reg
    have hUz'_open : IsOpen U_z' := hUz_open.inter hUreg_open
    have hz_Uz' : z ∈ U_z' := ⟨hz_Uz, hz_Ωz, hE_imm z hz⟩
    let ph := ph₀.restrOpen U_z' hUz'_open
    have hph_src : ph.source = U_z' := Set.inter_eq_right.mpr fun _ hw => hw.1.1
    have hE_img_eq : E '' U_z' = ch.source ∩ ch ⁻¹' ph.target := by
      ext p; constructor
      · rintro ⟨w, hw, rfl⟩
        have hw_Ωz : w ∈ Ω_z := hUz_sub_Ωz hw.1
        refine ⟨hw_Ωz.2, ?_⟩
        change ph w ∈ ph.target
        exact ph.map_source (by rwa [hph_src])
      · rintro ⟨hp_src, hp_tgt⟩
        let w := ph.symm (ch p)
        have hw_Uz' : w ∈ U_z' := by rw [← hph_src]; exact ph.map_target hp_tgt
        have hw_Ωz : w ∈ Ω_z := hUz_sub_Ωz hw_Uz'.1
        refine ⟨w, hw_Uz', ?_⟩
        have hch_eq : ch (E w) = ch p := ph.right_inv hp_tgt
        exact ch.injOn hw_Ωz.2 hp_src hch_eq
    have hEUz'_open : IsOpen (E '' U_z') := by
      rw [hE_img_eq]
      exact ch.continuousOn.isOpen_inter_preimage ch.open_source ph.open_target
    have hph_symm_cd : ContDiffOn ℝ ∞ ph.symm ph.target := fun y hy => by
      have hw : ph.symm y ∈ U_z' := by rw [← hph_src]; exact ph.map_target hy
      have hw_cd : ContDiffAt ℝ ∞ ph (ph.symm y) :=
        hcomp_cd.contDiffAt (hΩz_open.mem_nhds hw.2.1)
      let Lw : Euc4 ≃L[ℝ] Euc4 :=
        (LinearEquiv.ofBijective (fderiv ℝ (ch ∘ E) (ph.symm y)).toLinearMap hw.2.2).toContinuousLinearEquiv
      have hLw_fd : HasFDerivAt ph (Lw : Euc4 →L[ℝ] Euc4) (ph.symm y) := by
        have hLeq : (Lw : Euc4 →L[ℝ] Euc4) = fderiv ℝ (ch ∘ E) (ph.symm y) :=
          ContinuousLinearMap.ext fun _ => rfl
        rw [hLeq]; exact (hw_cd.differentiableAt (by simp)).hasFDerivAt
      exact (ph.contDiffAt_symm hy hLw_fd hw_cd).contDiffWithinAt
    refine ⟨U_z', hUz'_open, hz_Uz', fun w hw => (hUz_sub_Ωz hw.1).1, hEUz'_open,
      ph.symm ∘ ch, ?_, fun w hw => ?_⟩
    · have hsub1 : E '' U_z' ⊆ ch.source := by rw [hE_img_eq]; exact Set.inter_subset_left
      have hmaps : MapsTo ch (E '' U_z') ph.target := by rw [hE_img_eq]; exact Set.inter_subset_right
      exact hph_symm_cd.contMDiffOn.comp ((contMDiffOn_of_mem_maximalAtlas hch_max).mono hsub1) hmaps
    · exact ph.left_inv (by rwa [hph_src])
  have hEΩ_open : IsOpen (E '' beltAnnDomOf R) := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨U_z, _, hzU, hUΩ, hEU_open, _⟩ := hloc z hz
    exact ⟨E '' U_z, Set.image_mono hUΩ, hEU_open, ⟨z, hzU, rfl⟩⟩
  let invE : M → Euc4 := fun p => if hp : p ∈ E '' beltAnnDomOf R then hp.choose else 0
  have hinvE_left : ∀ z ∈ beltAnnDomOf R, invE (E z) = z := fun z hz => by
    have hp : E z ∈ E '' beltAnnDomOf R := ⟨z, hz, rfl⟩
    dsimp only [invE]; rw [dite_eq_left hp]
    exact hE_inj hp.choose_spec.1 hz hp.choose_spec.2
  have hinvE_right : ∀ p ∈ E '' beltAnnDomOf R, E (invE p) = p := fun p hp => by
    dsimp only [invE]; rw [dite_eq_left hp]; exact hp.choose_spec.2
  have hinvE_maps : ∀ p ∈ E '' beltAnnDomOf R, invE p ∈ beltAnnDomOf R := fun p hp => by
    dsimp only [invE]; rw [dite_eq_left hp]; exact hp.choose_spec.1
  have hinvE_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ invE (E '' beltAnnDomOf R) := by
    intro p hp
    rcases hp with ⟨z, hz, rfl⟩
    obtain ⟨U_z, _, hzU, hUΩ, hEU_open, inv_z, hinvz_sm, hinvz_eq⟩ := hloc z hz
    have hev : invE =ᶠ[𝓝 (E z)] inv_z := by
      filter_upwards [hEU_open.mem_nhds ⟨z, hzU, rfl⟩] with q hq
      rcases hq with ⟨w, hw, rfl⟩
      rw [hinvE_left w (hUΩ hw), hinvz_eq w hw]
    exact ((hinvz_sm.contMDiffAt (hEU_open.mem_nhds ⟨z, hzU, rfl⟩)).congr_of_eventuallyEq hev).contMDiffWithinAt
  let e : OpenPartialHomeomorph M Euc4 :=
    { toFun := invE
      invFun := E
      source := E '' beltAnnDomOf R
      target := beltAnnDomOf R
      map_source' := hinvE_maps
      map_target' := fun z hz => ⟨z, hz, rfl⟩
      left_inv' := hinvE_right
      right_inv' := hinvE_left
      open_source := hEΩ_open
      open_target := isOpen_beltAnnDomOf R
      continuousOn_toFun := hinvE_sm.continuousOn
      continuousOn_invFun := hE_sm.continuousOn }
  have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    e.mem_maximalAtlas_of_contMDiffOn hinvE_sm hE_sm
  exact ⟨e, he_max, rfl, fun x hx => hE_eq_framing x hx⟩

/-- Translate a `SmoothAmbientIsotopy4D U₀` by `+ c : Euc4` (conjugation by `x ↦ x + c`). -/
def SmoothAmbientIsotopy4D.translate {U₀ U : Set Euc4} (Φ : SmoothAmbientIsotopy4D U₀) (c : Euc4)
    (hU : (fun x => x + c) '' U₀ ⊆ U) : SmoothAmbientIsotopy4D U where
  toAmbient :=
    { homeo := fun t =>
        { toFun := fun x => Φ.toAmbient.homeo t (x - c) + c
          invFun := fun x => (Φ.toAmbient.homeo t).symm (x - c) + c
          left_inv := fun x => by simp
          right_inv := fun x => by simp
          continuous_toFun :=
            ((Φ.toAmbient.homeo t).continuous.comp (continuous_id.sub continuous_const)).add continuous_const
          continuous_invFun :=
            ((Φ.toAmbient.homeo t).symm.continuous.comp (continuous_id.sub continuous_const)).add continuous_const }
      continuous_apply :=
        (Φ.toAmbient.continuous_apply.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))).add
          continuous_const
      continuous_symm_apply :=
        (Φ.toAmbient.continuous_symm_apply.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))).add
          continuous_const
      homeo_zero := Homeomorph.ext fun x => by
        change Φ.toAmbient.homeo 0 (x - c) + c = x
        rw [Φ.toAmbient.homeo_zero]; simp
      exists_compact_support := by
        obtain ⟨K, hKU, hKc, hKfix⟩ := Φ.toAmbient.exists_compact_support
        refine ⟨(fun x => x + c) '' K, (Set.image_mono hKU).trans hU,
          hKc.image (continuous_id.add continuous_const), fun t x hx => ?_⟩
        have hx0 : x - c ∉ K := fun h => hx ⟨x - c, h, sub_add_cancel x c⟩
        change Φ.toAmbient.homeo t (x - c) + c = x
        rw [hKfix t (x - c) hx0, sub_add_cancel] }
  contDiff_one :=
    (Φ.contDiff_one.comp (contDiff_id.sub contDiff_const)).add contDiff_const
  bijective_fderiv_one := fun x => by
    have h1 : fderiv ℝ (fun y : Euc4 => Φ.toAmbient.homeo 1 (y - c) + c) x =
        fderiv ℝ (Φ.toAmbient.homeo 1) (x - c) := by
      have hfd1 : HasFDerivAt (fun y : Euc4 => y - c) (ContinuousLinearMap.id ℝ Euc4) x :=
        (hasFDerivAt_id x).sub_const c
      have hfd2 : HasFDerivAt (Φ.toAmbient.homeo 1) (fderiv ℝ (Φ.toAmbient.homeo 1) (x - c)) (x - c) :=
        (Φ.contDiff_one.differentiable (by simp) (x - c)).hasFDerivAt
      have hfd3 : HasFDerivAt (fun y : Euc4 => Φ.toAmbient.homeo 1 (y - c) + c)
          ((fderiv ℝ (Φ.toAmbient.homeo 1) (x - c)).comp (ContinuousLinearMap.id ℝ Euc4)) x :=
        (hfd2.comp x hfd1).add_const c
      simpa using hfd3.fderiv
    change Function.Bijective (fderiv ℝ (fun y : Euc4 => Φ.toAmbient.homeo 1 (y - c) + c) x)
    rw [h1]; exact Φ.bijective_fderiv_one (x - c)

set_option maxHeartbeats 800000 in
/-- **Local `C^∞` 2-Surface Straightening Diffeotopy (`exists_local_surface_straighten_4d`)**:
Given a `C^∞` map `f : Euc 2 → Euc4` near `0` with `f 0 = c` and injective `fderiv ℝ f 0`, inside
`Metric.closedBall c r_max ⊆ U`, constructs a `SmoothAmbientIsotopy4D U` supported in
`Metric.closedBall c r_max` plus `r₀ > 0` and a local `C^∞` reparametrization `h : Euc 2 → Euc 2`
(`h 0 = 0`, bijective `fderiv ℝ h u` on `Metric.closedBall 0 r₀`) straightening `f ∘ h` onto the
flat horizontal 2-disc `c + (u₀, u₁, 0, 0)` on `Metric.closedBall 0 r₀`! -/
theorem exists_local_surface_straighten_4d {U : Set Euc4} (c : Euc4) {r_max : ℝ} (hrmax : 0 < r_max)
    (hball : Metric.closedBall c r_max ⊆ U)
    {r_f : ℝ} (hrf : 0 < r_f) (f : Euc 2 → Euc4)
    (hf_cd : ContDiffOn ℝ ∞ f (Metric.ball 0 r_f)) (hf0 : f 0 = c)
    (hf_inj : Function.Injective (fderiv ℝ f 0)) :
    ∃ (Φ : SmoothAmbientIsotopy4D U) (r₀ : ℝ) (h : Euc 2 → Euc 2),
      0 < r₀ ∧ r₀ < r_max / 4 ∧
      (∀ t (x : Euc4), r_max < ‖x - c‖ → Φ.toAmbient.homeo t x = x) ∧
      ContDiffOn ℝ ∞ h (Metric.ball 0 (2 * r₀)) ∧
      h 0 = 0 ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) r₀, h u ∈ Metric.ball (0 : Euc 2) r_f) ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) r₀, Function.Bijective (fderiv ℝ h u)) ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) r₀,
        Φ.toAmbient.homeo 1 (f (h u)) = c + WithLp.toLp 2 ![u 0, u 1, 0, 0]) := by
  let L : Euc 2 →L[ℝ] Euc4 := fderiv ℝ f 0
  let e0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : Euc 2 := EuclideanSpace.single (1 : Fin 2) 1
  let v0 : Euc4 := L e0
  let v1 : Euc4 := L e1
  have hv0_ne : v0 ≠ 0 := fun h0 => by
    have := hf_inj (h0.trans (map_zero L).symm)
    have h1 : e0 0 = (0 : Euc 2) 0 := congrArg (fun z : Euc 2 => z 0) this
    simp [e0, EuclideanSpace.single] at h1
  have hv0_pos : 0 < ‖v0‖ := norm_pos_iff.mpr hv0_ne
  let w0 : Euc4 := ‖v0‖⁻¹ • v0
  have hw0 : ‖w0‖ = 1 := by
    dsimp only [w0]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv0_pos, inv_mul_cancel₀ hv0_pos.ne']
  let α : ℝ := ⟪v1, w0⟫_ℝ
  let v1' : Euc4 := v1 - α • w0
  have hv1'_ne : v1' ≠ 0 := fun h0 => by
    have hv1_eq : v1 = (α * ‖v0‖⁻¹) • v0 := by
      have h1 : v1 = α • w0 := sub_eq_zero.mp h0
      rw [h1]; dsimp only [w0]; rw [smul_smul]
    have hL : L e1 = L ((α * ‖v0‖⁻¹) • e0) := by rw [map_smul]; exact hv1_eq
    have heq := hf_inj hL
    have h1 : e1 1 = ((α * ‖v0‖⁻¹) • e0) 1 := congrArg (fun z : Euc 2 => z 1) heq
    simp [e0, e1, EuclideanSpace.single] at h1
  have hv1'_pos : 0 < ‖v1'‖ := norm_pos_iff.mpr hv1'_ne
  let w1 : Euc4 := ‖v1'‖⁻¹ • v1'
  have hw1 : ‖w1‖ = 1 := by
    dsimp only [w1]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv1'_pos, inv_mul_cancel₀ hv1'_pos.ne']
  have horth : ⟪w0, w1⟫_ℝ = 0 := by
    dsimp only [w1, v1']
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hw0, one_pow, mul_one,
      real_inner_comm, sub_self, mul_zero]
  obtain ⟨Φ_rot, Q, hrot_out, hrot_in, hQw0, hQw1⟩ :=
    exists_smoothSO4_align_e0e1 c hrmax hball w0 w1 hw0 hw1 horth
  -- Define `F z := Q (f z - c)` and `π z := (F z 0, F z 1)`!
  let F : Euc 2 → Euc4 := fun z => Q (f z - c)
  let proj01 : Euc4 →L[ℝ] Euc 2 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        EuclideanSpace.proj (𝕜 := ℝ) (if i = 0 then (0 : Fin 4) else (1 : Fin 4)))
  let π : Euc 2 → Euc 2 := fun z => proj01 (F z)
  have hF_cd : ContDiffOn ℝ ∞ F (Metric.ball 0 r_f) :=
    Q.toContinuousLinearEquiv.contDiff.comp_contDiffOn (hf_cd.sub contDiffOn_const)
  have hπ_cd : ContDiffOn ℝ ∞ π (Metric.ball 0 r_f) :=
    proj01.contDiff.comp_contDiffOn hF_cd
  have hπ_at0 : ContDiffAt ℝ ∞ π 0 := hπ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf))
  have hπ0 : π 0 = 0 := by simp [π, F, hf0]
  have hπ_fd0 : fderiv ℝ π 0 = proj01.comp (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp L) := by
    have hfd_f : HasFDerivAt f L 0 :=
      ((hf_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf))).differentiableAt (by simp)).hasFDerivAt
    have hfd_F : HasFDerivAt F (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp L) 0 :=
      Q.toContinuousLinearEquiv.hasFDerivAt.comp 0 (hfd_f.sub_const c)
    exact (proj01.hasFDerivAt.comp 0 hfd_F).fderiv
  have hπ_bij : Function.Bijective (fderiv ℝ π 0) := by
    have hinj : Function.Injective (fderiv ℝ π 0) := by
      intro a b hEq
      have hdiff : fderiv ℝ π 0 (a - b) = 0 := by rw [map_sub, hEq, sub_self]
      set d := a - b
      have hd_dec : d = d 0 • e0 + d 1 • e1 := by
        ext i; fin_cases i <;> simp [e0, e1, PiLp.add_apply, PiLp.smul_apply]
      have hQv0 : Q v0 = ‖v0‖ • EuclideanSpace.single (0 : Fin 4) 1 := by
        have hv0_w : v0 = ‖v0‖ • w0 := by dsimp only [w0]; rw [smul_smul, mul_inv_cancel₀ hv0_pos.ne', one_smul]
        conv_lhs => rw [hv0_w]
        rw [map_smul, hQw0]
      have hQv1 : Q v1 = α • EuclideanSpace.single (0 : Fin 4) 1 + ‖v1'‖ • EuclideanSpace.single (1 : Fin 4) 1 := by
        have hv1_w : v1 = α • w0 + ‖v1'‖ • w1 := by
          have he : ‖v1'‖ • w1 = v1' := by
            change (‖v1'‖ : ℝ) • (‖v1'‖⁻¹ • v1') = v1'
            rw [smul_smul, mul_inv_cancel₀ hv1'_pos.ne', one_smul]
          rw [he]
          change v1 = α • w0 + (v1 - α • w0)
          abel
        calc
          Q v1 = Q (α • w0 + ‖v1'‖ • w1) := congrArg Q hv1_w
          _ = _ := by simp only [map_add, map_smul, hQw0, hQw1]
      have hLd : Q (L d) = (d 0 * ‖v0‖ + d 1 * α) • EuclideanSpace.single (0 : Fin 4) 1 +
          (d 1 * ‖v1'‖) • EuclideanSpace.single (1 : Fin 4) 1 := by
        conv_lhs => rw [hd_dec]
        rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
        change d 0 • Q v0 + d 1 • Q v1 = _
        rw [hQv0, hQv1, smul_add, smul_smul, smul_smul, smul_smul, ← add_assoc, ← add_smul]
      have h0 : (Q (L d)) 0 = 0 := by
        have := congrArg (fun z : Euc 2 => z 0) hdiff
        rw [hπ_fd0] at this; simpa [proj01] using this
      have h1 : (Q (L d)) 1 = 0 := by
        have := congrArg (fun z : Euc 2 => z 1) hdiff
        rw [hπ_fd0] at this; simpa [proj01] using this
      rw [hLd] at h0 h1
      simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul,
        ↓reduceIte, mul_one, show (0 : Fin 4) ≠ 1 by decide, show (1 : Fin 4) ≠ 0 by decide,
        mul_zero, add_zero, zero_add] at h0 h1
      have hd1 : d 1 = 0 := (mul_eq_zero.mp h1).resolve_right hv1'_pos.ne'
      rw [hd1, zero_mul, add_zero] at h0
      have hd0 : d 0 = 0 := (mul_eq_zero.mp h0).resolve_right hv0_pos.ne'
      have hd_zero : d = 0 := by ext i; fin_cases i <;> [exact hd0; exact hd1]
      exact sub_eq_zero.mp hd_zero
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let Lπ : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective (fderiv ℝ π 0).toLinearMap hπ_bij).toContinuousLinearEquiv
  have hfd_π0 : HasFDerivAt π (Lπ : Euc 2 →L[ℝ] Euc 2) 0 := by
    have hEq : (Lπ : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ π 0 := ContinuousLinearMap.ext fun _ => rfl
    rw [hEq]; exact (hπ_at0.differentiableAt (by simp)).hasFDerivAt
  let ph₀ := hπ_at0.toOpenPartialHomeomorph π hfd_π0 (by simp)
  have h0_src : (0 : Euc 2) ∈ ph₀.source := hπ_at0.mem_toOpenPartialHomeomorph_source hfd_π0 (by simp)
  have hπ_df_cont : ContinuousOn (fderiv ℝ π) (Metric.ball 0 r_f) :=
    (hπ_cd.fderiv_of_isOpen Metric.isOpen_ball (m := 0) (by simp)).continuousOn
  let U_reg : Set (Euc 2) := {z ∈ Metric.ball 0 r_f | Function.Bijective (fderiv ℝ π z)}
  have hUreg_open : IsOpen U_reg := isOpen_bijective_clm_on Metric.isOpen_ball hπ_df_cont
  let V_src : Set (Euc 2) := ph₀.source ∩ U_reg
  have hVsrc_open : IsOpen V_src := ph₀.open_source.inter hUreg_open
  have h0_Vsrc : (0 : Euc 2) ∈ V_src := ⟨h0_src, Metric.mem_ball_self hrf, hπ_bij⟩
  let ph := ph₀.restrOpen V_src hVsrc_open
  have hph_src : ph.source = V_src := Set.inter_eq_right.mpr Set.inter_subset_left
  have h0_tgt : (0 : Euc 2) ∈ ph.target := by
    have : ph 0 = 0 := hπ0
    rw [← this]; exact ph.map_source (by rw [hph_src]; exact h0_Vsrc)
  let h : Euc 2 → Euc 2 := ph.symm
  have hh0 : h 0 = 0 := by
    have : ph 0 = 0 := hπ0
    change ph.symm 0 = 0
    calc
      ph.symm 0 = ph.symm (ph 0) := congrArg ph.symm this.symm
      _ = 0 := ph.left_inv (by rw [hph_src]; exact h0_Vsrc)
  have hh_cd : ContDiffOn ℝ ∞ h ph.target := fun u hu => by
    have hw : h u ∈ V_src := by rw [← hph_src]; exact ph.map_target hu
    have hw_cd : ContDiffAt ℝ ∞ ph (h u) := hπ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hw.2.1)
    let Lw : Euc 2 ≃L[ℝ] Euc 2 :=
      (LinearEquiv.ofBijective (fderiv ℝ π (h u)).toLinearMap hw.2.2).toContinuousLinearEquiv
    have hLw_fd : HasFDerivAt ph (Lw : Euc 2 →L[ℝ] Euc 2) (h u) := by
      have hEq : (Lw : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ π (h u) := ContinuousLinearMap.ext fun _ => rfl
      rw [hEq]; exact (hw_cd.differentiableAt (by simp)).hasFDerivAt
    exact (ph.contDiffAt_symm hu hLw_fd hw_cd).contDiffWithinAt
  have hh_bij : ∀ u ∈ ph.target, Function.Bijective (fderiv ℝ h u) := fun u hu => by
    have hw : h u ∈ V_src := by rw [← hph_src]; exact ph.map_target hu
    have hleft : (π ∘ h) =ᶠ[𝓝 u] id := by
      filter_upwards [ph.open_target.mem_nhds hu] with y hy
      exact ph.right_inv hy
    have hcomp := fderiv_comp u
      ((hπ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hw.2.1)).differentiableAt (by simp))
      ((hh_cd.contDiffAt (ph.open_target.mem_nhds hu)).differentiableAt (by simp))
    have hid : fderiv ℝ (π ∘ h) u = ContinuousLinearMap.id ℝ (Euc 2) := by
      rw [hleft.fderiv_eq, (hasFDerivAt_id u).fderiv]
    have hinj : Function.Injective (fderiv ℝ h u) := fun a b hEq => by
      have h1 := congrArg (fderiv ℝ π (h u)) hEq
      change ((fderiv ℝ π (h u)).comp (fderiv ℝ h u)) a = ((fderiv ℝ π (h u)).comp (fderiv ℝ h u)) b at h1
      rw [← hcomp, hid] at h1; exact h1
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  -- Define normal graph `g u := (F (h u) 2, F (h u) 3)` near `0`: note `g 0 = 0` and `fderiv ℝ g 0 = 0`!
  let proj23 : Euc4 →L[ℝ] Euc 2 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        EuclideanSpace.proj (𝕜 := ℝ) (if i = 0 then (2 : Fin 4) else (3 : Fin 4)))
  let g_raw : Euc 2 → Euc 2 := fun u => proj23 (F (h u))
  have hg_cd : ContDiffOn ℝ ∞ g_raw ph.target :=
    proj23.contDiff.comp_contDiffOn (hF_cd.comp hh_cd fun u hu => by
      have hw : h u ∈ V_src := by rw [← hph_src]; exact ph.map_target hu
      exact hw.2.1)
  have hg0 : g_raw 0 = 0 := by change proj23 (Q (f (h 0) - c)) = 0; rw [hh0, hf0, sub_self, map_zero, map_zero]
  have hF_fd0 : ∀ z : Euc 2, proj23 (fderiv ℝ F 0 z) = 0 := fun z => by
    have hfd_f : HasFDerivAt f L 0 :=
      ((hf_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf))).differentiableAt (by simp)).hasFDerivAt
    have hfd_F : HasFDerivAt F (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp L) 0 :=
      Q.toContinuousLinearEquiv.hasFDerivAt.comp 0 (hfd_f.sub_const c)
    rw [hfd_F.fderiv]
    have hz_dec : z = z 0 • e0 + z 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1, PiLp.add_apply, PiLp.smul_apply]
    have hQv0 : Q v0 = ‖v0‖ • EuclideanSpace.single (0 : Fin 4) 1 := by
      have hv0_w : v0 = ‖v0‖ • w0 := by dsimp only [w0]; rw [smul_smul, mul_inv_cancel₀ hv0_pos.ne', one_smul]
      conv_lhs => rw [hv0_w]
      rw [map_smul, hQw0]
    have hQv1 : Q v1 = α • EuclideanSpace.single (0 : Fin 4) 1 + ‖v1'‖ • EuclideanSpace.single (1 : Fin 4) 1 := by
      have hv1_w : v1 = α • w0 + ‖v1'‖ • w1 := by
        have he : ‖v1'‖ • w1 = v1' := by
          change (‖v1'‖ : ℝ) • (‖v1'‖⁻¹ • v1') = v1'
          rw [smul_smul, mul_inv_cancel₀ hv1'_pos.ne', one_smul]
        rw [he]
        change v1 = α • w0 + (v1 - α • w0)
        abel
      calc
        Q v1 = Q (α • w0 + ‖v1'‖ • w1) := congrArg Q hv1_w
        _ = _ := by simp only [map_add, map_smul, hQw0, hQw1]
    have hLz : Q (L z) = (z 0 * ‖v0‖ + z 1 * α) • EuclideanSpace.single (0 : Fin 4) 1 +
        (z 1 * ‖v1'‖) • EuclideanSpace.single (1 : Fin 4) 1 := by
      conv_lhs => rw [hz_dec]
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
      change z 0 • Q v0 + z 1 • Q v1 = _
      rw [hQv0, hQv1, smul_add, smul_smul, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    change proj23 (Q (L z)) = 0
    rw [hLz]
    ext i; fin_cases i <;> simp [proj23, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]
  have hg_fd0 : fderiv ℝ g_raw 0 = 0 := by
    have hg_diff : DifferentiableAt ℝ (proj23 ∘ F) (h 0) := by
      rw [hh0]
      exact ((proj23.contDiff.comp_contDiffOn hF_cd).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf))).differentiableAt (by simp)
    have h1 := fderiv_comp (0 : Euc 2) hg_diff
      ((hh_cd.contDiffAt (ph.open_target.mem_nhds h0_tgt)).differentiableAt (by simp))
    have h2 : fderiv ℝ (proj23 ∘ F) 0 = proj23.comp (fderiv ℝ F 0) :=
      (proj23.hasFDerivAt.comp 0
        ((hF_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf))).differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ ((proj23 ∘ F) ∘ h) 0 = 0
    rw [h1, hh0, h2]
    ext z; simp [hF_fd0]
  -- Pick `r_fl > 0` small enough so `closedBall 0 r_fl ⊆ ph.target`, `‖f (h u) - c‖ ≤ r_max / 2`, and `‖g_raw u‖ ≤ (1/4) * ‖u‖ ≤ r_fl / 4`!
  obtain ⟨r_t, hrt_pos, hrt_sub⟩ := Metric.isOpen_iff.mp ph.open_target 0 h0_tgt
  have hfh_cont : ContinuousAt (fun u => f (h u)) 0 :=
    ((hf_cd.continuousOn.continuousAt (by rw [hh0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf)))).comp
      (hh_cd.continuousOn.continuousAt (ph.open_target.mem_nhds h0_tgt))
  obtain ⟨r_fh, hrfh_pos, hrfh_sub⟩ := Metric.continuousAt_iff.mp hfh_cont (r_max / 2) (by positivity)
  have hg_o : ∀ᶠ u in 𝓝 (0 : Euc 2), ‖g_raw u‖ ≤ (1 / 4 : ℝ) * ‖u‖ := by
    have hfd := ((hg_cd.contDiffAt (ph.open_target.mem_nhds h0_tgt)).differentiableAt (by simp)).hasFDerivAt
    rw [hg_fd0] at hfd
    have hlo := hfd.isLittleO.bound (show (0 : ℝ) < 1 / 4 by norm_num)
    filter_upwards [hlo] with u hu
    simpa [hg0] using hu
  obtain ⟨r_g, hrg_pos, hrg_sub⟩ := Metric.eventually_nhds_iff.mp hg_o
  let r_fl : ℝ := min (r_max / 2) (min (r_t / 2) (min (r_fh / 2) (r_g / 2)))
  have hrfl_pos : 0 < r_fl := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hrfl_le_rmax : r_fl ≤ r_max / 2 := min_le_left _ _
  have hrfl_lt_rt : r_fl < r_t := by
    have : r_fl ≤ r_t / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hrfl_lt_rfh : r_fl < r_fh := by
    have : r_fl ≤ r_fh / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hrfl_lt_rg : r_fl < r_g := by
    have : r_fl ≤ r_g / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  -- Multiply `g_raw` by a smooth bump `χ_g` supported inside `ball 0 r_fl` (`= 1` on `‖u‖ ≤ r_fl / 2`)!
  let χ_g : Euc 2 → ℝ := fun u =>
    1 - Real.smoothTransition ((‖u‖ ^ 2 - (r_fl / 2) ^ 2) / ((3 * r_fl / 4) ^ 2 - (r_fl / 2) ^ 2))
  have hdenom_pos : 0 < (3 * r_fl / 4) ^ 2 - (r_fl / 2) ^ 2 := by nlinarith
  have hχg_cd : ContDiff ℝ ∞ χ_g :=
    contDiff_const.sub ((Real.smoothTransition.contDiff.comp
      (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)))
  let g_glob : Euc 2 → Euc 2 := fun u => if ‖u‖ < r_fl then χ_g u • g_raw u else 0
  have hg_glob_cd : ContDiff ℝ ∞ g_glob := by
    rw [contDiff_iff_contDiffAt]; intro u
    by_cases hu : ‖u‖ < 7 * r_fl / 8
    · have hev : g_glob =ᶠ[𝓝 u] fun y => χ_g y • g_raw y := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (show u ∈ Metric.ball 0 r_fl by simpa using lt_of_lt_of_le hu (by linarith))] with y hy
        dsimp only [g_glob]; rw [ite_eq_left (by simpa using hy)]
      have hu_tgt : u ∈ ph.target := hrt_sub (by simpa using lt_trans (lt_of_lt_of_le hu (by linarith)) hrfl_lt_rt)
      exact (hχg_cd.contDiffAt.smul (hg_cd.contDiffAt (ph.open_target.mem_nhds hu_tgt))).congr_of_eventuallyEq hev
    · push Not at hu
      have hev : g_glob =ᶠ[𝓝 u] fun _ => (0 : Euc 2) := by
        filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds (show 3 * r_fl / 4 < ‖u‖ by linarith)] with y hy
        dsimp only [g_glob]; split_ifs with hlt
        · have hge1 : 1 ≤ (‖y‖ ^ 2 - (r_fl / 2) ^ 2) / ((3 * r_fl / 4) ^ 2 - (r_fl / 2) ^ 2) :=
            (one_le_div hdenom_pos).mpr (by nlinarith [norm_nonneg y])
          have hχ0 : χ_g y = 0 := by dsimp only [χ_g]; rw [Real.smoothTransition.one_of_one_le hge1, sub_self]
          rw [hχ0, zero_smul]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hg_glob_eq : ∀ u : Euc 2, ‖u‖ ≤ r_fl / 2 → g_glob u = g_raw u := fun u hu => by
    have hle0 : (‖u‖ ^ 2 - (r_fl / 2) ^ 2) / ((3 * r_fl / 4) ^ 2 - (r_fl / 2) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg u]) hdenom_pos.le
    dsimp only [g_glob]; rw [ite_eq_left (by linarith)]
    have hχ1 : χ_g u = 1 := by dsimp only [χ_g]; rw [Real.smoothTransition.zero_of_nonpos hle0, sub_zero]
    rw [hχ1, one_smul]
  have hg_glob_bd : ∀ u : Euc 2, ‖u‖ ≤ r_fl / 2 → |g_glob u 0| ≤ r_fl / 4 ∧ |g_glob u 1| ≤ r_fl / 4 := fun u hu => by
    rw [hg_glob_eq u hu]
    have hbd : ‖g_raw u‖ ≤ (1 / 4 : ℝ) * ‖u‖ := hrg_sub (by simpa using (lt_of_le_of_lt (by linarith) hrfl_lt_rg))
    have h0 : |g_raw u 0| ≤ ‖g_raw u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g_raw u) 0
    have h1 : |g_raw u 1| ≤ ‖g_raw u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g_raw u) 1
    constructor <;> nlinarith
  -- Apply `exists_graphFlattenIsotopy4D` at `0` with radius `r_fl`, then translate by `+ c`!
  obtain ⟨Φ_fl0, hfl0_out, hfl0_in, _⟩ :=
    exists_graphFlattenIsotopy4D (U := Metric.ball (0 : Euc4) r_max) hrfl_pos
      (fun x hx => by
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        rw [Metric.mem_ball, dist_zero_right]; linarith)
      g_glob hg_glob_cd hg_glob_bd
  let Φ_fl : SmoothAmbientIsotopy4D U := Φ_fl0.translate c (by
    rintro _ ⟨x, hx, rfl⟩
    apply hball
    change dist (x + c) c ≤ r_max
    rw [dist_eq_norm, add_sub_cancel_right]
    exact (mem_ball_zero_iff.mp hx).le)
  let Φ : SmoothAmbientIsotopy4D U := Φ_rot.comp Φ_fl
  let r₀ : ℝ := r_fl / 4
  have hr₀_pos : 0 < r₀ := by positivity
  refine ⟨Φ, r₀, h, hr₀_pos, by dsimp only [r₀]; linarith, ?_, ?_, hh0, ?_, ?_, ?_⟩
  · intro t x hx
    have hx_fl : ∀ s, Φ_fl.toAmbient.homeo s x = x := fun s => by
      change Φ_fl0.toAmbient.homeo s (x - c) + c = x
      rw [hfl0_out s (x - c) (by linarith), sub_add_cancel]
    change (Φ_rot.comp Φ_fl).toAmbient.homeo t x = x
    rw [SmoothAmbientIsotopy4D.comp_apply]; split_ifs
    · exact hrot_out _ x hx.le
    · rw [hrot_out 1 x hx.le]; exact hx_fl _
  · exact hh_cd.mono fun u hu => hrt_sub (by
      rw [Metric.mem_ball, dist_zero_right] at hu ⊢; dsimp only [r₀] at hu; linarith)
  · intro u hu
    have hu_tgt : u ∈ ph.target := hrt_sub (by
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      rw [Metric.mem_ball, dist_zero_right]; dsimp only [r₀] at hu; linarith)
    have hw : h u ∈ V_src := by rw [← hph_src]; exact ph.map_target hu_tgt
    exact hw.2.1
  · intro u hu
    have hu_tgt : u ∈ ph.target := hrt_sub (by
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      rw [Metric.mem_ball, dist_zero_right]; dsimp only [r₀] at hu; linarith)
    exact hh_bij u hu_tgt
  · intro u hu
    have hu_le : ‖u‖ ≤ r_fl / 4 := by simpa [r₀] using hu
    have hu_tgt : u ∈ ph.target := hrt_sub (by
      rw [Metric.mem_ball, dist_zero_right]; linarith)
    have hfh_dist : ‖f (h u) - c‖ ≤ r_max / 2 := by
      have h1 : dist (f (h u)) (f (h 0)) < r_max / 2 :=
        hrfh_sub (by rw [dist_zero_right]; linarith)
      rw [hh0, hf0, dist_eq_norm] at h1; exact h1.le
    have hrot_u : Φ_rot.toAmbient.homeo 1 (f (h u)) = c + F (h u) := hrot_in (f (h u)) hfh_dist
    have hF_eq : F (h u) = WithLp.toLp 2 ![u 0, u 1, g_glob u 0, g_glob u 1] := by
      rw [hg_glob_eq u (by linarith)]
      have hπhu : π (h u) = u := ph.right_inv hu_tgt
      ext i; fin_cases i
      · exact congrArg (fun z : Euc 2 => z 0) hπhu
      · exact congrArg (fun z : Euc 2 => z 1) hπhu
      · rfl
      · rfl
    rw [SmoothAmbientIsotopy4D.comp_apply_one, hrot_u]
    change Φ_fl0.toAmbient.homeo 1 (c + F (h u) - c) + c = c + WithLp.toLp 2 ![u 0, u 1, 0, 0]
    rw [add_sub_cancel_left, hF_eq, hfl0_in u hu_le, add_comm]

set_option maxHeartbeats 800000 in
/-- **`x₂`-Lower-Bound-Preserving Local `C^∞` 2-Surface Straightening (`exists_local_surface_straighten_fix_x2_4d`)**:
When `f : Euc 2 → Euc4` achieves a local minimum in coordinate `2` at `0` (`∀ z ∈ ball 0 r_f, c 2 ≤ f z 2`
and `∀ z, (fderiv ℝ f 0 z) 2 = 0`), straightens `f` at `c` onto `c + (u₀, u₁, 0, 0)` while GUARANTEED
to satisfy `c 2 ≤ (Φ.homeo 1 (f z)) 2` for EVERY `z ∈ ball 0 r_f` (and `Φ` fixes `x 2` outside `closedBall c r_max`)! -/
theorem exists_local_surface_straighten_fix_x2_4d {U : Set Euc4} (c : Euc4) {r_max : ℝ} (hrmax : 0 < r_max)
    (hball : Metric.closedBall c r_max ⊆ U)
    {r_f : ℝ} (hrf : 0 < r_f) (f : Euc 2 → Euc4)
    (hf_cd : ContDiffOn ℝ ∞ f (Metric.ball 0 r_f)) (hf0 : f 0 = c)
    (hf_inj : Function.Injective (fderiv ℝ f 0))
    (hf_min : ∀ z ∈ Metric.ball (0 : Euc 2) r_f, c 2 ≤ f z 2)
    (hf_horz : ∀ z : Euc 2, (fderiv ℝ f 0 z) 2 = 0)
    (hf_closed : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ Metric.ball (0 : Euc 2) r_f, ‖f z - c‖ < δ → ‖z‖ < ε) :
    ∃ (Φ : SmoothAmbientIsotopy4D U) (r_fl r₀ : ℝ) (h : Euc 2 → Euc 2),
      0 < r₀ ∧ r₀ < r_fl ∧ r_fl ≤ r_max / 2 ∧
      (∀ t (x : Euc4), r_max < ‖x - c‖ → Φ.toAmbient.homeo t x = x) ∧
      ContDiffOn ℝ ∞ h (Metric.ball 0 (2 * r₀)) ∧
      h 0 = 0 ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) r₀, h u ∈ Metric.ball (0 : Euc 2) r_f) ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) r₀, Function.Bijective (fderiv ℝ h u)) ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) r₀,
        Φ.toAmbient.homeo 1 (f (h u)) = c + WithLp.toLp 2 ![u 0, u 1, 0, 0]) ∧
      (∀ x : Euc4, c 2 ≤ x 2 →
        (‖x - c‖ ≤ r_fl → ∃ z ∈ Metric.ball (0 : Euc 2) r_f, f z = x) →
        c 2 ≤ (Φ.toAmbient.homeo 1 x) 2) := by
  let L : Euc 2 →L[ℝ] Euc4 := fderiv ℝ f 0
  let e0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : Euc 2 := EuclideanSpace.single (1 : Fin 2) 1
  let v0 : Euc4 := L e0
  let v1 : Euc4 := L e1
  have hv0_ne : v0 ≠ 0 := fun h0 => by
    have := hf_inj (h0.trans (map_zero L).symm)
    have h1 : e0 0 = (0 : Euc 2) 0 := congrArg (fun z : Euc 2 => z 0) this
    simp [e0, EuclideanSpace.single] at h1
  have hv0_pos : 0 < ‖v0‖ := norm_pos_iff.mpr hv0_ne
  let w0 : Euc4 := ‖v0‖⁻¹ • v0
  have hw0 : ‖w0‖ = 1 := by
    dsimp only [w0]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv0_pos, inv_mul_cancel₀ hv0_pos.ne']
  have hw02 : w0 2 = 0 := by change ((‖v0‖⁻¹ : ℝ) • L e0) 2 = 0; rw [PiLp.smul_apply, hf_horz e0, smul_zero]
  let α : ℝ := ⟪v1, w0⟫_ℝ
  let v1' : Euc4 := v1 - α • w0
  have hv1'_ne : v1' ≠ 0 := fun h0 => by
    have hv1_eq : v1 = (α * ‖v0‖⁻¹) • v0 := by
      have h1 : v1 = α • w0 := sub_eq_zero.mp h0
      rw [h1]; dsimp only [w0]; rw [smul_smul]
    have hL : L e1 = L ((α * ‖v0‖⁻¹) • e0) := by rw [map_smul]; exact hv1_eq
    have heq := hf_inj hL
    have h1 : e1 1 = ((α * ‖v0‖⁻¹) • e0) 1 := congrArg (fun z : Euc 2 => z 1) heq
    simp [e0, e1, EuclideanSpace.single] at h1
  have hv1'_pos : 0 < ‖v1'‖ := norm_pos_iff.mpr hv1'_ne
  let w1 : Euc4 := ‖v1'‖⁻¹ • v1'
  have hw1 : ‖w1‖ = 1 := by
    dsimp only [w1]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv1'_pos, inv_mul_cancel₀ hv1'_pos.ne']
  have hw12 : w1 2 = 0 := by change ((‖v1'‖⁻¹ : ℝ) • (L e1 - α • w0)) 2 = 0; rw [PiLp.smul_apply, PiLp.sub_apply, hf_horz e1, PiLp.smul_apply, hw02, smul_zero, sub_zero, smul_zero]
  have horth : ⟪w0, w1⟫_ℝ = 0 := by
    dsimp only [w1, v1']
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hw0, one_pow, mul_one,
      real_inner_comm, sub_self, mul_zero]
  obtain ⟨Φ_rot, Q, hrot_out, hrot_x2, hrot_norm, hrot_in, hQ_x2, hQw0, hQw1⟩ :=
    exists_SO3_align_e0e1_fix_x2 c hrmax hball w0 w1 hw0 hw1 horth hw02 hw12
  let F : Euc 2 → Euc4 := fun z => Q (f z - c)
  let proj01 : Euc4 →L[ℝ] Euc 2 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        EuclideanSpace.proj (𝕜 := ℝ) (if i = 0 then (0 : Fin 4) else (1 : Fin 4)))
  let π : Euc 2 → Euc 2 := fun z => proj01 (F z)
  have hF_cd : ContDiffOn ℝ ∞ F (Metric.ball 0 r_f) :=
    Q.toContinuousLinearEquiv.contDiff.comp_contDiffOn (hf_cd.sub contDiffOn_const)
  have hπ_cd : ContDiffOn ℝ ∞ π (Metric.ball 0 r_f) := proj01.contDiff.comp_contDiffOn hF_cd
  have hπ_at0 : ContDiffAt ℝ ∞ π 0 := hπ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf))
  have hπ0 : π 0 = 0 := by simp [π, F, hf0]
  have hπ_fd0 : fderiv ℝ π 0 = proj01.comp (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp L) := by
    have hfd_f : HasFDerivAt f L 0 :=
      ((hf_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf))).differentiableAt (by simp)).hasFDerivAt
    have hfd_F : HasFDerivAt F (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp L) 0 :=
      Q.toContinuousLinearEquiv.hasFDerivAt.comp 0 (hfd_f.sub_const c)
    exact (proj01.hasFDerivAt.comp 0 hfd_F).fderiv
  have hπ_bij : Function.Bijective (fderiv ℝ π 0) := by
    have hinj : Function.Injective (fderiv ℝ π 0) := by
      intro a b hEq
      have hdiff : fderiv ℝ π 0 (a - b) = 0 := by rw [map_sub, hEq, sub_self]
      set d := a - b
      have hd_dec : d = d 0 • e0 + d 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1, PiLp.add_apply, PiLp.smul_apply]
      have hQv0 : Q v0 = ‖v0‖ • EuclideanSpace.single (0 : Fin 4) 1 := by
        have hv0_w : v0 = ‖v0‖ • w0 := by dsimp only [w0]; rw [smul_smul, mul_inv_cancel₀ hv0_pos.ne', one_smul]
        conv_lhs => rw [hv0_w]
        rw [map_smul, hQw0]
      have hQv1 : Q v1 = α • EuclideanSpace.single (0 : Fin 4) 1 + ‖v1'‖ • EuclideanSpace.single (1 : Fin 4) 1 := by
        have hv1_w : v1 = α • w0 + ‖v1'‖ • w1 := by
          have he : ‖v1'‖ • w1 = v1' := by
            change (‖v1'‖ : ℝ) • (‖v1'‖⁻¹ • v1') = v1'
            rw [smul_smul, mul_inv_cancel₀ hv1'_pos.ne', one_smul]
          rw [he]
          change v1 = α • w0 + (v1 - α • w0)
          abel
        calc
          Q v1 = Q (α • w0 + ‖v1'‖ • w1) := congrArg Q hv1_w
          _ = _ := by simp only [map_add, map_smul, hQw0, hQw1]
      have hLd : Q (L d) = (d 0 * ‖v0‖ + d 1 * α) • EuclideanSpace.single (0 : Fin 4) 1 +
          (d 1 * ‖v1'‖) • EuclideanSpace.single (1 : Fin 4) 1 := by
        conv_lhs => rw [hd_dec]
        rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
        change d 0 • Q v0 + d 1 • Q v1 = _
        rw [hQv0, hQv1, smul_add, smul_smul, smul_smul, smul_smul, ← add_assoc, ← add_smul]
      have h0 : (Q (L d)) 0 = 0 := by
        have := congrArg (fun z : Euc 2 => z 0) hdiff; rw [hπ_fd0] at this; simpa [proj01] using this
      have h1 : (Q (L d)) 1 = 0 := by
        have := congrArg (fun z : Euc 2 => z 1) hdiff; rw [hπ_fd0] at this; simpa [proj01] using this
      rw [hLd] at h0 h1
      simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul,
        ↓reduceIte, mul_one, show (0 : Fin 4) ≠ 1 by decide, show (1 : Fin 4) ≠ 0 by decide,
        mul_zero, add_zero, zero_add] at h0 h1
      have hd1 : d 1 = 0 := (mul_eq_zero.mp h1).resolve_right hv1'_pos.ne'
      rw [hd1, zero_mul, add_zero] at h0
      have hd0 : d 0 = 0 := (mul_eq_zero.mp h0).resolve_right hv0_pos.ne'
      exact sub_eq_zero.mp (by ext i; fin_cases i <;> [exact hd0; exact hd1])
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let Lπ : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective (fderiv ℝ π 0).toLinearMap hπ_bij).toContinuousLinearEquiv
  have hfd_π0 : HasFDerivAt π (Lπ : Euc 2 →L[ℝ] Euc 2) 0 := by
    have hEq : (Lπ : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ π 0 := ContinuousLinearMap.ext fun _ => rfl
    rw [hEq]; exact (hπ_at0.differentiableAt (by simp)).hasFDerivAt
  let ph₀ := hπ_at0.toOpenPartialHomeomorph π hfd_π0 (by simp)
  have h0_src : (0 : Euc 2) ∈ ph₀.source := hπ_at0.mem_toOpenPartialHomeomorph_source hfd_π0 (by simp)
  have hπ_df_cont : ContinuousOn (fderiv ℝ π) (Metric.ball 0 r_f) :=
    (hπ_cd.fderiv_of_isOpen Metric.isOpen_ball (m := 0) (by simp)).continuousOn
  let U_reg : Set (Euc 2) := {z ∈ Metric.ball 0 r_f | Function.Bijective (fderiv ℝ π z)}
  have hUreg_open : IsOpen U_reg := isOpen_bijective_clm_on Metric.isOpen_ball hπ_df_cont
  let V_src : Set (Euc 2) := ph₀.source ∩ U_reg
  have hVsrc_open : IsOpen V_src := ph₀.open_source.inter hUreg_open
  have h0_Vsrc : (0 : Euc 2) ∈ V_src := ⟨h0_src, Metric.mem_ball_self hrf, hπ_bij⟩
  let ph := ph₀.restrOpen V_src hVsrc_open
  have hph_src : ph.source = V_src := Set.inter_eq_right.mpr Set.inter_subset_left
  have h0_tgt : (0 : Euc 2) ∈ ph.target := by
    have : ph 0 = 0 := hπ0; rw [← this]; exact ph.map_source (by rw [hph_src]; exact h0_Vsrc)
  let h : Euc 2 → Euc 2 := ph.symm
  have hh0 : h 0 = 0 := by
    have : ph 0 = 0 := hπ0; change ph.symm 0 = 0
    calc
      ph.symm 0 = ph.symm (ph 0) := congrArg ph.symm this.symm
      _ = 0 := ph.left_inv (by rw [hph_src]; exact h0_Vsrc)
  have hh_cd : ContDiffOn ℝ ∞ h ph.target := fun u hu => by
    have hw : h u ∈ V_src := by rw [← hph_src]; exact ph.map_target hu
    have hw_cd : ContDiffAt ℝ ∞ ph (h u) := hπ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hw.2.1)
    let Lw : Euc 2 ≃L[ℝ] Euc 2 :=
      (LinearEquiv.ofBijective (fderiv ℝ π (h u)).toLinearMap hw.2.2).toContinuousLinearEquiv
    have hLw_fd : HasFDerivAt ph (Lw : Euc 2 →L[ℝ] Euc 2) (h u) := by
      have hEq : (Lw : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ π (h u) := ContinuousLinearMap.ext fun _ => rfl
      rw [hEq]; exact (hw_cd.differentiableAt (by simp)).hasFDerivAt
    exact (ph.contDiffAt_symm hu hLw_fd hw_cd).contDiffWithinAt
  have hh_bij : ∀ u ∈ ph.target, Function.Bijective (fderiv ℝ h u) := fun u hu => by
    have hw : h u ∈ V_src := by rw [← hph_src]; exact ph.map_target hu
    have hleft : (π ∘ h) =ᶠ[𝓝 u] id := by
      filter_upwards [ph.open_target.mem_nhds hu] with y hy; exact ph.right_inv hy
    have hcomp := fderiv_comp u
      ((hπ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hw.2.1)).differentiableAt (by simp))
      ((hh_cd.contDiffAt (ph.open_target.mem_nhds hu)).differentiableAt (by simp))
    have hid : fderiv ℝ (π ∘ h) u = ContinuousLinearMap.id ℝ (Euc 2) := by
      rw [hleft.fderiv_eq, (hasFDerivAt_id u).fderiv]
    have hinj : Function.Injective (fderiv ℝ h u) := fun a b hEq => by
      have h1 := congrArg (fderiv ℝ π (h u)) hEq
      change ((fderiv ℝ π (h u)).comp (fderiv ℝ h u)) a = ((fderiv ℝ π (h u)).comp (fderiv ℝ h u)) b at h1
      rw [← hcomp, hid] at h1; exact h1
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let proj23 : Euc4 →L[ℝ] Euc 2 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        EuclideanSpace.proj (𝕜 := ℝ) (if i = 0 then (2 : Fin 4) else (3 : Fin 4)))
  let g_raw : Euc 2 → Euc 2 := fun u => proj23 (F (h u))
  have hg_cd : ContDiffOn ℝ ∞ g_raw ph.target :=
    proj23.contDiff.comp_contDiffOn (hF_cd.comp hh_cd fun u hu => by
      have hw : h u ∈ V_src := by rw [← hph_src]; exact ph.map_target hu
      exact hw.2.1)
  have hg0 : g_raw 0 = 0 := by change proj23 (Q (f (h 0) - c)) = 0; rw [hh0, hf0, sub_self, map_zero, map_zero]
  have hg_nonneg : ∀ u ∈ ph.target, 0 ≤ g_raw u 0 := fun u hu => by
    have hw : h u ∈ V_src := by rw [← hph_src]; exact ph.map_target hu
    change (Q (f (h u) - c)) 2 ≥ 0
    rw [hQ_x2, PiLp.sub_apply]
    linarith [hf_min (h u) hw.2.1]
  have hF_fd0 : ∀ z : Euc 2, proj23 (fderiv ℝ F 0 z) = 0 := fun z => by
    have hfd_f : HasFDerivAt f L 0 :=
      ((hf_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf))).differentiableAt (by simp)).hasFDerivAt
    have hfd_F : HasFDerivAt F (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp L) 0 :=
      Q.toContinuousLinearEquiv.hasFDerivAt.comp 0 (hfd_f.sub_const c)
    rw [hfd_F.fderiv]
    have hz_dec : z = z 0 • e0 + z 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1, PiLp.add_apply, PiLp.smul_apply]
    have hQv0 : Q v0 = ‖v0‖ • EuclideanSpace.single (0 : Fin 4) 1 := by
      have hv0_w : v0 = ‖v0‖ • w0 := by dsimp only [w0]; rw [smul_smul, mul_inv_cancel₀ hv0_pos.ne', one_smul]
      conv_lhs => rw [hv0_w]
      rw [map_smul, hQw0]
    have hQv1 : Q v1 = α • EuclideanSpace.single (0 : Fin 4) 1 + ‖v1'‖ • EuclideanSpace.single (1 : Fin 4) 1 := by
      have hv1_w : v1 = α • w0 + ‖v1'‖ • w1 := by
        have he : ‖v1'‖ • w1 = v1' := by
          change (‖v1'‖ : ℝ) • (‖v1'‖⁻¹ • v1') = v1'
          rw [smul_smul, mul_inv_cancel₀ hv1'_pos.ne', one_smul]
        rw [he]
        change v1 = α • w0 + (v1 - α • w0)
        abel
      calc
        Q v1 = Q (α • w0 + ‖v1'‖ • w1) := congrArg Q hv1_w
        _ = _ := by simp only [map_add, map_smul, hQw0, hQw1]
    have hLz : Q (L z) = (z 0 * ‖v0‖ + z 1 * α) • EuclideanSpace.single (0 : Fin 4) 1 +
        (z 1 * ‖v1'‖) • EuclideanSpace.single (1 : Fin 4) 1 := by
      conv_lhs => rw [hz_dec]
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
      change z 0 • Q v0 + z 1 • Q v1 = _
      rw [hQv0, hQv1, smul_add, smul_smul, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    change proj23 (Q (L z)) = 0; rw [hLz]
    ext i; fin_cases i <;> simp [proj23, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]
  have hg_fd0 : fderiv ℝ g_raw 0 = 0 := by
    have hg_diff : DifferentiableAt ℝ (proj23 ∘ F) (h 0) := by
      rw [hh0]
      exact ((proj23.contDiff.comp_contDiffOn hF_cd).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf))).differentiableAt (by simp)
    have h1 := fderiv_comp (0 : Euc 2) hg_diff
      ((hh_cd.contDiffAt (ph.open_target.mem_nhds h0_tgt)).differentiableAt (by simp))
    have h2 : fderiv ℝ (proj23 ∘ F) 0 = proj23.comp (fderiv ℝ F 0) :=
      (proj23.hasFDerivAt.comp 0
        ((hF_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf))).differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ ((proj23 ∘ F) ∘ h) 0 = 0; rw [h1, hh0, h2]; ext z; simp [hF_fd0]
  -- Also ensure `f (z)` near `c` lands inside `V_src` so `z = h (π z)` when `‖f z - c‖ ≤ r_fl`!
  obtain ⟨r_t, hrt_pos, hrt_sub⟩ := Metric.isOpen_iff.mp ph.open_target 0 h0_tgt
  have hfh_cont : ContinuousAt (fun u => f (h u)) 0 :=
    ((hf_cd.continuousOn.continuousAt (by rw [hh0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf)))).comp
      (hh_cd.continuousOn.continuousAt (ph.open_target.mem_nhds h0_tgt))
  obtain ⟨r_fh, hrfh_pos, hrfh_sub⟩ := Metric.continuousAt_iff.mp hfh_cont (r_max / 2) (by positivity)
  have hg_o : ∀ᶠ u in 𝓝 (0 : Euc 2), ‖g_raw u‖ ≤ (1 / 4 : ℝ) * ‖u‖ := by
    have hfd := ((hg_cd.contDiffAt (ph.open_target.mem_nhds h0_tgt)).differentiableAt (by simp)).hasFDerivAt
    rw [hg_fd0] at hfd
    filter_upwards [hfd.isLittleO.bound (show (0 : ℝ) < 1 / 4 by norm_num)] with u hu; simpa [hg0] using hu
  obtain ⟨r_g, hrg_pos, hrg_sub⟩ := Metric.eventually_nhds_iff.mp hg_o
  -- Also ensure `∀ z ∈ ball 0 r_f, ‖f z - c‖ ≤ r_fl → z ∈ V_src` (ONLY if we shrink `r_f` or pass `r_f` already small)!
  -- Even cleaner: we only need `g_glob u 0 ≤ x 2` when `x = c + Q(f z - c)`, and `g_glob u 0 = χ_g u * g_raw u 0`!
  -- Wait: if `f` is injective on `ball 0 r_f` or `z ∈ V_src`? Actually `Q (f z - c)` has `x 2 = (f z - c) 2`, and `g_raw (π z) 0 = (f (h (π z)) - c) 2`!
  -- To guarantee `h (π z) = z`, we just pick `r_fl` so small that ONLY `z ∈ V_src` can satisfy `‖f z - c‖ ≤ r_fl`?
  -- Wait: if `f` could re-enter `ball c r_fl` from `ball 0 r_f \ V_src`, pass `hV_sub : ∀ z ∈ ball 0 r_f, ‖f z - c‖ ≤ r_max → z ∈ ...`?
  -- NO! `f` is a local embedding (`fderiv ℝ f 0` injective), so shrink `r_f'` inside the caller (`A_4 ∩ closedBall c r_st ⊆ f '' ball 0 r_f'`),
  -- OR even simpler: in `exists_local_surface_straighten_fix_x2_4d`, return `r_f_small`? YES! Return `r_fl` AND only require `z ∈ Metric.ball 0 r_v` where `Metric.ball 0 r_v ⊆ V_src`!
  obtain ⟨r_v, hrv_pos, hrv_sub⟩ := Metric.isOpen_iff.mp hVsrc_open 0 h0_Vsrc
  obtain ⟨δ_v, hδv_pos, hδv_spec⟩ := hf_closed r_v hrv_pos
  let r_fl : ℝ := min (r_max / 2) (min (r_t / 2) (min (r_fh / 2) (min (r_g / 2) (δ_v / 2))))
  have hrfl_pos : 0 < r_fl :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hrfl_le_rmax : r_fl ≤ r_max / 2 := min_le_left _ _
  have hrfl_lt_rt : r_fl < r_t := by have : r_fl ≤ r_t / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hrfl_lt_rfh : r_fl < r_fh := by
    have : r_fl ≤ r_fh / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hrfl_lt_rg : r_fl < r_g := by
    have : r_fl ≤ r_g / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))); linarith
  have hrfl_lt_δv : r_fl < δ_v := by
    have : r_fl ≤ δ_v / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))); linarith
  let χ_g : Euc 2 → ℝ := fun u =>
    1 - Real.smoothTransition ((‖u‖ ^ 2 - (r_fl / 2) ^ 2) / ((3 * r_fl / 4) ^ 2 - (r_fl / 2) ^ 2))
  have hdenom_pos : 0 < (3 * r_fl / 4) ^ 2 - (r_fl / 2) ^ 2 := by nlinarith
  have hχg_cd : ContDiff ℝ ∞ χ_g :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _))
  let g_glob : Euc 2 → Euc 2 := fun u => if ‖u‖ < r_fl then χ_g u • g_raw u else 0
  have hg_glob_cd : ContDiff ℝ ∞ g_glob := by
    rw [contDiff_iff_contDiffAt]; intro u
    by_cases hu : ‖u‖ < 7 * r_fl / 8
    · have hev : g_glob =ᶠ[𝓝 u] fun y => χ_g y • g_raw y := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (show u ∈ Metric.ball 0 r_fl by simpa using lt_of_lt_of_le hu (by linarith))] with y hy
        dsimp only [g_glob]; rw [ite_eq_left (by simpa using hy)]
      have hu_tgt : u ∈ ph.target := hrt_sub (by simpa using lt_trans (lt_of_lt_of_le hu (by linarith)) hrfl_lt_rt)
      exact (hχg_cd.contDiffAt.smul (hg_cd.contDiffAt (ph.open_target.mem_nhds hu_tgt))).congr_of_eventuallyEq hev
    · push Not at hu
      have hev : g_glob =ᶠ[𝓝 u] fun _ => (0 : Euc 2) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show 3 * r_fl / 4 < ‖u‖ by linarith)] with y hy
        dsimp only [g_glob]; split_ifs with hlt
        · have hge1 : 1 ≤ (‖y‖ ^ 2 - (r_fl / 2) ^ 2) / ((3 * r_fl / 4) ^ 2 - (r_fl / 2) ^ 2) :=
            (one_le_div hdenom_pos).mpr (by nlinarith [norm_nonneg y])
          have hχ0 : χ_g y = 0 := by dsimp only [χ_g]; rw [Real.smoothTransition.one_of_one_le hge1, sub_self]
          rw [hχ0, zero_smul]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hg_glob_eq : ∀ u : Euc 2, ‖u‖ ≤ r_fl / 2 → g_glob u = g_raw u := fun u hu => by
    have hle0 : (‖u‖ ^ 2 - (r_fl / 2) ^ 2) / ((3 * r_fl / 4) ^ 2 - (r_fl / 2) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg u]) hdenom_pos.le
    dsimp only [g_glob]; rw [ite_eq_left (by linarith)]
    have hχ1 : χ_g u = 1 := by dsimp only [χ_g]; rw [Real.smoothTransition.zero_of_nonpos hle0, sub_zero]
    rw [hχ1, one_smul]
  have hg_glob_bd : ∀ u : Euc 2, ‖u‖ ≤ r_fl / 2 → |g_glob u 0| ≤ r_fl / 4 ∧ |g_glob u 1| ≤ r_fl / 4 := fun u hu => by
    rw [hg_glob_eq u hu]
    have hbd : ‖g_raw u‖ ≤ (1 / 4 : ℝ) * ‖u‖ := hrg_sub (by simpa using (lt_of_le_of_lt (by linarith) hrfl_lt_rg))
    have h0 : |g_raw u 0| ≤ ‖g_raw u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g_raw u) 0
    have h1 : |g_raw u 1| ≤ ‖g_raw u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g_raw u) 1
    constructor <;> nlinarith
  obtain ⟨Φ_fl0, hfl0_out, hfl0_in, hfl0_x2⟩ :=
    exists_graphFlattenIsotopy4D (U := Metric.ball (0 : Euc4) r_max) hrfl_pos
      (fun x hx => by
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        rw [Metric.mem_ball, dist_zero_right]; linarith)
      g_glob hg_glob_cd hg_glob_bd
  let Φ_fl : SmoothAmbientIsotopy4D U := Φ_fl0.translate c (by
    rintro _ ⟨x, hx, rfl⟩
    apply hball
    change dist (x + c) c ≤ r_max
    rw [dist_eq_norm, add_sub_cancel_right]
    exact (mem_ball_zero_iff.mp hx).le)
  let Φ : SmoothAmbientIsotopy4D U := Φ_rot.comp Φ_fl
  let r₀ : ℝ := r_fl / 4
  have hr₀_pos : 0 < r₀ := by positivity
  refine ⟨Φ, r_fl, r₀, h, hr₀_pos, by dsimp only [r₀]; linarith, hrfl_le_rmax, ?_, ?_, hh0, ?_, ?_, ?_, ?_⟩
  · intro t x hx
    have hx_fl : ∀ s, Φ_fl.toAmbient.homeo s x = x := fun s => by
      change Φ_fl0.toAmbient.homeo s (x - c) + c = x
      rw [hfl0_out s (x - c) (by linarith), sub_add_cancel]
    change (Φ_rot.comp Φ_fl).toAmbient.homeo t x = x
    rw [SmoothAmbientIsotopy4D.comp_apply]; split_ifs
    · exact hrot_out _ x hx.le
    · rw [hrot_out 1 x hx.le]; exact hx_fl _
  · exact hh_cd.mono fun u hu => hrt_sub (by
      rw [Metric.mem_ball, dist_zero_right] at hu ⊢; dsimp only [r₀] at hu; linarith)
  · intro u hu
    have hu_tgt : u ∈ ph.target := hrt_sub (by
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      rw [Metric.mem_ball, dist_zero_right]; dsimp only [r₀] at hu; linarith)
    have hw : h u ∈ V_src := by rw [← hph_src]; exact ph.map_target hu_tgt
    exact hw.2.1
  · intro u hu
    have hu_tgt : u ∈ ph.target := hrt_sub (by
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      rw [Metric.mem_ball, dist_zero_right]; dsimp only [r₀] at hu; linarith)
    exact hh_bij u hu_tgt
  · intro u hu
    have hu_le : ‖u‖ ≤ r_fl / 4 := by simpa [r₀] using hu
    have hu_tgt : u ∈ ph.target := hrt_sub (by rw [Metric.mem_ball, dist_zero_right]; linarith)
    have hfh_dist : ‖f (h u) - c‖ ≤ r_max / 2 := by
      have h1 : dist (f (h u)) (f (h 0)) < r_max / 2 := hrfh_sub (by rw [dist_zero_right]; linarith)
      rw [hh0, hf0, dist_eq_norm] at h1; exact h1.le
    have hrot_u : Φ_rot.toAmbient.homeo 1 (f (h u)) = c + F (h u) := hrot_in (f (h u)) hfh_dist
    have hF_eq : F (h u) = WithLp.toLp 2 ![u 0, u 1, g_glob u 0, g_glob u 1] := by
      rw [hg_glob_eq u (by linarith)]
      have hπhu : π (h u) = u := ph.right_inv hu_tgt
      ext i; fin_cases i
      · exact congrArg (fun z : Euc 2 => z 0) hπhu
      · exact congrArg (fun z : Euc 2 => z 1) hπhu
      · rfl
      · rfl
    rw [SmoothAmbientIsotopy4D.comp_apply_one, hrot_u]
    change Φ_fl0.toAmbient.homeo 1 (c + F (h u) - c) + c = c + WithLp.toLp 2 ![u 0, u 1, 0, 0]
    rw [add_sub_cancel_left, hF_eq, hfl0_in u hu_le, add_comm]
  · intro x hx_ge hx_img
    rw [SmoothAmbientIsotopy4D.comp_apply_one]
    by_cases hx_far : r_fl < ‖x - c‖
    · have hrot_far : r_fl < ‖Φ_rot.toAmbient.homeo 1 x - c‖ := by rw [hrot_norm]; exact hx_far
      have hfl_fix : Φ_fl.toAmbient.homeo 1 (Φ_rot.toAmbient.homeo 1 x) = Φ_rot.toAmbient.homeo 1 x := by
        change Φ_fl0.toAmbient.homeo 1 (Φ_rot.toAmbient.homeo 1 x - c) + c = _
        rw [hfl0_out 1 (Φ_rot.toAmbient.homeo 1 x - c) hrot_far, sub_add_cancel]
      rw [hfl_fix, hrot_x2]; exact hx_ge
    · push Not at hx_far
      obtain ⟨z, hz_ball, hfz⟩ := hx_img hx_far
      have hz_rv : z ∈ Metric.ball (0 : Euc 2) r_v := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hδv_spec z hz_ball (by rw [hfz]; linarith)
      have hz_Vsrc : z ∈ V_src := hrv_sub hz_rv
      have hz_ph : z ∈ ph.source := by rw [hph_src]; exact hz_Vsrc
      have hrot_x : Φ_rot.toAmbient.homeo 1 x = c + F z := by
        rw [hrot_in x (by linarith), ← hfz]
      let y : Euc4 := F z
      let u : Euc 2 := WithLp.toLp 2 ![y 0, y 1]
      have hu_eq : u = π z := by ext i; fin_cases i <;> rfl
      have hu_tgt : u ∈ ph.target := by rw [hu_eq]; exact ph.map_source hz_ph
      have hhu_z : h u = z := by rw [hu_eq]; exact ph.left_inv hz_ph
      have hy2_eq : y 2 = g_raw u 0 := by change (F z) 2 = (F (h u)) 2; rw [hhu_z]
      have hg_raw_nn : 0 ≤ g_raw u 0 := hg_nonneg u hu_tgt
      have hg_glob_nn : 0 ≤ g_glob u 0 := by
        dsimp only [g_glob]; split_ifs
        · simp only [PiLp.smul_apply, smul_eq_mul]
          have hχ_nn : 0 ≤ χ_g u := by
            dsimp only [χ_g]; linarith [Real.smoothTransition.le_one ((‖u‖ ^ 2 - (r_fl / 2) ^ 2) / ((3 * r_fl / 4) ^ 2 - (r_fl / 2) ^ 2))]
          exact mul_nonneg hχ_nn hg_raw_nn
        · simp
      have hg_glob_le : g_glob u 0 ≤ y 2 := by
        rw [hy2_eq]; dsimp only [g_glob]; split_ifs
        · simp only [PiLp.smul_apply, smul_eq_mul]
          have hχ_le : χ_g u ≤ 1 := by
            dsimp only [χ_g]; linarith [Real.smoothTransition.nonneg ((‖u‖ ^ 2 - (r_fl / 2) ^ 2) / ((3 * r_fl / 4) ^ 2 - (r_fl / 2) ^ 2))]
          nlinarith
        · simpa using hg_raw_nn
      have hy_ge : 0 ≤ (Φ_fl0.toAmbient.homeo 1 y) 2 := hfl0_x2 y hg_glob_nn hg_glob_le
      rw [hrot_x]
      change (Φ_fl0.toAmbient.homeo 1 (c + y - c) + c) 2 ≥ c 2
      rw [add_sub_cancel_left, PiLp.add_apply]; linarith

/-- **Constant Sign of Nonvanishing Jacobian Determinant on a Ball in `ℝ²` (`det_const_sign_on_ball_2d`)**: -/
lemma det_const_sign_on_ball_2d {R : ℝ} (hR : 0 < R) {τ : Euc 2 → Euc 2}
    (hτ_cd : ContDiffOn ℝ ∞ τ (Metric.ball 0 R))
    (hτ_det : ∀ u ∈ Metric.ball (0 : Euc 2) R, LinearMap.det (fderiv ℝ τ u).toLinearMap ≠ 0) :
    ∀ u ∈ Metric.ball (0 : Euc 2) R,
      (0 < LinearMap.det (fderiv ℝ τ u).toLinearMap ↔ 0 < LinearMap.det (fderiv ℝ τ 0).toLinearMap) := by
  intro u hu
  let φ : ℝ → ℝ := fun t => LinearMap.det (fderiv ℝ τ (t • u)).toLinearMap
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • u ∈ Metric.ball (0 : Euc 2) R := fun t ht => by
    rw [Metric.mem_ball, dist_zero_right] at hu ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [norm_nonneg u, ht.2]
  have hdf_cont : ContinuousOn (fderiv ℝ τ) (Metric.ball 0 R) :=
    (hτ_cd.fderiv_of_isOpen Metric.isOpen_ball (m := 0) (by simp)).continuousOn
  have hdet_cont : Continuous (fun A : Euc 2 →L[ℝ] Euc 2 => LinearMap.det A.toLinearMap) := by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    have heq : (fun A : Euc 2 →L[ℝ] Euc 2 => LinearMap.det A.toLinearMap) =
        fun A => Matrix.det (LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap) := by
      ext A; exact (LinearMap.det_toMatrix b.toBasis A.toLinearMap).symm
    rw [heq]
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    have hcoeff : (fun A : Euc 2 →L[ℝ] Euc 2 => LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap i j) =
        fun A => (A (b j)) i := by
      ext A; simp [LinearMap.toMatrix_apply, b]
    rw [hcoeff]
    exact (PiLp.continuous_apply 2 _ i).comp (ContinuousLinearMap.apply ℝ (Euc 2) (b j)).continuous
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    hdet_cont.comp_continuousOn (hdf_cont.comp (continuous_id.smul continuous_const).continuousOn hseg)
  have hφ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≠ 0 := fun t ht => hτ_det (t • u) (hseg t ht)
  have hφ0 : φ 0 = LinearMap.det (fderiv ℝ τ 0).toLinearMap := by simp [φ]
  have hφ1 : φ 1 = LinearMap.det (fderiv ℝ τ u).toLinearMap := by simp [φ]
  constructor
  · intro h1; by_contra h0
    have h0' : φ 0 < 0 := lt_of_le_of_ne (by rw [hφ0]; exact not_lt.mp h0) (by rw [hφ0]; exact hτ_det 0 (Metric.mem_ball_self hR))
    have hmem : (0 : ℝ) ∈ Set.Icc (φ 0) (φ 1) := ⟨h0'.le, by rw [hφ1]; exact h1.le⟩
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hφ_cont hmem
    exact hφ_ne t ht htz
  · intro h0; by_contra h1
    have h1' : φ 1 < 0 := lt_of_le_of_ne (by rw [hφ1]; exact not_lt.mp h1) (by rw [hφ1]; exact hτ_det u hu)
    have hmem : (0 : ℝ) ∈ Set.Icc (φ 1) (φ 0) := ⟨h1'.le, by rw [hφ0]; exact h0.le⟩
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hφ_cont hmem
    exact hφ_ne t ht htz

/-- Every `u` with `‖u‖ ≤ 7/512` and `capRayMap u 2 ≤ 0` actually lies strictly inside `ball 0 (3/256)`! -/
lemma capRayMap_norm_lt_of_z_le_zero {u : Euc 2}
    (hu : u 0 ^ 2 + u 1 ^ 2 ≤ (7 / 512 : ℝ) ^ 2) (hz : capRayMap u 2 ≤ 0) :
    u 0 ^ 2 + u 1 ^ 2 < (3 / 256 : ℝ) ^ 2 := by
  let s : ℝ := (64 * u 0) ^ 2 + (64 * u 1) ^ 2
  have hs_le : s ≤ (7 / 8 : ℝ) ^ 2 := by dsimp only [s]; nlinarith
  have h1s : 0 < 1 - s := by nlinarith
  let ω₂ : ℝ := -Real.sqrt (1 - s)
  let R : ℝ := beltRayRadius (3 / 2) ω₂
  have hR_pos : 0 < R := by
    have hs0 : 0 ≤ s := by dsimp only [s]; positivity
    have hω : |ω₂| ≤ 1 := by
      dsimp only [ω₂]
      rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
    exact lt_of_lt_of_le (by norm_num : 0 < (3 / 2 : ℝ) - 47 / 32)
      (beltRayRadius_bounds (by norm_num : (47 / 32 : ℝ) < 3 / 2) hω).1
  have hR_sq : (47 / 32 : ℝ) ^ 2 + 2 * (47 / 32) * ω₂ * R + R ^ 2 = (3 / 2) ^ 2 := by
    dsimp only [R, beltRayRadius]
    have hrad : 0 ≤ ((47 / 32 : ℝ) * ω₂) ^ 2 + ((3 / 2) ^ 2 - (47 / 32) ^ 2) := by
      nlinarith [sq_nonneg ((47 / 32 : ℝ) * ω₂)]
    nlinarith [Real.sq_sqrt hrad]
  have h47 : 47 / 32 + R * ω₂ ≤ 0 := by
    have h2 : capRayMap u 2 = (2 / 3 : ℝ) * (47 / 32 + R * ω₂) := rfl
    linarith
  have hRω_sq : (47 / 32 : ℝ) ^ 2 ≤ R ^ 2 * (1 - s) := by
    have h1 : (47 / 32 : ℝ) ≤ R * Real.sqrt (1 - s) := by dsimp only [ω₂] at h47; linarith
    have h2 : (47 / 32 : ℝ) ^ 2 ≤ (R * Real.sqrt (1 - s)) ^ 2 := by nlinarith
    rwa [mul_pow, Real.sq_sqrt h1s.le] at h2
  have hR_le : R ^ 2 * s ≤ (3 / 2 : ℝ) ^ 2 := by
    have hcap_s := capRayMap_mem_sphere hu
    rw [mem_sphere_zero_iff_norm] at hcap_s
    have hsq : capRayMap u 0 ^ 2 + capRayMap u 1 ^ 2 + capRayMap u 2 ^ 2 = 1 := by
      have := congrArg (fun t : ℝ => t ^ 2) hcap_s
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    have h01 : capRayMap u 0 ^ 2 + capRayMap u 1 ^ 2 = (4 / 9 : ℝ) * R ^ 2 * s := by
      dsimp only [capRayMap, s, R, ω₂]; simp; ring
    nlinarith [sq_nonneg (capRayMap u 2)]
  have hs_lt : s < 9 / 16 := by
    by_contra hs
    push Not at hs
    have h := mul_nonneg (sub_nonneg.mpr hRω_sq) (show 0 ≤ s by linarith)
    have h' := mul_nonneg (sub_nonneg.mpr hR_le) h1s.le
    nlinarith
  dsimp only [s] at hs_lt; nlinarith

/-- For every `u ∈ Metric.ball 0 (3 / 256)`, `capRayMap u 2 < 1 / 2`! -/
lemma capRayMap_z_lt_half {u : Euc 2} (hu : u ∈ Metric.ball (0 : Euc 2) (3 / 256)) :
    capRayMap u 2 < 1 / 2 := by
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 < (3 / 256 : ℝ) ^ 2 := by
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg u]
  let s : ℝ := (64 * u 0) ^ 2 + (64 * u 1) ^ 2
  have hs_lt : s < 9 / 16 := by dsimp only [s]; nlinarith
  have h1s : 7 / 16 < 1 - s := by linarith
  let t : ℝ := Real.sqrt (1 - s)
  have ht_pos : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  have hR_ge : (47 / 16 : ℝ) * t ≤ beltRayRadius (3 / 2) (-t) := by
    unfold beltRayRadius
    have hrad : ((47 / 32 : ℝ) * t) ^ 2 ≤ ((47 / 32 : ℝ) * (-t)) ^ 2 + ((3 / 2) ^ 2 - (47 / 32) ^ 2) := by
      nlinarith
    have hsqrt := Real.le_sqrt_of_sq_le hrad
    linarith
  have hmul : (47 / 16 : ℝ) * (7 / 16) ≤ beltRayRadius (3 / 2) (-t) * t := by nlinarith
  have h2 : capRayMap u 2 = (2 / 3 : ℝ) * (47 / 32 - beltRayRadius (3 / 2) (-t) * t) := by
    dsimp only [capRayMap, s, t]; simp; ring
  linarith

/-- Smooth south-pole chart coordinate of `capRayMap`: `u ↦ sphereLocalInv4D southPoleS2Step2 (capRayMap u)`
is `C^∞` with **BIJECTIVE** Fréchet derivative (hence nonzero Jacobian determinant!) everywhere on
`Metric.ball 0 (3 / 256)` — proved in 10 lines via chain rule from `exists_dentIsotopy4D` + `exists_smoothBeltExpand4D`! -/
lemma capRayMap_coord_smooth_and_bijective :
    let sp : SphereS2 := ⟨WithLp.toLp 2 ![0, 0, -1], by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_three]⟩
    let σ : Euc 2 → Euc 2 := fun u => sphereLocalInv4D sp (capRayMap u)
    ContDiffOn ℝ ∞ σ (Metric.ball 0 (3 / 256)) ∧
    ∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256), Function.Bijective (fderiv ℝ σ u) := by
  intro sp σ
  have hsp2 : sp.1 2 = -1 := rfl
  have hcap_cd : ContDiffOn ℝ ∞ capRayMap (Metric.ball 0 (3 / 256)) := by
    intro u hu
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 < (3 / 256 : ℝ) ^ 2 := by
      rw [Metric.mem_ball, dist_zero_right] at hu
      have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg u]
    let sFun : Euc 2 → ℝ := fun v => (64 * v 0) ^ 2 + (64 * v 1) ^ 2
    have hsFun_cd : ContDiff ℝ ∞ sFun :=
      ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).pow 2).add
        ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).pow 2)
    have h1s_pos : 0 < 1 - sFun u := by dsimp only [sFun]; nlinarith
    have hω₂_cd : ContDiffAt ℝ ∞ (fun v => -Real.sqrt (1 - sFun v)) u :=
      ((contDiffAt_const.sub hsFun_cd.contDiffAt).sqrt h1s_pos.ne').neg
    have hR_cd : ContDiffAt ℝ ∞ (fun v => beltRayRadius (3 / 2) (-Real.sqrt (1 - sFun v))) u := by
      unfold beltRayRadius
      refine (contDiffAt_const.mul hω₂_cd).add (((contDiffAt_const.mul hω₂_cd).pow 2 |>.add contDiffAt_const).sqrt ?_)
      have : (0 : ℝ) < (3 / 2) ^ 2 - (47 / 32) ^ 2 := by norm_num
      nlinarith [sq_nonneg ((47 / 32 : ℝ) * (-Real.sqrt (1 - sFun u)))]
    refine ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contDiffAt.comp u
      (contDiffAt_pi.mpr fun i => ?_)).contDiffWithinAt
    fin_cases i
    · exact contDiffAt_const.mul (hR_cd.mul (contDiffAt_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt))
    · exact contDiffAt_const.mul (hR_cd.mul (contDiffAt_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt))
    · exact contDiffAt_const.mul (contDiffAt_const.add (hR_cd.mul hω₂_cd))
  have hσ_cd : ContDiffOn ℝ ∞ σ (Metric.ball 0 (3 / 256)) := fun u hu => by
    have hinv_cd : ContDiffAt ℝ ∞ (sphereLocalInv4D sp) (capRayMap u) :=
      contDiffAt_neckSlideSphereLocalInv4D (θ₀ := sp) (w := capRayMap u) (by
        rw [ite_eq_right (by rw [hsp2]; norm_num)]; linarith [capRayMap_z_lt_half hu])
    exact (hinv_cd.comp u (hcap_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hu))).contDiffWithinAt
  refine ⟨hσ_cd, fun u hu => ?_⟩
  -- Use `Φ_exp ∘ Φ_dent` (a global `C^∞` diffeomorphism!) to see `fderiv ℝ (P ∘ σ) u` is injective!
  obtain ⟨Φ_dent, _, hdent_flat⟩ := exists_dentIsotopy4D (U := Set.univ) (Set.subset_univ _)
  obtain ⟨Φ_exp, _, hexp_sph, _⟩ := exists_smoothBeltExpand4D (U := Set.univ) (Set.subset_univ _)
  let ι2 : Euc 2 → Euc4 := fun v => WithLp.toLp 2 ![v 0, v 1, 13 / 8, 0]
  let G : Euc 2 → Euc4 := fun v => Φ_exp.toAmbient.homeo 1 (Φ_dent.toAmbient.homeo 1 (ι2 v))
  let P : Euc 2 → Euc4 := fun z =>
    let w := sphereLocalParam4D sp z
    WithLp.toLp 2 ![(3 / 2 : ℝ) * w 0, (3 / 2 : ℝ) * w 1, (3 / 2 : ℝ) * w 2, 0]
  have hι2_cd : ContDiff ℝ ∞ ι2 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        · exact contDiff_const
        · exact contDiff_const)
  have hι2_inj : Function.Injective (fderiv ℝ ι2 u) := by
    let p01 : Euc4 →L[ℝ] Euc 2 :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 =>
          EuclideanSpace.proj (𝕜 := ℝ) (if i = 0 then (0 : Fin 4) else (1 : Fin 4)))
    have hcomp : p01 ∘ ι2 = id := by ext v i; fin_cases i <;> rfl
    have hfd : p01.comp (fderiv ℝ ι2 u) = ContinuousLinearMap.id ℝ (Euc 2) := by
      have h1 := (p01.hasFDerivAt.comp u (hι2_cd.differentiable (by simp) u).hasFDerivAt).fderiv
      change fderiv ℝ (p01 ∘ ι2) u = _ at h1; rw [hcomp, (hasFDerivAt_id u).fderiv] at h1; exact h1.symm
    intro a b hEq
    have := congrArg p01 hEq
    change (p01.comp (fderiv ℝ ι2 u)) a = (p01.comp (fderiv ℝ ι2 u)) b at this
    rwa [hfd] at this
  have hG_inj : Function.Injective (fderiv ℝ G u) := by
    have h1 := fderiv_comp u
      (Φ_exp.contDiff_one.differentiable (by simp) _)
      ((Φ_dent.contDiff_one.comp hι2_cd).differentiable (by simp) u)
    have h2 := fderiv_comp u
      (Φ_dent.contDiff_one.differentiable (by simp) _)
      (hι2_cd.differentiable (by simp) u)
    change Function.Injective (fderiv ℝ (Φ_exp.toAmbient.homeo 1 ∘ (Φ_dent.toAmbient.homeo 1 ∘ ι2)) u)
    rw [h1, h2]
    exact ((Φ_exp.bijective_fderiv_one _).1.comp (Φ_dent.bijective_fderiv_one _).1).comp hι2_inj
  have hP_cd : ContDiff ℝ ∞ P := by
    have hparam : ContDiff ℝ ∞ (sphereLocalParam4D sp) := contDiff_sphereLocalParam4D sp
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hparam)
        · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hparam)
        · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hparam)
        · exact contDiff_const)
  have hG_eq : G =ᶠ[𝓝 u] P ∘ σ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv
    have hv_sq : v 0 ^ 2 + v 1 ^ 2 < (3 / 256 : ℝ) ^ 2 := by
      rw [Metric.mem_ball, dist_zero_right] at hv
      have hsq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg v]
    have hv_7 : v 0 ^ 2 + v 1 ^ 2 ≤ (7 / 512 : ℝ) ^ 2 := by nlinarith
    have hparam : sphereLocalParam4D sp (σ v) = capRayMap v :=
      sphereLocalParam4D_sphereLocalInv4D sp (capRayMap_mem_sphere hv_7)
        (by rw [ite_eq_right (by rw [hsp2]; norm_num)]; linarith [capRayMap_z_lt_half hv])
    let s : ℝ := (64 * v 0) ^ 2 + (64 * v 1) ^ 2
    have h1s : 0 ≤ 1 - s := by dsimp only [s]; nlinarith
    let ω : Euc 3 := WithLp.toLp 2 ![64 * v 0, 64 * v 1, -Real.sqrt (1 - s)]
    have hω : ‖ω‖ = 1 := by
      have hsq : ‖ω‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [ω, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs, neg_sq, Real.sq_sqrt h1s]
        dsimp only [s]; ring
      nlinarith [norm_nonneg ω]
    have hdent_v : dentProfile (v 0) (v 1) = 47 / 32 + (1 / 64 : ℝ) * (-Real.sqrt (1 - s)) := by
      rw [dentProfile_on_cap hv_7]
      have hsub : (1 / 64 : ℝ) ^ 2 - (v 0 ^ 2 + v 1 ^ 2) = (1 / 64 : ℝ) ^ 2 * (1 - s) := by
        dsimp only [s]; ring
      rw [hsub, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
    have hdent_pt : Φ_dent.toAmbient.homeo 1 (ι2 v) =
        WithLp.toLp 2 ![((WithLp.toLp 2 ![0, 0, 47 / 32] : Euc 3) + (1 / 64 : ℝ) • ω) 0,
                        ((WithLp.toLp 2 ![0, 0, 47 / 32] : Euc 3) + (1 / 64 : ℝ) • ω) 1,
                        ((WithLp.toLp 2 ![0, 0, 47 / 32] : Euc 3) + (1 / 64 : ℝ) • ω) 2, 0] := by
      change Φ_dent.toAmbient.homeo 1 (WithLp.toLp 2 ![v 0, v 1, 13 / 8, 0]) = _
      rw [hdent_flat (v 0) (v 1), hdent_v]
      ext i; fin_cases i <;> simp [ω]
    change Φ_exp.toAmbient.homeo 1 (Φ_dent.toAmbient.homeo 1 (ι2 v)) = P (σ v)
    rw [hdent_pt, hexp_sph ω hω 0 (by simp; positivity)]
    dsimp only [P]; rw [hparam]
    ext i; fin_cases i <;> simp [capRayMap, ω, s, PiLp.add_apply, PiLp.smul_apply] <;> ring
  have hcomp_fd : fderiv ℝ G u = (fderiv ℝ P (σ u)).comp (fderiv ℝ σ u) := by
    rw [hG_eq.fderiv_eq]
    exact fderiv_comp u (hP_cd.differentiable (by simp) (σ u))
      ((hσ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).differentiableAt (by simp))
  have hinj : Function.Injective (fderiv ℝ σ u) := fun a b hEq => by
    apply hG_inj
    rw [hcomp_fd]; change fderiv ℝ P (σ u) (fderiv ℝ σ u a) = fderiv ℝ P (σ u) (fderiv ℝ σ u b)
    rw [hEq]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Lift Any Compactly Supported `GlobalIsotopy M_mid` (Disjoint from Inactive Handles `H.hi.C k`)
to `GlobalIsotopy (UpperHalfPeeledSlice H S_active)` (`liftIsotopyToPeeledSlice`)**: -/
def liftIsotopyToPeeledSlice
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S_active : Set κ)
    (G : GlobalIsotopy M_mid) (K_G : Set M_mid) (hKG_cpt : IsCompact K_G)
    (hKG_fix : ∀ t (m : M_mid), m ∉ K_G → G.homeo t m = m)
    (hKG_disj : Disjoint K_G (⋃ k ∈ S_activeᶜ, H.hi.C k)) :
    GlobalIsotopy (UpperHalfPeeledSlice H S_active) := by
  classical
  let X := UpperHalfPeeledSlice H S_active
  let U_bot : Set M_mid := (⋃ k ∈ S_activeᶜ, H.hi.C k)ᶜ
  have hUbot_open : IsOpen U_bot := by
    have hlf : LocallyFinite (fun k : κ => if k ∉ S_active then H.hi.C k else ∅) :=
      H.hi.locallyFinite_C.subset fun k => by split_ifs <;> first | exact Subset.rfl | exact empty_subset _
    have hcl : IsClosed (⋃ k ∈ S_activeᶜ, H.hi.C k) := by
      have heq : (⋃ k ∈ S_activeᶜ, H.hi.C k) = ⋃ k, if k ∉ S_active then H.hi.C k else ∅ := by
        ext m; simp
      rw [heq]
      exact hlf.isClosed_iUnion fun k => by split_ifs <;> first | exact H.hi.isClosed_C k | exact isClosed_empty
    exact hcl.isOpen_compl
  let V_X : Set X := {x : X | x.1 ∉ ⋃ k ∈ S_activeᶜ, H.hi.H3 k}
  have hVX_open : IsOpen V_X := by
    have hlf : LocallyFinite (fun k : κ => if k ∉ S_active then H.hi.H3 k else ∅) :=
      H.hi.locallyFinite_H3.subset fun k => by split_ifs <;> first | exact Subset.rfl | exact empty_subset _
    have hcl : IsClosed (⋃ k ∈ S_activeᶜ, H.hi.H3 k) := by
      have heq : (⋃ k ∈ S_activeᶜ, H.hi.H3 k) = ⋃ k, if k ∉ S_active then H.hi.H3 k else ∅ := by
        ext w; simp
      rw [heq]
      exact hlf.isClosed_iUnion fun k => by split_ifs <;> first | exact H.hi.isClosed_H3 k | exact isClosed_empty
    exact (hcl.preimage continuous_subtype_val).isOpen_compl
  have hKG_sub : K_G ⊆ U_bot := Set.disjoint_left.mp hKG_disj
  have hG_pres : ∀ t (m : M_mid), m ∈ U_bot → G.homeo t m ∈ U_bot := fun t m hm hbad => by
    have hnotK : G.homeo t m ∉ K_G := fun hk => hKG_sub hk hbad
    have hfix := hKG_fix t (G.homeo t m) hnotK
    exact hm (((G.homeo t).injective hfix.symm) ▸ hbad)
  have hGinv_pres : ∀ t (m : M_mid), m ∈ U_bot → (G.homeo t).symm m ∈ U_bot := fun t m hm hbad => by
    have hnotK : (G.homeo t).symm m ∉ K_G := fun hk => hKG_sub hk hbad
    have hfix := hKG_fix t ((G.homeo t).symm m) hnotK
    rw [(G.homeo t).apply_symm_apply] at hfix
    exact hm (hfix.symm ▸ hbad)
  have hbot_mem_X : ∀ m ∈ U_bot, H.hi.botEmb m ∈ UpperHalfPeeledSlice H S_active := fun m hm =>
    botEmb_mem_peeledSlice_of_not_inactive_C H S_active fun hmem => by
      rcases mem_iUnion.mp hmem with ⟨⟨k, hk⟩, q, _, hqEq⟩
      exact hm (mem_iUnion₂.mpr ⟨k, hk, hqEq ▸ (H.hi.attach3 k q).2⟩)
  have hbot_mem_VX : ∀ (m : M_mid) (hm : m ∈ U_bot), (⟨H.hi.botEmb m, hbot_mem_X m hm⟩ : X) ∈ V_X :=
    fun m hm hmem => by
      rcases mem_iUnion₂.mp hmem with ⟨k, hk, hH3⟩
      have hEq : H.hi.botEmb m = ((H.hi.h3Chart k).symm (H.hi.h3Chart k ⟨H.hi.botEmb m, hH3⟩)).1 :=
        (congrArg Subtype.val ((H.hi.h3Chart k).symm_apply_apply ⟨H.hi.botEmb m, hH3⟩)).symm
      obtain ⟨hA, hmEq⟩ := H.hi_inter_bot_H3 k m _ hEq
      exact hm (mem_iUnion₂.mpr ⟨k, hk, hmEq ▸ (H.hi.attach3 k _).2⟩)
  -- Build explicit homeomorphism `eUV : U_bot ≃ₜ V_X` via `botEmbPeeledDomHomeo H S_active`!
  let eBot := botEmbPeeledDomHomeo H S_active
  have hVX_dom : ∀ (x : X), x ∈ V_X →
      x ∈ (Subtype.val ⁻¹' ((fun m₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) ''
        ⋃ b : ↥(S_activeᶜ : Set κ), H.hiBelt3 b.1 '' {q | q.1 ∉ ModelAttach3}))ᶜ := fun x hx hmem => by
    rcases hmem with ⟨m₁, hU, hmEq⟩
    rcases mem_iUnion.mp hU with ⟨⟨k, hk⟩, q, _, rfl⟩
    exact hx (mem_iUnion₂.mpr ⟨k, hk, by
      rw [← hmEq]; change (H.hi.collarHiHomeo.symm (H.hiBelt3 k q, 0)).1 ∈ H.hi.H3 k
      rw [H.hiBelt3_collar]; exact ((H.hi.h3Chart k).symm _).2⟩)
  have hUbot_dom : ∀ m ∈ U_bot,
      m ∈ (⋃ b : ↥(S_activeᶜ : Set κ), (fun q => (H.hi.attach3 b.1 q).1) '' {q | q.1 ∉ ModelBelt3})ᶜ :=
    fun m hm hmem => by
      rcases mem_iUnion.mp hmem with ⟨⟨k, hk⟩, q, _, hqEq⟩
      exact hm (mem_iUnion₂.mpr ⟨k, hk, hqEq ▸ (H.hi.attach3 k q).2⟩)
  have heBot_inv_Ubot : ∀ (x : X) (hx : x ∈ V_X), (eBot.symm ⟨x, hVX_dom x hx⟩).1 ∈ U_bot :=
    fun x hx hbad => by
      rcases mem_iUnion₂.mp hbad with ⟨k, hk, hCk⟩
      set m := (eBot.symm ⟨x, hVX_dom x hx⟩).1
      have hbm : H.hi.botEmb m = x.1 := by
        have h1 := eBot.apply_symm_apply ⟨x, hVX_dom x hx⟩
        exact congrArg (fun z => z.1.1) h1
      have hq := (H.hi.attach3 k).apply_symm_apply ⟨m, hCk⟩
      have hH3 : H.hi.botEmb m ∈ H.hi.H3 k := by
        have hEq : m = (H.hi.attach3 k ((H.hi.attach3 k).symm ⟨m, hCk⟩)).1 := (congrArg Subtype.val hq).symm
        rw [hEq, H.hi.botEmb_attach3]; exact ((H.hi.h3Chart k).symm _).2
      exact hx (mem_iUnion₂.mpr ⟨k, hk, hbm ▸ hH3⟩)
  let eUV : U_bot ≃ₜ V_X :=
    { toFun := fun m => ⟨⟨H.hi.botEmb m.1, hbot_mem_X m.1 m.2⟩, hbot_mem_VX m.1 m.2⟩
      invFun := fun x => ⟨(eBot.symm ⟨x.1, hVX_dom x.1 x.2⟩).1, heBot_inv_Ubot x.1 x.2⟩
      left_inv := fun m => by
        apply Subtype.ext
        have h1 : (⟨⟨H.hi.botEmb m.1, hbot_mem_X m.1 m.2⟩, hVX_dom _ (hbot_mem_VX m.1 m.2)⟩ :
            ((Subtype.val ⁻¹' ((fun m₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) ''
              ⋃ b : ↥(S_activeᶜ : Set κ), H.hiBelt3 b.1 '' {q | q.1 ∉ ModelAttach3}))ᶜ : Set X)) =
            eBot ⟨m.1, hUbot_dom m.1 m.2⟩ := Subtype.ext (Subtype.ext rfl)
        dsimp only
        rw [h1, eBot.symm_apply_apply]
      right_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext
        exact congrArg (fun z => z.1.1) (eBot.apply_symm_apply ⟨x.1, hVX_dom x.1 x.2⟩)
      continuous_toFun := ((H.hi.continuous_botEmb.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp (eBot.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  let K_X : Set X := {x : X | x.1 ∈ H.hi.botEmb '' K_G}
  have hKX_cl : IsClosed K_X :=
    (hKG_cpt.image H.hi.continuous_botEmb).isClosed.preimage continuous_subtype_val
  let fwd : unitInterval × X → X := fun p =>
    if hx : p.2 ∈ V_X then (eUV ⟨G.homeo p.1 (eUV.symm ⟨p.2, hx⟩).1, hG_pres p.1 _ (eUV.symm ⟨p.2, hx⟩).2⟩).1
    else p.2
  let bwd : unitInterval × X → X := fun p =>
    if hx : p.2 ∈ V_X then (eUV ⟨(G.homeo p.1).symm (eUV.symm ⟨p.2, hx⟩).1, hGinv_pres p.1 _ (eUV.symm ⟨p.2, hx⟩).2⟩).1
    else p.2
  have hfwd_out : ∀ t (x : X), x ∉ K_X → fwd (t, x) = x := fun t x hxK => by
    dsimp only [fwd]; split_ifs with hxV
    · have hm_notK : (eUV.symm ⟨x, hxV⟩).1 ∉ K_G := fun hmK => by
        have h1 : H.hi.botEmb (eUV.symm ⟨x, hxV⟩).1 = x.1 :=
          congrArg (fun z : V_X => z.1.1) (eUV.apply_symm_apply ⟨x, hxV⟩)
        exact hxK ⟨_, hmK, h1⟩
      have hfix := hKG_fix t _ hm_notK
      have heq : (⟨G.homeo t (eUV.symm ⟨x, hxV⟩).1, hG_pres t _ (eUV.symm ⟨x, hxV⟩).2⟩ : U_bot) =
          eUV.symm ⟨x, hxV⟩ := Subtype.ext hfix
      rw [heq, eUV.apply_symm_apply]
    · rfl
  have hbwd_out : ∀ t (x : X), x ∉ K_X → bwd (t, x) = x := fun t x hxK => by
    dsimp only [bwd]; split_ifs with hxV
    · have hm_notK : (eUV.symm ⟨x, hxV⟩).1 ∉ K_G := fun hmK => by
        have h1 : H.hi.botEmb (eUV.symm ⟨x, hxV⟩).1 = x.1 :=
          congrArg (fun z : V_X => z.1.1) (eUV.apply_symm_apply ⟨x, hxV⟩)
        exact hxK ⟨_, hmK, h1⟩
      have hfix : (G.homeo t).symm (eUV.symm ⟨x, hxV⟩).1 = (eUV.symm ⟨x, hxV⟩).1 := by
        apply (G.homeo t).injective; rw [(G.homeo t).apply_symm_apply]
        exact (hKG_fix t _ hm_notK).symm
      have heq : (⟨(G.homeo t).symm (eUV.symm ⟨x, hxV⟩).1, hGinv_pres t _ (eUV.symm ⟨x, hxV⟩).2⟩ : U_bot) =
          eUV.symm ⟨x, hxV⟩ := Subtype.ext hfix
      rw [heq, eUV.apply_symm_apply]
    · rfl
  have hfwd_cont : Continuous fwd := by
    rw [continuous_iff_continuousAt]; rintro ⟨t, x⟩
    by_cases hxV : x ∈ V_X
    · have hev : fwd =ᶠ[𝓝 (t, x)] fun p : unitInterval × X =>
          if hx : p.2 ∈ V_X then (eUV ⟨G.homeo p.1 (eUV.symm ⟨p.2, hx⟩).1, hG_pres p.1 _ (eUV.symm ⟨p.2, hx⟩).2⟩).1 else p.2 :=
        EventuallyEq.rfl
      -- Continuous on the open neighborhood `Set.univ ×ˢ V_X`!
      let fV : unitInterval × V_X → X := fun q =>
        (eUV ⟨G.homeo q.1 (eUV.symm q.2).1, hG_pres q.1 _ (eUV.symm q.2).2⟩).1
      have hfV_cont : Continuous fV :=
        continuous_subtype_val.comp (eUV.continuous.comp
          ((G.continuous_fwd.comp (continuous_fst.prodMk (continuous_subtype_val.comp
            (eUV.symm.continuous.comp continuous_snd)))).subtype_mk _))
      have hopen : IsOpen ((Set.univ : Set unitInterval) ×ˢ V_X) := isOpen_univ.prod hVX_open
      have hca : ContinuousOn fwd ((Set.univ : Set unitInterval) ×ˢ V_X) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : ((Set.univ : Set unitInterval) ×ˢ V_X).domRestrict fwd =
            fV ∘ fun p : ↥((Set.univ : Set unitInterval) ×ˢ V_X) => (p.1.1, ⟨p.1.2, p.2.2⟩) := by
          funext q
          dsimp only [Function.comp, Set.domRestrict, fwd, fV]
          rw [dite_eq_left q.2.2]
        rw [heq]
        exact hfV_cont.comp ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
      exact hca.continuousAt (hopen.mem_nhds ⟨trivial, hxV⟩)
    · have hxK : x ∉ K_X := fun ⟨m, hmK, hmEq⟩ =>
        hxV (by have : x = ⟨H.hi.botEmb m, hbot_mem_X m (hKG_sub hmK)⟩ := Subtype.ext hmEq.symm
                rw [this]; exact hbot_mem_VX m (hKG_sub hmK))
      have hev : fwd =ᶠ[𝓝 (t, x)] Prod.snd := by
        filter_upwards [(isOpen_univ.prod hKX_cl.isOpen_compl).mem_nhds ⟨trivial, hxK⟩] with p hp
        exact hfwd_out p.1 p.2 hp.2
      exact continuous_snd.continuousAt.congr_of_eventuallyEq hev
  have hbwd_cont : Continuous bwd := by
    rw [continuous_iff_continuousAt]; rintro ⟨t, x⟩
    by_cases hxV : x ∈ V_X
    · let fV : unitInterval × V_X → X := fun q =>
        (eUV ⟨(G.homeo q.1).symm (eUV.symm q.2).1, hGinv_pres q.1 _ (eUV.symm q.2).2⟩).1
      have hfV_cont : Continuous fV :=
        continuous_subtype_val.comp (eUV.continuous.comp
          ((G.continuous_bwd.comp (continuous_fst.prodMk (continuous_subtype_val.comp
            (eUV.symm.continuous.comp continuous_snd)))).subtype_mk _))
      have hopen : IsOpen ((Set.univ : Set unitInterval) ×ˢ V_X) := isOpen_univ.prod hVX_open
      have hca : ContinuousOn bwd ((Set.univ : Set unitInterval) ×ˢ V_X) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : ((Set.univ : Set unitInterval) ×ˢ V_X).domRestrict bwd =
            fV ∘ fun p : ↥((Set.univ : Set unitInterval) ×ˢ V_X) => (p.1.1, ⟨p.1.2, p.2.2⟩) := by
          funext q
          dsimp only [Function.comp, Set.domRestrict, bwd, fV]
          rw [dite_eq_left q.2.2]
        rw [heq]
        exact hfV_cont.comp ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
      exact hca.continuousAt (hopen.mem_nhds ⟨trivial, hxV⟩)
    · have hxK : x ∉ K_X := fun ⟨m, hmK, hmEq⟩ =>
        hxV (by have : x = ⟨H.hi.botEmb m, hbot_mem_X m (hKG_sub hmK)⟩ := Subtype.ext hmEq.symm
                rw [this]; exact hbot_mem_VX m (hKG_sub hmK))
      have hev : bwd =ᶠ[𝓝 (t, x)] Prod.snd := by
        filter_upwards [(isOpen_univ.prod hKX_cl.isOpen_compl).mem_nhds ⟨trivial, hxK⟩] with p hp
        exact hbwd_out p.1 p.2 hp.2
      exact continuous_snd.continuousAt.congr_of_eventuallyEq hev
  let gU : unitInterval → U_bot ≃ₜ U_bot := fun t =>
    { toFun := fun x => ⟨G.homeo t x.1, hG_pres t _ x.2⟩
      invFun := fun x => ⟨(G.homeo t).symm x.1, hGinv_pres t _ x.2⟩
      left_inv := fun x => Subtype.ext ((G.homeo t).symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext ((G.homeo t).apply_symm_apply x.1)
      continuous_toFun := ((G.homeo t).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((G.homeo t).symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let gV : unitInterval → V_X ≃ₜ V_X := fun t => (eUV.symm.trans (gU t)).trans eUV
  have hfV : ∀ t (x : V_X), fwd (t, x.1) = (gV t x).1 := fun t x => by
    dsimp only [fwd]
    rw [dite_eq_left x.2]
    rfl
  have hbV : ∀ t (x : V_X), bwd (t, x.1) = ((gV t).symm x).1 := fun t x => by
    dsimp only [bwd]
    rw [dite_eq_left x.2]
    rfl
  have hleft : ∀ t x, bwd (t, fwd (t, x)) = x := fun t x => by
    by_cases hx : x ∈ V_X
    · let v : V_X := ⟨x, hx⟩
      change bwd (t, fwd (t, v.1)) = v.1
      rw [hfV t v, hbV t (gV t v), (gV t).symm_apply_apply]
    · have hf : fwd (t, x) = x := by dsimp only [fwd]; rw [dite_eq_right hx]
      have hb : bwd (t, x) = x := by dsimp only [bwd]; rw [dite_eq_right hx]
      rw [hf, hb]
  have hright : ∀ t x, fwd (t, bwd (t, x)) = x := fun t x => by
    by_cases hx : x ∈ V_X
    · let v : V_X := ⟨x, hx⟩
      change fwd (t, bwd (t, v.1)) = v.1
      rw [hbV t v, hfV t ((gV t).symm v), (gV t).apply_symm_apply]
    · have hf : fwd (t, x) = x := by dsimp only [fwd]; rw [dite_eq_right hx]
      have hb : bwd (t, x) = x := by dsimp only [bwd]; rw [dite_eq_right hx]
      rw [hb, hf]
  have hzero : ∀ x, fwd (0, x) = x := fun x => by
    by_cases hx : x ∈ V_X
    · let v : V_X := ⟨x, hx⟩
      change fwd (0, v.1) = v.1
      rw [hfV]
      have h0 : gU 0 (eUV.symm v) = eUV.symm v := by
        apply Subtype.ext
        change G.homeo 0 (eUV.symm v).1 = (eUV.symm v).1
        rw [G.homeo_zero]; rfl
      change (eUV (gU 0 (eUV.symm v))).1 = v.1
      rw [h0, eUV.apply_symm_apply]
    · dsimp only [fwd]; rw [dite_eq_right hx]
  exact
    { homeo := fun t =>
        { toFun := fun x => fwd (t, x)
          invFun := fun x => bwd (t, x)
          left_inv := hleft t
          right_inv := hright t
          continuous_toFun := hfwd_cont.comp (continuous_const.prodMk continuous_id)
          continuous_invFun := hbwd_cont.comp (continuous_const.prodMk continuous_id) }
      homeo_zero := Homeomorph.ext hzero
      continuous_fwd := hfwd_cont
      continuous_bwd := hbwd_cont }


set_option maxHeartbeats 1500000 in
lemma liftIsotopyToPeeledSlice_apply_bot
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S_active : Set κ)
    (G : GlobalIsotopy M_mid) (K_G : Set M_mid) (hKG_cpt : IsCompact K_G)
    (hKG_fix : ∀ t (m : M_mid), m ∉ K_G → G.homeo t m = m)
    (hKG_disj : Disjoint K_G (⋃ k ∈ S_activeᶜ, H.hi.C k))
    (t : unitInterval) (m : M_mid) (hmU : m ∉ ⋃ k ∈ S_activeᶜ, H.hi.C k)
    (hmX : H.hi.botEmb m ∈ UpperHalfPeeledSlice H S_active) :
    ((liftIsotopyToPeeledSlice H S_active G K_G hKG_cpt hKG_fix hKG_disj).homeo t ⟨H.hi.botEmb m, hmX⟩).1 =
      H.hi.botEmb (G.homeo t m) := by
  classical
  have hnotH3 : H.hi.botEmb m ∉ ⋃ k ∈ S_activeᶜ, H.hi.H3 k := fun hmem => by
    rcases mem_iUnion₂.mp hmem with ⟨k, hk, hH3⟩
    have hEq : H.hi.botEmb m = ((H.hi.h3Chart k).symm (H.hi.h3Chart k ⟨H.hi.botEmb m, hH3⟩)).1 :=
      (congrArg Subtype.val ((H.hi.h3Chart k).symm_apply_apply ⟨H.hi.botEmb m, hH3⟩)).symm
    obtain ⟨_, hmEq⟩ := H.hi_inter_bot_H3 k m _ hEq
    exact hmU (mem_iUnion₂.mpr ⟨k, hk, hmEq ▸ (H.hi.attach3 k _).2⟩)
  unfold liftIsotopyToPeeledSlice
  simp only [Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
  rw [dite_eq_left (show (⟨H.hi.botEmb m, hmX⟩ : UpperHalfPeeledSlice H S_active) ∈
    {x : UpperHalfPeeledSlice H S_active | x.1 ∉ ⋃ k ∈ S_activeᶜ, H.hi.H3 k} from hnotH3)]
  have hsym : ((botEmbPeeledDomHomeo H S_active).symm ⟨⟨H.hi.botEmb m, hmX⟩, by
      intro hmem; rcases hmem with ⟨m₁, hU, hmEq⟩
      rcases mem_iUnion.mp hU with ⟨⟨k, hk⟩, q, _, rfl⟩
      exact hnotH3 (mem_iUnion₂.mpr ⟨k, hk, by
        change (H.hi.collarHiHomeo.symm (H.hiBelt3 k q, 0)).1 = H.hi.botEmb m at hmEq
        rw [← hmEq, H.hiBelt3_collar]; exact ((H.hi.h3Chart k).symm _).2⟩)⟩).1 = m := by
    have h1 : (⟨⟨H.hi.botEmb m, hmX⟩, _⟩ :
        ((Subtype.val ⁻¹' ((fun m₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) ''
          ⋃ b : ↥(S_activeᶜ : Set κ), H.hiBelt3 b.1 '' {q | q.1 ∉ ModelAttach3}))ᶜ : Set (UpperHalfPeeledSlice H S_active))) =
        botEmbPeeledDomHomeo H S_active ⟨m, fun hmem => by
          rcases mem_iUnion.mp hmem with ⟨⟨k, hk⟩, q, _, hqEq⟩
          exact hmU (mem_iUnion₂.mpr ⟨k, hk, hqEq ▸ (H.hi.attach3 k q).2⟩)⟩ := Subtype.ext (Subtype.ext rfl)
    rw [h1, (botEmbPeeledDomHomeo H S_active).symm_apply_apply]
  change H.hi.botEmb (G.homeo t _) = H.hi.botEmb (G.homeo t m)
  exact congrArg (fun z : M_mid => H.hi.botEmb (G.homeo t z)) hsym

set_option maxHeartbeats 1500000 in
lemma liftIsotopyToPeeledSlice_apply_outside
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S_active : Set κ)
    (G : GlobalIsotopy M_mid) (K_G : Set M_mid) (hKG_cpt : IsCompact K_G)
    (hKG_fix : ∀ t (m : M_mid), m ∉ K_G → G.homeo t m = m)
    (hKG_disj : Disjoint K_G (⋃ k ∈ S_activeᶜ, H.hi.C k))
    (t : unitInterval) (x : UpperHalfPeeledSlice H S_active) (hx : x.1 ∉ H.hi.botEmb '' K_G) :
    (liftIsotopyToPeeledSlice H S_active G K_G hKG_cpt hKG_fix hKG_disj).homeo t x = x := by
  classical
  unfold liftIsotopyToPeeledSlice
  simp only [Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
  split_ifs with hV
  · set m := ((botEmbPeeledDomHomeo H S_active).symm ⟨x, _⟩).1
    have hbm : H.hi.botEmb m = x.1 :=
      congrArg (fun z => z.1.1) ((botEmbPeeledDomHomeo H S_active).apply_symm_apply ⟨x, _⟩)
    have hm_notK : m ∉ K_G := fun hmK => hx ⟨m, hmK, hbm⟩
    apply Subtype.ext; change H.hi.botEmb (G.homeo t m) = x.1
    rw [hKG_fix t m hm_notK, hbm]
  · rfl

set_option maxHeartbeats 1500000 in
/-- **Pushforward of a Regular `AnnularCInfFramedSphere` by a Local `C^∞` Diffeomorphism `F` on Open `W`**:
Given `A` with `A.framing '' (S² × closedBall 0 (2 * ρ)) ⊆ W` (`0 < ρ ≤ 1/2`) and `F : M → M` that is
`ContMDiffOn ∞`, injective, and a local diffeomorphism on open `W`, builds a new regular
`AnnularCInfFramedSphere M ∅` whose framing is `(θ, v) ↦ F (A.framing (θ, ρ • v))`! -/
def pushForwardAnnularSphere4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (A : AnnularCInfFramedSphere M ∅) (hA_inj : Function.Injective A.framing)
    (hA_reg : A.IsRegular)
    {W : Set M} (hW_open : IsOpen W) (F : M → M)
    (hF_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hF_inj : Set.InjOn F W)
    (hF_imm : ∀ p ∈ W,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F p) ∘ F ∘ (chartAt Euc4 p).symm) (chartAt Euc4 p p)))
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : 2 * ρ ≤ 1)
    (hA_W : ∀ (θ : SphereS2) (v : Euc 2) (hv : ‖v‖ ≤ 2 * ρ),
      A.framing (θ, ⟨v, mem_closedBall_zero_iff.mpr (hv.trans hρ_le)⟩) ∈ W) :
    { A' : AnnularCInfFramedSphere M ∅ //
      (∀ (θ : SphereS2) (v : ClosedD2),
        A'.framing (θ, v) = F (A.framing (θ, ⟨ρ • v.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
          nlinarith [mem_closedBall_zero_iff.mp v.2])⟩))) ∧
      Function.Injective A'.framing ∧
      A'.IsRegular } := by
  -- Smooth radial clamp `clampV v := (ρ * (1 - Real.smoothTransition ((‖v‖² - 1) / 3))) • v`:
  -- equals `ρ • v` on `‖v‖ ≤ 1` and ALWAYS has `‖clampV v‖ ≤ 2 * ρ`!
  let χV : Euc 2 → ℝ := fun v => 1 - Real.smoothTransition ((‖v‖ ^ 2 - 1) / 3)
  have hχV_cd : ContDiff ℝ ∞ χV :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const 3))
  let clampV : Euc 2 → Euc 2 := fun v => (ρ * χV v) • v
  have hclampV_cd : ContDiff ℝ ∞ clampV :=
    (contDiff_const.mul hχV_cd).smul contDiff_id
  have hclampV_le : ∀ v : Euc 2, ‖clampV v‖ ≤ 2 * ρ := fun v => by
    dsimp only [clampV, χV]
    by_cases hv : ‖v‖ ≤ 2
    · have h0 := Real.smoothTransition.nonneg ((‖v‖ ^ 2 - 1) / 3)
      have h1 := Real.smoothTransition.le_one ((‖v‖ ^ 2 - 1) / 3)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hρ_pos.le (by linarith))]
      have hle : ρ * (1 - Real.smoothTransition ((‖v‖ ^ 2 - 1) / 3)) ≤ ρ :=
        mul_le_of_le_one_right hρ_pos.le (by linarith)
      exact (mul_le_mul_of_nonneg_right hle (norm_nonneg v)).trans (by nlinarith)
    · push Not at hv
      have hge1 : 1 ≤ (‖v‖ ^ 2 - 1) / 3 := by nlinarith
      rw [Real.smoothTransition.one_of_one_le hge1, sub_self, mul_zero, zero_smul, norm_zero]; positivity
  have hclampV_eq : ∀ v : Euc 2, ‖v‖ ≤ 1 → clampV v = ρ • v := fun v hv => by
    dsimp only [clampV, χV]
    have hle0 : (‖v‖ ^ 2 - 1) / 3 ≤ 0 := by nlinarith [norm_nonneg v]
    rw [Real.smoothTransition.zero_of_nonpos hle0, sub_zero, mul_one]
  let extM : Euc 3 × Euc 2 → M := fun p => F (A.extMap (‖p.1‖⁻¹ • p.1, clampV p.2))
  have hext_in_W : ∀ p ∈ annularSphereDomain, A.extMap (‖p.1‖⁻¹ • p.1, clampV p.2) ∈ W := fun p hp => by
    have hp1 : 0 < ‖p.1‖ := norm_pos_iff.mpr hp.1
    let θ : SphereS2 := ⟨‖p.1‖⁻¹ • p.1, by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hp1, inv_mul_cancel₀ hp1.ne']⟩
    let v : ClosedD2 := ⟨clampV p.2, mem_closedBall_zero_iff.mpr (by linarith [hclampV_le p.2])⟩
    have h1 : A.extMap (‖p.1‖⁻¹ • p.1, clampV p.2) = A.framing (θ, v) := A.extMap_eq θ v
    rw [h1]; exact hA_W θ (clampV p.2) (hclampV_le p.2)
  have hext_sm : ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extM annularSphereDomain := by
    intro p hp
    have hp1 : 0 < ‖p.1‖ := norm_pos_iff.mpr hp.1
    have hθ_cd : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => ‖q.1‖⁻¹ • q.1) p :=
      ((contDiffAt_inv (𝕜 := ℝ) hp1.ne').comp p ((contDiffAt_norm ℝ hp.1).comp p contDiffAt_fst)).smul contDiffAt_fst
    have hv_cd : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => clampV q.2) p :=
      hclampV_cd.contDiffAt.comp p contDiffAt_snd
    have hdom : (‖p.1‖⁻¹ • p.1, clampV p.2) ∈ annularSphereDomain := by
      refine ⟨?_, trivial⟩
      intro h0
      have h1 : ‖‖p.1‖⁻¹ • p.1‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp1, inv_mul_cancel₀ hp1.ne']
      change ‖p.1‖⁻¹ • p.1 = 0 at h0
      rw [h0, norm_zero] at h1; exact zero_ne_one h1
    have hA_at : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
        (fun q : Euc 3 × Euc 2 => A.extMap (‖q.1‖⁻¹ • q.1, clampV q.2)) p :=
      (A.contMDiffOn_extMap.contMDiffAt (isOpen_annularSphereDomain.mem_nhds hdom)).comp p
        (hθ_cd.prodMk hv_cd).contMDiffAt
    exact ((hF_sm.contMDiffAt (hW_open.mem_nhds (hext_in_W p hp))).comp p hA_at).contMDiffWithinAt
  let frFun : SphereS2 × ClosedD2 → M := fun p =>
    F (A.framing (p.1, ⟨ρ • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩))
  have hfr_cont : Continuous frFun := by
    refine hF_sm.continuousOn.comp_continuous ?_ fun p => ?_
    · have h : Continuous (fun p : SphereS2 × ClosedD2 => p.2.1) :=
        continuous_subtype_val.comp continuous_snd
      exact A.framing.continuous.comp (continuous_fst.prodMk
        (((continuous_const (y := ρ)).smul h).subtype_mk _))
    · exact hA_W p.1 (ρ • p.2.1) (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2])
  have hfr_inj : Function.Injective frFun := fun p₁ p₂ hEq => by
    have h1 := hF_inj
      (hA_W p₁.1 (ρ • p₁.2.1) (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]; nlinarith [mem_closedBall_zero_iff.mp p₁.2.2]))
      (hA_W p₂.1 (ρ • p₂.2.1) (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]; nlinarith [mem_closedBall_zero_iff.mp p₂.2.2]))
      hEq
    have h2 := hA_inj h1
    have hv : ρ • p₁.2.1 = ρ • p₂.2.1 := congrArg (fun z : SphereS2 × ClosedD2 => z.2.1) h2
    have hfst := congrArg (fun q : SphereS2 × ClosedD2 => q.1) h2
    exact Prod.ext hfst (Subtype.ext (smul_right_injective (Euc 2) hρ_pos.ne' hv))
  let A' : AnnularCInfFramedSphere M ∅ :=
    { framing := ⟨frFun, hfr_cont⟩
      disjoint_K := Set.disjoint_empty _
      locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, hfr_inj.injOn⟩
      extMap := extM
      contMDiffOn_extMap := hext_sm
      extMap_eq := fun θ v => by
        dsimp only [extM, frFun]
        have hθ1 : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
        rw [hθ1, inv_one, one_smul, hclampV_eq v.1 (mem_closedBall_zero_iff.mp v.2)]
        let w : ClosedD2 := ⟨ρ • v.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
          nlinarith [mem_closedBall_zero_iff.mp v.2]⟩
        exact congrArg F (A.extMap_eq θ w) }
  have hA'_reg : A'.IsRegular := fun θ => by
    let p₀ : M := A.core θ
    have hp₀_W : p₀ ∈ W := hA_W θ 0 (by rw [norm_zero]; positivity)
    let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))
    let sc : Euc4 →L[ℝ] Euc4 :=
      euc4ProdCLEStep2.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).prod
          (ρ • ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))) |>.comp euc4ProdCLEStep2.toContinuousLinearMap
    have hsc_bij : Function.Bijective sc := by
      have hinj : Function.Injective sc := fun a b hEq => by
        have h1 := euc4ProdCLEStep2.symm.injective hEq
        change ((euc4ToEuc2Prod a).1, ρ • (euc4ToEuc2Prod a).2) = ((euc4ToEuc2Prod b).1, ρ • (euc4ToEuc2Prod b).2) at h1
        have hfst := congrArg (fun q : Euc 2 × Euc 2 => q.1) h1
        have hsnd := congrArg (fun q : Euc 2 × Euc 2 => q.2) h1
        exact euc4ProdCLEStep2.injective (Prod.ext hfst (smul_right_injective (Euc 2) hρ_pos.ne' hsnd))
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let Φ_A : Euc4 → M := annularLocalFramedMap4D A θ
    let Φ_A' : Euc4 → M := annularLocalFramedMap4D A' θ
    have hΦA_pt : Φ_A z₀ = p₀ := by
      change A.extMap (sphereLocalParam4D θ (euc4ToEuc2Prod z₀).1, (euc4ToEuc2Prod z₀).2) = A.core θ
      dsimp only [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]
      exact A.extMap_eq θ ⟨0, mem_closedBall_self zero_le_one⟩
    have hΦA'_eq : (chartAt Euc4 (A'.core θ) ∘ Φ_A') =ᶠ[𝓝 z₀]
        (chartAt Euc4 (F p₀) ∘ F ∘ (chartAt Euc4 p₀).symm) ∘ (chartAt Euc4 p₀ ∘ Φ_A) ∘ sc := by
      have hsc_z0 : sc z₀ = z₀ := by
        dsimp only [sc, z₀]; simp [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ProdCLEStep2]
      have hsrc : ∀ᶠ z in 𝓝 z₀, Φ_A (sc z) ∈ (chartAt Euc4 p₀).source :=
        ((((contMDiff_annularLocalFramedMap4D A θ).contMDiffAt).continuousAt.comp sc.continuous.continuousAt).eventually
          (by change _ ∈ 𝓝 (Φ_A (sc z₀)); rw [hsc_z0, hΦA_pt]; exact (chartAt Euc4 p₀).open_source.mem_nhds (mem_chart_source Euc4 p₀)))
      have hsmall : ∀ᶠ z in 𝓝 z₀, ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by
        have hcont : Continuous (fun z : Euc4 => ‖(euc4ToEuc2Prod z).2‖) :=
          (continuous_snd.comp euc4ProdCLEStep2.continuous).norm
        filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds (by
          change ‖(euc4ToEuc2Prod z₀).2‖ < 1; simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4])] with z hz
        exact hz.le
      filter_upwards [hsrc, hsmall] with z hz_src hz_sm
      have hcore_eq : A'.core θ = F p₀ := by
        change F (A.framing (θ, ⟨ρ • 0, _⟩)) = F (A.framing (θ, ⟨0, mem_closedBall_self zero_le_one⟩))
        congr 2; exact Prod.ext rfl (Subtype.ext (by simp))
      have hnorm_p : ‖sphereLocalParam4D θ (euc4ToEuc2Prod z).1‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (sphereLocalParam4D_mem_sphere θ _)
      have hsc_eq : sc z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ • (euc4ToEuc2Prod z).2) := rfl
      change chartAt Euc4 (A'.core θ) (F (A.extMap (‖sphereLocalParam4D θ (euc4ToEuc2Prod z).1‖⁻¹ •
        sphereLocalParam4D θ (euc4ToEuc2Prod z).1, clampV (euc4ToEuc2Prod z).2))) = _
      rw [hcore_eq, hnorm_p, inv_one, one_smul, hclampV_eq _ hz_sm]
      have hsc_val : Φ_A (sc z) = A.extMap (sphereLocalParam4D θ (euc4ToEuc2Prod z).1, ρ • (euc4ToEuc2Prod z).2) := by
        change A.extMap (sphereLocalParam4D θ (euc4ToEuc2Prod (sc z)).1, (euc4ToEuc2Prod (sc z)).2) = _
        rw [hsc_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [← hsc_val]
      change chartAt Euc4 (F p₀) (F (Φ_A (sc z))) =
        chartAt Euc4 (F p₀) (F ((chartAt Euc4 p₀).symm (chartAt Euc4 p₀ (Φ_A (sc z)))))
      rw [(chartAt Euc4 p₀).left_inv hz_src]
    have hsc_z0 : sc z₀ = z₀ := by
      dsimp only [sc, z₀]; simp [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ProdCLEStep2]
    have hFch_diff : DifferentiableAt ℝ (chartAt Euc4 (F p₀) ∘ F ∘ (chartAt Euc4 p₀).symm) (chartAt Euc4 p₀ p₀) := by
      have hch1 := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) p₀
      have hch2 := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F p₀)
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 p₀).symm (chartAt Euc4 p₀ p₀) :=
        (contMDiffOn_symm_of_mem_maximalAtlas hch1).contMDiffAt
          ((chartAt Euc4 p₀).open_target.mem_nhds ((chartAt Euc4 p₀).map_source (mem_chart_source Euc4 p₀)))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F p₀ :=
        hF_sm.contMDiffAt (hW_open.mem_nhds hp₀_W)
      have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F p₀)) (F p₀) :=
        (contMDiffOn_of_mem_maximalAtlas hch2).contMDiffAt
          ((chartAt Euc4 (F p₀)).open_source.mem_nhds (mem_chart_source Euc4 (F p₀)))
      have hp := (chartAt Euc4 p₀).left_inv (mem_chart_source Euc4 p₀)
      have h2' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F
          ((chartAt Euc4 p₀).symm (chartAt Euc4 p₀ p₀)) := by rw [hp]; exact h2
      have h3' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F p₀))
          ((F ∘ (chartAt Euc4 p₀).symm) (chartAt Euc4 p₀ p₀)) := by simp only [Function.comp_apply, hp]; exact h3
      have hcomp := h3'.comp (chartAt Euc4 p₀ p₀) (h2'.comp _ h1)
      exact (contMDiffAt_iff_contDiffAt.mp hcomp).differentiableAt (by simp)
    have hΦA_diff : DifferentiableAt ℝ (chartAt Euc4 p₀ ∘ Φ_A) z₀ :=
      (contDiffAt_chart_annularLocalFramedMap4D A θ).differentiableAt (by simp)
    have hfd : fderiv ℝ (chartAt Euc4 (A'.core θ) ∘ Φ_A') z₀ =
        (fderiv ℝ (chartAt Euc4 (F p₀) ∘ F ∘ (chartAt Euc4 p₀).symm) (chartAt Euc4 p₀ p₀)).comp
          ((fderiv ℝ (chartAt Euc4 p₀ ∘ Φ_A) z₀).comp sc) := by
      rw [hΦA'_eq.fderiv_eq]
      have hd : DifferentiableAt ℝ (chartAt Euc4 p₀ ∘ Φ_A) (sc z₀) := by rw [hsc_z0]; exact hΦA_diff
      have hf : DifferentiableAt ℝ (chartAt Euc4 (F p₀) ∘ F ∘ (chartAt Euc4 p₀).symm)
          (((chartAt Euc4 p₀ ∘ Φ_A) ∘ sc) z₀) := by simp only [Function.comp_apply, hsc_z0, hΦA_pt]; exact hFch_diff
      have h1 := fderiv_comp z₀ hf (hd.comp z₀ sc.differentiableAt)
      have h2 := fderiv_comp z₀ hd sc.differentiableAt
      simp only [Function.comp_apply, hsc_z0, hΦA_pt, sc.fderiv] at h1 h2
      rw [h1, h2]
    rw [hfd]
    exact (hF_imm p₀ hp₀_W).comp ((hA_reg θ).comp hsc_bij)
  exact ⟨A', fun _ _ => rfl, hfr_inj, hA'_reg⟩

/-- `SphereS2` is infinite, so any finite subset `F ⊆ SphereS2` misses some point `θ ∈ SphereS2`. -/
lemma exists_sphereS2_not_mem_finite {F : Set SphereS2} (hF : F.Finite) :
    ∃ θ : SphereS2, θ ∉ F := by
  let g : ℝ → SphereS2 := fun t => ⟨WithLp.toLp 2 ![Real.cos t, Real.sin t, 0], by
    change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![Real.cos t, Real.sin t, 0] : Euc 3)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos t, Real.sin t, 0] : Euc 3)]⟩
  have hinj : Set.InjOn g (Set.Icc 0 1) := fun t₁ ht₁ t₂ ht₂ hEq => by
    have hcos : Real.cos t₁ = Real.cos t₂ := congrArg (fun z : SphereS2 => z.1 0) hEq
    exact Real.injOn_cos ⟨ht₁.1, ht₁.2.trans (by linarith [Real.two_le_pi])⟩
      ⟨ht₂.1, ht₂.2.trans (by linarith [Real.two_le_pi])⟩ hcos
  have hinf : (g '' Set.Icc (0 : ℝ) 1).Infinite :=
    (Set.Icc_infinite (zero_lt_one : (0 : ℝ) < 1)).image hinj
  obtain ⟨θ, _, hθF⟩ := hinf.exists_notMem_finite hF
  exact ⟨θ, hθF⟩

/-- Smooth image of an `AnnularCInfFramedSphere.core` under a `ManifoldSmoothIsotopy4D` has `IsSmooth2DTrace`. -/
lemma isSmooth2DTrace_manifoldIsotopy_annularCore
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (Ψ : ManifoldSmoothIsotopy4D M) (G : AnnularCInfFramedSphere M ∅) :
    IsSmooth2DTrace (Ψ.toGlobal.homeo 1 '' Set.range G.core) := by
  let Fp : Euc 2 → M := fun u => Ψ.toGlobal.homeo 1 (G.extMap (sphereS2HemispherePlus u, 0))
  let Fm : Euc 2 → M := fun u => Ψ.toGlobal.homeo 1 (G.extMap (sphereS2HemisphereMinus u, 0))
  have hFp : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ Fp :=
    Ψ.contMDiff_one.comp (G.contMDiffOn_extMap.comp_contMDiff
      (contDiff_sphereS2HemispherePlus.prodMk contDiff_const).contMDiff fun u =>
        mem_annularSphereDomain_of_sphere ⟨sphereS2HemispherePlus u, sphereS2HemispherePlus_mem_sphere u⟩ 0)
  have hFm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ Fm :=
    Ψ.contMDiff_one.comp (G.contMDiffOn_extMap.comp_contMDiff
      (contDiff_sphereS2HemisphereMinus.prodMk contDiff_const).contMDiff fun u =>
        mem_annularSphereDomain_of_sphere ⟨sphereS2HemisphereMinus u, sphereS2HemisphereMinus_mem_sphere u⟩ 0)
  have hsub : Ψ.toGlobal.homeo 1 '' Set.range G.core ⊆
      Fp '' Metric.closedBall (0 : Euc 2) 1 ∪ Fm '' Metric.closedBall (0 : Euc 2) 1 := by
    rintro _ ⟨_, ⟨θ, rfl⟩, rfl⟩
    rcases sphereS2_subset_hemisphere_cover θ with ⟨u, hu, hux⟩ | ⟨u, hu, hux⟩
    · left; refine ⟨u, hu, ?_⟩
      change Ψ.toGlobal.homeo 1 (G.extMap (sphereS2HemispherePlus u, 0)) = Ψ.toGlobal.homeo 1 (G.framing (θ, ⟨0, mem_closedBall_self zero_le_one⟩))
      rw [hux, G.extMap_eq θ ⟨0, mem_closedBall_self zero_le_one⟩]
    · right; refine ⟨u, hu, ?_⟩
      change Ψ.toGlobal.homeo 1 (G.extMap (sphereS2HemisphereMinus u, 0)) = Ψ.toGlobal.homeo 1 (G.framing (θ, ⟨0, mem_closedBall_self zero_le_one⟩))
      rw [hux, G.extMap_eq θ ⟨0, mem_closedBall_self zero_le_one⟩]
  exact isSmooth2DTrace_mono hsub
    ((isSmooth2DTrace_of_contMDiff_euc2 hFp _).union (isSmooth2DTrace_of_contMDiff_euc2 hFm _))


end Part2BSingleAnnularHandleSlide

#print axioms reparamUpperHalf_5d
#print axioms isOpenEmbedding_extendedBeltChartUpperHalfPeeled
#print axioms exists_global_annular_pushoff_persistence_4d
#print axioms exists_extendedBeltSmoothChart
#print axioms exists_local_surface_straighten_4d
#print axioms exists_local_surface_straighten_fix_x2_4d
#print axioms capRayMap_coord_smooth_and_bijective
#print axioms liftIsotopyToPeeledSlice
#print axioms liftIsotopyToPeeledSlice_apply_bot
#print axioms liftIsotopyToPeeledSlice_apply_outside
#print axioms pushForwardAnnularSphere4D

end Poincare4DModern.Outer
