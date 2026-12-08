import Poincare4DModern.DiffTop.SphereAndHandleHomology
import Poincare4DModern.DiffTop.InvarianceOfDomain4D
import Poincare4DModern.Core.SmoothGropeSurgeryAndKirby13_2

/-!
# CaseASep Module 08A1: Local Degree `±1` of Continuous Local Homeomorphisms & Box Extension
(`BKKPR15_16Stage4_SwarmP1AF3_CaseASep_08A1_LocalHomeoDegree4D`)

Zero-smoothness topological degree helpers supporting `CaseASep_08A2` and `CaseASep_08A`:
1. `caseASep08A_localSphereDegree_pm_one_of_localHomeo`: any `f : C(stdSphere k, stdSphere k)`
   acting as a homeomorphism `U ≃ₜ V` between open neighborhoods of `x` and `f x` has
   `localSphereDegree ∈ {1, -1}`.
2. `caseASep08A_stereo_localHomeo_of_open_injOn`: promotes any continuous injection `g : U_E → Euc4`
   (`U_E ⊆ Euc4` open, `g c₀ = 0`) to `localSphereDegree = ±1` via `InvarianceOfDomain4D`.
3. `caseASep08A_sphereExt` / `caseASep08A_sphereExt_degree_one`: global `S⁴ → S⁴` extension of
   `(u, v) ↦ f u - g v` agreeing with `L_neg(u, v) = (u, -v)` outside `{max ‖u‖ ‖v‖ ≥ 2}`, of
   exact Brouwer degree `+1` with zero extra zeros outside `OpenD2 × OpenD2`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter CategoryTheory
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical BigOperators

section LocalHomeoDegree

theorem caseASep08A_localSphereDegree_pm_one_of_localHomeo
    (k : ℕ) (hk : k ≠ 0) (f : C(stdSphere k, stdSphere k))
    (U V : Set (stdSphere k)) (hU : IsOpen U) (hV : IsOpen V)
    (x p : stdSphere k) (hxU : x ∈ U) (hpV : p ∈ V) (hfx : f x = p)
    (hpre : ∀ y ∈ U, f y = p → y = x)
    (eUV : (Set.univ \ Uᶜ : Set (stdSphere k)) ≃ₜ (Set.univ \ Vᶜ : Set (stdSphere k)))
    (heUV : ∀ y : (Set.univ \ Uᶜ : Set (stdSphere k)), (eUV y).1 = f y.1) :
    localSphereDegree k hk f U hU x hxU p hpre = 1 ∨
      localSphereDegree k hk f U hU x hxU p hpre = -1 := by
  let AU : Set (stdSphere k) := ({x}ᶜ : Set (stdSphere k)) \ Uᶜ
  let BU : Set (stdSphere k) := (Set.univ : Set (stdSphere k)) \ Uᶜ
  let AV : Set (stdSphere k) := ({p}ᶜ : Set (stdSphere k)) \ Vᶜ
  let BV : Set (stdSphere k) := (Set.univ : Set (stdSphere k)) \ Vᶜ
  have hABU : AU ⊆ BU := Set.sdiff_subset_sdiff_left (Set.subset_univ _)
  have hABV : AV ⊆ BV := Set.sdiff_subset_sdiff_left (Set.subset_univ _)
  have hfUV_A : ∀ a : AU, (eUV ⟨a.1, hABU a.2⟩).1 ∈ AV := by
    intro a
    refine ⟨?_, (eUV ⟨a.1, hABU a.2⟩).2.2⟩
    intro hEq
    have hfp : f a.1 = p := (heUV ⟨a.1, hABU a.2⟩).symm.trans hEq
    exact a.2.1 (hpre a.1 (by simpa using a.2.2) hfp)
  have hgVU_A : ∀ a : AV, (eUV.symm ⟨a.1, hABV a.2⟩).1 ∈ AU := by
    intro a
    refine ⟨?_, (eUV.symm ⟨a.1, hABV a.2⟩).2.2⟩
    intro hEq
    have h1 := heUV (eUV.symm ⟨a.1, hABV a.2⟩)
    rw [eUV.apply_symm_apply] at h1
    have hap : a.1 = p := by rw [h1, hEq, hfx]
    exact a.2.1 hap
  let hA : TopCat.of AU ≅ TopCat.of AV := TopCat.isoOfHomeo
    { toFun := fun a => ⟨(eUV ⟨a.1, hABU a.2⟩).1, hfUV_A a⟩
      invFun := fun a => ⟨(eUV.symm ⟨a.1, hABV a.2⟩).1, hgVU_A a⟩
      left_inv := fun a => Subtype.ext (by
        change (eUV.symm (eUV ⟨a.1, hABU a.2⟩)).1 = a.1
        exact congrArg Subtype.val (eUV.symm_apply_apply ⟨a.1, hABU a.2⟩))
      right_inv := fun a => Subtype.ext (by
        change (eUV (eUV.symm ⟨a.1, hABV a.2⟩)).1 = a.1
        exact congrArg Subtype.val (eUV.apply_symm_apply ⟨a.1, hABV a.2⟩))
      continuous_toFun := Continuous.subtype_mk
        (continuous_subtype_val.comp (eUV.continuous.comp (continuous_inclusion hABU))) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_subtype_val.comp (eUV.symm.continuous.comp (continuous_inclusion hABV))) _ }
  let hB : TopCat.of BU ≅ TopCat.of BV := TopCat.isoOfHomeo eUV
  let fUV : C(BU, BV) := ⟨eUV, eUV.continuous⟩
  let isoPair : topSSetPair hABU ≅ topSSetPair hABV :=
    { hom := pairMapToSSetPairHom hABU hABV fUV hfUV_A
      inv := SSetPair.homMk (TopCat.toSSet.map hA.inv) (TopCat.toSSet.map hB.inv) (by
        change TopCat.toSSet.map hA.inv ≫ TopCat.toSSet.map _ =
          TopCat.toSSet.map _ ≫ TopCat.toSSet.map hB.inv
        rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp]; congr 1)
      hom_inv_id := by
        ext m σ
        · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) (TopCat.toSSet.mapIso hA).hom_inv_id)
        · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) (TopCat.toSSet.mapIso hB).hom_inv_id)
      inv_hom_id := by
        ext m σ
        · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) (TopCat.toSSet.mapIso hA).inv_hom_id)
        · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) (TopCat.toSSet.mapIso hB).inv_hom_id) }
  have hIsoUV : IsIso (relHMap hABU hABV fUV hfUV_A k) :=
    inferInstanceAs (IsIso (((SSetPair.homologyFunctor ZAb₀ k).mapIso isoPair).hom))
  let inclV : C(BV, (Set.univ : Set (stdSphere k))) :=
    ⟨fun y => ⟨y.1, trivial⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  have hinclV_A : ∀ a : AV, (inclV ⟨a.1, hABV a.2⟩).1 ∈ ({p}ᶜ : Set (stdSphere k)) := fun a => a.2.1
  have hIsoIncl : IsIso (relHMap hABV (Set.subset_univ ({p}ᶜ : Set (stdSphere k))) inclV hinclV_A k) :=
    isIso_sphereLocalExcision k p V hV hpV k
  let fLoc : C(BU, (Set.univ : Set (stdSphere k))) :=
    ⟨fun y => ⟨f y.1, trivial⟩, Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _⟩
  have hfLocA : ∀ a : AU, (fLoc ⟨a.1, hABU a.2⟩).1 ∈ ({p}ᶜ : Set (stdSphere k)) :=
    fun a hfp => a.2.1 (hpre a.1 (by simpa using a.2.2) hfp)
  have hcomp_eq : inclV.comp fUV = fLoc := ContinuousMap.ext fun y => Subtype.ext (heUV y)
  have hMap_eq :
      relHMap hABU (Set.subset_univ ({p}ᶜ : Set (stdSphere k))) fLoc hfLocA k =
        relHMap hABU hABV fUV hfUV_A k ≫
          relHMap hABV (Set.subset_univ ({p}ᶜ : Set (stdSphere k))) inclV hinclV_A k := by
    rw [← relHMap_comp hABU hABV (Set.subset_univ _) fUV hfUV_A inclV hinclV_A k]
    unfold relHMap
    exact congrArg (fun φ => SSetPair.homologyMap φ ZAb₀ k)
      (pairMapToSSetPairHom_congr hABU (Set.subset_univ _) hcomp_eq.symm hfLocA _)
  have hIsoMap : IsIso (relHMap hABU (Set.subset_univ ({p}ᶜ : Set (stdSphere k))) fLoc hfLocA k) := by
    rw [hMap_eq]; infer_instance
  let eGen : ZAb₀ ≅ relH (Set.subset_univ ({x}ᶜ : Set (stdSphere k))) k :=
    (sphereHomologyTopIsoZ k hk).symm.trans (sphereToPointRelHIso k hk x)
  have hisoExc := isIso_sphereLocalExcision k x U hU hxU k
  let eExc : relH hABU k ≅ relH (Set.subset_univ ({x}ᶜ : Set (stdSphere k))) k :=
    @asIso _ _ _ _ _ hisoExc
  let eTgt : relH (Set.subset_univ ({p}ᶜ : Set (stdSphere k))) k ≅ ZAb₀ :=
    (sphereToPointRelHIso k hk p).symm.trans (sphereHomologyTopIsoZ k hk)
  let m : ZAb₀ ⟶ ZAb₀ :=
    eGen.hom ≫ eExc.inv ≫
      relHMap hABU (Set.subset_univ ({p}ᶜ : Set (stdSphere k))) fLoc hfLocA k ≫ eTgt.hom
  have hIsom : IsIso m := by dsimp only [m]; infer_instance
  let φ : ZAb₀ ≅ ZAb₀ := @asIso _ _ _ _ _ hIsom
  have hmul : φ.hom.hom (1 : ℤ) * φ.inv.hom (1 : ℤ) = 1 := by
    have h1 : (φ.hom ≫ φ.inv).hom (1 : ℤ) = 1 := by rw [φ.hom_inv_id]; rfl
    change φ.inv.hom (φ.hom.hom (1 : ℤ)) = 1 at h1
    rw [addMonoidHom_int_apply φ.inv.hom (φ.hom.hom 1)] at h1
    exact h1
  exact Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨φ.inv.hom 1, hmul.symm⟩)

lemma caseASep08A_stereoInv_isOpen_image (W : Set Euc4) (hW : IsOpen W) :
    IsOpen (stereoInv 4 '' W) := by
  have hNS_open : IsOpen {z : stdSphere 4 | z ≠ southPole 4} := isClosed_singleton.isOpen_compl
  have hEq : stereoInv 4 '' W =
      (Subtype.val : {z : stdSphere 4 // z ≠ southPole 4} → stdSphere 4) ''
        ((stereoHomeo 4) ⁻¹' W) := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨stereoInv 4 w, stereoInv_ne_southPole 4 w⟩,
        by simpa [stereoHomeo, stereoFwd_stereoInv], rfl⟩
    · rintro ⟨⟨z, hz⟩, hzw, rfl⟩
      exact ⟨stereoFwd 4 ⟨z, hz⟩, hzw, stereoInv_stereoFwd 4 ⟨z, hz⟩⟩
  rw [hEq]
  exact hNS_open.isOpenMap_subtype_val _ (hW.preimage (stereoHomeo 4).continuous)

theorem caseASep08A_stereo_localHomeo_of_open_injOn
    (f : C(stdSphere 4, stdSphere 4))
    (g : Euc4 → Euc4) (U_E : Set Euc4) (hUE_open : IsOpen U_E)
    (c₀ : Euc4) (hc₀ : c₀ ∈ U_E) (hg_cont : ContinuousOn g U_E) (hg_inj : Set.InjOn g U_E)
    (hg0 : g c₀ = 0)
    (hf_eq : ∀ y ∈ U_E, f (stereoInv 4 y) = stereoInv 4 (g y)) :
    let U : Set (stdSphere 4) := stereoInv 4 '' U_E
    ∃ (hU : IsOpen U) (hpre : ∀ z ∈ U, f z = northPole 4 → z = stereoInv 4 c₀),
      localSphereDegree 4 (by decide) f U hU (stereoInv 4 c₀) ⟨c₀, hc₀, rfl⟩ (northPole 4) hpre = 1 ∨
        localSphereDegree 4 (by decide) f U hU (stereoInv 4 c₀) ⟨c₀, hc₀, rfl⟩ (northPole 4) hpre = -1 := by
  intro U
  have hU_open : IsOpen U := caseASep08A_stereoInv_isOpen_image U_E hUE_open
  let V_E : Set Euc4 := g '' U_E
  have hVE_open : IsOpen V_E := invariance_of_domain_open_map g U_E hUE_open hg_cont hg_inj
  let V : Set (stdSphere 4) := stereoInv 4 '' V_E
  have hV_open : IsOpen V := caseASep08A_stereoInv_isOpen_image V_E hVE_open
  have hfx : f (stereoInv 4 c₀) = northPole 4 := by rw [hf_eq c₀ hc₀, hg0, stereoInv_zero]
  have hpV : northPole 4 ∈ V := ⟨0, ⟨c₀, hc₀, hg0⟩, stereoInv_zero 4⟩
  have hStereo_inj : Function.Injective (stereoInv 4) := fun a b h => by
    have h1 : (⟨stereoInv 4 a, stereoInv_ne_southPole 4 a⟩ : {z : stdSphere 4 // z ≠ southPole 4}) =
        ⟨stereoInv 4 b, stereoInv_ne_southPole 4 b⟩ := Subtype.ext h
    simpa [stereoFwd_stereoInv] using congrArg (stereoFwd 4) h1
  have hpre : ∀ z ∈ U, f z = northPole 4 → z = stereoInv 4 c₀ := by
    rintro z ⟨y, hy, rfl⟩ hfz
    rw [hf_eq y hy, ← stereoInv_zero 4] at hfz
    exact congrArg (stereoInv 4) (hg_inj hy hc₀ ((hStereo_inj hfz).trans hg0.symm))
  let e_E_fun : U_E → V_E := fun y => ⟨g y.1, ⟨y.1, y.2, rfl⟩⟩
  have he_E_bij : Function.Bijective e_E_fun :=
    ⟨fun a b hab => Subtype.ext (hg_inj a.2 b.2 (congrArg Subtype.val hab)),
     fun ⟨_, ⟨y, hy, rfl⟩⟩ => ⟨⟨y, hy⟩, rfl⟩⟩
  let e_E_equiv : U_E ≃ V_E := Equiv.ofBijective e_E_fun he_E_bij
  have he_E_inv_cont : Continuous e_E_equiv.symm := by
    rw [continuous_def]
    intro W hW
    obtain ⟨W_o, hWo_open, hW_eq⟩ := isOpen_induced_iff.mp hW
    have hImg_open : IsOpen (g '' (W_o ∩ U_E)) :=
      invariance_of_domain_open_map g (W_o ∩ U_E) (hWo_open.inter hUE_open)
        (hg_cont.mono inter_subset_right) (hg_inj.mono inter_subset_right)
    have hPre_eq : e_E_equiv.symm ⁻¹' W = (Subtype.val : V_E → Euc4) ⁻¹' (g '' (W_o ∩ U_E)) := by
      ext v; constructor
      · intro hv
        have hy_mem : (e_E_equiv.symm v).1 ∈ W_o := by rwa [← hW_eq] at hv
        exact ⟨(e_E_equiv.symm v).1, ⟨hy_mem, (e_E_equiv.symm v).2⟩,
          congrArg Subtype.val (e_E_equiv.apply_symm_apply v)⟩
      · rintro ⟨w, ⟨hwO, hwU⟩, hgw⟩
        have hSym : e_E_equiv.symm v = ⟨w, hwU⟩ := by
          rw [← (Subtype.ext hgw : e_E_equiv ⟨w, hwU⟩ = v), e_E_equiv.symm_apply_apply]
        rw [Set.mem_preimage, hSym, ← hW_eq]; exact hwO
    rw [hPre_eq]
    exact hImg_open.preimage continuous_subtype_val
  let e_E : U_E ≃ₜ V_E :=
    { toEquiv := e_E_equiv
      continuous_toFun := Continuous.subtype_mk
        (hg_cont.comp_continuous continuous_subtype_val fun y => y.2) _
      continuous_invFun := he_E_inv_cont }
  have hSubU (z : (Set.univ \ Uᶜ : Set (stdSphere 4))) : z.1 ≠ southPole 4 := by
    have hzU : z.1 ∈ U := by simpa using z.2.2
    rcases hzU with ⟨w, _, hEq⟩; rw [← hEq]; exact stereoInv_ne_southPole 4 w
  have hSubV (z : (Set.univ \ Vᶜ : Set (stdSphere 4))) : z.1 ≠ southPole 4 := by
    have hzV : z.1 ∈ V := by simpa using z.2.2
    rcases hzV with ⟨w, _, hEq⟩; rw [← hEq]; exact stereoInv_ne_southPole 4 w
  have hsU_mem (z : (Set.univ \ Uᶜ : Set (stdSphere 4))) : stereoFwd 4 ⟨z.1, hSubU z⟩ ∈ U_E := by
    have hzU : z.1 ∈ U := by simpa using z.2.2
    rcases hzU with ⟨w, hw, hEq⟩
    have h1 : (⟨z.1, hSubU z⟩ : {q : stdSphere 4 // q ≠ southPole 4}) =
        ⟨stereoInv 4 w, stereoInv_ne_southPole 4 w⟩ := Subtype.ext hEq.symm
    rw [h1, stereoFwd_stereoInv]; exact hw
  have hsV_mem (z : (Set.univ \ Vᶜ : Set (stdSphere 4))) : stereoFwd 4 ⟨z.1, hSubV z⟩ ∈ V_E := by
    have hzV : z.1 ∈ V := by simpa using z.2.2
    rcases hzV with ⟨w, hw, hEq⟩
    have h1 : (⟨z.1, hSubV z⟩ : {q : stdSphere 4 // q ≠ southPole 4}) =
        ⟨stereoInv 4 w, stereoInv_ne_southPole 4 w⟩ := Subtype.ext hEq.symm
    rw [h1, stereoFwd_stereoInv]; exact hw
  let sU : (Set.univ \ Uᶜ : Set (stdSphere 4)) ≃ₜ U_E :=
    { toFun := fun z => ⟨stereoFwd 4 ⟨z.1, hSubU z⟩, hsU_mem z⟩
      invFun := fun y => ⟨stereoInv 4 y.1, ⟨trivial, by simp [U]; exact ⟨y.1, y.2, rfl⟩⟩⟩
      left_inv := fun z => Subtype.ext (stereoInv_stereoFwd 4 ⟨z.1, hSubU z⟩)
      right_inv := fun y => Subtype.ext (stereoFwd_stereoInv 4 y.1)
      continuous_toFun := Continuous.subtype_mk
        ((continuous_stereoFwd 4).comp (continuous_subtype_val.subtype_mk hSubU)) hsU_mem
      continuous_invFun := Continuous.subtype_mk
        ((continuous_stereoInv 4).comp continuous_subtype_val) _ }
  let sV : (Set.univ \ Vᶜ : Set (stdSphere 4)) ≃ₜ V_E :=
    { toFun := fun z => ⟨stereoFwd 4 ⟨z.1, hSubV z⟩, hsV_mem z⟩
      invFun := fun y => ⟨stereoInv 4 y.1, ⟨trivial, by simp [V]; exact ⟨y.1, y.2, rfl⟩⟩⟩
      left_inv := fun z => Subtype.ext (stereoInv_stereoFwd 4 ⟨z.1, hSubV z⟩)
      right_inv := fun y => Subtype.ext (stereoFwd_stereoInv 4 y.1)
      continuous_toFun := Continuous.subtype_mk
        ((continuous_stereoFwd 4).comp (continuous_subtype_val.subtype_mk hSubV)) hsV_mem
      continuous_invFun := Continuous.subtype_mk
        ((continuous_stereoInv 4).comp continuous_subtype_val) _ }
  let eUV := (sU.trans e_E).trans sV.symm
  have heUV : ∀ y : (Set.univ \ Uᶜ : Set (stdSphere 4)), (eUV y).1 = f y.1 := by
    intro y
    change stereoInv 4 (g (sU y).1) = f y.1
    rw [← hf_eq (sU y).1 (sU y).2]
    exact congrArg f (stereoInv_stereoFwd 4 ⟨y.1, hSubU y⟩)
  exact ⟨hU_open, hpre, caseASep08A_localSphereDegree_pm_one_of_localHomeo 4 (by decide) f U V
    hU_open hV_open (stereoInv 4 c₀) (northPole 4) ⟨c₀, hc₀, rfl⟩ hpV hfx hpre eUV heUV⟩

end LocalHomeoDegree

section BoxExtension

def caseASep08A_Lneg : EucN 4 ≃ₗ[ℝ] EucN 4 where
  toFun z := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, -(euc4ToEuc2Prod z).2)
  invFun z := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, -(euc4ToEuc2Prod z).2)
  map_add' x y := by ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod]
  left_inv z := by simp [euc4ToEuc2Prod_euc2ProdToEuc4, euc2ProdToEuc4_euc4ToEuc2Prod]
  right_inv z := by simp [euc4ToEuc2Prod_euc2ProdToEuc4, euc2ProdToEuc4_euc4ToEuc2Prod]

lemma caseASep08A_det_Lneg_pos : 0 < LinearMap.det caseASep08A_Lneg.toLinearMap := by
  let b : Module.Basis (Fin 4) ℝ (EucN 4) := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hdet : LinearMap.det caseASep08A_Lneg.toLinearMap =
      Matrix.det (LinearMap.toMatrix b b caseASep08A_Lneg.toLinearMap) :=
    (LinearMap.det_toMatrix b caseASep08A_Lneg.toLinearMap).symm
  rw [hdet]
  have hM : LinearMap.toMatrix b b caseASep08A_Lneg.toLinearMap =
      Matrix.diagonal ![(1 : ℝ), 1, -1, -1] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [b, caseASep08A_Lneg, euc2ProdToEuc4, euc4ToEuc2Prod, Matrix.diagonal]
  rw [hM, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

def caseASep08A_boxRad (x : Euc4) : ℝ := max ‖euc4FstCLM x‖ ‖euc4SndCLM x‖

def caseASep08A_projD2 (w : Euc 2) (r : ℝ) (hr : ‖w‖ ≤ r) : ClosedD2 :=
  ⟨(max 1 r)⁻¹ • w, mem_closedBall_zero_iff.mpr (by
    have h1 : 0 < max 1 r := lt_of_lt_of_le zero_lt_one (le_max_left 1 r)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1.le), inv_mul_le_iff₀ h1, mul_one]
    exact hr.trans (le_max_right 1 r))⟩

def caseASep08A_extMap (f g : C(ClosedD2, Euc2 × Euc2)) (x : Euc4) : Euc4 :=
  let u := euc4FstCLM x
  let v := euc4SndCLM x
  let r := caseASep08A_boxRad x
  let t : ℝ := max 0 (min 1 (2 - r))
  let uD := caseASep08A_projD2 u r (le_max_left _ _)
  let vD := caseASep08A_projD2 v r (le_max_right _ _)
  euc2ProdToEuc4
    ((1 - t) • u + t • ((f uD).1 - (g vD).1),
     t • ((f uD).2 - (g vD).2) - (1 - t) • v)

lemma caseASep08A_extMap_continuous (f g : C(ClosedD2, Euc2 × Euc2)) :
    Continuous (caseASep08A_extMap f g) := by
  have hr_cont : Continuous caseASep08A_boxRad :=
    (euc4FstCLM.continuous.norm).max (euc4SndCLM.continuous.norm)
  have hinv_cont : Continuous (fun x : Euc4 => (max 1 (caseASep08A_boxRad x))⁻¹) :=
    (continuous_const.max hr_cont).inv₀ fun x =>
      ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
  have huD : Continuous (fun x : Euc4 => caseASep08A_projD2 (euc4FstCLM x) (caseASep08A_boxRad x) (le_max_left _ _)) :=
    Continuous.subtype_mk (hinv_cont.smul euc4FstCLM.continuous) _
  have hvD : Continuous (fun x : Euc4 => caseASep08A_projD2 (euc4SndCLM x) (caseASep08A_boxRad x) (le_max_right _ _)) :=
    Continuous.subtype_mk (hinv_cont.smul euc4SndCLM.continuous) _
  have ht : Continuous (fun x : Euc4 => max (0 : ℝ) (min 1 (2 - caseASep08A_boxRad x))) :=
    continuous_const.max (continuous_const.min (continuous_const.sub hr_cont))
  exact continuous_euc2ProdToEuc4.comp
    ((((continuous_const.sub ht).smul euc4FstCLM.continuous).add
      (ht.smul ((continuous_fst.comp (f.continuous.comp huD)).sub
        (continuous_fst.comp (g.continuous.comp hvD))))).prodMk
      ((ht.smul ((continuous_snd.comp (f.continuous.comp huD)).sub
        (continuous_snd.comp (g.continuous.comp hvD)))).sub
        ((continuous_const.sub ht).smul euc4SndCLM.continuous)))

lemma caseASep08A_extMap_on_box (f g : C(ClosedD2, Euc2 × Euc2)) (u v : ClosedD2) :
    caseASep08A_extMap f g (euc2ProdToEuc4 (u.1, v.1)) =
      euc2ProdToEuc4 ((f u).1 - (g v).1, (f u).2 - (g v).2) := by
  have hu : euc4FstCLM (euc2ProdToEuc4 (u.1, v.1)) = u.1 := by simp [euc4FstCLM]
  have hv : euc4SndCLM (euc2ProdToEuc4 (u.1, v.1)) = v.1 := by simp [euc4SndCLM]
  have hr : caseASep08A_boxRad (euc2ProdToEuc4 (u.1, v.1)) ≤ 1 := by
    unfold caseASep08A_boxRad; rw [hu, hv]
    exact max_le (mem_closedBall_zero_iff.mp u.2) (mem_closedBall_zero_iff.mp v.2)
  have hmax1 : max 1 (caseASep08A_boxRad (euc2ProdToEuc4 (u.1, v.1))) = 1 := max_eq_left hr
  have ht1 : max (0 : ℝ) (min 1 (2 - caseASep08A_boxRad (euc2ProdToEuc4 (u.1, v.1)))) = 1 := by
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have huD : caseASep08A_projD2 (euc4FstCLM (euc2ProdToEuc4 (u.1, v.1)))
      (caseASep08A_boxRad (euc2ProdToEuc4 (u.1, v.1))) (le_max_left _ _) = u := by
    apply Subtype.ext; dsimp only [caseASep08A_projD2]; rw [hmax1, hu]; simp
  have hvD : caseASep08A_projD2 (euc4SndCLM (euc2ProdToEuc4 (u.1, v.1)))
      (caseASep08A_boxRad (euc2ProdToEuc4 (u.1, v.1))) (le_max_right _ _) = v := by
    apply Subtype.ext; dsimp only [caseASep08A_projD2]; rw [hmax1, hv]; simp
  unfold caseASep08A_extMap; dsimp only; rw [ht1, huD, hvD]; simp

lemma caseASep08A_extMap_outside_two (f g : C(ClosedD2, Euc2 × Euc2))
    {x : Euc4} (hx : 2 ≤ caseASep08A_boxRad x) :
    caseASep08A_extMap f g x = caseASep08A_Lneg x := by
  have ht0 : max (0 : ℝ) (min 1 (2 - caseASep08A_boxRad x)) = 0 := by
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  unfold caseASep08A_extMap caseASep08A_Lneg; dsimp only; rw [ht0]; simp [euc4FstCLM, euc4SndCLM]

lemma caseASep08A_boxRad_ge_two_of_norm_ge_four {x : Euc4} (hx : 4 ≤ ‖x‖) :
    2 ≤ caseASep08A_boxRad x := by
  by_contra hlt; push Not at hlt
  have h1 : ‖euc4FstCLM x‖ < 2 := lt_of_le_of_lt (le_max_left _ _) hlt
  have h2 : ‖euc4SndCLM x‖ < 2 := lt_of_le_of_lt (le_max_right _ _) hlt
  have hsq : ‖x‖ ^ 2 = ‖euc4FstCLM x‖ ^ 2 + ‖euc4SndCLM x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
  nlinarith [norm_nonneg (euc4FstCLM x), norm_nonneg (euc4SndCLM x)]

lemma caseASep08A_extMap_ne_zero_of_boxRad_ge_one
    (f g : C(ClosedD2, Euc2 × Euc2))
    (hf_bdy : ∀ u : ClosedD2, ‖(u : Euc 2)‖ = 1 → f u = (u.1, 0))
    (hg_bdy : ∀ v : ClosedD2, ‖(v : Euc 2)‖ = 1 → g v = (0, v.1))
    (hf_small : ∀ u : ClosedD2, ‖(f u).2‖ < 1)
    (hg_small : ∀ v : ClosedD2, ‖(g v).1‖ < 1)
    {x : Euc4} (hx : 1 ≤ caseASep08A_boxRad x) :
    caseASep08A_extMap f g x ≠ 0 := by
  intro h0
  let u := euc4FstCLM x
  let v := euc4SndCLM x
  let r := caseASep08A_boxRad x
  let t : ℝ := max 0 (min 1 (2 - r))
  let uD := caseASep08A_projD2 u r (le_max_left _ _)
  let vD := caseASep08A_projD2 v r (le_max_right _ _)
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hmaxr : max 1 r = r := max_eq_right hx
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hx
  have hfst_prod : ∀ p : Euc 2 × Euc 2, euc4FstCLM (euc2ProdToEuc4 p) = p.1 := fun p => by
    simp [euc4FstCLM]
  have hsnd_prod : ∀ p : Euc 2 × Euc 2, euc4SndCLM (euc2ProdToEuc4 p) = p.2 := fun p => by
    simp [euc4SndCLM]
  have h1 : (1 - t) • u + t • ((f uD).1 - (g vD).1) = 0 := by
    have h := congrArg euc4FstCLM h0
    dsimp only [caseASep08A_extMap] at h
    rwa [hfst_prod, map_zero] at h
  have h2 : t • ((f uD).2 - (g vD).2) - (1 - t) • v = 0 := by
    have h := congrArg euc4SndCLM h0
    dsimp only [caseASep08A_extMap] at h
    rwa [hsnd_prod, map_zero] at h
  rcases max_choice ‖u‖ ‖v‖ with hru | hrv
  · have hru' : r = ‖u‖ := hru
    have huD_norm : ‖(uD : Euc 2)‖ = 1 := by
      change ‖(max 1 r)⁻¹ • u‖ = 1
      rw [hmaxr, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), ← hru',
        inv_mul_cancel₀ hr_pos.ne']
    rw [hf_bdy uD huD_norm] at h1
    have hcomb : (1 - t) • u + t • (uD.1 - (g vD).1) = ((1 - t) * r + t) • uD.1 - t • (g vD).1 := by
      have hu_eq : u = r • uD.1 := by
        change u = r • ((max 1 r)⁻¹ • u)
        rw [hmaxr, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      conv_lhs => rw [hu_eq]
      rw [smul_sub, smul_smul, ← add_sub_assoc, ← add_smul]
    rw [hcomb, sub_eq_zero] at h1
    have hn := congrArg norm h1
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by nlinarith), huD_norm, mul_one,
      Real.norm_of_nonneg ht0] at hn
    by_cases htz : t = 0
    · rw [htz] at hn; linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htz)
      have hglt : t * ‖(g vD).1‖ < t := by nlinarith [hg_small vD]
      nlinarith
  · have hrv' : r = ‖v‖ := hrv
    have hvD_norm : ‖(vD : Euc 2)‖ = 1 := by
      change ‖(max 1 r)⁻¹ • v‖ = 1
      rw [hmaxr, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), ← hrv',
        inv_mul_cancel₀ hr_pos.ne']
    rw [hg_bdy vD hvD_norm] at h2
    have hcomb : t • ((f uD).2 - vD.1) - (1 - t) • v = t • (f uD).2 - ((1 - t) * r + t) • vD.1 := by
      have hv_eq : v = r • vD.1 := by
        change v = r • ((max 1 r)⁻¹ • v)
        rw [hmaxr, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      conv_lhs => rw [hv_eq]
      rw [smul_sub, smul_smul, sub_sub, ← add_smul, add_comm t]
    rw [hcomb, sub_eq_zero] at h2
    have hn := congrArg norm h2
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0,
      Real.norm_of_nonneg (by nlinarith), hvD_norm, mul_one] at hn
    by_cases htz : t = 0
    · rw [htz] at hn; linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htz)
      have hflt : t * ‖(f uD).2‖ < t := by nlinarith [hf_small uD]
      nlinarith

private def caseASep08A_sphereHomotopy (f g : C(ClosedD2, Euc2 × Euc2)) :
    C(unitInterval × stdSphere 4, stdSphere 4) where
  toFun p :=
    if h : p.2 ≠ southPole 4 then
      let x := stereoFwd 4 ⟨p.2, h⟩
      stereoInv 4 ((1 - (p.1 : ℝ)) • caseASep08A_extMap f g x + (p.1 : ℝ) • caseASep08A_Lneg x)
    else southPole 4
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨s₀, z₀⟩
    by_cases hz : z₀ ≠ southPole 4
    · have hev : (fun p : unitInterval × stdSphere 4 =>
          if h : p.2 ≠ southPole 4 then
            let x := stereoFwd 4 ⟨p.2, h⟩
            stereoInv 4 ((1 - (p.1 : ℝ)) • caseASep08A_extMap f g x + (p.1 : ℝ) • caseASep08A_Lneg x)
          else southPole 4) =ᶠ[𝓝 (s₀, z₀)]
          fun p : unitInterval × stdSphere 4 =>
            let x := (1 + p.2.1 (Fin.last 4))⁻¹ • initEuc 4 p.2.1
            stereoInv 4 ((1 - (p.1 : ℝ)) • caseASep08A_extMap f g x + (p.1 : ℝ) • caseASep08A_Lneg x) := by
        filter_upwards [(isOpen_univ.prod isClosed_singleton.isOpen_compl).mem_nhds ⟨trivial, hz⟩] with p hp
        exact dite_eq_left hp.2
      rw [continuousAt_congr hev]
      have hlast : ContinuousAt (fun p : unitInterval × stdSphere 4 => 1 + p.2.1 (Fin.last 4)) (s₀, z₀) :=
        (continuous_const.add
          ((PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) (Fin.last 4)).comp
            (continuous_subtype_val.comp continuous_snd))).continuousAt
      have hx_cont : ContinuousAt (fun p : unitInterval × stdSphere 4 =>
          (1 + p.2.1 (Fin.last 4))⁻¹ • initEuc 4 p.2.1) (s₀, z₀) :=
        (hlast.inv₀ (ne_of_gt (one_add_last_pos_of_ne_southPole hz))).smul
          ((continuous_initEuc 4).comp (continuous_subtype_val.comp continuous_snd)).continuousAt
      exact (continuous_stereoInv 4).continuousAt.comp
        ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousAt).smul
          ((caseASep08A_extMap_continuous f g).continuousAt.comp hx_cont)).add
          (((continuous_subtype_val.comp continuous_fst).continuousAt).smul
            (caseASep08A_Lneg.toLinearMap.continuous_of_finiteDimensional.continuousAt.comp hx_cont)))
    · push Not at hz; subst hz
      let W : Set (stdSphere 4) := {z : stdSphere 4 | z.1 (Fin.last 4) < -15 / 17}
      have hW_open : IsOpen W :=
        isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) (Fin.last 4)).comp continuous_subtype_val)
          continuous_const
      have hSW : southPole 4 ∈ W := by simp [W, southPole]; norm_num
      have hev : (fun p : unitInterval × stdSphere 4 =>
          if h : p.2 ≠ southPole 4 then
            let x := stereoFwd 4 ⟨p.2, h⟩
            stereoInv 4 ((1 - (p.1 : ℝ)) • caseASep08A_extMap f g x + (p.1 : ℝ) • caseASep08A_Lneg x)
          else southPole 4) =ᶠ[𝓝 (s₀, southPole 4)]
          fun p : unitInterval × stdSphere 4 => stereoLift 4 caseASep08A_Lneg p.2 := by
        filter_upwards [(isOpen_univ.prod hW_open).mem_nhds ⟨trivial, hSW⟩] with p hp
        by_cases hne : p.2 ≠ southPole 4
        · have hp2 : p.2.1 (Fin.last 4) < -15 / 17 := hp.2
          have ht_pos : 0 < 1 + p.2.1 (Fin.last 4) := one_add_last_pos_of_ne_southPole hne
          have hnorm : ‖p.2.1‖ = 1 := by
            simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using p.2.2
          have hinit_sq : ‖initEuc 4 p.2.1‖ ^ 2 = 1 - (p.2.1 (Fin.last 4)) ^ 2 := by
            have := norm_sq_eq_init_add_last 4 p.2.1; rw [hnorm, one_pow] at this; linarith
          have hfwd_sq : ‖stereoFwd 4 ⟨p.2, hne⟩‖ ^ 2 =
              (1 - p.2.1 (Fin.last 4)) / (1 + p.2.1 (Fin.last 4)) := by
            change ‖(1 + p.2.1 (Fin.last 4))⁻¹ • initEuc 4 p.2.1‖ ^ 2 = _
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), mul_pow, inv_pow, hinit_sq]
            field_simp [ht_pos.ne']; ring
          have hge4 : 4 ≤ ‖stereoFwd 4 ⟨p.2, hne⟩‖ := by
            have h16 : (16 : ℝ) ≤ ‖stereoFwd 4 ⟨p.2, hne⟩‖ ^ 2 := by
              rw [hfwd_sq, le_div_iff₀ ht_pos]; linarith
            nlinarith [norm_nonneg (stereoFwd 4 ⟨p.2, hne⟩)]
          have heq := caseASep08A_extMap_outside_two f g (caseASep08A_boxRad_ge_two_of_norm_ge_four hge4)
          rw [dite_eq_left hne]
          change stereoInv 4 ((1 - (p.1 : ℝ)) • caseASep08A_extMap f g (stereoFwd 4 ⟨p.2, hne⟩) +
            (p.1 : ℝ) • caseASep08A_Lneg (stereoFwd 4 ⟨p.2, hne⟩)) =
            (if h : p.2 ≠ southPole 4 then stereoInv 4 (caseASep08A_Lneg (stereoFwd 4 ⟨p.2, h⟩)) else southPole 4)
          rw [dite_eq_left hne, heq, ← add_smul, sub_add_cancel, one_smul]
        · simp [hne, stereoLift]
      rw [continuousAt_congr hev]
      exact ((stereoLift 4 caseASep08A_Lneg).continuous.comp continuous_snd).continuousAt

def caseASep08A_sphereExt (f g : C(ClosedD2, Euc2 × Euc2)) : C(stdSphere 4, stdSphere 4) where
  toFun z := caseASep08A_sphereHomotopy f g (0, z)
  continuous_toFun := (caseASep08A_sphereHomotopy f g).continuous.comp (continuous_const.prodMk continuous_id)

lemma caseASep08A_sphereExt_eq_stereoInv (f g : C(ClosedD2, Euc2 × Euc2)) (x : Euc4) :
    caseASep08A_sphereExt f g (stereoInv 4 x) = stereoInv 4 (caseASep08A_extMap f g x) := by
  change (if h : stereoInv 4 x ≠ southPole 4 then _ else southPole 4) = _
  rw [dite_eq_left (stereoInv_ne_southPole 4 x), stereoFwd_stereoInv]; simp

lemma caseASep08A_sphereExt_southPole (f g : C(ClosedD2, Euc2 × Euc2)) :
    caseASep08A_sphereExt f g (southPole 4) = southPole 4 := by
  change (if h : southPole 4 ≠ southPole 4 then _ else southPole 4) = southPole 4; simp

theorem caseASep08A_sphereExt_degree_one (f g : C(ClosedD2, Euc2 × Euc2)) :
    sphereDegree 4 (by decide) (caseASep08A_sphereExt f g) = 1 := by
  let H : (caseASep08A_sphereExt f g).Homotopy (stereoLift 4 caseASep08A_Lneg) :=
    { toContinuousMap := caseASep08A_sphereHomotopy f g
      map_zero_left := fun _ => rfl
      map_one_left := fun z => by
        change (if h : z ≠ southPole 4 then _ else southPole 4) = stereoLift 4 caseASep08A_Lneg z
        by_cases h : z ≠ southPole 4 <;> simp [h, stereoLift] }
  rw [sphereDegree_eq_of_homotopy 4 (by decide) H,
    sphereDegree_stereoLift_eq_sign_det 4 (by decide) caseASep08A_Lneg,
    ite_eq_left caseASep08A_det_Lneg_pos]

end BoxExtension

#print axioms caseASep08A_localSphereDegree_pm_one_of_localHomeo
#print axioms caseASep08A_stereo_localHomeo_of_open_injOn
#print axioms caseASep08A_sphereExt_degree_one

end Poincare4DModern.Core
