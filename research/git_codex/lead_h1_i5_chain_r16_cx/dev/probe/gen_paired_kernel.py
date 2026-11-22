from pathlib import Path
b=Path('source/I5XPairedCocore.lean').read_text()
head='''import I5XRadialEndpoint
import I5XFundamentalGroupTools
import VanKampenKernel

/-! The two-disk kernel bound, using the same punctured open cover as the paired cocore proof. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric CategoryTheory
open scoped ContinuousMap

namespace Poincare4D.H1.Handle.I5C.DiskAttachment

open DifferentialGeometry.Topology
open I5X

'''
v=b[b.index('variable {E Z'):b.index('include A in')].replace('Type*','Type')
st='''def sphereMap : C(sphere (0 : E) 1, M) :=
  ⟨fun z => ⟨A.f z.val, A.hbdry (mem_image_of_mem A.f z.property)⟩,
    (A.hf.comp continuous_subtype_val).subtype_mk _⟩

def sphereLoopClasses (x : M) : Set (FundamentalGroup M x) :=
  {g | ∃ z, ∃ a : FundamentalGroup (sphere (0 : E) 1) z, ∃ p : Path (A.sphereMap z) x,
    transport p (FundamentalGroup.map A.sphereMap z a) = g}

theorem pi1_kernel_le_normalClosure [PathConnectedSpace (sphere (0 : E) 1)] (x : M) :
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(M, Z)) x).ker ≤
      Subgroup.normalClosure (A.sphereLoopClasses x) := by
  intro g hg
  change (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(M, Z)) x) g = 1 at hg
  obtain ⟨H, _, hH1, hHfix, hRad⟩ := A.puncturedRetract_radial
'''
setup=b[b.index('  let r : C('):b.index('    have hinj_vk')]
setup=setup.replace('''    let : SimplyConnectedSpace (↑(U₁' ∩ U₂')) :=
      (eInter.symm.toHomotopyEquiv.trans heq_sp).simplyConnectedSpace''','''    let : PathConnectedSpace (↑(U₁' ∩ U₂')) :=
      (eInter.symm.toHomotopyEquiv.trans heq_sp).pathConnectedSpace''')
null=b[b.index("    have hxU₁'"):b.index("    have hU₁'_null")]
null=null.replace("    have hconj_null :",'''    let p₀ : FundamentalGroup U₁' xU₁' := CategoryTheory.End.of ⟦pU₁'⟧
    let p₁ := fundamentalGroupChangeBasepoint β p₀
    have hconj_null :''').replace('''        (fundamentalGroupChangeBasepoint β (CategoryTheory.End.of ⟦pU₁'⟧)) = 1''','''        p₁ = 1''')
r=b[b.index("    let rC :"):b.index("    have hhomM :")]
rt='''    have hrx : rC xU₁' = x := hr_left x
    let F : FundamentalGroup U₁' (VanKampen.leftBasepoint U₁' c₀ hc₀.1) →*
        FundamentalGroup M x :=
      (FundamentalGroup.mapOfEq rC hrx).comp ((fundamentalGroupChangeBasepoint β).symm.toMonoidHom)
    have hFp : F p₁ = (CategoryTheory.End.of ⟦p⟧ : FundamentalGroup M x) := by
      change FundamentalGroup.mapOfEq rC hrx
        ((fundamentalGroupChangeBasepoint β).symm (fundamentalGroupChangeBasepoint β p₀)) = _
      rw [MulEquiv.symm_apply_apply, FundamentalGroup.mapOfEq_apply]
      apply CategoryTheory.End.ext
      have hp_eq : ((pU₁'.map rC.continuous).cast hrx.symm hrx.symm) = p := by
        ext t
        exact congrArg Subtype.val (hr_left (p t))
      exact congrArg Path.Homotopic.Quotient.mk hp_eq
    rw [← hFp]
    let N := Subgroup.normalClosure (A.sphereLoopClasses x)
    change p₁ ∈ N.comap F
    let vk := VanKampen.fundamentalGroupInterToRight U₁' U₂' c₀ hc₀
    have hSurj : Surjective vk := fun a => ⟨1, Subsingleton.elim _ _⟩
    have hKer := (Poincare4D.ComplementMeridians.openCover_surjective_and_kernel
      U₁' U₂' hU₁' hU₂' hcov' c₀ hc₀ hSurj).2
    have hpKer := MonoidHom.mem_ker.mpr hconj_null
    rw [hKer] at hpKer
    refine (Subgroup.normalClosure_le_normal ?_) hpKer
    rintro _ ⟨a, _, rfl⟩
    apply Subgroup.subset_normalClosure
    let j : C(↑(U₁' ∩ U₂'), U₁') :=
      ⟨fun z => ⟨z.val, z.property.1⟩, continuous_subtype_val.subtype_mk _⟩
    let jFG := VanKampen.fundamentalGroupInterToLeft U₁' U₂' c₀ hc₀
    have hj : jFG a = FundamentalGroup.map j c₀_sub a := by
      change FundamentalGroup.mapOfEq j (rfl : j c₀_sub = VanKampen.leftBasepoint U₁' c₀ hc₀.1) a = _
      rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
      rfl
    let z : ↑(U₁' ∩ U₂') → E := fun w => (eInter.symm w).val
    have hz : Continuous z := continuous_subtype_val.comp eInter.symm.continuous
    have hz₀ (w) : z w ≠ 0 := fun h => (eInter.symm w).property.2 (by simpa using h)
    let rad : C(↑(U₁' ∩ U₂'), sphere (0 : E) 1) :=
      ⟨fun w => ⟨‖z w‖⁻¹ • z w, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hz₀ w))])⟩,
        (((continuous_norm.comp hz).inv₀ (fun w => norm_ne_zero_iff.mpr (hz₀ w))).smul hz).subtype_mk _⟩
    have hfactor : rC.comp j = A.sphereMap.comp rad := by
      ext w
      apply Subtype.ext
      have hzw : A.f (z w) = w.val.val :=
        congrArg (fun u : ↑(U₁' ∩ U₂') => u.val.val) (eInter.apply_symm_apply w)
      change (r ⟨w.val.val, w.property.1⟩).val = A.f (‖z w‖⁻¹ • z w)
      have hzb := ball_subset_closedBall (eInter.symm w).property.1
      exact (congrArg (fun u : ({A.f 0}ᶜ : Set Z) => (r u).val) (Subtype.ext hzw)).symm.trans
        (hRad (z w) hzb (hz₀ w))
    let q₀ := (β.map rC.continuous).cast rfl hrx.symm
    let he := congrArg (fun k : C(↑(U₁' ∩ U₂'), M) => k c₀_sub) hfactor
    let q : Path (A.sphereMap (rad c₀_sub)) x := q₀.cast he.symm rfl
    refine ⟨rad c₀_sub, FundamentalGroup.map rad c₀_sub a, q, ?_⟩
    change transport q _ = F (jFG a)
    change transport q _ = FundamentalGroup.mapOfEq rC hrx
      ((fundamentalGroupChangeBasepoint β).symm (jFG a))
    rw [transport_symm_changeBase, hj, group_mapOfEq_transport, ← group_map_comp_apply]
    have hm := transport_map_comp_eq j rC (A.sphereMap.comp rad) hfactor q a
    have hq : q.cast he rfl = q₀ := by ext t; rfl
    rw [hq] at hm
    exact hm.symm
'''
negative=b[b.index('  · rcases g with ⟨g⟩',b.index('rwa [hp_eq, hrefl_eq]')):b.index('\nend DiskAttachment')]
negative=negative.replace('    apply CategoryTheory.End.ext\n    apply Path.Homotopic.Quotient.eq.mpr','''    suffices h : (CategoryTheory.End.of ⟦p⟧ : FundamentalGroup M x) = 1 by
      rw [h]
      exact Subgroup.one_mem _
    apply CategoryTheory.End.ext
    apply Path.Homotopic.Quotient.eq.mpr''')
Path('source/I5XPairedKernel.lean').write_text(head+v+st+setup+null+r+rt+negative+
  '\nend Poincare4D.H1.Handle.I5C.DiskAttachment\n')
