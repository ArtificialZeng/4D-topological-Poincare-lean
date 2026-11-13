import SBA5BaseR3
import SBA5Gluing
import SBaseChildCompat
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.SBA5.R3
open SmoothStageLead
open GlobalSelfPlumbing (Ambient)
variable {n : ℕ}

theorem good_compat_of_no_boundary_overlap (sign : Fin n → Bool) (e f : SBase.Chart sign)
    (he : SBase.GoodChart sign e) (hf : SBase.GoodChart sign f)
    (hbd : ∀ x ∈ e.source, x ∈ f.source → x ∉ FiniteKinkBoundary.boundarySet sign) : Compat e f := by
  apply compat_of_local
  intro y hy
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hy
  have hes := e.map_target hy.1
  have hn := hbd (e.symm y) hes hy.2
  obtain ⟨i,q,hq⟩ := (ThreeStageSmoothAtlas.blockFamily sign).cover ⟨e.symm y,hn⟩
  refine ⟨(SBase.blockPatch sign i).half,?_,he.2 i,(hf.2 i).symm⟩
  rw [AmbientPatch.half_source]
  exact ⟨q,congrArg Subtype.val hq⟩

theorem outside_formula_source (sign : Fin n → Bool) (e : SBase.Chart sign)
    (V : Set H4) (F : H4 → Ambient) (h : SBase.Formula sign V F (SBase.OutsideRep sign) e)
    {x : SBase.Block sign} (hx : x ∈ e.source) :
    ∃ o : FiniteKinkPorts.Outside n, ((o.1 : ℂ),(o.2 : ℂ)) = F (e x) ∧
      x = FiniteKinkPlumbing.outsideInclusion sign o := by
  obtain ⟨o,ho,hx'⟩ := h.2.1 (e x) (h.1 ▸ e.map_source hx)
  rw [e.left_inv hx] at hx'
  exact ⟨o,ho,hx'⟩

theorem compat_of_inverse_extension {X : Type*} [TopologicalSpace X]
    (e f : OpenPartialHomeomorph X H4) (hsub : f.target ⊆ e.target)
    (hinv : ∀ u ∈ f.target, f.symm u = e.symm u) : Compat f e := by
  let g := f.symm ≫ₕ e
  have hs : g.source = f.target := by
    ext u
    change (u ∈ f.target ∧ f.symm u ∈ e.source) ↔ u ∈ f.target
    exact ⟨fun h => h.1,fun h => ⟨h,by rw [hinv u h]; exact e.map_target (hsub h)⟩⟩
  have hv : ∀ u ∈ g.source, g u = u := by
    intro u hu
    rw [hs] at hu
    change e (f.symm u) = u
    rw [hinv u hu,e.right_inv (hsub hu)]
  have hm := closedUnderRestriction' (G := contDiffGroupoid ∞ (𝓡∂ 4))
    (contDiffGroupoid ∞ (𝓡∂ 4)).id_mem f.open_target
  apply (contDiffGroupoid ∞ (𝓡∂ 4)).mem_of_eqOnSource hm
  constructor
  · change g.source = ((OpenPartialHomeomorph.refl H4).restr f.target).source
    rw [hs]
    simp only [OpenPartialHomeomorph.restr_source,OpenPartialHomeomorph.refl_source,
      Set.univ_inter,f.open_target.interior_eq]
  · intro u hu
    exact hv u hu

theorem outside_formula_restriction_compat (sign : Fin n → Bool) (e f : SBase.Chart sign)
    (V W : Set H4) (F : H4 → Ambient)
    (he : SBase.Formula sign V F (SBase.OutsideRep sign) e)
    (hf : SBase.Formula sign W F (SBase.OutsideRep sign) f) (hsub : W ⊆ V) : Compat f e := by
  apply compat_of_inverse_extension e f
  · rw [hf.1,he.1]
    exact hsub
  · intro u hu
    rw [hf.1] at hu
    exact outsideRep_unique sign (hf.2.1 u hu) (he.2.1 u (hsub hu))
end Poincare4D.SBA5.R3
