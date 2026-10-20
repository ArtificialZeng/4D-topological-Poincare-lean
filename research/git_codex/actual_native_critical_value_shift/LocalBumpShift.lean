import LocalShiftShape

noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Poincare4D.ActualNativeCriticalValueShift
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M]

/-- A genuine compact-supported local critical-value perturbation. The stability
proof uses a real compact transition region in a true interior chart; no global
Boundaryless premise or desired noncriticality certificate is assumed. -/
theorem eventually_exists_local_bump_shift {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f)
    (c : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞) {p : M}
    (O : Set M) (hO : IsOpen O) (hpO : p∈O) (hOc : O⊆c.source)
    {a b : ℝ} (hOv : ∀x∈O, f x∈Ioo a b)
    (hunique : ∀x∈O, IsCriticalPointAt I f x → x=p) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∃ (g : M→ℝ) (K : Set M),
      IsCompact K ∧ K⊆O ∧ EqOn g f Kᶜ ∧
      ContMDiff I 𝓘(ℝ,ℝ) ∞ g ∧ ModifiedWithin f a b g ∧
      (∀x,LocalShiftShape (I:=I) f g ε x) ∧ g p=f p+ε ∧
      (∀x,IsCriticalPointAt I f x → x≠p → g x=f x) := by
  obtain ⟨β,_,hβO⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=I) p).mem_iff.mp
    (hO.mem_nhds hpO)
  have hpβ : p∈tsupport β := subset_closure (by
    change β p≠0
    rw [β.eq_one]
    exact one_ne_zero)
  have hpone : p∈interior {x : M | β x=1} :=
    mem_interior_iff_mem_nhds.mpr β.eventuallyEq_one
  let K₀ : Set M := tsupport β \ interior {x : M | β x=1}
  have hKc : IsCompact K₀ := β.hasCompactSupport.diff isOpen_interior
  have hKnoncrit : ∀x∈K₀, ¬IsCriticalPointAt I f x := by
    intro x hx hc
    exact hx.2 ((hunique x (hβO hx.1) hc) ▸ hpone)
  let A : Set E := c '' K₀
  have hAc : IsCompact A := hKc.image_of_continuousOn
    (c.contMDiffOn.continuousOn.mono (fun x hx=>hOc (hβO hx.1)))
  have hAT : A⊆c.target := by
    rintro y ⟨x,hx,rfl⟩
    exact c.map_source (hOc (hβO hx.1))
  let F : E→ℝ := fun y=>f (c.symm y)
  let B : E→ℝ := fun y=>β (c.symm y)
  have hF : ContDiffOn ℝ ∞ F c.target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn c.symm.contMDiffOn)
  have hB : ContDiffOn ℝ ∞ B c.target :=
    contMDiffOn_iff_contDiffOn.mp (β.contMDiff.comp_contMDiffOn c.symm.contMDiffOn)
  have hFc : ContinuousOn (fderiv ℝ F) c.target :=
    hF.continuousOn_fderiv_of_isOpen c.open_target (by simp)
  have hBc : ContinuousOn (fderiv ℝ B) c.target :=
    hB.continuousOn_fderiv_of_isOpen c.open_target (by simp)
  have hAne : ∀y∈A, fderiv ℝ F y≠0 := by
    rintro y ⟨x,hx,rfl⟩ hzero
    have hxs := hOc (hβO hx.1)
    have hc := (DifferentialGeometry.Morse.fderiv_scalar_partialDiffeomorph_symm_eq_zero_iff
      hf c (c.map_source hxs)).mp hzero
    have hpoint := c.toPartialEquiv.left_inv hxs
    exact hKnoncrit x hx (hpoint ▸ hc)
  have hev : ∀ᶠ ε in 𝓝 (0:ℝ), ∀y∈A,
      fderiv ℝ F y+ε • fderiv ℝ B y≠0 := by
    refine hAc.eventually_forall_of_forall_eventually (x₀:=(0:ℝ)) fun y hy=>?_
    have hcont : ContinuousAt
        (fun z : ℝ×E => fderiv ℝ F z.2+z.1 • fderiv ℝ B z.2) (0,y) :=
      ((hFc.continuousAt (c.open_target.mem_nhds (hAT hy))).comp continuousAt_snd).add
        (continuousAt_fst.smul
          ((hBc.continuousAt (c.open_target.mem_nhds (hAT hy))).comp continuousAt_snd))
    have hne : fderiv ℝ F y+(0:ℝ) • fderiv ℝ B y≠0 := by simpa using hAne y hy
    exact hcont.eventually_ne hne
  obtain ⟨m,hm,hmK⟩ : ∃m>0, ∀x∈tsupport β, a+m≤f x ∧ f x≤b-m := by
    obtain ⟨x₀,hx₀,hmin⟩ := β.hasCompactSupport.exists_isMinOn ⟨p,hpβ⟩ hf.continuous.continuousOn
    obtain ⟨x₁,hx₁,hmax⟩ := β.hasCompactSupport.exists_isMaxOn ⟨p,hpβ⟩ hf.continuous.continuousOn
    refine ⟨min (f x₀-a) (b-f x₁),
      lt_min (sub_pos.mpr (hOv x₀ (hβO hx₀)).1)
        (sub_pos.mpr (hOv x₁ (hβO hx₁)).2),fun x hx=>⟨?_,?_⟩⟩
    · have := isMinOn_iff.mp hmin x hx
      have := min_le_left (f x₀-a) (b-f x₁)
      linarith
    · have := isMaxOn_iff.mp hmax x hx
      have := min_le_right (f x₀-a) (b-f x₁)
      linarith
  filter_upwards [hev,eventually_abs_sub_lt (0:ℝ) hm] with ε hε hεm
  rw [sub_zero] at hεm
  let g : M→ℝ := fun x=>f x+ε*β x
  have hgs : ContMDiff I 𝓘(ℝ,ℝ) ∞ g := hf.add (contMDiff_const.mul β.contMDiff)
  have hout : ∀x, x∉tsupport β → g x=f x := by
    intro x hx
    change f x+ε*β x=f x
    rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,add_zero]
  have hshape : ∀x,LocalShiftShape (I:=I) f g ε x := by
    intro x
    by_cases hx : x∈tsupport β
    · have hxs := hOc (hβO hx)
      by_cases hxone : x∈interior {x : M | β x=1}
      · right; left
        filter_upwards [isOpen_interior.mem_nhds hxone] with y hy
        change f y+ε*β y=f y+ε
        have hone : β y=1 := (interior_subset (s:={z : M | β z=1})) hy
        rw [hone,mul_one]
      · right; right
        have hxK : x∈K₀ := ⟨hx,hxone⟩
        refine ⟨hKnoncrit x hxK,?_⟩
        intro hc
        have hpoint := c.toPartialEquiv.left_inv hxs
        have hcz : IsCriticalPointAt I g (c.symm (c x)) :=
          (congrArg (fun z=>IsCriticalPointAt I g z) hpoint).mpr hc
        have hzero := (DifferentialGeometry.Morse.fderiv_scalar_partialDiffeomorph_symm_eq_zero_iff
          hgs c (c.map_source hxs)).mpr hcz
        have hFd : DifferentiableAt ℝ F (c x) :=
          (hF.contDiffAt (c.open_target.mem_nhds (c.map_source hxs))).differentiableAt (by simp)
        have hBd : DifferentiableAt ℝ B (c x) :=
          (hB.contDiffAt (c.open_target.mem_nhds (c.map_source hxs))).differentiableAt (by simp)
        change fderiv ℝ (fun y=>F y+ε*B y) (c x)=0 at hzero
        have hd : HasFDerivAt (fun y=>F y+ε*B y)
            (fderiv ℝ F (c x)+ε • fderiv ℝ B (c x)) (c x) :=
          hFd.hasFDerivAt.add (hBd.hasFDerivAt.const_mul ε)
        exact hε (c x) ⟨x,hxK,rfl⟩ (hd.fderiv.symm.trans hzero)
    · left
      filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds hx] with y hy
      exact hout y hy
  have hmod : ModifiedWithin f a b g := by
    refine ⟨?_,?_⟩
    · intro x hx
      exact hout x (fun h=>hx (hOv x (hβO h)))
    · intro x hx
      by_cases hxs : x∈tsupport β
      · obtain ⟨h₁,h₂⟩ := hmK x hxs
        have hb : |β x|≤1 := by
          rw [abs_le]
          exact ⟨by linarith [β.nonneg (x:=x)],β.le_one⟩
        have hprod : |ε*β x|<m := by
          rw [abs_mul]
          calc |ε| * |β x|≤|ε| * 1 := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
            _ < m := by simpa using hεm
        obtain ⟨h₃,h₄⟩ := abs_lt.mp hprod
        change f x+ε*β x∈Ioo a b
        exact ⟨by linarith,by linarith⟩
      · rw [hout x hxs]; exact hx
  refine ⟨g,tsupport β,β.hasCompactSupport,hβO,fun x hx=>hout x hx,hgs,hmod,hshape,?_,?_⟩
  · change f p+ε*β p=f p+ε
    rw [β.eq_one,mul_one]
  · intro x hc hxp
    apply hout
    intro hx
    exact hxp (hunique x (hβO hx) hc)

end Poincare4D.ActualNativeCriticalValueShift
