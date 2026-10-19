import NativeVerticalRegularity

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.CappedEndRounding
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperMorseSlabCrossing EndLocalRounding

variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P] (U : Opens P)
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {k : ℕ} {hk : k≤4} {c : ℝ}

def bottomEndFamily {f : P→ℝ} (D : MorseChart 4 k hk c fourModel f)
    (ε r δ R₀ R₁ s : ℝ) (z : CappedCylinder (U : Set P)) : ℝ :=
  endFamily hk c ε r δ R₀ R₁ s (D.χ.symm z.val.1,(z.val.2:ℝ))

def topEndFamily {f : U→ℝ} (D : MorseChart 4 k hk c fourModel f)
    (ε r δ R₀ R₁ s : ℝ) (z : CappedCylinder (U : Set P)) : ℝ :=
  if hz : z.val.1∈U then
    endFamily hk c ε r δ R₀ R₁ s (D.χ.symm ⟨z.val.1,hz⟩,1-(z.val.2:ℝ)) else 0

theorem smooth_base :
    ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) (𝓘(ℝ,Euclidean4)) ∞
      (fun z : CappedCylinder (U : Set P) => z.val.1) :=
  contMDiff_fst.comp (contMDiff_subtype_val (U := CappedBoundary.cappedOpen U))

theorem smooth_height :
    ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞
      (fun z : CappedCylinder (U : Set P) => (z.val.2:ℝ)) :=
  contMDiff_subtypeVal_Icc.comp
    (contMDiff_snd.comp (contMDiff_subtype_val (U := CappedBoundary.cappedOpen U)))

theorem original_chart_inverse_smooth {X : Type*} [TopologicalSpace X]
    [ChartedSpace Euclidean4 X] {f : X→ℝ} (D : MorseChart 4 k hk c fourModel f)
    (y : MorseModel 4) (hy : morseNorm 4 y<min D.R D.smoothRadius) :
    ContMDiffAt (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,MorseModel 4) ∞ D.χ.symm (D.χ y) :=
  (ContinuousLinearEquiv.contMDiffAt_transContinuousLinearEquiv_left
    (I:=𝓘(ℝ,Euclidean4)) fourCoordinates).mp (chart_smooth_inverse_at D y hy).2

theorem bottomEndFamily_smooth_at {f : P→ℝ} (D : MorseChart 4 k hk c fourModel f)
    (ε r δ R₀ R₁ s : ℝ) (z : CappedCylinder (U : Set P))
    (y : MorseModel 4) (hy : morseNorm 4 y<min D.R D.smoothRadius)
    (hz : z.val.1=D.χ y) :
    ContMDiffAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞
      (bottomEndFamily U D ε r δ R₀ R₁ s) z := by
  have hd : ContMDiffAt (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,MorseModel 4) ∞ D.χ.symm z.val.1 :=
    hz ▸ original_chart_inverse_smooth D y hy
  have hcoord := (hd.comp z (smooth_base U).contMDiffAt).prodMk (smooth_height U).contMDiffAt
  have hcoord' : ContMDiffAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      𝓘(ℝ,MorseModel 4 × ℝ) ∞
      (fun z : CappedCylinder (U:Set P) => (D.χ.symm z.val.1,(z.val.2:ℝ))) z := by
    rw [modelWithCornersSelf_prod, ←chartedSpaceSelf_prod]
    exact hcoord
  exact (contDiff_endFamily hk c ε r δ R₀ R₁ s).contMDiff.contMDiffAt.comp z hcoord'

theorem bottomEndFamily_native_regular {f : P→ℝ} (D : MorseChart 4 k hk c fourModel f)
    (ε r δ R₀ R₁ s : ℝ) (hδ : 0<δ) (hδR : 40*δ<R₁^2-R₀^2)
    (hs : s∈Icc (0:ℝ) 1) (z : CappedCylinder (U : Set P))
    (y : MorseModel 4) (hy : morseNorm 4 y<min D.R D.smoothRadius)
    (hz : z.val.1=D.χ y) :
    ¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (bottomEndFamily U D ε r δ R₀ R₁ s) z := by
  have hd := endFamily_hasDerivAt_time hk c ε r δ R₀ R₁ s (D.χ.symm z.val.1) (z.val.2:ℝ)
  have hp := endFamily_time_coefficient_pos hk c ε r δ R₀ R₁ s hδ hδR hs
    (D.χ.symm z.val.1) (z.val.2:ℝ)
  exact noncritical_of_vertical_derivative U _ z
    (bottomEndFamily_smooth_at U D ε r δ R₀ R₁ s z y hy hz) _ _ hp.ne' hd (fun _ => rfl)

/-- The top formula is defined only using the actual cap-base subtype. Its
smoothness is asserted on that open region, not at the artificial zero branch. -/
theorem topEndFamily_smooth_at {f : U→ℝ} (D : MorseChart 4 k hk c fourModel f)
    (ε r δ R₀ R₁ s : ℝ) (z : CappedCylinder (U : Set P)) (hzU : z.val.1∈U)
    (y : MorseModel 4) (hy : morseNorm 4 y<min D.R D.smoothRadius)
    (hz : (⟨z.val.1,hzU⟩ : U)=D.χ y) :
    ContMDiffAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞
      (topEndFamily U D ε r δ R₀ R₁ s) z := by
  let V : Opens (CappedCylinder (U:Set P)) :=
    ⟨{z | z.val.1∈U},U.isOpen.preimage (smooth_base U).continuous⟩
  let π : V → U := fun v => ⟨v.val.val.1,v.property⟩
  have hπ : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,Euclidean4) ∞ π := by
    apply (ContMDiff.subtypeVal_comp_iff U π).mp
    exact (smooth_base U).comp (contMDiff_subtype_val (U:=V))
  let v : V := ⟨z,hzU⟩
  have hd : ContMDiffAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ,MorseModel 4) ∞ D.χ.symm (π v) := by
    change ContMDiffAt _ _ _ _ (⟨z.val.1,hzU⟩ : U)
    rw [hz]
    exact original_chart_inverse_smooth D y hy
  have ht : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞
      (fun v : V => 1-(v.val.val.2:ℝ)) :=
    contMDiff_const.sub ((smooth_height U).comp (contMDiff_subtype_val (U:=V)))
  have hcoord : ContMDiffAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      𝓘(ℝ,MorseModel 4 × ℝ) ∞ (fun v : V => (D.χ.symm (π v),1-(v.val.val.2:ℝ))) v := by
    rw [modelWithCornersSelf_prod, ←chartedSpaceSelf_prod]
    exact (hd.comp v hπ.contMDiffAt).prodMk ht.contMDiffAt
  have heq : (fun v : V => topEndFamily U D ε r δ R₀ R₁ s v.val)=
      fun v : V => endFamily hk c ε r δ R₀ R₁ s (D.χ.symm (π v),1-(v.val.val.2:ℝ)) := by
    funext w
    unfold topEndFamily
    rw [dite_eq_left (show w.val.val.1∈U from w.property)]
  apply (contMDiffAt_subtype_iff (U:=V) (x:=v)).mp
  rw [heq]
  exact (contDiff_endFamily hk c ε r δ R₀ R₁ s).contMDiff.contMDiffAt.comp v hcoord

theorem topEndFamily_native_regular {f : U→ℝ} (D : MorseChart 4 k hk c fourModel f)
    (ε r δ R₀ R₁ s : ℝ) (hδ : 0<δ) (hδR : 40*δ<R₁^2-R₀^2)
    (hs : s∈Icc (0:ℝ) 1) (z : CappedCylinder (U : Set P)) (hzU : z.val.1∈U)
    (y : MorseModel 4) (hy : morseNorm 4 y<min D.R D.smoothRadius)
    (hz : (⟨z.val.1,hzU⟩ : U)=D.χ y) :
    ¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (topEndFamily U D ε r δ R₀ R₁ s) z := by
  let Y := D.χ.symm (⟨z.val.1,hzU⟩ : U)
  have hd := endFamily_hasDerivAt_time hk c ε r δ R₀ R₁ s Y (1-(z.val.2:ℝ))
  have hp := endFamily_time_coefficient_pos hk c ε r δ R₀ R₁ s hδ hδR hs Y (1-(z.val.2:ℝ))
  have hq := hd.comp (z.val.2:ℝ) ((hasDerivAt_id (z.val.2:ℝ)).const_sub 1)
  refine noncritical_of_vertical_derivative U _ z
    (topEndFamily_smooth_at U D ε r δ R₀ R₁ s z hzU y hy hz) _ _ ?_ hq ?_
  · exact mul_ne_zero hp.ne' (by norm_num : (-1:ℝ)≠0)
  · intro u
    dsimp only [topEndFamily,verticalCurve,Function.comp_apply]
    rw [dite_eq_left hzU]

end Poincare4D.CappedEndRounding
