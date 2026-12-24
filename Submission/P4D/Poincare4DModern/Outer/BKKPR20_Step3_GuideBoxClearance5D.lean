import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_GuideTube5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Compact guide clearance gives an honest ambient box, uniformly clear
of fixed closed obstacles. A smooth saturation additionally extends maps
defined on the larger box to all Euclidean source coordinates, without
changing them on a smaller box. The varying adjacent caps of a neck are
not among the fixed obstacles covered by this lemma. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold RealInnerProductSpace

def step3GuideBox (ρ : ℝ) : Set Euc4 :=
  {z | ‖(euc4ToEuc2Prod z).1‖ < ρ ∧ |z 2| < ρ ∧ |z 3| < 1+ρ}

def step3GuideClosedBox (ρ : ℝ) : Set Euc4 :=
  {z | ‖(euc4ToEuc2Prod z).1‖ ≤ ρ ∧ |z 2| ≤ ρ ∧ |z 3| ≤ 1+ρ}

lemma step3GuideBox_isOpen (ρ : ℝ) : IsOpen (step3GuideBox ρ) :=
  (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
    ((isOpen_lt (EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 4)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜:=ℝ) (3:Fin 4)).continuous.abs continuous_const))

lemma step3GuideBox_mono {ρ σ : ℝ} (h : ρ≤σ) : step3GuideBox ρ ⊆ step3GuideBox σ :=
  fun _ hz => ⟨hz.1.trans_le h,hz.2.1.trans_le h,hz.2.2.trans_le (by linarith)⟩

lemma step3GuideBox_subset_closedBox (ρ : ℝ) : step3GuideBox ρ ⊆ step3GuideClosedBox ρ :=
  fun _ hz => ⟨hz.1.le,hz.2.1.le,hz.2.2.le⟩

lemma step3GuideClosedBox_subset_thickening {ρ ε : ℝ} (hρ : 0<ρ) (hε : 2*ρ<ε) :
    step3GuideClosedBox ρ ⊆ Metric.thickening ε step3GuideAxis := by
  intro z hz
  let s := max (-1:ℝ) (min 1 (z 3))
  have hs : s∈Set.Icc (-1:ℝ) 1 := ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have h3 : |z 3 - s|≤ρ := by
    have h := abs_le.mp hz.2.2
    dsimp [s]
    by_cases hl : z 3 < -1
    · rw [min_eq_right (by linarith),max_eq_left hl.le]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · have hl' : -1 ≤ z 3 := le_of_not_gt hl
      by_cases hu : z 3 ≤ 1
      · rw [min_eq_right hu,max_eq_right hl',sub_self,abs_zero]; exact hρ.le
      · rw [min_eq_left (le_of_not_ge hu),max_eq_right (by norm_num : (-1:ℝ)≤1)]
        exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h0 : |z 0| ≤ ρ := by
    change |(euc4ToEuc2Prod z).1 0| ≤ ρ
    exact (show |(euc4ToEuc2Prod z).1 0| ≤ ‖(euc4ToEuc2Prod z).1‖ from
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (euc4ToEuc2Prod z).1 (0:Fin 2))).trans hz.1
  have h1 : |z 1| ≤ ρ := by
    change |(euc4ToEuc2Prod z).1 1| ≤ ρ
    exact (show |(euc4ToEuc2Prod z).1 1| ≤ ‖(euc4ToEuc2Prod z).1‖ from
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (euc4ToEuc2Prod z).1 (1:Fin 2))).trans hz.1
  let y := step3GuideAxisParam s
  have hycoord : ∀ i : Fin 4, |z i-y i|≤ρ := by
    intro i;fin_cases i
    · simpa [y,step3GuideAxisParam] using h0
    · simpa [y,step3GuideAxisParam] using h1
    · simpa [y,step3GuideAxisParam] using hz.2.1
    · exact h3
  have hsqs (i : Fin 4) : (z i-y i)^2≤ρ^2 := by
    rw [←sq_abs]; nlinarith [hycoord i,abs_nonneg (z i-y i)]
  have hsq := EuclideanSpace.norm_sq_eq (z-y)
  simp only [Fin.sum_univ_four,PiLp.sub_apply,Real.norm_eq_abs,sq_abs] at hsq
  have hd : dist z y ≤ 2*ρ := by
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (z-y),hsqs 0,hsqs 1,hsqs 2,hsqs 3]
  exact Metric.mem_thickening_iff.mpr ⟨y,⟨s,hs,rfl⟩,hd.trans_lt hε⟩

/-- Any open neighborhood containing the entire compact guide axis contains a
closed guide box of positive radius. The same box works simultaneously
against all closed bad sets bundled into its ambient preimage. -/
theorem exists_step3GuideBox_subset_open {U : Set Euc4} (hU : IsOpen U)
    (haxis : step3GuideAxis ⊆ U) :
    ∃ ρ>0, step3GuideClosedBox ρ ⊆ U := by
  obtain ⟨ε,hε,hsub⟩ := step3GuideAxis_compact.exists_thickening_subset_open hU haxis
  exact ⟨ε/3,by positivity,(step3GuideClosedBox_subset_thickening (by positivity) (by linarith)).trans hsub⟩

/-- Compact guide clearance in an actual ambient chart, where the map only
needs to be continuous on the chosen open regularity region. -/
theorem exists_step3GuideBox_clearance {M : Type*} [TopologicalSpace M]
    {E : Euc4→M} {U : Set Euc4} {V : Set M}
    (hU : IsOpen U) (haxis : step3GuideAxis ⊆ U) (hE : ContinuousOn E U)
    (hV : IsOpen V) (hclear : E '' step3GuideAxis ⊆ V) :
    ∃ ρ>0, step3GuideClosedBox ρ ⊆ U ∧ E '' step3GuideClosedBox ρ ⊆ V := by
  have ho : IsOpen (U ∩ E ⁻¹' V) := (continuousOn_open_iff hU).mp hE V hV
  have hsub : step3GuideAxis ⊆ U ∩ E ⁻¹' V := fun x hx =>
    ⟨haxis hx,hclear ⟨x,hx,rfl⟩⟩
  obtain ⟨ρ,hρ,hρsub⟩ := exists_step3GuideBox_subset_open ho hsub
  exact ⟨ρ,hρ,fun x hx => (hρsub hx).1,by rintro _ ⟨x,hx,rfl⟩; exact (hρsub hx).2⟩

section Saturate
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private def guideBoxCutoff (r s : ℝ) (x : F) : F :=
  (1-Real.smoothTransition ((‖x‖^2-r^2)/(s^2-r^2))) • x

private lemma guideBoxCutoff_smooth (r s : ℝ) : ContDiff ℝ ∞ (guideBoxCutoff (F:=F) r s) :=
  (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _))).smul contDiff_id

private lemma guideBoxCutoff_eq {r s : ℝ} (hr : 0<r) (hrs : r<s)
    {x : F} (hx : ‖x‖≤r) : guideBoxCutoff r s x=x := by
  have hden : 0<s^2-r^2 := by nlinarith
  have hnum : ‖x‖^2-r^2 ≤ 0 := by nlinarith [norm_nonneg x]
  unfold guideBoxCutoff
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le),sub_zero,one_smul]

private lemma guideBoxCutoff_norm_lt {r s : ℝ} (hr : 0<r) (hrs : r<s)
    (x : F) : ‖guideBoxCutoff r s x‖<s := by
  have hden : 0<s^2-r^2 := by nlinarith
  let t := (‖x‖^2-r^2)/(s^2-r^2)
  by_cases hx : ‖x‖<s
  · change ‖(1-Real.smoothTransition t) • x‖<s
    have h : 0≤1-Real.smoothTransition t := sub_nonneg.mpr (Real.smoothTransition.le_one _)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h]
    exact (mul_le_of_le_one_left (norm_nonneg x) (by linarith [Real.smoothTransition.nonneg t])).trans_lt hx
  · have h : 1≤t := (one_le_div hden).mpr (by nlinarith [norm_nonneg x,le_of_not_gt hx])
    change ‖(1-Real.smoothTransition t) • x‖<s
    rw [Real.smoothTransition.one_of_one_le h,sub_self,zero_smul,norm_zero]
    exact hr.trans hrs
end Saturate

/-- Smooth global saturation; identity on the closed smaller guide box. -/
def step3GuideBoxSaturate (r s : ℝ) (z : Euc4) : Euc4 :=
  let w := guideBoxCutoff r s (euc4ToEuc2Prod z).1
  Core.mkEuc4 (w 0) (w 1) (guideBoxCutoff r s (z 2))
    (guideBoxCutoff (1+r) (1+s) (z 3))

lemma step3GuideBoxSaturate_smooth (r s : ℝ) :
    ContDiff ℝ ∞ (step3GuideBoxSaturate r s) := by
  have hp : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) := by
    have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 2 => ![z 0,z 1] i) := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 4)).contDiff
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
  have hw : ContDiff ℝ ∞ (fun z : Euc4 => guideBoxCutoff r s (euc4ToEuc2Prod z).1) :=
    (guideBoxCutoff_smooth r s).comp hp
  exact contDiff_mkEuc4 ((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).contDiff.comp hw)
    ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff.comp hw)
    ((guideBoxCutoff_smooth r s).comp (EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 4)).contDiff)
    ((guideBoxCutoff_smooth (1+r) (1+s)).comp (EuclideanSpace.proj (𝕜:=ℝ) (3:Fin 4)).contDiff)

lemma step3GuideBoxSaturate_eq {r s : ℝ} (hr : 0<r) (hrs : r<s)
    {z : Euc4} (hz : z∈step3GuideClosedBox r) :
    step3GuideBoxSaturate r s z=z := by
  unfold step3GuideBoxSaturate
  rw [guideBoxCutoff_eq hr hrs hz.1,
    guideBoxCutoff_eq hr hrs (by simpa [Real.norm_eq_abs] using hz.2.1 : ‖z 2‖≤r),
    guideBoxCutoff_eq (by linarith : 0<1+r) (by linarith : 1+r<1+s)
      (by simpa [Real.norm_eq_abs] using hz.2.2 : ‖z 3‖≤1+r)]
  ext i;fin_cases i <;> rfl

lemma step3GuideBoxSaturate_mem {r s : ℝ} (hr : 0<r) (hrs : r<s)
    (z : Euc4) : step3GuideBoxSaturate r s z∈step3GuideBox s := by
  refine ⟨?_,?_,?_⟩
  · have h := guideBoxCutoff_norm_lt hr hrs (euc4ToEuc2Prod z).1
    have he : (euc4ToEuc2Prod (step3GuideBoxSaturate r s z)).1 =
        guideBoxCutoff r s (euc4ToEuc2Prod z).1 := by ext i;fin_cases i <;> rfl
    rw [he];exact h
  · change |guideBoxCutoff r s (z 2)|<s
    simpa [Real.norm_eq_abs] using guideBoxCutoff_norm_lt hr hrs (z 2)
  · change |guideBoxCutoff (1+r) (1+s) (z 3)|<1+s
    simpa [Real.norm_eq_abs] using guideBoxCutoff_norm_lt
      (by linarith : 0<1+r) (by linarith : 1+r<1+s) (z 3)

theorem exists_step3GuideBox_globalExtension {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r s : ℝ} (hr : 0<r) (hrs : r<s) {f : Euc4→M}
    (hf : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ f (step3GuideBox s)) :
    ∃ ψ : Euc4→M, ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ ψ ∧
      Set.EqOn ψ f (step3GuideClosedBox r) ∧ Set.range ψ ⊆ f '' step3GuideBox s := by
  refine ⟨f ∘ step3GuideBoxSaturate r s,?_,?_,?_⟩
  · exact hf.comp_contMDiff (step3GuideBoxSaturate_smooth r s).contMDiff
      (step3GuideBoxSaturate_mem hr hrs)
  · intro z hz; exact congrArg f (step3GuideBoxSaturate_eq hr hrs hz)
  · rintro _ ⟨z,rfl⟩
    exact ⟨step3GuideBoxSaturate r s z,step3GuideBoxSaturate_mem hr hrs z,rfl⟩

#print axioms exists_step3GuideBox_clearance
#print axioms exists_step3GuideBox_globalExtension

end Poincare4DModern.Outer
