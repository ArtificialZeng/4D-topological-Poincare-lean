import PatchIncidence
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ClosedBoundaryTwistPatch
open ActualBoundaryTwistStrip EndpointFlatTwistStrip

theorem fixed_germs : EqOn completePatch straightBaseline {q | q.1<1/4 ∨ 3/4<q.1 ∨ 1<q.2} := by
  intro q h
  rcases h with h|h|h
  · have ht := flatTime_left h.le
    ext i
    fin_cases i <;> simp [completePatch,straightBaseline,angle,ht]
  · have ht := flatTime_right h.le
    ext i
    fin_cases i <;> simp [completePatch,straightBaseline,angle,ht]
  · have hp := amplitude_high h.le
    ext i
    fin_cases i <;> simp [completePatch,straightBaseline,hp]

theorem relative_support (q : Plane) (hv : 0≤q.2) (hne : completePatch q≠straightBaseline q) : q∈supportContainer := by
  have hu : ¬q.1<1/4 := fun h=>hne (fixed_germs (Or.inl h))
  have hu1 : ¬3/4<q.1 := fun h=>hne (fixed_germs (Or.inr (Or.inl h)))
  have hv1 : ¬1<q.2 := fun h=>hne (fixed_germs (Or.inr (Or.inr h)))
  exact ⟨⟨le_of_not_gt hu,le_of_not_gt hu1⟩,⟨hv,le_of_not_gt hv1⟩⟩

theorem bottom_tangent (u a : ℝ) : fderiv ℝ completePatch (u,0) (a,0)=![a,0,0,0] := by
  rw [patch_fderiv]
  ext i
  fin_cases i <;> simp [amplitude_low (by norm_num : (0:ℝ)≤1/2)]

theorem bottom_inward (u : ℝ) : fderiv ℝ completePatch (u,0) (0,1)=
    ![0,Real.sin (angle u),Real.cos (angle u),-Real.sin (angle u)/2] := by
  rw [patch_fderiv]
  ext i
  fin_cases i <;> simp [amplitude_low (by norm_num : (0:ℝ)≤1/2),amplitude_deriv_low (by norm_num : (0:ℝ)<1/2)]

theorem sheet_fderiv (q w : Plane) : fderiv ℝ sheetReading q w =
    ((fderiv ℝ completePatch q w) 2,(fderiv ℝ completePatch q w) 3) := by
  have h := normalProjection.hasFDerivAt.comp q (patch_hasFDerivAt q)
  change HasFDerivAt sheetReading _ q at h
  rw [h.fderiv,(patch_hasFDerivAt q).fderiv]
  rfl

theorem crossing_derivative {τ : ℝ} (ht : flatTime τ=1/4) (a b : ℝ) :
    fderiv ℝ sheetReading (τ,1/2) (a,b)=
      (-Real.pi*deriv flatTime τ*a,Real.pi*deriv flatTime τ*a/2+b/2) := by
  have hs := crossing_trig ht
  rw [sheet_fderiv,patch_fderiv]
  dsimp
  rw [amplitude_low (by norm_num : (1/2:ℝ)≤1/2),amplitude_deriv_low_closed (by norm_num : (1/2:ℝ)≤1/2),hs.1,hs.2]
  apply Prod.ext <;> ring

theorem crossing_bijective {τ : ℝ} (ht : flatTime τ=1/4) (hpos : 0<deriv flatTime τ) :
    Bijective (fderiv ℝ sheetReading (τ,1/2)) := by
  have hp : Real.pi*deriv flatTime τ≠0 := ne_of_gt (mul_pos Real.pi_pos hpos)
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ he
    rw [crossing_derivative ht,crossing_derivative ht] at he
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    dsimp at he1 he2
    have hac : a=c := by apply (mul_left_cancel₀ hp); nlinarith
    apply Prod.ext hac
    nlinarith
  · rintro ⟨a,b⟩
    refine ⟨(-a/(Real.pi*deriv flatTime τ),2*b+a),?_⟩
    rw [crossing_derivative ht]
    apply Prod.ext
    all_goals dsimp
    all_goals field_simp
    all_goals ring
theorem rectangle_embedding : IsEmbedding (fun q : rectangle => completePatch q) := by
  have hc : IsCompact rectangle := isCompact_Icc.prod isCompact_Icc
  have : CompactSpace rectangle := isCompact_iff_compactSpace.mp hc
  exact ((patch_smooth.continuous.comp continuous_subtype_val).isClosedEmbedding (by
    intro q r h
    apply Subtype.ext
    exact patch_injOn q.property.2.1 r.property.2.1 h)).isEmbedding
end Poincare4D.ClosedBoundaryTwistPatch
