import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4V3EuclideanChartTransport4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SmoothSurgeryCore4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A smooth change of the normal-disc parameter makes a product
meridian in the original chart have the exact product patch in the
constructor's normalized chart. The new normal-disc map contracts into
the old one, preserving all full-frame avoidance and locality data. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped ContDiff Manifold

/-- Lift a two-dimensional diffeomorphism on normal fibres, holding the
sphere-local coordinates fixed. -/
def SmoothEucDiffeo.v3NormalLift (a : SmoothEucDiffeo 2) : SmoothEucDiffeo 4 where
  toEquiv :=
    { toFun := fun z => euc2ProdToEuc4 (euc4FstCLM z,a.toEquiv (euc4SndCLM z))
      invFun := fun z => euc2ProdToEuc4 (euc4FstCLM z,a.toEquiv.symm (euc4SndCLM z))
      left_inv := by
        intro z
        change euc2ProdToEuc4
          ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
            a.toEquiv.symm (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4,a.toEquiv.symm_apply_apply]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z
      right_inv := by
        intro z
        change euc2ProdToEuc4
          ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
            a.toEquiv (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4,a.toEquiv.apply_symm_apply]
        exact euc2ProdToEuc4_euc4ToEuc2Prod z }
  contDiff_toFun := euc2ProdToEuc4CLM.contDiff.comp
    (euc4FstCLM.contDiff.prodMk (a.contDiff_toFun.comp euc4SndCLM.contDiff))
  contDiff_invFun := euc2ProdToEuc4CLM.contDiff.comp
    (euc4FstCLM.contDiff.prodMk (a.contDiff_invFun.comp euc4SndCLM.contDiff))

/-- Narrow a regular framed sphere by an arbitrary globally smooth
normal-fibre diffeomorphism mapping the closed normal disc into itself.
The actual new sphere is locally injective and its complete framed chart
has bijective derivative. -/
theorem exists_regular_sphere_normal_reparam_v3
    {K : Set Euc4} (D : CInfFramedSphere Euc4 K) (a : SmoothEucDiffeo 2)
    (ha : MapsTo a.toEquiv ClosedD2 ClosedD2)
    (hDreg : ∀ (w : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ
        (chartAt Euc4 (D.framing (w,v)) ∘ sphereLocalFramedMap4D D w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)))) :
    ∃ D' : CInfFramedSphere Euc4 K,
      (∀ (w : SphereS2) (v : ClosedD2),
        D'.framing (w,v) = D.framing (w,⟨a.toEquiv v.1,ha v.2⟩)) ∧
      (∀ (w : SphereS2) (v : ClosedD2),
        Function.Bijective (fderiv ℝ
          (chartAt Euc4 (D'.framing (w,v)) ∘ sphereLocalFramedMap4D D' w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)))) := by
  let A : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun p =>
    (p.1,⟨a.toEquiv p.2.1,ha p.2.2⟩)
  have hA : Continuous A := continuous_fst.prodMk
    ((a.contDiff_toFun.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have hAinj : Injective A := by
    intro p q heq
    have hfst := congrArg (fun z : SphereS2 × ClosedD2 => z.1) heq
    change p.1=q.1 at hfst
    apply Prod.ext hfst
    apply Subtype.ext
    have hS := congrArg (fun z : SphereS2 × ClosedD2 => z.2.1) heq
    change a.toEquiv p.2.1=a.toEquiv q.2.1 at hS
    exact a.toEquiv.injective hS
  let D' : CInfFramedSphere Euc4 K :=
    { framing := ⟨D.framing ∘ A,D.framing.continuous.comp hA⟩
      disjoint_K := disjoint_left.mpr (by
        rintro _ ⟨p,rfl⟩ hp
        exact disjoint_left.mp D.disjoint_K (mem_range_self (A p)) hp)
      locally_injective := by
        intro p
        obtain ⟨V,hV,hVinj⟩ := D.locally_injective (A p)
        refine ⟨A ⁻¹' V,hA.continuousAt.preimage_mem_nhds hV,?_⟩
        intro x hx y hy heq
        exact hAinj (hVinj hx hy heq)
      extMap := fun p => D.extMap (p.1,a.toEquiv p.2)
      contMDiff_extMap := D.contMDiff_extMap.comp
        (contDiff_fst.prodMk (a.contDiff_toFun.comp contDiff_snd)).contMDiff
      extMap_eq := fun w v => D.extMap_eq w ⟨a.toEquiv v.1,ha v.2⟩ }
  refine ⟨D',fun _ _ => rfl,?_⟩
  intro w v
  let z := euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)
  let L := sphereLocalFramedMap4D D w
  let Ψ := a.v3NormalLift
  have hΨz : Ψ.toEquiv z = euc2ProdToEuc4 (sphereLocalCoord4D w,a.toEquiv v.1) := by
    change euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,a.toEquiv (euc4ToEuc2Prod z).2) = _
    dsimp only [z]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hBijL : Function.Bijective (fderiv ℝ L (Ψ.toEquiv z)) := by
    rw [hΨz]
    simpa only [chartAt_self_eq,OpenPartialHomeomorph.refl_apply,id_comp,L]
      using hDreg w ⟨a.toEquiv v.1,ha v.2⟩
  have hDiffL : DifferentiableAt ℝ L (Ψ.toEquiv z) := by
    by_contra h
    rw [fderiv_zero_of_not_differentiableAt h] at hBijL
    have heq := hBijL.1 (a₁ := (0:Euc4)) (a₂ := WithLp.toLp 2 ![(1:ℝ),0,0,0]) (by simp)
    have hf := congrArg (fun u : Euc4 => u 0) heq
    norm_num at hf
  have hComp : sphereLocalFramedMap4D D' w = L ∘ Ψ.toEquiv := by
    funext x
    change D.extMap (sphereLocalParam4D w (euc4ToEuc2Prod x).1,
      a.toEquiv (euc4ToEuc2Prod x).2) =
      D.extMap (sphereLocalParam4D w
        (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2)
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rfl
  rw [chartAt_self_eq, hComp]
  change Function.Bijective (fderiv ℝ (L ∘ Ψ.toEquiv) z)
  rw [fderiv_comp z hDiffL ((Ψ.contDiff_toFun.differentiable (by simp)) _)]
  exact hBijL.comp (Ψ.bijective_fderiv z)

set_option maxHeartbeats 500000 in
/-- The precise small normal-disc diffeomorphism needed to turn a
raw affine patch into the corresponding normalized affine patch.
Its core is fixed. No quantitative derivative bound on ψ is required:
the new patch radius is chosen by continuity at the actual center. -/
theorem exists_normalized_patch_fibre_v3
    (ψ : SmoothEucDiffeo 2) (c : Euc2) {τ : ℝ} (hτ : 0<τ) {R : ℝ} (hR : 0<R) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ<R ∧
      ∃ a : SmoothEucDiffeo 2,
        a.toEquiv 0 = 0 ∧ MapsTo a.toEquiv ClosedD2 ClosedD2 ∧
        (∀ v : Euc2, c + τ • a.toEquiv v =
          ψ.toEquiv (ψ.toEquiv.symm c + ρ • v)) := by
  let c' := ψ.toEquiv.symm c
  have hNear : ∀ᶠ x in 𝓝 c', ψ.toEquiv x ∈ ball c τ := by
    apply ψ.contDiff_toFun.continuous.continuousAt
    apply isOpen_ball.mem_nhds
    change ψ.toEquiv (ψ.toEquiv.symm c) ∈ ball c τ
    rw [ψ.toEquiv.apply_symm_apply]
    exact mem_ball_self hτ
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  have hBnd (x : Euc2) (hx : x ∈ ball c' d) : ψ.toEquiv x ∈ ball c τ :=
    hBall hx
  let ρ := min (d/2) (R/2)
  have hρ : 0<ρ := lt_min (half_pos hd) (half_pos hR)
  refine ⟨ρ,hρ,(min_le_right _ _).trans_lt (by linarith),?_⟩
  let A : Euc2 → Euc2 := fun v => τ⁻¹ • (ψ.toEquiv (c' + ρ • v) - c)
  let B : Euc2 → Euc2 := fun v => ρ⁻¹ • (ψ.toEquiv.symm (c+τ • v)-c')
  have hAffineA : ContDiff ℝ ∞ (fun v : Euc2 => c'+ρ • v) :=
    contDiff_const.add (contDiff_id.const_smul ρ)
  have hAffineB : ContDiff ℝ ∞ (fun v : Euc2 => c+τ • v) :=
    contDiff_const.add (contDiff_id.const_smul τ)
  have hA : ContDiff ℝ ∞ A :=
    ((ψ.contDiff_toFun.comp hAffineA).sub contDiff_const).const_smul τ⁻¹
  have hB : ContDiff ℝ ∞ B :=
    ((ψ.contDiff_invFun.comp hAffineB).sub contDiff_const).const_smul ρ⁻¹
  have hLeft : LeftInverse B A := by
    intro v
    dsimp only [A,B]
    rw [smul_smul,mul_inv_cancel₀ hτ.ne',one_smul,add_sub_cancel,
      ψ.toEquiv.symm_apply_apply,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hρ.ne',one_smul]
  have hRight : RightInverse B A := by
    intro v
    dsimp only [A,B]
    rw [smul_smul,mul_inv_cancel₀ hρ.ne',one_smul,add_sub_cancel,
      ψ.toEquiv.apply_symm_apply,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hτ.ne',one_smul]
  let a : SmoothEucDiffeo 2 := ⟨⟨A,B,hLeft,hRight⟩,hA,hB⟩
  refine ⟨a,?_,?_,?_⟩
  · change τ⁻¹ • (ψ.toEquiv (c'+ρ • (0:Euc2))-c)=0
    simp [c']
  · intro v hv
    have hV : c'+ρ • v ∈ ball c' d := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
      have hn := mem_closedBall_zero_iff.mp hv
      exact (mul_le_of_le_one_right hρ.le hn).trans_lt
        ((min_le_left _ _).trans_lt (by linarith))
    have hu : ψ.toEquiv (c'+ρ • v) ∈ ball c τ := hBnd _ hV
    have hu' : ‖ψ.toEquiv (c'+ρ • v)-c‖ < τ := by
      simpa only [mem_ball,dist_eq_norm] using hu
    change τ⁻¹ • (ψ.toEquiv (c'+ρ • v)-c) ∈ ClosedD2
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hτ,inv_mul_eq_div,div_le_one hτ]
    exact hu'.le
  · intro v
    change c + τ • (τ⁻¹ • (ψ.toEquiv (c'+ρ • v)-c)) = _
    rw [smul_smul,mul_inv_cancel₀ hτ.ne',one_smul,add_sub_cancel]

#print axioms exists_regular_sphere_normal_reparam_v3
#print axioms exists_normalized_patch_fibre_v3

end Poincare4DModern.Core
