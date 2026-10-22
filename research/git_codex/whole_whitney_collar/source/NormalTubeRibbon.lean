import TubeRibbonTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.WholeWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open NormalTubeParallelTransversality ActualMorseSphereNormalFraming

/-- The actual full tube supplies the transverse direction. Its positive
width depends only on the original normal-ball point, uniformly for the
ENTIRE real arc, not on finitely many unrelated local patches. -/
theorem uniformTubeRibbonTarget_holds
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    {r : ℝ} (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (a : NormalBall r) (γ : ℝ→CellBoundary 3) : uniformTubeRibbonTarget O T a γ := by
  intro hγ hγreg
  obtain ⟨n,hn⟩ := exists_norm_eq E2 (show (0:ℝ)≤1 by norm_num)
  have hn0 : n≠0 := by intro he; rw [he,norm_zero] at hn; norm_num at hn
  let δ : ℝ := (r-‖a.val‖)/2
  have hδ : 0<δ := by dsimp [δ]; linarith [a.property]
  have hline (s : thinInterval δ) : ‖a.val+s.val • n‖<r := by
    have hs : |s.val|<δ := abs_lt.mpr s.property
    calc
      ‖a.val+s.val • n‖ ≤ ‖a.val‖+‖s.val • n‖ := norm_add_le _ _
      _ = ‖a.val‖+|s.val| := by rw [norm_smul,Real.norm_eq_abs,hn,mul_one]
      _ < r := by dsimp [δ] at hs; linarith [a.property]
  let L : thinInterval δ→NormalBall r := fun s=>⟨a.val+s.val • n,hline s⟩
  have hLs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ L := by
    apply (ContMDiff.subtypeVal_comp_iff (normalBallOpen r) L).mp
    exact contMDiff_const.add
      ((contMDiff_subtype_val (I:=𝓘(ℝ,ℝ)) (U:=thinInterval δ)).smul contMDiff_const)
  let f : ℝ→E2 := fun s=>a.val+s • n
  let A : ℝ→L[ℝ]E2 := ContinuousLinearMap.toSpanSingleton ℝ n
  have hf (s : ℝ) : HasFDerivAt f A s := by
    have H := (hasFDerivAt_const a.val s).add A.hasFDerivAt
    have he : ((fun _ : ℝ=>a.val)+⇑A)=f := rfl
    rw [he,zero_add] at H
    exact H
  have hfm : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ f :=
    contMDiff_const.add (contMDiff_id.smul contMDiff_const)
  have hfinj (s : ℝ) : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) f s) := by
    apply PrescribedCornerImmersion.normed_mfderiv_injective_of_fderiv_injective
    rw [(hf s).fderiv]
    exact smul_left_injective ℝ hn0
  have hLinj (s : thinInterval δ) : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) L s) := by
    have hv := contMDiff_subtype_val (I:=𝓘(ℝ,ℝ)) (U:=thinInterval δ) (n:=∞)
    have hj : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (Subtype.val : thinInterval δ→ℝ) s) :=
      (openInclusionDerivative (I:=𝓘(ℝ,ℝ)) (thinInterval δ) s).injective
    have hi : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2)
        (f ∘ (Subtype.val : thinInterval δ→ℝ)) s) := by
      rw [mfderiv_comp s (hfm.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))]
      exact (hfinj s.val).comp hj
    have he : f ∘ (Subtype.val : thinInterval δ→ℝ)=
        (Subtype.val : NormalBall r→E2) ∘ L := rfl
    rw [he,mfderiv_comp s ((normalBall_val_smooth r).mdifferentiableAt (by simp))
      (hLs.mdifferentiableAt (by simp))] at hi
    intro u v huv
    exact hi (congrArg (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2)
      (Subtype.val : NormalBall r→E2) (L s)) huv)
  have hprod : ContMDiff ribbonModel NormalProductModel ∞ (Prod.map L γ) :=
    (hLs.comp contMDiff_fst).prodMk (hγ.comp contMDiff_snd)
  have hprodInj (z : thinInterval δ×ℝ) :
      Injective (mfderiv ribbonModel NormalProductModel (Prod.map L γ) z) := by
    rw [mfderiv_prodMap (hLs.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))]
    intro v w hvw
    exact Prod.ext (hLinj z.1 (congrArg Prod.fst hvw)) (hγreg z.2 (congrArg Prod.snd hvw))
  refine ⟨δ,n,hδ,hn,⟨{
    map := T ∘ Prod.map L γ
    smooth := T.contMDiff.comp hprod
    ambient_rank := ?_
    normal := ?_
    sheet := ?_
    edge := ?_ }⟩⟩
  · intro z
    change Injective (mfderiv ribbonModel (𝓡∂ 4)
      (NormalTubeParallelTransversality.wholeTube O T ∘ Prod.map L γ) z)
    rw [mfderiv_comp z ((NormalTubeParallelTransversality.wholeTube_smooth O T).mdifferentiableAt (by simp))
      (hprod.mdifferentiableAt (by simp))]
    have hw : Injective (mfderiv NormalProductModel (𝓡∂ 4)
        (NormalTubeParallelTransversality.wholeTube O T) (Prod.map L γ z)) := by
      rw [←wholeTubeDerivativeAt_eq]
      exact (wholeTubeDerivativeAt O T (Prod.map L γ z)).injective
    exact hw.comp (hprodInj z)
  · intro z
    change (T.symm (T (L z.1,γ z.2))).1.val=_
    rw [T.symm_apply_apply]
  · intro z
    change (T.symm (T (L z.1,γ z.2))).2=_
    rw [T.symm_apply_apply]
  · intro hδ' t
    change (T (L ⟨0,by constructor <;> linarith⟩,γ t)).val=normalSlice O T a (γ t)
    have hz : L ⟨0,by constructor <;> linarith⟩=a := by apply Subtype.ext; simp [L]
    rw [hz]
    rfl

end Poincare4D.WholeWhitneyCollar
