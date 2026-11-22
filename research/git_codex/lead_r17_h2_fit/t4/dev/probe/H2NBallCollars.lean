import H2NBallModel
import TriadR5ModelTransfer

/-! T4(b), short-slab model: all three `CollaredFace`s (`lower`, `upper`, `side`) on
`BallCyl = Ball4 × unitInterval`, plus `collaredFace_tangent_of_collar`,
`contMDiffAt_halfSpace1`, and `contMDiffAt_to_opens`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace WithLp
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open DifferentialGeometry.Topology TriadContractR5
open CompactTriadInterface (Corner5 triadModel CollaredFace)

theorem collaredFace_tangent_of_collar {X : Type} [TopologicalSpace X] [ChartedSpace Corner5 X]
    [IsManifold triadModel ∞ X] {A : Set X} [ChartedSpace (EuclideanHalfSpace 4) A]
    [IsManifold (𝓡∂ 4) ∞ A] (hsm : ContMDiff (𝓡∂ 4) triadModel ∞ (Subtype.val : A → X))
    (col : OpenPartialHomeomorph X (A × EuclideanHalfSpace 1))
    (hz_in : ∀ a : A, (a,CompactTriadInterface.collarZero) ∈ col.target)
    (hz_eq : ∀ a : A, col.symm (a,CompactTriadInterface.collarZero) = a.val)
    (hfwd : ContMDiffOn triadModel triadModel ∞ col col.source) (a : A) :
    Injective (mfderiv (𝓡∂ 4) triadModel (Subtype.val : A → X) a) := by
  have ht := hz_in a
  have hs : a.val ∈ col.source := by rw [← hz_eq a]; exact col.map_target ht
  have hc := (hfwd a.val hs).contMDiffAt (col.open_source.mem_nhds hs)
  have he (b : A) : (col b.val).1 = b := by rw [← hz_eq b,col.right_inv (hz_in b)]
  have hm := mfderiv_comp a ((contMDiffAt_fst.comp a.val hc).mdifferentiableAt (by simp))
    ((hsm a).mdifferentiableAt (by simp))
  change mfderiv (𝓡∂ 4) (𝓡∂ 4) (fun b : A => (col b.val).1) a = _ at hm
  rw [show (fun b : A => (col b.val).1) = id from funext he,mfderiv_id] at hm
  intro u v huv
  have h := congrArg (mfderiv triadModel (𝓡∂ 4) (fun x => (col x).1) a.val) huv
  exact (congrArg (fun f => f u) hm).trans (h.trans (congrArg (fun f => f v) hm).symm)

theorem contMDiffAt_halfSpace1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → EuclideanHalfSpace 1} {m : M} (hc : ContinuousAt f m)
    (hf : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun x => (f x).val 0) m) :
    ContMDiffAt I (𝓡∂ 1) ∞ f m := by
  rw [contMDiffAt_iff_target]
  refine ⟨hc,?_⟩
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (toLp 2 fun _ => (1 : ℝ))
  have hL : (extChartAt (𝓡∂ 1) (f m) ∘ f) = L ∘ (fun x => (f x).val 0) :=
    funext fun x => by ext i; fin_cases i; simp [L]
  rw [hL]; exact L.contDiff.contMDiff.contMDiffAt.comp m hf

theorem contMDiffAt_to_opens {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    {V : Opens N} {f : M → V} {m : M} (hc : ContinuousAt f m)
    (hf : ContMDiffAt I I' ∞ (fun x => (f x).val) m) : ContMDiffAt I I' ∞ f m := by
  rw [contMDiffAt_iff_target]
  refine ⟨hc,?_⟩
  have h1 : ContMDiffAt I 𝓘(ℝ,E') ∞ (extChartAt I' (f m).val ∘ fun x => (f x).val) m :=
    ((contMDiffOn_extChartAt (I := I') (x := (f m).val)).contMDiffAt
      ((chartAt H' (f m).val).open_source.mem_nhds (mem_chart_source H' (f m).val))).comp m hf
  exact h1.congr_of_eventuallyEq (.of_forall fun _ => rfl)

private def endFaceHomeo (t0 : unitInterval) : Ball4 ≃ₜ {x : BallCyl | x.2 = t0} where
  toFun u := ⟨(u,t0),rfl⟩; invFun x := x.val.1
  left_inv _ := rfl; right_inv x := Subtype.ext (Prod.ext rfl x.property.symm)
  continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
  continuous_invFun := continuous_fst.comp continuous_subtype_val

private def ballCyl_endCollar (t0 : unitInterval)
    (c0 : OpenPartialHomeomorph BallCyl (Ball4 × EuclideanHalfSpace 1))
    (hc_fwd : ContMDiffOn triadModel triadModel ∞ c0 c0.source)
    (hc_inv : ContMDiffOn triadModel triadModel ∞ c0.symm c0.target)
    (hz_in : ∀ u : Ball4, (u,CompactTriadInterface.collarZero) ∈ c0.target)
    (hz_eq : ∀ u : Ball4, c0.symm (u,CompactTriadInterface.collarZero) = (u,t0))
    (hf_iff : ∀ x ∈ c0.source, x.2 = t0 ↔ (c0 x).2.val 0 = 0) :
    CollaredFace BallCyl {x : BallCyl | x.2 = t0} := by
  let e := endFaceHomeo t0
  letI : ChartedSpace (EuclideanHalfSpace 4) {x : BallCyl | x.2 = t0} := carrierCharts (H := EuclideanHalfSpace 4) e
  haveI hM : IsManifold (𝓡∂ 4) ∞ {x : BallCyl | x.2 = t0} := carrier_manifold (𝓡∂ 4) e
  let hD := carrierDiffeomorph (𝓡∂ 4) e
  have hsm : ContMDiff (𝓡∂ 4) triadModel ∞ (Subtype.val : {x : BallCyl | x.2 = t0} → BallCyl) := by
    rw [show (Subtype.val : {x : BallCyl | x.2 = t0} → BallCyl) = (fun u => (u,t0)) ∘ hD.symm from funext fun x => by
      obtain ⟨u,rfl⟩ := e.surjective x; change (u,t0) = (e.symm (e u),t0); rw [e.symm_apply_apply]]
    exact (contMDiff_id.prodMk contMDiff_const).comp hD.symm.contMDiff
  let col := c0.trans (e.prodCongr (Homeomorph.refl _)).toOpenPartialHomeomorph
  have hfwd : ContMDiffOn triadModel triadModel ∞ col col.source :=
    (hD.prodCongr (Diffeomorph.refl (𝓡∂ 1) _ ∞)).contMDiff.comp_contMDiffOn (hc_fwd.mono fun _ hx => hx.1)
  have hinv : ContMDiffOn triadModel triadModel ∞ col.symm col.target :=
    hc_inv.comp (hD.prodCongr (Diffeomorph.refl (𝓡∂ 1) _ ∞)).symm.contMDiff.contMDiffOn fun _ hx => hx.2
  have hzi : ∀ a : {x : BallCyl | x.2 = t0}, (a,CompactTriadInterface.collarZero) ∈ col.target := fun a => ⟨trivial,hz_in (e.symm a)⟩
  have hze : ∀ a : {x : BallCyl | x.2 = t0}, col.symm (a,CompactTriadInterface.collarZero) = a.val := fun a => by
    obtain ⟨u,rfl⟩ := e.surjective a; change c0.symm (e.symm (e u),CompactTriadInterface.collarZero) = (u,t0); rw [e.symm_apply_apply,hz_eq]
  exact ⟨inferInstance,hM,hsm,collaredFace_tangent_of_collar hsm col hzi hze hfwd,col,hzi,hze,fun x hx => hf_iff x hx.1,hfwd,hinv⟩

def ballCyl_lowerCollar : CollaredFace BallCyl {x : BallCyl | x.2 = 0} :=
  ballCyl_endCollar 0 (ProductTopology.lowerCollar (P := Ball4)) (ProductTopology.lowerCollar_smooth (P := Ball4))
    (ProductTopology.lowerCollar_inverse_smooth (P := Ball4)) (ProductTopology.bottomCollar (P := Ball4)).zero_target
    (ProductTopology.bottomCollar (P := Ball4)).zero_eq (ProductTopology.bottomCollar (P := Ball4)).face_iff

def ballCyl_upperCollar : CollaredFace BallCyl {x : BallCyl | x.2 = 1} :=
  ballCyl_endCollar 1 (ProductTopology.upperCollar (P := Ball4)) (ProductTopology.upperCollar_smooth (P := Ball4))
    (ProductTopology.upperCollar_inverse_smooth (P := Ball4)) (ProductTopology.topCollar (P := Ball4)).zero_target
    (ProductTopology.topCollar (P := Ball4)).zero_eq (ProductTopology.topCollar (P := Ball4)).face_iff

private def sideFaceHomeo : Cylinder.P ≃ₜ {x : BallCyl | ‖x.1.val‖ = 1} where
  toFun q := ⟨(⟨q.2.val,mem_closedBall_zero_iff.2 (norm_eq_of_mem_sphere q.2).le⟩,q.1),
    norm_eq_of_mem_sphere q.2⟩
  invFun x := (x.val.2,⟨x.val.1.val,mem_sphere_zero_iff_norm.2 x.property⟩)
  left_inv q := Prod.ext rfl (Subtype.ext rfl)
  right_inv x := Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)
  continuous_toFun := (((continuous_subtype_val.comp continuous_snd).subtype_mk _).prodMk
    continuous_fst).subtype_mk _
  continuous_invFun := (continuous_snd.comp continuous_subtype_val).prodMk
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _)

def ballCyl_sideCollar : CollaredFace BallCyl {x : BallCyl | ‖x.1.val‖ = 1} := by
  let e := sideFaceHomeo
  letI : ChartedSpace (EuclideanHalfSpace 4) {x : BallCyl | ‖x.1.val‖ = 1} :=
    carrierCharts (H := EuclideanHalfSpace 4) e
  haveI hM : IsManifold (𝓡∂ 4) ∞ {x : BallCyl | ‖x.1.val‖ = 1} := carrier_manifold (𝓡∂ 4) e
  let hD := carrierDiffeomorph (𝓡∂ 4) e
  let s0 : Cylinder.Sphere3 := ⟨EuclideanSpace.single 0 (1 : ℝ),by
    rw [mem_sphere_zero_iff_norm]; simp [EuclideanSpace.single,PiLp.norm_single]⟩
  let normHalf (r : ℝ) (hr : r ≤ 1) : EuclideanHalfSpace 1 := ⟨toLp 2 (fun _ => 1 - r),by simp [hr]⟩
  let toF : BallCyl → Cylinder.P × EuclideanHalfSpace 1 := fun x =>
    if h : 1/2 < ‖x.1.val‖ then
      ((x.2,⟨‖x.1.val‖⁻¹ • x.1.val,mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),inv_mul_cancel₀ (by linarith)])⟩),
        normHalf ‖x.1.val‖ (mem_closedBall_zero_iff.1 x.1.property))
    else ((0,s0),CompactTriadInterface.collarZero)
  let invF : Cylinder.P × EuclideanHalfSpace 1 → BallCyl := fun q =>
    if h : q.2.val 0 < 1/2 then
      (⟨(1 - q.2.val 0) • q.1.2.val,mem_closedBall_zero_iff.2 (by
          have h0 : 0 ≤ q.2.val 0 := q.2.property
          rw [norm_smul,Real.norm_of_nonneg (by linarith),norm_eq_of_mem_sphere q.1.2,mul_one]; linarith)⟩,q.1.1)
    else (⟨0,by simp⟩,0)
  have htoF : ∀ x : BallCyl, 1/2 < ‖x.1.val‖ →
      (toF x).1.1 = x.2 ∧ (toF x).1.2.val = ‖x.1.val‖⁻¹ • x.1.val ∧ (toF x).2.val 0 = 1 - ‖x.1.val‖ := fun x hx => by
    dsimp only [toF]; rw [dite_eq_left hx]; exact ⟨rfl,rfl,rfl⟩
  have hinvF : ∀ q : Cylinder.P × EuclideanHalfSpace 1, q.2.val 0 < 1/2 →
      (invF q).1.val = (1 - q.2.val 0) • q.1.2.val ∧ (invF q).2 = q.1.1 := fun q hq => by
    dsimp only [invF]; rw [dite_eq_left hq]; exact ⟨rfl,rfl⟩
  let col0 : OpenPartialHomeomorph BallCyl (Cylinder.P × EuclideanHalfSpace 1) :=
    { toFun := toF
      invFun := invF
      source := {x : BallCyl | 1/2 < ‖x.1.val‖}
      target := {q : Cylinder.P × EuclideanHalfSpace 1 | q.2.val 0 < 1/2}
      map_source' := fun x hx => by
        have hx' : 1/2 < ‖x.1.val‖ := hx; change (toF x).2.val 0 < 1/2
        rw [(htoF x hx').2.2]; linarith
      map_target' := fun q hq => by
        have hq' : q.2.val 0 < 1/2 := hq; have h0 : 0 ≤ q.2.val 0 := q.2.property
        change 1/2 < ‖(invF q).1.val‖; rw [(hinvF q hq').1,norm_smul,Real.norm_of_nonneg (by linarith),
          norm_eq_of_mem_sphere q.1.2,mul_one]; linarith
      left_inv' := fun x hx => by
        have hx' : 1/2 < ‖x.1.val‖ := hx
        have hlt : (toF x).2.val 0 < 1/2 := by rw [(htoF x hx').2.2]; linarith
        apply Prod.ext
        · apply Subtype.ext; rw [(hinvF _ hlt).1,(htoF x hx').2.2,(htoF x hx').2.1,sub_sub_cancel,smul_smul,
            mul_inv_cancel₀ (by linarith),one_smul]
        · rw [(hinvF _ hlt).2,(htoF x hx').1]
      right_inv' := fun q hq => by
        have hq' : q.2.val 0 < 1/2 := hq; have h0 : 0 ≤ q.2.val 0 := q.2.property
        have hn : ‖(invF q).1.val‖ = 1 - q.2.val 0 := by
          rw [(hinvF q hq').1,norm_smul,Real.norm_of_nonneg (by linarith),norm_eq_of_mem_sphere q.1.2,mul_one]
        have hgt : 1/2 < ‖(invF q).1.val‖ := by rw [hn]; linarith
        apply Prod.ext
        · apply Prod.ext
          · rw [(htoF _ hgt).1,(hinvF q hq').2]
          · apply Subtype.ext; rw [(htoF _ hgt).2.1,hn,(hinvF q hq').1,smul_smul,
              inv_mul_cancel₀ (by linarith),one_smul]
        · apply Subtype.ext; ext i; fin_cases i; change (toF (invF q)).2.val 0 = q.2.val 0
          rw [(htoF _ hgt).2.2,hn]; ring
      open_source := isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst).norm
      open_target := isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const
      continuousOn_toFun := by
        refine ContinuousOn.prodMk (ContinuousOn.prodMk ?_ ?_) ?_
        · exact continuous_snd.continuousOn.congr fun x hx => (htoF x hx).1
        · refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
          exact ((((continuous_subtype_val.comp continuous_fst).norm.continuousOn.inv₀ fun x hx =>
            by have hx' : 1/2 < ‖x.1.val‖ := hx; change ‖x.1.val‖ ≠ 0; linarith).smul
            (continuous_subtype_val.comp continuous_fst).continuousOn).congr fun x hx => (htoF x hx).2.1)
        · refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
          exact (((PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
            (continuous_pi fun _ => continuous_const.sub (continuous_subtype_val.comp continuous_fst).norm)).continuousOn.congr
            fun x hx => by ext i; fin_cases i; exact (htoF x hx).2.2)
      continuousOn_invFun := by
        refine ContinuousOn.prodMk ?_ ?_
        · refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
          exact (((continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
            (continuous_subtype_val.comp continuous_snd))).smul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).continuousOn.congr
            fun q hq => (hinvF q hq).1)
        · exact (continuous_fst.comp continuous_fst).continuousOn.congr fun q hq => (hinvF q hq).2 }
  haveI : Fact (Module.finrank ℝ Euclidean4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hsm : ContMDiff (𝓡∂ 4) triadModel ∞ (Subtype.val : {x : BallCyl | ‖x.1.val‖ = 1} → BallCyl) := by
    have hv : (Subtype.val : {x : BallCyl | ‖x.1.val‖ = 1} → BallCyl) =
        (fun q : Cylinder.P => (⟨q.2.val,mem_closedBall_zero_iff.2 (norm_eq_of_mem_sphere q.2).le⟩,q.1)) ∘ hD.symm :=
      funext fun x => by obtain ⟨q,rfl⟩ := e.surjective x; apply Prod.ext
                         · apply Subtype.ext; change q.2.val = ((e.symm (e q)).2).val; rw [e.symm_apply_apply]
                         · change q.1 = (e.symm (e q)).1; rw [e.symm_apply_apply]
    have hmid : ContMDiff Cylinder.I0 triadModel ∞
        (fun q : Cylinder.P => (⟨q.2.val,mem_closedBall_zero_iff.2 (norm_eq_of_mem_sphere q.2).le⟩,q.1) : Cylinder.P → BallCyl) :=
      fun q => (ball_contMDiffAt_of_ambient ((continuous_subtype_val.comp continuous_snd).subtype_mk _).continuousAt
        ((contMDiff_coe_sphere (n := 3) (E := Euclidean4) (m := ∞)).contMDiffAt.comp q contMDiffAt_snd)).prodMk contMDiffAt_fst
    rw [hv]; exact (hmid.comp Cylinder.modelDiffeomorph.symm.contMDiff).comp hD.symm.contMDiff
  let Uopen : Opens Ball4 := ⟨{u : Ball4 | 1/2 < ‖u.val‖},isOpen_lt continuous_const continuous_subtype_val.norm⟩
  have hrad_sm : ContMDiff (𝓡∂ 4) (𝓡 3) ∞
      (fun u : Uopen => (⟨‖u.val.val‖⁻¹ • u.val.val,mem_sphere_zero_iff_norm.2 (by
        have hu : 1/2 < ‖u.val.val‖ := u.property
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),inv_mul_cancel₀ (by linarith)])⟩ : Cylinder.Sphere3)) := by
    refine ContMDiff.codRestrict_sphere (n := 3) (E := Euclidean4) ?_ _
    intro u; have hu : 1/2 < ‖u.val.val‖ := u.property
    have hval : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,Euclidean4) ∞ (fun v : Uopen => v.val.val) u :=
      (ballVal_smooth u.val).comp u (contMDiff_subtype_val u)
    have hnorm : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,ℝ) ∞ (fun v : Uopen => ‖v.val.val‖) u :=
      (contDiffAt_norm ℝ (norm_ne_zero_iff.1 (by linarith))).contMDiffAt.comp u hval
    exact ((contDiffAt_id.inv (by linarith : ‖u.val.val‖ ≠ 0)).contMDiffAt.comp u hnorm).smul hval
  have hc0_fwd : ContMDiffOn triadModel triadModel ∞ col0 col0.source := by
    intro x hx; have hx' : 1/2 < ‖x.1.val‖ := hx
    have hval : ContMDiffAt triadModel 𝓘(ℝ,Euclidean4) ∞ (fun y : BallCyl => y.1.val) x :=
      (ballVal_smooth x.1).comp x contMDiffAt_fst
    have hnorm : ContMDiffAt triadModel 𝓘(ℝ,ℝ) ∞ (fun y : BallCyl => ‖y.1.val‖) x :=
      (contDiffAt_norm ℝ (norm_ne_zero_iff.1 (by linarith))).contMDiffAt.comp x hval
    have h1 : ContMDiffAt triadModel (𝓡∂ 4) ∞ (fun y : BallCyl => (col0 y).1) x := by
      let toU : Ball4 → Uopen := fun u => if h : 1/2 < ‖u.val‖ then ⟨u,h⟩ else ⟨x.1,hx'⟩
      have htoU_eq : ∀ u : Ball4, 1/2 < ‖u.val‖ → (toU u).val = u := fun u hu => by
        dsimp only [toU]; rw [dite_eq_left hu]
      have htoU_cont : ContinuousAt toU x.1 := IsInducing.subtypeVal.continuousAt_iff.2
        (continuousAt_id.congr (Filter.mem_of_superset (Uopen.isOpen.mem_nhds hx') fun u hu => (htoU_eq u hu).symm))
      have htoU_sm : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ toU x.1 :=
        contMDiffAt_to_opens htoU_cont (contMDiffAt_id.congr_of_eventuallyEq
          (Filter.mem_of_superset (Uopen.isOpen.mem_nhds hx') fun u hu => htoU_eq u hu))
      have htoU_x : toU x.1 = ⟨x.1,hx'⟩ := Subtype.ext (htoU_eq x.1 hx')
      have hrad_at : ContMDiffAt triadModel (𝓡 3) ∞ (fun y : BallCyl => (col0 y).1.2) x := by
        have hcomp := ((hrad_sm (toU x.1)).comp x.1 htoU_sm).comp x (contMDiffAt_fst (I := 𝓡∂ 4) (J := 𝓡∂ 1))
        exact hcomp.congr_of_eventuallyEq (Filter.mem_of_superset (col0.open_source.mem_nhds hx) fun y hy => by
          have hy' : 1/2 < ‖y.1.val‖ := hy; apply Subtype.ext
          change (toF y).1.2.val = ‖(toU y.1).val.val‖⁻¹ • (toU y.1).val.val
          rw [(htoF y hy').2.1,htoU_eq y.1 hy'])
      have ht_at : ContMDiffAt triadModel (𝓡∂ 1) ∞ (fun y : BallCyl => (col0 y).1.1) x :=
        contMDiffAt_snd.congr_of_eventuallyEq (Filter.mem_of_superset (col0.open_source.mem_nhds hx)
          fun y hy => (htoF y hy).1)
      exact Cylinder.modelDiffeomorph.contMDiff.contMDiffAt.comp x (ht_at.prodMk hrad_at)
    have h2 : ContMDiffAt triadModel (𝓡∂ 1) ∞ (fun y : BallCyl => (col0 y).2) x :=
      contMDiffAt_halfSpace1 ((col0.continuousOn.continuousAt (col0.open_source.mem_nhds hx)).snd)
        ((contMDiffAt_const.sub hnorm).congr_of_eventuallyEq
          (Filter.mem_of_superset (col0.open_source.mem_nhds hx) fun y hy => (htoF y hy).2.2))
    exact (h1.prodMk h2).contMDiffWithinAt
  have hc0_inv : ContMDiffOn triadModel triadModel ∞ col0.symm col0.target := by
    intro q hq
    have hq1 : ContMDiffAt triadModel Cylinder.I0 ∞ (fun p : Cylinder.P × EuclideanHalfSpace 1 => p.1) q :=
      Cylinder.modelDiffeomorph.symm.contMDiff.contMDiffAt.comp q contMDiffAt_fst
    have hq2 : ContMDiffAt triadModel 𝓘(ℝ,ℝ) ∞ (fun p : Cylinder.P × EuclideanHalfSpace 1 => p.2.val 0) q :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contMDiff.contMDiffAt.comp q
        ((𝓡∂ 1).contMDiff.contMDiffAt.comp q contMDiffAt_snd)
    have hsph : ContMDiffAt triadModel 𝓘(ℝ,Euclidean4) ∞ (fun p : Cylinder.P × EuclideanHalfSpace 1 => p.1.2.val) q :=
      (contMDiff_coe_sphere (n := 3) (E := Euclidean4) (m := ∞)).contMDiffAt.comp q (contMDiffAt_snd.comp q hq1)
    have hball : ContMDiffAt triadModel (𝓡∂ 4) ∞ (fun p : Cylinder.P × EuclideanHalfSpace 1 => (col0.symm p).1) q :=
      ball_contMDiffAt_of_ambient ((col0.continuousOn_symm.continuousAt (col0.open_target.mem_nhds hq)).fst)
        (((contMDiffAt_const.sub hq2).smul hsph).congr_of_eventuallyEq
          (Filter.mem_of_superset (col0.open_target.mem_nhds hq) fun p hp => (hinvF p hp).1))
    have ht : ContMDiffAt triadModel (𝓡∂ 1) ∞ (fun p : Cylinder.P × EuclideanHalfSpace 1 => (col0.symm p).2) q :=
      (contMDiffAt_fst.comp q hq1).congr_of_eventuallyEq
        (Filter.mem_of_superset (col0.open_target.mem_nhds hq) fun p hp => (hinvF p hp).2)
    exact (hball.prodMk ht).contMDiffWithinAt
  let col := col0.trans (e.prodCongr (Homeomorph.refl _)).toOpenPartialHomeomorph
  have hfwd : ContMDiffOn triadModel triadModel ∞ col col.source :=
    (hD.prodCongr (Diffeomorph.refl (𝓡∂ 1) _ ∞)).contMDiff.comp_contMDiffOn (hc0_fwd.mono fun _ hx => hx.1)
  have hinv : ContMDiffOn triadModel triadModel ∞ col.symm col.target :=
    hc0_inv.comp (hD.prodCongr (Diffeomorph.refl (𝓡∂ 1) _ ∞)).symm.contMDiff.contMDiffOn fun _ hx => hx.2
  have hzi : ∀ a : {x : BallCyl | ‖x.1.val‖ = 1}, (a,CompactTriadInterface.collarZero) ∈ col.target := fun _ =>
    ⟨trivial,by change (0 : ℝ) < 1/2; norm_num⟩
  have hze : ∀ a : {x : BallCyl | ‖x.1.val‖ = 1}, col.symm (a,CompactTriadInterface.collarZero) = a.val := fun a => by
    obtain ⟨q,rfl⟩ := e.surjective a
    change invF (e.symm (e q),CompactTriadInterface.collarZero) = _
    rw [e.symm_apply_apply]
    have h0 : (CompactTriadInterface.collarZero : EuclideanHalfSpace 1).val 0 < 1/2 := by
      change (0 : ℝ) < 1/2; norm_num
    apply Prod.ext
    · apply Subtype.ext; rw [(hinvF _ h0).1]; change (1 - (0 : ℝ)) • q.2.val = q.2.val; simp
    · rw [(hinvF _ h0).2]; rfl
  have hfi : ∀ x ∈ col.source, ‖x.1.val‖ = 1 ↔ (col x).2.val 0 = 0 := fun x hx => by
    have hx' : 1/2 < ‖x.1.val‖ := hx.1; change ‖x.1.val‖ = 1 ↔ (toF x).2.val 0 = 0
    rw [(htoF x hx').2.2]; constructor <;> intro h <;> linarith
  exact ⟨inferInstance,hM,hsm,collaredFace_tangent_of_collar hsm col hzi hze hfwd,
    col,hzi,hze,hfi,hfwd,hinv⟩

end Poincare4D.H2N
