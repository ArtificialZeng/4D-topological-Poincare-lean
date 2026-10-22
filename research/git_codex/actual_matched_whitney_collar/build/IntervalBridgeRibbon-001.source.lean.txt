import RibbonSourceCoordinates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMatchedWhitneyCollar
open WholeWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open NormalTubeParallelTransversality PrescribedCornerImmersion ActualMorseSphereNormalFraming

/-- A varying nonzero normal field gives a genuine rank-two product map.
The field derivative may be arbitrary: regularity of the sphere curve
first forces the longitudinal component of a kernel vector to vanish. -/
theorem interval_normal_product_rank (a : E2) (N : ℝ→E2)
    (hN : ContDiff ℝ ∞ N) (hn : ∀ t,N t≠0)
    (γ : ℝ→CellBoundary 3) (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ)
    (hγr : ∀ t∈Icc (0:ℝ) 1,Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t)) (z : Plane) (hz : z.2∈Icc (0:ℝ) 1) :
    Injective (mfderiv planeModel NormalProductModel
      (fun w : Plane=>(a+w.1 • N w.2,γ w.2)) z) := by
  let f : Plane→E2 := fun w=>a+w.1 • N w.2
  have hf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  have hsmooth : ContMDiff planeModel 𝓘(ℝ,ℝ) ∞ (Prod.snd : Plane→ℝ) :=
    contDiff_snd.contMDiff
  have hG : ContMDiff planeModel 𝓘(ℝ,E2) ∞ (γ ∘ Prod.snd) := hγ.comp hsmooth
  have hp := mfderiv_prodMk (hf.contMDiff.mdifferentiableAt (by simp))
    (hG.mdifferentiableAt (by simp)) (x:=z)
  have hg := mfderiv_comp z (hγ.mdifferentiableAt (by simp))
    (hsmooth.mdifferentiableAt (by simp))
  have hsnd : mfderiv planeModel 𝓘(ℝ,ℝ) (Prod.snd : Plane→ℝ) z=
      ContinuousLinearMap.snd ℝ ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (Prod.snd : Plane→ℝ) z=ContinuousLinearMap.snd ℝ ℝ ℝ
    exact hasFDerivAt_snd.fderiv
  have hdf := ((hasFDerivAt_fst (𝕜:=ℝ) (p:=z)).fun_smul
    (((hN.differentiable (by simp)) z.2).hasFDerivAt.comp z hasFDerivAt_snd)).const_add a
  change HasFDerivAt f _ z at hdf
  intro u v huv
  change (mfderiv planeModel NormalProductModel (fun w : Plane=>(f w,(γ ∘ Prod.snd) w)) z) u=
    (mfderiv planeModel NormalProductModel (fun w : Plane=>(f w,(γ ∘ Prod.snd) w)) z) v at huv
  rw [hp] at huv
  have h2 := congrArg Prod.snd huv
  rw [hg,hsnd] at h2
  have ht : u.2=v.2 := hγr z.2 hz h2
  have h1 := congrArg Prod.fst huv
  rw [mfderiv_eq_fderiv] at h1
  change fderiv ℝ f z u=fderiv ℝ f z v at h1
  rw [hdf.fderiv] at h1
  have hs : u.1=v.1 := by
    have he : u.1 • N z.2=v.1 • N z.2 := by
      change z.1 • fderiv ℝ N z.2 u.2+u.1 • N z.2=
        z.1 • fderiv ℝ N z.2 v.2+v.1 • N z.2 at h1
      rw [ht] at h1
      exact add_left_cancel h1
    exact (smul_left_injective ℝ (hn z.2)) he
  exact Prod.ext hs ht


variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- A bounded, smoothly varying ACTUAL normal field produces an immersed
ribbon of ONE positive width through the original full normal tube. This
retains its exact normal and sphere coordinates for all real edge times. -/
theorem actual_interval_normal_ribbon {r : ℝ} (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (a : NormalBall r) (N : ℝ→E2) (hN : ContDiff ℝ ∞ N)
    (hn : ∀ t,N t≠0) (M : ℝ) (hM : 0<M) (hb : ∀ t,‖N t‖≤M)
    (γ : ℝ→CellBoundary 3) (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ)
    (hγr : ∀ t∈Icc (0:ℝ) 1,Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t)) :
    ∃ (δ : ℝ) (hδ : 0<δ) (R : normalRibbonStrip δ→O),
      ContMDiff planeModel (𝓡∂ 4) ∞ R ∧
      (∀ z,z.val.2∈Icc (0:ℝ) 1 → Injective (mfderiv planeModel (𝓡∂ 4) (fun w=>(R w).val) z)) ∧
      (∀ z,(T.symm (R z)).1.val=a.val+z.val.1 • N z.val.2) ∧
      (∀ z,(T.symm (R z)).2=γ z.val.2) ∧
      ∀ t,(R ⟨(0,t),⟨by constructor <;> linarith,trivial⟩⟩).val=normalSlice O T a (γ t) := by
  let δ : ℝ := (r-‖a.val‖)/(2*M)
  have hδ : 0<δ := div_pos (sub_pos.mpr a.property) (by positivity)
  have hδM : δ*M=(r-‖a.val‖)/2 := by
    dsimp [δ]
    field_simp
  have hline (z : normalRibbonStrip δ) : ‖a.val+z.val.1 • N z.val.2‖<r := by
    have hz : |z.val.1|<δ := abs_lt.mpr z.property.1
    calc
      ‖a.val+z.val.1 • N z.val.2‖ ≤ ‖a.val‖+‖z.val.1 • N z.val.2‖ := norm_add_le _ _
      _ = ‖a.val‖+|z.val.1| *‖N z.val.2‖ := by rw [norm_smul,Real.norm_eq_abs]
      _ ≤ ‖a.val‖+|z.val.1| *M := by gcongr; exact hb _
      _ < ‖a.val‖+δ*M := by gcongr
      _ < r := by rw [hδM]; linarith [a.property]
  let f : Plane→E2 := fun w=>a.val+w.1 • N w.2
  let L : normalRibbonStrip δ→NormalBall r := fun z=>⟨f z.val,hline z⟩
  let G : normalRibbonStrip δ→NormalSphereProduct r := fun z=>(L z,γ z.val.2)
  have hf : ContMDiff planeModel 𝓘(ℝ,E2) ∞ f := by
    apply ContDiff.contMDiff
    dsimp [f]
    fun_prop
  have hv : ContMDiff planeModel planeModel ∞ (Subtype.val : normalRibbonStrip δ→Plane) :=
    contMDiff_subtype_val
  have hLs : ContMDiff planeModel 𝓘(ℝ,E2) ∞ L := by
    apply (ContMDiff.subtypeVal_comp_iff (normalBallOpen r) L).mp
    exact hf.comp hv
  have hsnd : ContMDiff planeModel 𝓘(ℝ,ℝ) ∞ (Prod.snd : Plane→ℝ) := contDiff_snd.contMDiff
  have hGs : ContMDiff planeModel NormalProductModel ∞ G :=
    hLs.prodMk (hγ.comp (hsnd.comp hv))
  let forget : NormalSphereProduct r→E2×CellBoundary 3 := fun w=>(w.1.val,w.2)
  have hforget : ContMDiff NormalProductModel NormalProductModel ∞ forget :=
    ((normalBall_val_smooth r).comp contMDiff_fst).prodMk contMDiff_snd
  let F : Plane→E2×CellBoundary 3 := fun w=>(f w,γ w.2)
  have hFs : ContMDiff planeModel NormalProductModel ∞ F := hf.prodMk (hγ.comp hsnd)
  have hGr (z : normalRibbonStrip δ) (hz : z.val.2∈Icc (0:ℝ) 1) : Injective (mfderiv planeModel NormalProductModel G z) := by
    have hi : Injective (mfderiv planeModel NormalProductModel
        (F ∘ (Subtype.val : normalRibbonStrip δ→Plane)) z) := by
      rw [mfderiv_comp z (hFs.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))]
      exact (interval_normal_product_rank a.val N hN hn γ hγ hγr z.val hz).comp
        (openInclusionDerivative (I:=planeModel) (normalRibbonStrip δ) z).injective
    have he : F ∘ (Subtype.val : normalRibbonStrip δ→Plane)=forget ∘ G := rfl
    rw [he,mfderiv_comp z (hforget.mdifferentiableAt (by simp)) (hGs.mdifferentiableAt (by simp))] at hi
    intro u v huv
    exact hi (congrArg (mfderiv NormalProductModel NormalProductModel forget (G z)) huv)
  let R : normalRibbonStrip δ→O := T ∘ G
  refine ⟨δ,hδ,R,T.contMDiff.comp hGs,?_,?_,?_,?_⟩
  · intro z hz
    change Injective (mfderiv planeModel (𝓡∂ 4)
      (NormalTubeParallelTransversality.wholeTube O T ∘ G) z)
    rw [mfderiv_comp z ((NormalTubeParallelTransversality.wholeTube_smooth O T).mdifferentiableAt (by simp))
      (hGs.mdifferentiableAt (by simp)),←wholeTubeDerivativeAt_eq]
    exact (wholeTubeDerivativeAt O T (G z)).injective.comp (hGr z hz)
  · intro z
    change (T.symm (T (G z))).1.val=_
    rw [T.symm_apply_apply]
  · intro z
    change (T.symm (T (G z))).2=_
    rw [T.symm_apply_apply]
  · intro t
    change (T (G ⟨(0,t),_⟩)).val=normalSlice O T a (γ t)
    have hz : L ⟨(0,t),⟨by constructor <;> linarith,trivial⟩⟩=a := by
      apply Subtype.ext
      simp [L,f]
    change (T (L ⟨(0,t),_⟩,γ t)).val=_
    rw [hz]
    rfl

/-- Actual output ribbon with prescribed constant endpoint NORMAL germs.
Its full map is not asserted equal to the nonlinear corner patches. -/
structure IntervalBridgeRibbon {r : ℝ} (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (a : NormalBall r) (γ : ℝ→CellBoundary 3) (u v : E2) where
  normal : ℝ→E2
  normal_smooth : ContDiff ℝ ∞ normal
  normal_ne_zero : ∀ t,normal t≠0
  start : ∀ t≤(1/3:ℝ),normal t=u
  finish : ∀ t,(2/3:ℝ)≤t → normal t=v
  bound : ℝ
  bound_pos : 0<bound
  normal_bound : ∀ t,‖normal t‖≤bound
  width : ℝ
  width_pos : 0<width
  map : normalRibbonStrip width→O
  smooth : ContMDiff planeModel (𝓡∂ 4) ∞ map
  rank : ∀ z,z.val.2∈Icc (0:ℝ) 1 → Injective (mfderiv planeModel (𝓡∂ 4) (fun w=>(map w).val) z)
  normal_eq : ∀ z,(T.symm (map z)).1.val=a.val+z.val.1 • normal z.val.2
  base_eq : ∀ z,(T.symm (map z)).2=γ z.val.2
  edge : ∀ t,(map ⟨(0,t),⟨by constructor <;> linarith [width_pos],trivial⟩⟩).val=
    normalSlice O T a (γ t)

/-- A previously proved global ribbon is reused literally, with its rank
requirement weakened only to the actual closed edge interval. -/
def IntervalBridgeRibbon.ofGlobal {r : ℝ} {O : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
    {a : NormalBall r} {γ : ℝ→CellBoundary 3} {u v : E2}
    (P : NormalBridgeRibbon O T a γ u v) : IntervalBridgeRibbon O T a γ u v where
  normal := P.normal
  normal_smooth := P.normal_smooth
  normal_ne_zero := P.normal_ne_zero
  start := P.start
  finish := P.finish
  bound := P.bound
  bound_pos := P.bound_pos
  normal_bound := P.normal_bound
  width := P.width
  width_pos := P.width_pos
  map := P.map
  smooth := P.smooth
  rank := fun z _=>P.rank z
  normal_eq := P.normal_eq
  base_eq := P.base_eq
  edge := P.edge

/-- Produce the field AND its original-tube ribbon from the two nonzero
normal vectors; successful field/ribbon data are outputs, not raw inputs. -/
theorem exists_interval_bridge_ribbon {r : ℝ} (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (a : NormalBall r) (γ : ℝ→CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ)
    (hγr : ∀ t∈Icc (0:ℝ) 1,Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t))
    {u v : E2} (hu : u≠0) (hv : v≠0) : Nonempty (IntervalBridgeRibbon O T a γ u v) := by
  obtain ⟨N,M,hN,hn,hstart,hfinish,hM,hbound⟩ := exists_bounded_normal_bridge hu hv
  obtain ⟨δ,hδ,R,hs,hr,hno,hba,hedge⟩ := actual_interval_normal_ribbon O T a N hN hn M hM hbound γ hγ hγr
  exact ⟨⟨N,hN,hn,hstart,hfinish,M,hM,hbound,δ,hδ,R,hs,hr,hno,hba,hedge⟩⟩


end Poincare4D.ActualMatchedWhitneyCollar
