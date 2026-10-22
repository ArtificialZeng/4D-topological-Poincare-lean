import SameHAdapter

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSameHNonlinearPlumbing
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualPrescribedThickeningNextSpec

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {S O : Set ℂ} {u : ∀ z:ℂ,TangentSpace JFour (d z)}

open ActualPrescribedPlumbingNextSpec ActualEmbeddedNormalNeighborhood
set_option linter.style.haveILetI false

/-- Inverse-coordinate change with its real open source and target. -/
def inverseConjugate (Q : PartialDiffeomorph ICoord ICoord Ambient Ambient ∞)
    (L : Ambient ≃L[ℝ] Ambient) : PartialDiffeomorph ICoord ICoord Ambient Ambient ∞ where
  toFun p := Q.symm (L p)
  invFun p := L.symm (Q p)
  source := L ⁻¹' Q.target
  target := Q.source
  map_source' := fun _ hp=>Q.toPartialEquiv.map_target hp
  map_target' := by intro p hp;simpa using Q.toPartialEquiv.map_source hp
  left_inv' := by
    intro p hp
    change L.symm (Q (Q.symm (L p)))=p
    have he : Q (Q.symm (L p))=L p := Q.toPartialEquiv.right_inv hp
    exact (congrArg L.symm he).trans (L.symm_apply_apply p)
  right_inv' := by
    intro p hp
    change Q.symm (L (L.symm (Q p)))=p
    rw [L.apply_symm_apply]
    exact Q.toPartialEquiv.left_inv hp
  open_source := Q.open_target.preimage L.continuous
  open_target := Q.open_source
  contMDiffOn_toFun := Q.symm.contMDiffOn.comp L.contDiff.contMDiff.contMDiffOn (fun _ hp=>hp)
  contMDiffOn_invFun :=
    (show ContMDiffOn ICoord ICoord ∞ L.symm univ from L.symm.contDiff.contMDiff.contMDiffOn).comp
      Q.contMDiffOn (fun _ _=>mem_univ _)

variable {K : Set ℂ}

/-- Actual given-H nonlinear branch coordinates, not just a first-jet equality. -/
theorem normalize_given_branch
    (F : FreeImmersion d K) (x : ℂ) (hx : x∈F.Omega)
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (r : ℝ) (hr : 0<r)
    (ha : ∀ a∈ball (0:ℂ) r,c (d (x+a))=(a,0))
    (hs : d x∈c.source) (haxis : c (d x)=(0,0))
    (J : BranchJet F.H d x (c.symm : Ambient→X)) :
    ∃ (Phi : PartialDiffeomorph ICoord ICoord Ambient Ambient ∞) (b : ℝ),
      0<b ∧ (0:Ambient)∈Phi.source ∧
      (ball (0:ℂ) b ×ˢ ball (0:ℂ) b⊆Phi.source) ∧
      (∀ a∈ball (0:ℂ) b,Phi (a,0)=(a,0)) ∧
      fderiv ℝ Phi (0,0)=ContinuousLinearMap.id ℝ Ambient ∧
      (∀ p∈Phi.source,x+(Phi p).1∈F.Omega ∧ (Phi p).2∈ball (0:ℂ) F.rho) ∧
      MapsTo J.change.Lambda Phi.source c.target ∧
      (∀ p∈Phi.source,centeredH F.H x (Phi p)=c.symm (J.change.Lambda p)) ∧
      IsOpenEmbedding (fun p:Phi.target=>centeredH F.H x p.val) := by
  let H : Ambient→X := centeredH F.H x
  let f : Ambient→Ambient := fun p=>c (H p)
  let T : Set Ambient := F.Omega ×ˢ ball (0:ℂ) F.rho
  let shift : Ambient→Ambient := fun p=>(x,0)+p
  let V : Set Ambient := shift ⁻¹' (T ∩ F.H ⁻¹' c.source)
  have hT : IsOpen T := F.open_Omega.prod isOpen_ball
  have hV : IsOpen V :=
    (F.smooth.continuousOn.isOpen_inter_preimage hT c.open_source).preimage
      (continuous_const.add continuous_id)
  have h0 : (0:Ambient)∈V := by
    change (x,0)+(0:Ambient)∈T ∩ F.H ⁻¹' c.source
    rw [add_zero]
    refine ⟨⟨hx,mem_ball_self F.rho_pos⟩,?_⟩
    change F.H (x,0)∈c.source
    rw [F.zero x hx]
    exact hs
  have hshift (p : Ambient) : shift p=(x+p.1,p.2) := by ext <;> simp [shift]
  have hfs : ContDiffOn ℝ ∞ f V := by
    intro p hp
    have hh := F.smooth.contMDiffAt (hT.mem_nhds hp.1)
    have hc := c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hp.2)
    have hv := (hc.comp (shift p) hh).comp p (shift_contMDiff (x,0) p)
    have he : (c ∘ F.H) ∘ shift=f := by funext q;dsimp [f,H,centeredH];rw [hshift]
    rw [he] at hv
    exact hv.contDiffAt.contDiffWithinAt
  have hdf : HasFDerivAt f J.change.Lambda.toContinuousLinearMap (0,0) :=
    actual_branch_coordinate_jet F x hx c J hs haxis
  obtain ⟨P,hP0,hPf⟩ := smooth_inverse_on_open f V hV h0 hfs ⟨J.change.Lambda,hdf.fderiv.symm⟩
  let Q := restrictCoordinateDiffeomorph P V
  have hQ0 : (0:Ambient)∈Q.source := ⟨hP0,by rw [hV.interior_eq];exact h0⟩
  have hQf (p : Ambient) : Q p=f p := hPf p
  have hQsub : Q.source⊆V := restrictCoordinateDiffeomorph_source P V
  have hf0 : f (0,0)=(0,0) := by dsimp [f,H,centeredH];rw [add_zero,F.zero x hx,haxis]
  have hQzero : Q (0,0)=(0,0) := (hQf _).trans hf0
  have h0t : (0:Ambient)∈Q.target := by
    have ht := Q.toPartialEquiv.map_source hQ0
    change Q (0,0)∈Q.target at ht
    rw [hQzero] at ht
    exact ht
  have hQinv0 : Q.symm (0,0)=(0,0) := by
    calc
      Q.symm (0,0)=Q.symm (Q (0,0)) := congrArg Q.symm hQzero.symm
      _=(0,0) := Q.toPartialEquiv.left_inv hQ0
  let Phi := inverseConjugate Q J.change.Lambda
  have hPhi0 : (0:Ambient)∈Phi.source := by change J.change.Lambda (0:Ambient)∈Q.target;simpa using h0t
  have hinvder : HasFDerivAt (Q.symm : Ambient→Ambient) J.change.Lambda.symm.toContinuousLinearMap (0,0) := by
    have hd : HasFDerivAt (Q.toOpenPartialHomeomorph : Ambient→Ambient)
        J.change.Lambda.toContinuousLinearMap (Q.toOpenPartialHomeomorph.symm (0:Ambient)) := by
      change HasFDerivAt (Q : Ambient→Ambient) J.change.Lambda.toContinuousLinearMap (Q.symm (0,0))
      rw [hQinv0]
      have he : (Q : Ambient→Ambient)=f := funext hQf
      rw [he]
      exact hdf
    exact Q.toOpenPartialHomeomorph.hasFDerivAt_symm h0t hd
  have hPhider : fderiv ℝ Phi (0,0)=ContinuousLinearMap.id ℝ Ambient := by
    have hd0 : HasFDerivAt (Q.symm : Ambient→Ambient) J.change.Lambda.symm.toContinuousLinearMap
        (J.change.Lambda (0:Ambient)) := by convert hinvder using 1 <;> simp <;> rfl
    have hd := hd0.comp (0:Ambient) J.change.Lambda.hasFDerivAt
    have he : J.change.Lambda.symm.toContinuousLinearMap.comp J.change.Lambda.toContinuousLinearMap=
        ContinuousLinearMap.id ℝ Ambient := by
      apply ContinuousLinearMap.ext
      intro p
      exact J.change.Lambda.symm_apply_apply p
    have hd' : HasFDerivAt (Phi : Ambient→Ambient) (ContinuousLinearMap.id ℝ Ambient) (0,0) := by
      change HasFDerivAt ((Q.symm : Ambient→Ambient) ∘ J.change.Lambda)
        (ContinuousLinearMap.id ℝ Ambient) (0,0)
      convert hd using 1 <;> simp [he]
    exact hd'.fderiv
  have hn : Phi.source ∩ Q.source∈𝓝 (0:Ambient) :=
    (Phi.open_source.inter Q.open_source).mem_nhds ⟨hPhi0,hQ0⟩
  obtain ⟨e,he,heb⟩ := Metric.mem_nhds_iff.mp hn
  let b := min e (r/2)
  have hb : 0<b := lt_min he (half_pos hr)
  have hbe : b≤e := min_le_left _ _
  have hbr : b<r := (min_le_right _ _).trans_lt (half_lt_self hr)
  have hprod : ball (0:ℂ) b ×ˢ ball (0:ℂ) b ⊆ Phi.source ∩ Q.source := by
    intro p hp
    apply heb
    exact max_lt (hp.1.trans_le hbe) (hp.2.trans_le hbe)
  have hroom : ∀ p∈Q.source,x+p.1∈F.Omega ∧ p.2∈ball (0:ℂ) F.rho := by
    intro p hp
    simpa only [T,hshift,mem_prod] using (hQsub hp).1
  have hcsource : ∀ p∈Q.source,H p∈c.source := by
    intro p hp
    simpa only [H,centeredH,hshift,mem_preimage] using (hQsub hp).2
  have hchart : ∀ p∈Phi.source,J.change.Lambda p∈c.target := by
    intro p hp
    have hq : Phi p∈Q.source := Q.toPartialEquiv.map_target hp
    have heq : c (H (Phi p))=J.change.Lambda p :=
      (hQf _).symm.trans (Q.toPartialEquiv.right_inv hp)
    exact heq ▸ c.toOpenPartialHomeomorph.map_source (hcsource _ hq)
  have hmatch : ∀ p∈Phi.source,H (Phi p)=c.symm (J.change.Lambda p) := by
    intro p hp
    have hq : Phi p∈Q.source := Q.toPartialEquiv.map_target hp
    have heq : c (H (Phi p))=J.change.Lambda p :=
      (hQf _).symm.trans (Q.toPartialEquiv.right_inv hp)
    rw [←heq]
    exact (c.toOpenPartialHomeomorph.left_inv (hcsource _ hq)).symm
  have hlocal : IsLocalDiffeomorphOn ICoord JFour ∞ H Q.source := by
    let A := Q.trans c.symm
    have hA : EqOn H A A.source := by
      intro p hp
      change H p=c.symm (Q p)
      rw [hQf]
      exact (c.toOpenPartialHomeomorph.left_inv (hcsource _ hp.1)).symm
    intro p
    refine ⟨A,⟨p.property,?_⟩,hA⟩
    change Q p∈c.target
    rw [hQf]
    exact c.toOpenPartialHomeomorph.map_source (hcsource _ p.property)
  have hinj : InjOn H Q.source := by
    intro p hp q hq heq
    apply Q.toPartialEquiv.injOn hp hq
    rw [hQf,hQf]
    exact congrArg c heq
  have hopen := open_embedding_of_local_homeomorph_on H Q.source Q.open_source hlocal.isLocalHomeomorphOn hinj
  refine ⟨Phi,b,hb,hPhi0,(fun _ hp=>(hprod hp).1),?_,hPhider,?_,hchart,hmatch,hopen⟩
  · intro a ha'
    have hq := (hprod (show (a,0)∈ball (0:ℂ) b ×ˢ ball (0:ℂ) b from ⟨ha',mem_ball_self hb⟩)).2
    have hv : Q (a,0)=(a,0) := by
      rw [hQf]
      dsimp [f,H,centeredH]
      rw [F.zero (x+a) (hroom _ hq).1,ha a (ha'.trans hbr)]
    change Q.symm (J.change.Lambda (a,0))=(a,0)
    rw [triangular_axis]
    calc
      Q.symm (a,0)=Q.symm (Q (a,0)) := congrArg Q.symm hv.symm
      _=(a,0) := Q.toPartialEquiv.left_inv hq
  · intro p hp
    exact hroom _ (Q.toPartialEquiv.map_target hp)

end Poincare4D.ActualSameHNonlinearPlumbing
