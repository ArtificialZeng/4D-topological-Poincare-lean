import AnnularAugmentedCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAnnularCompactSupportedIsotopy
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ActualAnnularNormalJetIsotopy ActualUniformZeroFamilyRoom

structure ReflectingAnnularChart (f : ℂ × ℂ → ℂ × ℂ)
    (O : Set ℂ) (rho : ℝ) (S : Set ℂ) (V : Set (ℂ × ℂ)) where
  sigma : ℝ
  sigma_pos : 0<sigma
  sigma_lt : sigma<rho
  chart : PartialDiffeomorph 𝓘(ℝ,ℝ × (ℂ × ℂ)) 𝓘(ℝ,ℝ × (ℂ × ℂ))
    (ℝ × (ℂ × ℂ)) (ℝ × (ℂ × ℂ)) ∞
  chart_map : (chart : (ℝ × (ℂ × ℂ)) → (ℝ × (ℂ × ℂ)))=
    augmentedZeroFamily (annularJetFamily f)
  source_old : chart.source ⊆ univ ×ˢ (O ×ˢ ball (0:ℂ) rho)
  core_in_source : Icc (0:ℝ) 1 ×ˢ (S ×ˢ closedBall (0:ℂ) sigma) ⊆ chart.source
  fixed_axis : ∀ q∈chart.source,q.2∈(univ ×ˢ ({0}:Set ℂ)) → (chart q).2=q.2
  reflects_axis : ∀ q∈chart.source,(chart q).2∈(univ ×ˢ ({0}:Set ℂ)) →
    q.2∈(univ ×ˢ ({0}:Set ℂ))
  trace_in_V : chart '' (Icc (0:ℝ) 1 ×ˢ (S ×ˢ closedBall (0:ℂ) sigma)) ⊆ univ ×ˢ V

/-- Two real uniform rooms make inverse-axis reflection a proved output.
The smaller room image lands in the larger base, where zero fixation and the
LARGER augmented injection compare it with the actual image-axis point. -/
theorem reflecting_annular_chart
    (f : ℂ × ℂ → ℂ × ℂ) (O : Set ℂ) (rho : ℝ)
    (S : Set ℂ) (V : Set (ℂ × ℂ))
    (hO : IsOpen O) (hr : 0<rho)
    (hf : ContDiffOn ℝ ∞ f (O ×ˢ ball (0:ℂ) rho))
    (hzero : ∀ z∈O,f (z,0)=(z,0))
    (hInv : ∀ z∈O,(fderiv ℝ f (z,0)).IsInvertible)
    (hS : IsCompact S) (hSO : S⊆O) (hV : IsOpen V)
    (hAxis : (fun z : ℂ => (z,(0:ℂ))) '' S⊆V) :
    Nonempty (ReflectingAnnularChart f O rho S V) := by
  obtain ⟨A⟩ := annularNormalJetTarget_holds f O rho S V hO hr hf hzero hInv hS hSO hV hAxis
  let B1 := A.room
  let Psi := annularJetFamily f
  have hPsi2 : ContDiffOn ℝ ∞ Psi (univ ×ˢ (B1.base ×ˢ ball (0:ℂ) B1.radius)) :=
    A.joint_smooth.mono (fun q hq => ⟨hq.1,B1.base_old hq.2.1,
      ball_subset_ball B1.radius_lt.le hq.2.2⟩)
  let V2 := V∩(B1.base ×ˢ ball (0:ℂ) B1.radius)
  have hV2 : IsOpen V2 := hV.inter (B1.base_open.prod isOpen_ball)
  have hAxis2 : (fun z : ℂ => (z,(0:ℂ))) '' S⊆V2 := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨hAxis ⟨z,hz,rfl⟩,B1.source_contains hz,mem_ball_self B1.radius_pos⟩
  obtain ⟨B2⟩ := uniformZeroFamilyRoomTarget_holds Psi B1.base B1.radius S V2
    B1.base_open B1.radius_pos hPsi2
    (fun t z hz => A.zero t z (B1.base_old hz))
    (fun t z hz => A.jet_invertible t z (B1.base_old hz)) hS B1.source_contains hV2 hAxis2
  let W := (B1.time∩B2.time) ×ˢ (B2.base ×ˢ ball (0:ℂ) B2.radius)
  have hW : IsOpen W := (B1.time_open.inter B2.time_open).prod (B2.base_open.prod isOpen_ball)
  have hPsiW : ContDiffOn ℝ ∞ Psi W :=
    B2.joint_smooth.mono (fun _ hq => ⟨hq.1.2,hq.2⟩)
  have hAug : ContDiffOn ℝ ∞ (augmentedZeroFamily Psi) W := contDiff_fst.contDiffOn.prodMk hPsiW
  have hLocal : IsLocalDiffeomorphOn 𝓘(ℝ,ℝ × (ℂ × ℂ)) 𝓘(ℝ,ℝ × (ℂ × ℂ)) ∞
      (augmentedZeroFamily Psi) W := by
    intro q
    have hi := augmented_family_native_invertible Psi W hW hPsiW q.val q.property
      (B2.derivative_invertible q.val.1 q.property.1.2 q.val.2 q.property.2)
    have heq : (show (ℝ × (ℂ × ℂ)) →L[ℝ] (ℝ × (ℂ × ℂ)) from
        mfderiv 𝓘(ℝ,ℝ × (ℂ × ℂ)) 𝓘(ℝ,ℝ × (ℂ × ℂ)) (augmentedZeroFamily Psi) q.val)=
      fderiv ℝ (augmentedZeroFamily Psi) q.val := by
      rw [mfderiv_eq_fderiv]
      rfl
    have hm : (mfderiv 𝓘(ℝ,ℝ × (ℂ × ℂ)) 𝓘(ℝ,ℝ × (ℂ × ℂ))
        (augmentedZeroFamily Psi) q.val).IsInvertible :=
      (congrArg (fun L : (ℝ × (ℂ × ℂ)) →L[ℝ] (ℝ × (ℂ × ℂ)) => L.IsInvertible) heq).mpr hi
    exact DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      hW q.property hAug.contMDiffOn hm
  have hInj : InjOn (augmentedZeroFamily Psi) W := by
    intro x hx y hy hxy
    exact B2.augmented_injective
      (show x∈B2.time ×ˢ (B2.base ×ˢ ball (0:ℂ) B2.radius) from ⟨hx.1.2,hx.2⟩)
      (show y∈B2.time ×ˢ (B2.base ×ˢ ball (0:ℂ) B2.radius) from ⟨hy.1.2,hy.2⟩) hxy
  obtain ⟨e,hs,_ht,he⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_of_injOn hW hLocal hInj
  let sigma := B2.radius/2
  have hsigma : 0<sigma := half_pos B2.radius_pos
  have hsigma2 : sigma<B2.radius := half_lt_self B2.radius_pos
  have hsigmaOld : sigma<rho := hsigma2.trans (B2.radius_lt.trans B1.radius_lt)
  have hCore : Icc (0:ℝ) 1 ×ˢ (S ×ˢ closedBall (0:ℂ) sigma)⊆e.source := by
    intro q hq
    rw [hs]
    exact ⟨⟨B1.time_contains hq.1,B2.time_contains hq.1⟩,B2.source_contains hq.2.1,
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hq.2.2).trans_lt hsigma2)⟩
  refine ⟨{
    sigma := sigma
    sigma_pos := hsigma
    sigma_lt := hsigmaOld
    chart := e
    chart_map := he
    source_old := ?_
    core_in_source := hCore
    fixed_axis := ?_
    reflects_axis := ?_
    trace_in_V := ?_
  }⟩
  · intro q hq
    rw [hs] at hq
    exact ⟨mem_univ _,B1.base_old (B2.base_old hq.2.1),
      ball_subset_ball (B2.radius_lt.le.trans B1.radius_lt.le) hq.2.2⟩
  · intro q hq haxis
    rw [hs] at hq
    rw [he]
    change Psi q=q.2
    have hw : q.2.2=0 := mem_singleton_iff.mp haxis.2
    have hp : q.2=(q.2.1,0) := Prod.ext rfl hw
    change Psi (q.1,q.2)=q.2
    rw [hp]
    exact B2.zero q.1 hq.1.2 q.2.1 hq.2.1
  · intro q hq haxis
    rw [hs] at hq
    rw [he] at haxis
    change Psi q∈univ ×ˢ ({0}:Set ℂ) at haxis
    have hOut := B2.image_in q.1 hq.1.2 hq.2
    have hy : (Psi q).1∈B1.base := hOut.2.1
    have hw : (Psi q).2=0 := mem_singleton_iff.mp haxis.2
    have hqBig : q∈B1.time ×ˢ (B1.base ×ˢ ball (0:ℂ) B1.radius) :=
      ⟨hq.1.1,B2.base_old hq.2.1,ball_subset_ball B2.radius_lt.le hq.2.2⟩
    have hyBig : (q.1,((Psi q).1,(0:ℂ)))∈B1.time ×ˢ (B1.base ×ˢ ball (0:ℂ) B1.radius) :=
      ⟨hq.1.1,hy,mem_ball_self B1.radius_pos⟩
    have hsame : augmentedZeroFamily Psi q=augmentedZeroFamily Psi (q.1,((Psi q).1,0)) := by
      apply Prod.ext
      · rfl
      · change Psi q=Psi (q.1,((Psi q).1,0))
        have hout : Psi q=((Psi q).1,(0:ℂ)) := Prod.ext rfl hw
        exact hout.trans (B1.zero q.1 hq.1.1 (Psi q).1 hy).symm
    have hpair := B1.augmented_injective hqBig hyBig hsame
    have hp := congrArg Prod.snd hpair
    exact ⟨mem_univ _,mem_singleton_iff.mpr (congrArg Prod.snd hp)⟩
  · rintro _ ⟨q,hq,rfl⟩
    have hqW := hCore hq
    rw [hs] at hqW
    rw [he]
    exact ⟨mem_univ _,(B2.image_in q.1 hqW.1.2 hqW.2).1⟩

end Poincare4D.ActualAnnularCompactSupportedIsotopy
