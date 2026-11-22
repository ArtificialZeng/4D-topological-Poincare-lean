import I3WOuterSideAux

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3W

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PlanarJordan Schoenflies
open NativeComparisonTransport I3C I3U I3V I3DiskSource I3AttachingCircle

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Endpoint local-side lemma, full opposite-side collar, and sharp Move 1 isolation -/

private theorem boundaryCutR2_outer_side_endpoint {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCutR2 E) (M : HalfExchange B N)
    (hDisk : M.site.disk = (E.boundary C.i).upper '' Icc C.a C.d)
    {p : Disk 2} (hpC : p ∈ C.carrier) (hpCurv : p ∈ range C.curved) (hpNotBall : p ∉ cutBall) :
    ∃ V : Set (Disk 2), IsOpen V ∧ p ∈ V ∧
      ∀ z ∈ (V ∩ cutDisk) \ C.carrier,
        (M.mode = .subtract → (E.disk C.i).read z ∈ Xᶜ) ∧
        (M.mode = .attach → (E.disk C.i).read z ∈ interior X) := by
  let f := (E.disk C.i).read
  let h := N.ρ ∘ f
  let J := range C.edge ∪ range C.curved
  let L := diskFrontierPreimage N f
  have hCarrSide := boundaryCutR2_carrier_side C M hDisk
  have hInSub : Schoenflies.inside J ⊆ C.carrier := C.inside_in_carrier.trans interior_subset
  obtain ⟨F, hFC, hFB, hFD, _, _⟩ := boundaryCutR2_schoenflies C
  have hOpenIn : IsOpen (Schoenflies.inside J) := by
    rw [show Schoenflies.inside J = F '' cutBall from hFB.symm]; exact F.isOpenMap _ isOpen_ball
  have hCurvSub : range C.curved ⊆ C.carrier := fun z hz =>
    hFD ▸ image_mono sphere_subset_closedBall (hFC.symm ▸ Or.inr hz)
  have hfCont : ContDiffOn ℝ ∞ h cutDisk :=
    contMDiffOn_iff_contDiffOn.mp (N.smooth.comp_contMDiffOn (E.disk C.i).smooth)
  have hIntReg (z : Disk 2) (hz : z ∈ cutBall) (hL : h z = N.c) : fderiv ℝ h z ≠ 0 := by
    have hr := (E.disk C.i).regular _ (ball_subset_closedBall hz) hL
    rwa [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)] at hr
  obtain ⟨a₀, ha₀, _⟩ := choose_reflected_disk_center (f := h) (c := N.c)
    (hIntReg 0 (mem_ball_self one_pos))
  let φ := reflectedDisk a₀
  let g := h ∘ φ
  have hg : ContDiff ℝ ∞ g := contDiffOn_univ.mp
    (hfCont.comp (reflectedDisk_smooth a₀).contDiffOn (reflectedDisk_maps ha₀))
  have hgReg (z : Disk 2) (hz : g z = N.c) : fderiv ℝ g z ≠ 0 :=
    reflected_level_regular hfCont hIntReg
      (fun _ hR hL => actual_contour_tangential_derivative (E.boundary C.i) hfCont hR hL) ha₀ z hz
  have hgRad (z : Disk 2) (hz : ‖z‖ = 1) (_ : g z = N.c) : fderiv ℝ g z z = 0 :=
    reflected_level_radial_kernel hfCont ha₀ hz
  have hpS : ‖p‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp (C.carrier_in hpC))
    (le_of_not_gt fun hlt => hpNotBall (mem_ball_zero_iff.mpr hlt))
  have hpPhi : φ p = p := reflectedDisk_circle a₀ hpS
  have hpL : g p = N.c := by
    change h (φ p) = N.c; rw [hpPhi]
    obtain ⟨t, ht⟩ := hpCurv; rw [← ht]; exact (C.curved_level t).2
  let Ψ : Disk 2 → ℝ × ℝ := fun w => (g w, ‖w‖ ^ 2)
  have hΨS : ContDiff ℝ ∞ Ψ := hg.prodMk (contDiff_norm_sq ℝ)
  have hΨF : fderiv ℝ Ψ p = (fderiv ℝ g p).prod (fderiv ℝ (fun v : Disk 2 => ‖v‖ ^ 2) p) :=
    ((hg.differentiable (by simp) p).hasFDerivAt.prodMk
      (hasStrictFDerivAt_norm_sq p).hasFDerivAt.differentiableAt.hasFDerivAt).fderiv
  have hΨInj : Injective (fderiv ℝ Ψ p) := by
    rw [hΨF]; exact radial_kernel_pair_injective hpS (hgReg p hpL) (hgRad p hpS hpL)
  have hΨBij : Bijective (fderiv ℝ Ψ p) :=
    ⟨hΨInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Disk, Module.finrank_prod]) (f := (fderiv ℝ Ψ p).toLinearMap)).mp hΨInj⟩
  let L_eq : Disk 2 ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofBijective (fderiv ℝ Ψ p).toLinearMap hΨBij).toContinuousLinearEquiv
  have hStrict : HasStrictFDerivAt Ψ (L_eq : Disk 2 →L[ℝ] ℝ × ℝ) p := by
    have h1 : HasStrictFDerivAt Ψ (fderiv ℝ Ψ p) p :=
      (hΨS.contDiffAt (x := p)).hasStrictFDerivAt (by simp)
    exact h1
  let e := hStrict.toOpenPartialHomeomorph Ψ
  have hpE : p ∈ e.source := hStrict.mem_toOpenPartialHomeomorph_source
  have hEp : e p = (N.c, 1) := Prod.ext hpL (by change ‖p‖ ^ 2 = 1; rw [hpS]; norm_num)
  obtain ⟨ε₀, hε₀, hEB⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source hpE)
  let ε : ℝ := min ε₀ (1 / 2)
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  let box : Set (ℝ × ℝ) := Ioo (N.c - ε) (N.c + ε) ×ˢ Ioo (1 - ε) (1 + ε)
  have hBT : box ⊆ e.target := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    apply hEB; rw [hEp, mem_ball, Prod.dist_eq, max_lt_iff]
    have hεle : ε ≤ ε₀ := min_le_left _ _
    exact ⟨by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  let V₀ := e.symm '' box
  have hV₀Open : IsOpen V₀ := e.symm.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) hBT
  have hEVal (w : ℝ × ℝ) (hw : w ∈ box) : g (e.symm w) = w.1 ∧ ‖e.symm w‖ ^ 2 = w.2 := by
    have h1 : Ψ (e.symm w) = w := e.right_inv (hBT hw)
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  have hBij := reflectedDisk_disk_bijOn ha₀
  let φD : cutDisk → cutDisk := fun w => ⟨φ w.val, hBij.mapsTo w.property⟩
  have hφC : Continuous φD := ((reflectedDisk_smooth a₀).continuous.comp continuous_subtype_val).subtype_mk _
  have hφB : Bijective φD := ⟨fun x y hxy => Subtype.ext (hBij.injOn x.property y.property (congrArg Subtype.val hxy)),
    fun z => by obtain ⟨w, hw, he⟩ := hBij.surjOn z.property; exact ⟨⟨w, hw⟩, Subtype.ext he⟩⟩
  let _ : CompactSpace cutDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Disk 2) 1)
  let φH : cutDisk ≃ₜ cutDisk := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φD hφB) hφC
  have hSubOpen : IsOpen (φH '' {w : cutDisk | w.val ∈ V₀}) :=
    φH.isOpenMap _ (hV₀Open.preimage continuous_subtype_val)
  obtain ⟨V, hVOpen, hVInter⟩ := isOpen_induced_iff.mp hSubOpen
  have hpV : p ∈ V := by
    have h1 : (⟨p, C.carrier_in hpC⟩ : cutDisk) ∈ Subtype.val ⁻¹' V := by
      rw [hVInter]
      refine ⟨⟨p, C.carrier_in hpC⟩, ?_, Subtype.ext hpPhi⟩
      exact ⟨e p, by rw [hEp]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, e.left_inv hpE⟩
    exact h1
  have hVMem (z : Disk 2) (hz : z ∈ V ∩ cutDisk) : ∃ w ∈ box, w.2 ≤ 1 ∧ φ (e.symm w) = z := by
    have hz' : (⟨z, hz.2⟩ : cutDisk) ∈ Subtype.val ⁻¹' V := hz.1
    rw [hVInter] at hz'
    obtain ⟨u, huV₀, huEq⟩ := hz'
    obtain ⟨w, hw, hwEq⟩ := huV₀
    have hNorm : ‖e.symm w‖ ^ 2 ≤ 1 := by
      have hn : ‖u.val‖ ≤ 1 := mem_closedBall_zero_iff.mp u.property
      rw [← hwEq] at hn; nlinarith [norm_nonneg (e.symm w)]
    exact ⟨w, hw, (hEVal w hw).2 ▸ hNorm, by rw [hwEq]; exact congrArg Subtype.val huEq⟩
  have hQ0Sub : φ '' (e.symm '' ({N.c} ×ˢ Ioc (1 - ε) 1)) ⊆ C.carrier := by
    have hSubB : ({N.c} : Set ℝ) ×ˢ Ioc (1 - ε) 1 ⊆ box := fun w hw =>
      ⟨⟨by rw [mem_singleton_iff.mp hw.1]; linarith, by rw [mem_singleton_iff.mp hw.1]; linarith⟩,
       ⟨hw.2.1, by linarith [hw.2.2]⟩⟩
    have hConn : IsPreconnected (φ '' (e.symm '' ({N.c} ×ˢ Ioc (1 - ε) 1))) :=
      ((isPreconnected_singleton.prod (convex_Ioc (1 - ε) 1).isPreconnected).image _
        (e.symm.continuousOn.mono (hSubB.trans hBT))).image _ (reflectedDisk_smooth a₀).continuous.continuousOn
    have hpIn0 : p ∈ φ '' (e.symm '' ({N.c} ×ˢ Ioc (1 - ε) 1)) :=
      ⟨p, ⟨e p, by rw [hEp]; exact ⟨rfl, by linarith, le_rfl⟩, e.left_inv hpE⟩, hpPhi⟩
    have hToL : φ '' (e.symm '' ({N.c} ×ˢ Ioc (1 - ε) 1)) ⊆ L := by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨reflectedDisk_maps ha₀ (mem_univ _), (hEVal w (hSubB hw)).1.trans (mem_singleton_iff.mp hw.1)⟩
    have hEqComp : connectedComponentIn L p = range C.curved := by
      rw [boundaryCutR2_curved_is_component C]
      exact (connectedComponentIn_eq (show p ∈ connectedComponentIn L (C.curved 0) from
        boundaryCutR2_curved_is_component C ▸ hpCurv)).symm
    exact (hConn.subset_connectedComponentIn hpIn0 hToL).trans (hEqComp ▸ hCurvSub)
  let Qpos := φ '' (e.symm '' (Ioo N.c (N.c + ε) ×ˢ Ioo (1 - ε) 1))
  let Qneg := φ '' (e.symm '' (Ioo (N.c - ε) N.c ×ˢ Ioo (1 - ε) 1))
  have hQpB : Ioo N.c (N.c + ε) ×ˢ Ioo (1 - ε) 1 ⊆ box :=
    fun w hw => ⟨⟨by linarith [hw.1.1], hw.1.2⟩, ⟨hw.2.1, by linarith [hw.2.2]⟩⟩
  have hQnB : Ioo (N.c - ε) N.c ×ˢ Ioo (1 - ε) 1 ⊆ box :=
    fun w hw => ⟨⟨hw.1.1, by linarith [hw.1.2]⟩, ⟨hw.2.1, by linarith [hw.2.2]⟩⟩
  have hQpConn : IsPreconnected Qpos :=
    (((convex_Ioo N.c (N.c + ε)).isPreconnected.prod (convex_Ioo (1 - ε) 1).isPreconnected).image _
      (e.symm.continuousOn.mono (hQpB.trans hBT))).image _ (reflectedDisk_smooth a₀).continuous.continuousOn
  have hQnConn : IsPreconnected Qneg :=
    (((convex_Ioo (N.c - ε) N.c).isPreconnected.prod (convex_Ioo (1 - ε) 1).isPreconnected).image _
      (e.symm.continuousOn.mono (hQnB.trans hBT))).image _ (reflectedDisk_smooth a₀).continuous.continuousOn
  have hQpDisjJ : Disjoint Qpos J := disjoint_left.mpr fun z hz hj => by
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hz
    have hNormLt : ‖e.symm w‖ < 1 := by
      have hsq : ‖e.symm w‖ ^ 2 < 1 := (hEVal w (hQpB hw)).2.trans_lt hw.2.2
      nlinarith [norm_nonneg (e.symm w)]
    have hBallZ : φ (e.symm w) ∈ cutBall :=
      mem_ball_zero_iff.mpr ((reflectedDisk_norm_lt_one_iff ha₀).mpr hNormLt.ne)
    have hgt : N.c < h (φ (e.symm w)) := by rw [show h (φ (e.symm w)) = g (e.symm w) from rfl, (hEVal w (hQpB hw)).1]; exact hw.1.1
    rcases hj with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact (mem_ball_zero_iff.mp hBallZ).ne (mem_sphere_zero_iff_norm.mp (ht ▸ C.edge_on_circle t))
    · exact hgt.ne' (ht ▸ (C.curved_level t).2)
  have hQnDisjJ : Disjoint Qneg J := disjoint_left.mpr fun z hz hj => by
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hz
    have hNormLt : ‖e.symm w‖ < 1 := by
      have hsq : ‖e.symm w‖ ^ 2 < 1 := (hEVal w (hQnB hw)).2.trans_lt hw.2.2
      nlinarith [norm_nonneg (e.symm w)]
    have hBallZ : φ (e.symm w) ∈ cutBall :=
      mem_ball_zero_iff.mpr ((reflectedDisk_norm_lt_one_iff ha₀).mpr hNormLt.ne)
    have hlt : h (φ (e.symm w)) < N.c := by rw [show h (φ (e.symm w)) = g (e.symm w) from rfl, (hEVal w (hQnB hw)).1]; exact hw.1.2
    rcases hj with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact (mem_ball_zero_iff.mp hBallZ).ne (mem_sphere_zero_iff_norm.mp (ht ▸ C.edge_on_circle t))
    · exact hlt.ne (ht ▸ (C.curved_level t).2)
  have hpCl : p ∈ closure (Schoenflies.inside J) := by rw [← C.carrier_eq_inside]; exact hpC
  obtain ⟨q, hqV, hqIn⟩ := mem_closure_iff.mp hpCl V hVOpen hpV
  have hqBall : q ∈ cutBall := by
    have : Schoenflies.inside J ⊆ interior cutDisk := interior_maximal (hInSub.trans C.carrier_in) hOpenIn
    rw [interior_closedBall (0 : Disk 2) one_ne_zero] at this; exact this hqIn
  obtain ⟨wq, hwqB, hwqLe, hwqEq⟩ := hVMem q ⟨hqV, ball_subset_closedBall hqBall⟩
  have hwqLt : wq.2 < 1 := lt_of_le_of_ne hwqLe fun h1 => by
    have hns : ‖e.symm wq‖ = 1 := by
      have hsq : ‖e.symm wq‖ ^ 2 = 1 := (hEVal wq hwqB).2.trans h1
      nlinarith [norm_nonneg (e.symm wq)]
    have hqS : ‖q‖ = 1 := by
      rw [← hwqEq]; change ‖reflectedDisk a₀ (e.symm wq)‖ = 1; rw [reflectedDisk_circle a₀ hns, hns]
    exact (mem_ball_zero_iff.mp hqBall).ne hqS
  have hClMap {S : Set (ℝ × ℝ)} {w : ℝ × ℝ} (hw : w ∈ box) (hwCl : w ∈ closure S) :
      φ (e.symm w) ∈ closure (φ '' (e.symm '' S)) := by
    have hC' : ContinuousAt (fun x => φ (e.symm x)) w :=
      (reflectedDisk_smooth a₀).continuous.continuousAt.comp
        (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (hBT hw)))
    simpa only [image_image] using mem_closure_image hC' hwCl
  refine ⟨V, hVOpen, hpV, fun z ⟨⟨hzV, hzD⟩, hzNotC⟩ => ?_⟩
  obtain ⟨w, hwB, hwLe, hwEq⟩ := hVMem z ⟨hzV, hzD⟩
  have hne : w.1 ≠ N.c := fun he =>
    hzNotC (hwEq ▸ hQ0Sub ⟨e.symm w, ⟨w, ⟨he, hwB.2.1, hwLe⟩, rfl⟩, rfl⟩)
  have hwCl (T : Set ℝ) (hT : w.1 ∈ T) : w ∈ closure (T ×ˢ Ioo (1 - ε) 1) := by
    rw [closure_prod_eq]
    refine ⟨subset_closure hT, ?_⟩
    rw [closure_Ioo (by linarith : 1 - ε ≠ 1)]; exact ⟨hwB.2.1.le, hwLe⟩
  constructor
  · intro hm
    have hQpIn : Qpos ⊆ Schoenflies.inside J := by
      have hqGt : N.c < wq.1 := by
        have h1 : N.c < h q := (neat_interior_eq N).subset ((hCarrSide.1 hm).2 ⟨_, hqIn, rfl⟩)
        rw [← hwqEq] at h1; exact (hEVal wq hwqB).1 ▸ h1
      exact connected_subset_inside_of_meets C hQpConn hQpDisjJ
        ⟨q, ⟨e.symm wq, ⟨wq, ⟨⟨hqGt, hwqB.1.2⟩, ⟨hwqB.2.1, hwqLt⟩⟩, rfl⟩, hwqEq⟩, hqIn⟩
    have hlt : w.1 < N.c := lt_of_le_of_ne (le_of_not_gt fun hgt =>
      hzNotC (by
        rw [← hwEq, C.carrier_eq_inside]
        exact closure_mono hQpIn (hClMap hwB (hwCl (Ioo N.c (N.c + ε)) ⟨hgt, hwB.1.2⟩)))) hne
    intro hX
    have hge : N.c ≤ N.ρ (f z) := (Set.ext_iff.mp N.eq _).mp hX
    exact not_lt_of_ge hge
      (by rw [← hwEq]; change g (e.symm w) < N.c; rw [(hEVal w hwB).1]; exact hlt)
  · intro hm
    have hQnIn : Qneg ⊆ Schoenflies.inside J := by
      have hqLt : wq.1 < N.c := by
        have hOut : f q ∉ X := (hCarrSide.2 hm).2 ⟨_, hqIn, rfl⟩
        have h1 : h q < N.c := not_le.mp fun hge => hOut ((Set.ext_iff.mp N.eq _).mpr hge)
        rw [← hwqEq] at h1; exact (hEVal wq hwqB).1 ▸ h1
      exact connected_subset_inside_of_meets C hQnConn hQnDisjJ
        ⟨q, ⟨e.symm wq, ⟨wq, ⟨⟨hwqB.1.1, hqLt⟩, ⟨hwqB.2.1, hwqLt⟩⟩, rfl⟩, hwqEq⟩, hqIn⟩
    have hgt : N.c < w.1 := lt_of_le_of_ne (le_of_not_gt fun hlt =>
      hzNotC (by
        rw [← hwEq, C.carrier_eq_inside]
        exact closure_mono hQnIn (hClMap hwB (hwCl (Ioo (N.c - ε) N.c) ⟨hwB.1.1, hlt⟩)))) hne.symm
    exact (neat_interior_eq N).symm.subset
      (by rw [← hwEq]; change N.c < g (e.symm w); rw [(hEVal w hwB).1]; exact hgt)

/-- Near every point of `C.carrier`, points of `cutDisk \ C.carrier` lie strictly on the
opposite side of `frontier X` from `coreSide X M.mode`. -/
theorem boundaryCutR2_outer_opposite_side {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCutR2 E) (M : HalfExchange B N)
    (hDisk : M.site.disk = (E.boundary C.i).upper '' Icc C.a C.d) :
    ∃ W_car : Set (Disk 2), IsOpen W_car ∧ C.carrier ⊆ W_car ∧
      ∀ z ∈ (W_car ∩ cutDisk) \ C.carrier,
        (M.mode = .subtract → (E.disk C.i).read z ∈ Xᶜ) ∧
        (M.mode = .attach → (E.disk C.i).read z ∈ interior X) := by
  classical
  let J := range C.edge ∪ range C.curved
  obtain ⟨F, hFC, hFB, hFD, _, _⟩ := boundaryCutR2_schoenflies C
  have hInSub : Schoenflies.inside J ⊆ C.carrier := C.inside_in_carrier.trans interior_subset
  have hOpenIn : IsOpen (Schoenflies.inside J) := by
    rw [show Schoenflies.inside J = F '' cutBall from hFB.symm]; exact F.isOpenMap _ isOpen_ball
  have hPoint (p : C.carrier) :
      ∃ V : Set (Disk 2), IsOpen V ∧ p.val ∈ V ∧
        ∀ z ∈ (V ∩ cutDisk) \ C.carrier,
          (M.mode = .subtract → (E.disk C.i).read z ∈ Xᶜ) ∧
          (M.mode = .attach → (E.disk C.i).read z ∈ interior X) := by
    by_cases hpIn : p.val ∈ Schoenflies.inside J
    · exact ⟨Schoenflies.inside J, hOpenIn, hpIn, fun z hz => (hz.2 (hInSub hz.1.1)).elim⟩
    · have hpJ : p.val ∈ J := by
        have hpFD : p.val ∈ F '' cutDisk := by rw [hFD]; exact p.property
        obtain ⟨u, hu, he⟩ := hpFD
        have huNotB : u ∉ cutBall := fun hB => hpIn (hFB ▸ ⟨u, hB, he⟩)
        have huS : u ∈ cutCircle := mem_sphere_zero_iff_norm.mpr
          (le_antisymm (mem_closedBall_zero_iff.mp hu)
            (le_of_not_gt fun hlt => huNotB (mem_ball_zero_iff.mpr hlt)))
        exact by dsimp [J]; rw [← hFC]; exact ⟨u, huS, he⟩
      by_cases hpCurv : p.val ∈ range C.curved
      · by_cases hpBall : p.val ∈ cutBall
        · exact boundaryCutR2_outer_side_curved_interior C M hDisk p.property hpCurv hpBall
        · exact boundaryCutR2_outer_side_endpoint C M hDisk p.property hpCurv hpBall
      · obtain ⟨V, hVOpen, hpV, hVSub⟩ :=
          boundaryCutR2_outer_side_edge_open C p.property (hpJ.resolve_right hpCurv) hpCurv
        exact ⟨V, hVOpen, hpV, fun z hz => (hz.2 (hVSub hz.1)).elim⟩
  choose V hVOpen hpV hVProp using hPoint
  refine ⟨⋃ p : C.carrier, V p, isOpen_iUnion hVOpen,
    fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hpV ⟨z, hz⟩⟩, fun z ⟨⟨hzU, hzD⟩, hzNotC⟩ => ?_⟩
  obtain ⟨p, hzp⟩ := mem_iUnion.mp hzU
  exact hVProp p z ⟨⟨hzp, hzD⟩, hzNotC⟩

end Poincare4D.H1.Handle.I3W
