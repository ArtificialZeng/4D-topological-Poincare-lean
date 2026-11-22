import I3WIsolatedHalf
import I3CActualContourArcs
import I3CInteriorLevelChart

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

/-! ## Auxiliary local-side lemmas near `C.carrier` -/

theorem connected_subset_inside_of_meets {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCutR2 E) {A : Set (Disk 2)}
    (hA : IsPreconnected A) (hDisj : Disjoint A (range C.edge ∪ range C.curved))
    (hMeet : (A ∩ Schoenflies.inside (range C.edge ∪ range C.curved)).Nonempty) :
    A ⊆ Schoenflies.inside (range C.edge ∪ range C.curved) := by
  obtain ⟨F, hFC, hFB, hFD, _, _⟩ := boundaryCutR2_schoenflies C
  let Uin := Schoenflies.inside (range C.edge ∪ range C.curved)
  let Uout := F '' cutDiskᶜ
  have hOpenIn : IsOpen Uin := by
    rw [show Uin = F '' cutBall from hFB.symm]; exact F.isOpenMap _ isOpen_ball
  have hOpenOut : IsOpen Uout := F.isOpenMap _ isClosed_closedBall.isOpen_compl
  have hDisjIO : Disjoint Uin Uout := by
    rw [show Uin = F '' cutBall from hFB.symm, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact hy (ball_subset_closedBall (F.injective hxy ▸ hx))
  have hPart : A ⊆ Uin ∪ Uout := fun z hz => by
    have hne : z ∉ range C.edge ∪ range C.curved := disjoint_left.mp hDisj hz
    let u := F.symm z
    have hzu : F u = z := F.apply_symm_apply z
    by_cases huB : u ∈ cutBall
    · exact Or.inl (by dsimp [Uin]; rw [← hFB]; exact ⟨u, huB, hzu⟩)
    · by_cases huD : u ∈ cutDisk
      · have huS : u ∈ cutCircle := mem_sphere_zero_iff_norm.mpr
          (le_antisymm (mem_closedBall_zero_iff.mp huD)
            (le_of_not_gt fun hlt => huB (mem_ball_zero_iff.mpr hlt)))
        exact (hne (hFC ▸ ⟨u, huS, hzu⟩)).elim
      · exact Or.inr ⟨u, huD, hzu⟩
  rcases hA.subset_or_subset hOpenIn hOpenOut hDisjIO hPart with h | h
  · exact h
  · obtain ⟨x, hxA, hxIn⟩ := hMeet
    exact (disjoint_left.mp hDisjIO hxIn (h hxA)).elim

theorem edge_open_in_cutCircle {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCutR2 E) {t : ℝ} (ht : t ∈ Ioo C.a C.d) :
    ∃ W : Set (Disk 2), IsOpen W ∧ C.edge ⟨t, ht.1.le, ht.2.le⟩ ∈ W ∧
      W ∩ cutCircle ⊆ range C.edge := by
  let e : ℂ ≃ₗᵢ[ℝ] Disk 2 := Complex.orthonormalBasisOneI.repr
  let f := (E.disk C.i).read
  let p : Disk 2 := C.edge ⟨t, ht.1.le, ht.2.le⟩
  have hEnds := boundary_cut_strictly_between_tips C.toBoundaryCut
  let K : Set (W U) := range (lowerBoundaryRead E C.i) ∪
    ((E.boundary C.i).upper '' Icc 0 C.a) ∪ ((E.boundary C.i).upper '' Icc C.d 1)
  have hKClosed : IsClosed K :=
    ((isCompact_range (lower_boundary_read_continuous E C.i)).union
      (isCompact_Icc.image (E.boundary C.i).upper_smooth.continuous)).union
      (isCompact_Icc.image (E.boundary C.i).upper_smooth.continuous) |>.isClosed
  have hPreClosed : IsClosed (cutDisk ∩ f ⁻¹' K) := by
    let _ : CompactSpace cutDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Disk 2) 1)
    let g : cutDisk → W U := fun z => f z.val
    have hg : Continuous g := continuousOn_iff_continuous_domRestrict.mp (E.disk C.i).smooth.continuousOn
    have hEq : cutDisk ∩ f ⁻¹' K = Subtype.val '' (g ⁻¹' K) := by
      ext z; constructor
      · rintro ⟨hzD, hzK⟩; exact ⟨⟨z, hzD⟩, hzK, rfl⟩
      · rintro ⟨w, hw, rfl⟩; exact ⟨w.property, hw⟩
    rw [hEq]
    exact ((hKClosed.preimage hg).isCompact.image continuous_subtype_val).isClosed
  have hpNot : p ∉ cutDisk ∩ f ⁻¹' K := by
    rintro ⟨_, hpK⟩
    have hpRead : f p = (E.boundary C.i).upper t := C.edge_read ⟨t, ht.1.le, ht.2.le⟩
    have ht01 : t ∈ Icc (0 : ℝ) 1 := C.interval ⟨ht.1.le, ht.2.le⟩
    rcases hpK with (⟨u, hu⟩ | ⟨s, hs, hEq⟩) | ⟨s, hs, hEq⟩
    · obtain ⟨v, hv⟩ := longitude_surjective (⟨t, ht01⟩ : unitInterval)
      have hUpV := (E.boundary C.i).upper_exact v
      rw [show (longitude v).val = t from congrArg Subtype.val hv] at hUpV
      have hEqS : lowerSemicircle u = upperSemicircle v := Subtype.ext (e.injective
        ((E.disk C.i).injOn (DGP.diskMap e (lowerSemicircle u).property)
          (DGP.diskMap e (upperSemicircle v).property) (hu.trans (hpRead.trans hUpV.symm))))
      obtain ⟨he, hTip⟩ := (diskQuotient_eq_iff (0, u) (1, v)).mp hEqS
      change u = v at he; subst u
      rcases hTip with h01 | (rfl | rfl)
      · exact zero_ne_one h01
      · have : t = 0 := by rw [longitude_zero] at hv; exact (congrArg Subtype.val hv).symm
        linarith [hEnds.1, ht.1]
      · have : t = 1 := by rw [longitude_one] at hv; exact (congrArg Subtype.val hv).symm
        linarith [hEnds.2, ht.2]
    · have hst : s = t := (E.boundary C.i).upper_inj ⟨hs.1, hs.2.trans (C.interval ⟨le_rfl, C.ordered.le⟩).2⟩
        ht01 (hEq.trans hpRead)
      linarith [hs.2, ht.1]
    · have hst : s = t := (E.boundary C.i).upper_inj ⟨(C.interval ⟨C.ordered.le, le_rfl⟩).1.trans hs.1, hs.2⟩
        ht01 (hEq.trans hpRead)
      linarith [hs.1, ht.2]
  refine ⟨(cutDisk ∩ f ⁻¹' K)ᶜ, hPreClosed.isOpen_compl, hpNot, fun z ⟨hzNot, hzS⟩ => ?_⟩
  have hzD : z ∈ cutDisk := sphere_subset_closedBall hzS
  have hrad : ‖e.symm z‖ = 1 := by rw [e.symm.norm_map]; exact mem_sphere_zero_iff_norm.mp hzS
  let x : ClosedDisk := ⟨e.symm z, mem_closedBall_zero_iff.mpr hrad.le⟩
  have hx : e x.val = z := e.apply_symm_apply z
  rcases le_total (e.symm z).im 0 with him | him
  · obtain ⟨u, hu⟩ := (range_lowerSemicircle.symm ▸ ⟨hrad, him⟩ : x ∈ range lowerSemicircle)
    exact (hzNot ⟨hzD, Or.inl (Or.inl ⟨u, by change f (e (lowerSemicircle u).val) = f z; rw [hu, hx]⟩)⟩).elim
  · obtain ⟨u, hu⟩ := (range_upperSemicircle.symm ▸ ⟨hrad, him⟩ : x ∈ range upperSemicircle)
    have hfz : f z = (E.boundary C.i).upper (longitude u).val := by
      rw [← (E.boundary C.i).upper_exact u, hu, hx]
    have hgt : C.a < (longitude u).val := lt_of_not_ge fun hle =>
      hzNot ⟨hzD, Or.inl (Or.inr ⟨(longitude u).val, ⟨(longitude u).property.1, hle⟩, hfz.symm⟩)⟩
    have hlt : (longitude u).val < C.d := lt_of_not_ge fun hge =>
      hzNot ⟨hzD, Or.inr ⟨(longitude u).val, ⟨hge, (longitude u).property.2⟩, hfz.symm⟩⟩
    refine ⟨⟨(longitude u).val, hgt.le, hlt.le⟩, ?_⟩
    exact (E.disk C.i).injOn (sphere_subset_closedBall (C.edge_on_circle _)) hzD
      ((C.edge_read _).trans hfz.symm)

theorem boundaryCutR2_outer_side_curved_interior {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCutR2 E) (M : HalfExchange B N)
    (hDisk : M.site.disk = (E.boundary C.i).upper '' Icc C.a C.d)
    {p : Disk 2} (hpC : p ∈ C.carrier) (hpCurv : p ∈ range C.curved) (hpBall : p ∈ cutBall) :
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
  have hfCont : ContDiffOn ℝ ∞ h cutDisk :=
    contMDiffOn_iff_contDiffOn.mp (N.smooth.comp_contMDiffOn (E.disk C.i).smooth)
  have hCurvSub : range C.curved ⊆ C.carrier := by
    obtain ⟨F, hFC, _, hFD, _, _⟩ := boundaryCutR2_schoenflies C
    exact fun z hz => hFD ▸ image_mono sphere_subset_closedBall (hFC.symm ▸ Or.inr hz)
  have hpL : h p = N.c := by obtain ⟨t, ht⟩ := hpCurv; rw [← ht]; exact (C.curved_level t).2
  have hReg : fderiv ℝ h p ≠ 0 := by
    have hr := (E.disk C.i).regular p (ball_subset_closedBall hpBall) hpL
    rwa [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hpBall) ball_subset_closedBall)] at hr
  have hSurj : Surjective (fderiv ℝ h p) := by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hReg
    have hNe : fderiv ℝ h p v ≠ 0 := by simpa using hv
    exact fun t => ⟨(t / fderiv ℝ h p v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hNe]⟩
  obtain ⟨Φ, hpΦ, hΦB, hFirst, hSecond⟩ :=
    DifferentialGeometry.Manifold.RegularZero.exists_coordinates (by simp) isOpen_ball
      (hfCont.mono ball_subset_closedBall) hpBall hSurj
  let K := (fderiv ℝ h p).ker
  have hCenterΦ : Φ p = (N.c, 0) := Prod.ext ((hFirst p).trans hpL) hSecond
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp Φ.open_target (Φ p) (Φ.map_source hpΦ)
  let box : Set (ℝ × K) := Ioo (N.c - ε) (N.c + ε) ×ˢ ball 0 ε
  have hBT : box ⊆ Φ.target := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    apply hB; rw [hCenterΦ, mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩, hy⟩
  let V := Φ.symm '' box
  have hVOpen : IsOpen V := Φ.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (isOpen_Ioo.prod isOpen_ball) hBT
  have hpV : p ∈ V := ⟨Φ p, by rw [hCenterΦ]; exact ⟨⟨by linarith, by linarith⟩, mem_ball_self hε⟩, Φ.left_inv hpΦ⟩
  have hVBall : V ⊆ cutBall := by rintro _ ⟨w, hw, rfl⟩; exact hΦB (Φ.map_target (hBT hw))
  have hPhiH (w : ℝ × K) (hw : w ∈ box) : h (Φ.symm w) = w.1 :=
    (hFirst _).symm.trans (congrArg Prod.fst (Φ.right_inv (hBT hw)))
  have hLevelSub : Φ.symm '' ({N.c} ×ˢ ball (0 : K) ε) ⊆ C.carrier := by
    have hSegSub : ({N.c} : Set ℝ) ×ˢ ball (0 : K) ε ⊆ box := fun w hw =>
      ⟨⟨by rw [mem_singleton_iff.mp hw.1]; linarith, by rw [mem_singleton_iff.mp hw.1]; linarith⟩, hw.2⟩
    have hConn : IsPreconnected (Φ.symm '' ({N.c} ×ˢ ball (0 : K) ε)) :=
      (isPreconnected_singleton.prod (convex_ball (0 : K) ε).isPreconnected).image _
        (Φ.symm.toOpenPartialHomeomorph.continuousOn.mono (hSegSub.trans hBT))
    have hpSeg : p ∈ Φ.symm '' ({N.c} ×ˢ ball (0 : K) ε) :=
      ⟨Φ p, by rw [hCenterΦ]; exact ⟨rfl, mem_ball_self hε⟩, Φ.left_inv hpΦ⟩
    have hToL : Φ.symm '' ({N.c} ×ˢ ball (0 : K) ε) ⊆ L := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨ball_subset_closedBall (hVBall ⟨w, hSegSub hw, rfl⟩),
        (hPhiH w (hSegSub hw)).trans (mem_singleton_iff.mp hw.1)⟩
    have hEqComp : connectedComponentIn L p = range C.curved := by
      rw [boundaryCutR2_curved_is_component C]
      exact (connectedComponentIn_eq (show p ∈ connectedComponentIn L (C.curved 0) from
        boundaryCutR2_curved_is_component C ▸ hpCurv)).symm
    exact (hConn.subset_connectedComponentIn hpSeg hToL).trans (hEqComp ▸ hCurvSub)
  let Hpos := Φ.symm '' (Ioo N.c (N.c + ε) ×ˢ ball (0 : K) ε)
  let Hneg := Φ.symm '' (Ioo (N.c - ε) N.c ×ˢ ball (0 : K) ε)
  have hHposSub : Ioo N.c (N.c + ε) ×ˢ ball (0 : K) ε ⊆ box := fun w hw => ⟨⟨by linarith [hw.1.1], hw.1.2⟩, hw.2⟩
  have hHnegSub : Ioo (N.c - ε) N.c ×ˢ ball (0 : K) ε ⊆ box := fun w hw => ⟨⟨hw.1.1, by linarith [hw.1.2]⟩, hw.2⟩
  have hHposConn : IsPreconnected Hpos :=
    ((convex_Ioo N.c (N.c + ε)).isPreconnected.prod (convex_ball (0 : K) ε).isPreconnected).image _
      (Φ.symm.toOpenPartialHomeomorph.continuousOn.mono (hHposSub.trans hBT))
  have hHnegConn : IsPreconnected Hneg :=
    ((convex_Ioo (N.c - ε) N.c).isPreconnected.prod (convex_ball (0 : K) ε).isPreconnected).image _
      (Φ.symm.toOpenPartialHomeomorph.continuousOn.mono (hHnegSub.trans hBT))
  have hHposDisjJ : Disjoint Hpos J := disjoint_left.mpr fun z hz hj => by
    obtain ⟨w, hw, rfl⟩ := hz
    have hgt : N.c < h (Φ.symm w) := by rw [hPhiH w (hHposSub hw)]; exact hw.1.1
    rcases hj with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact (mem_ball_zero_iff.mp (hVBall ⟨w, hHposSub hw, rfl⟩)).ne
        (mem_sphere_zero_iff_norm.mp (ht ▸ C.edge_on_circle t))
    · exact hgt.ne' (ht ▸ (C.curved_level t).2)
  have hHnegDisjJ : Disjoint Hneg J := disjoint_left.mpr fun z hz hj => by
    obtain ⟨w, hw, rfl⟩ := hz
    have hlt : h (Φ.symm w) < N.c := by rw [hPhiH w (hHnegSub hw)]; exact hw.1.2
    rcases hj with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact (mem_ball_zero_iff.mp (hVBall ⟨w, hHnegSub hw, rfl⟩)).ne
        (mem_sphere_zero_iff_norm.mp (ht ▸ C.edge_on_circle t))
    · exact hlt.ne (ht ▸ (C.curved_level t).2)
  have hpCl : p ∈ closure (Schoenflies.inside J) := by rw [← C.carrier_eq_inside]; exact hpC
  obtain ⟨q, hqV, hqIn⟩ := mem_closure_iff.mp hpCl V hVOpen hpV
  obtain ⟨wq, hwq, rfl⟩ := hqV
  refine ⟨V, hVOpen, hpV, fun z ⟨⟨hzV, _⟩, hzNotC⟩ => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hzV
  have hne : w.1 ≠ N.c := fun he => hzNotC (hLevelSub ⟨w, ⟨he, hw.2⟩, rfl⟩)
  constructor
  · intro hm
    have hPosIn : Hpos ⊆ C.carrier := by
      have hqGt : N.c < wq.1 := by
        have h1 : N.c < h (Φ.symm wq) := (neat_interior_eq N).subset ((hCarrSide.1 hm).2 ⟨_, hqIn, rfl⟩)
        rwa [hPhiH wq hwq] at h1
      exact (connected_subset_inside_of_meets C hHposConn hHposDisjJ
        ⟨Φ.symm wq, ⟨wq, ⟨⟨hqGt, hwq.1.2⟩, hwq.2⟩, rfl⟩, hqIn⟩).trans hInSub
    have hlt : w.1 < N.c := lt_of_le_of_ne (le_of_not_gt fun hgt =>
      hzNotC (hPosIn ⟨w, ⟨⟨hgt, hw.1.2⟩, hw.2⟩, rfl⟩)) hne
    intro hX
    exact not_lt_of_ge ((Set.ext_iff.mp N.eq _).mp hX) (by change h (Φ.symm w) < N.c; rw [hPhiH w hw]; exact hlt)
  · intro hm
    have hNegIn : Hneg ⊆ C.carrier := by
      have hqLt : wq.1 < N.c := by
        have hOut : f (Φ.symm wq) ∉ X := (hCarrSide.2 hm).2 ⟨_, hqIn, rfl⟩
        have h1 : h (Φ.symm wq) < N.c := not_le.mp fun hge => hOut ((Set.ext_iff.mp N.eq _).mpr hge)
        rwa [hPhiH wq hwq] at h1
      exact (connected_subset_inside_of_meets C hHnegConn hHnegDisjJ
        ⟨Φ.symm wq, ⟨wq, ⟨⟨hwq.1.1, hqLt⟩, hwq.2⟩, rfl⟩, hqIn⟩).trans hInSub
    have hgt : N.c < w.1 := lt_of_le_of_ne (le_of_not_gt fun hlt =>
      hzNotC (hNegIn ⟨w, ⟨⟨hw.1.1, hlt⟩, hw.2⟩, rfl⟩)) hne.symm
    exact (neat_interior_eq N).symm.subset (by change N.c < h (Φ.symm w); rw [hPhiH w hw]; exact hgt)

theorem boundaryCutR2_outer_side_edge_open {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCutR2 E)
    {p : Disk 2} (hpC : p ∈ C.carrier) (hpEdge : p ∈ range C.edge) (hpNotCurv : p ∉ range C.curved) :
    ∃ V : Set (Disk 2), IsOpen V ∧ p ∈ V ∧ V ∩ cutDisk ⊆ C.carrier := by
  let J := range C.edge ∪ range C.curved
  have hInSub : Schoenflies.inside J ⊆ C.carrier := C.inside_in_carrier.trans interior_subset
  obtain ⟨F, hFC, hFB, hFD, _, _⟩ := boundaryCutR2_schoenflies C
  have hEdgeSub : range C.edge ⊆ C.carrier := fun z hz =>
    hFD ▸ image_mono sphere_subset_closedBall (hFC.symm ▸ Or.inl hz)
  have hOpenIn : IsOpen (Schoenflies.inside J) := by
    rw [show Schoenflies.inside J = F '' cutBall from hFB.symm]; exact F.isOpenMap _ isOpen_ball
  obtain ⟨⟨t, ht⟩, hpt⟩ := hpEdge
  have htIoo : t ∈ Ioo C.a C.d := by
    refine ⟨lt_of_le_of_ne ht.1 fun ha => hpNotCurv ⟨0, ?_⟩, lt_of_le_of_ne ht.2 fun hd => hpNotCurv ⟨1, ?_⟩⟩
    · rw [C.curved.source, ← hpt]; congr 1; exact Subtype.ext ha
    · rw [C.curved.target, ← hpt]; congr 1; exact Subtype.ext hd.symm
  obtain ⟨W, hWOpen, hpW, hWS⟩ := edge_open_in_cutCircle C htIoo
  rw [hpt] at hpW
  have hOpen : IsOpen (W \ range C.curved) := hWOpen.sdiff (isCompact_range C.curved.continuous).isClosed
  obtain ⟨ε, hε, hBSub⟩ := Metric.isOpen_iff.mp hOpen p ⟨hpW, hpNotCurv⟩
  have hBallConn : IsPreconnected (ball p ε ∩ cutBall) :=
    ((convex_ball p ε).inter (convex_ball (0 : Disk 2) 1)).isPreconnected
  have hBallDisjJ : Disjoint (ball p ε ∩ cutBall) J := disjoint_left.mpr fun z hz hj => by
    rcases hj with ⟨u, hu⟩ | hu
    · exact (mem_ball_zero_iff.mp hz.2).ne (mem_sphere_zero_iff_norm.mp (hu ▸ C.edge_on_circle u))
    · exact (hBSub hz.1).2 hu
  have hpCl : p ∈ closure (Schoenflies.inside J) := by rw [← C.carrier_eq_inside]; exact hpC
  obtain ⟨q, hqB, hqIn⟩ := mem_closure_iff.mp hpCl (ball p ε) isOpen_ball (mem_ball_self hε)
  have hqCB : q ∈ cutBall := by
    have : Schoenflies.inside J ⊆ interior cutDisk := interior_maximal (hInSub.trans C.carrier_in) hOpenIn
    rw [interior_closedBall (0 : Disk 2) one_ne_zero] at this; exact this hqIn
  have hBallIn : ball p ε ∩ cutBall ⊆ C.carrier :=
    (connected_subset_inside_of_meets C hBallConn hBallDisjJ ⟨q, ⟨hqB, hqCB⟩, hqIn⟩).trans hInSub
  refine ⟨ball p ε, isOpen_ball, mem_ball_self hε, fun z ⟨hzB, hzD⟩ => ?_⟩
  by_cases hzCB : z ∈ cutBall
  · exact hBallIn ⟨hzB, hzCB⟩
  · have hzS : z ∈ cutCircle := mem_sphere_zero_iff_norm.mpr
      (le_antisymm (mem_closedBall_zero_iff.mp hzD) (le_of_not_gt fun hlt => hzCB (mem_ball_zero_iff.mpr hlt)))
    exact hEdgeSub (hWS ⟨(hBSub hzB).1, hzS⟩)

end Poincare4D.H1.Handle.I3W
