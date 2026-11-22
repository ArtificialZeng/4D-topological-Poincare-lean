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

/-! ## Opposite-side collar outside `C.carrier` -/

private theorem connected_subset_inside_of_meets {J A : Set (Disk 2)}
    (hJ : IsCompact J) (hA : IsPreconnected A) (hDisj : Disjoint A J)
    (hMeet : (A ∩ Schoenflies.inside J).Nonempty) :
    A ⊆ Schoenflies.inside J := by
  have hPart : A ⊆ Schoenflies.inside J ∪ Schoenflies.outside J := fun z hz => by
    rcases Schoenflies.mem_inside_or_outside_of_notMem (disjoint_left.mp hDisj hz) with h | h
    · exact Or.inl h
    · exact Or.inr h
  rcases hA.subset_or_subset Schoenflies.isOpen_inside (Schoenflies.isOpen_outside hJ)
      Schoenflies.disjoint_inside_outside hPart with h | h
  · exact h
  · obtain ⟨x, hxA, hxIn⟩ := hMeet
    exact (disjoint_left.mp Schoenflies.disjoint_inside_outside hxIn (h hxA)).elim

private theorem edge_open_in_cutCircle {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCutR2 E) {t : ℝ} (ht : t ∈ Ioo C.a C.d) :
    ∃ W : Set (Disk 2), IsOpen W ∧ C.edge ⟨t, ht.1.le, ht.2.le⟩ ∈ W ∧
      W ∩ cutCircle ⊆ range C.edge := by
  let e : ℂ ≃ₗᵢ[ℝ] Disk 2 := Complex.orthonormalBasisOneI.repr
  let p : Disk 2 := C.edge ⟨t, ht.1.le, ht.2.le⟩
  have hEnds := boundary_cut_strictly_between_tips C.toBoundaryCut
  let K_low : Set (Disk 2) := (fun u : unitInterval => e (lowerSemicircle u).val) '' univ
  let K_a : Set (Disk 2) := (fun u : unitInterval => e (upperSemicircle u).val) '' {u | (longitude u).val ≤ C.a}
  let K_d : Set (Disk 2) := (fun u : unitInterval => e (upperSemicircle u).val) '' {u | C.d ≤ (longitude u).val}
  have hUpCont : Continuous (fun u : unitInterval => e (upperSemicircle u).val) :=
    e.continuous.comp (continuous_subtype_val.comp upperSemicircle.continuous)
  have hLowCont : Continuous (fun u : unitInterval => e (lowerSemicircle u).val) :=
    e.continuous.comp (continuous_subtype_val.comp lowerSemicircle.continuous)
  have hLongCont : Continuous (fun u : unitInterval => (longitude u).val) :=
    continuous_subtype_val.comp longitude.continuous
  have hKClosed : IsClosed (K_low ∪ K_a ∪ K_d) := by
    refine ((isCompact_univ.image hLowCont).isClosed.union ?_).union ?_
    · exact ((isClosed_Iic.preimage hLongCont).isCompact.image hUpCont).isClosed
    · exact ((isClosed_Ici.preimage hLongCont).isCompact.image hUpCont).isClosed
  have hpNotK : p ∉ K_low ∪ K_a ∪ K_d := by
    have hpRead : (E.disk C.i).read p = (E.boundary C.i).upper t := C.edge_read ⟨t, ht.1.le, ht.2.le⟩
    have ht01 : t ∈ Icc (0 : ℝ) 1 := C.interval ⟨ht.1.le, ht.2.le⟩
    rintro ((⟨u, _, hu⟩ | ⟨u, hu, hEq⟩) | ⟨u, hu, hEq⟩)
    · have hLow : (E.disk C.i).read p ∈ range (lowerBoundaryRead E C.i) :=
        ⟨u, congrArg (E.disk C.i).read hu⟩
      have hUp : (E.disk C.i).read p ∈ (E.boundary C.i).upper '' Icc C.a C.d :=
        ⟨t, ⟨ht.1.le, ht.2.le⟩, hpRead.symm⟩
      -- lowerBoundaryRead is disjoint from upper '' Icc C.a C.d:
      obtain ⟨v, hv⟩ := longitude_surjective (⟨t, ht01⟩ : unitInterval)
      have hUpV := (E.boundary C.i).upper_exact v
      rw [show (longitude v).val = t from congrArg Subtype.val hv] at hUpV
      have hEqS : lowerSemicircle u = upperSemicircle v := Subtype.ext (e.injective
        ((E.disk C.i).injOn (DGP.diskMap e (lowerSemicircle u).property)
          (DGP.diskMap e (upperSemicircle v).property) ((congrArg (E.disk C.i).read hu).trans (hpRead.trans hUpV.symm))))
      obtain ⟨he, hTip⟩ := (diskQuotient_eq_iff (0, u) (1, v)).mp hEqS
      change u = v at he; subst u
      rcases hTip with h01 | (rfl | rfl)
      · exact zero_ne_one h01
      · have : t = 0 := by rw [longitude_zero] at hv; exact (congrArg Subtype.val hv).symm
        linarith [hEnds.1, ht.1]
      · have : t = 1 := by rw [longitude_one] at hv; exact (congrArg Subtype.val hv).symm
        linarith [hEnds.2, ht.2]
    · have h1 : (E.boundary C.i).upper (longitude u).val = (E.boundary C.i).upper t := by
        rw [← (E.boundary C.i).upper_exact u, hEq, hpRead]
      have hEqT : (longitude u).val = t :=
        (E.boundary C.i).upper_inj (longitude u).property ht01 h1
      linarith [hu, ht.1]
    · have h1 : (E.boundary C.i).upper (longitude u).val = (E.boundary C.i).upper t := by
        rw [← (E.boundary C.i).upper_exact u, hEq, hpRead]
      have hEqT : (longitude u).val = t :=
        (E.boundary C.i).upper_inj (longitude u).property ht01 h1
      linarith [hu, ht.2]
  refine ⟨(K_low ∪ K_a ∪ K_d)ᶜ, hKClosed.isOpen_compl, hpNotK, fun z ⟨hzNot, hzS⟩ => ?_⟩
  have hrad : ‖e.symm z‖ = 1 := by rw [e.symm.norm_map]; exact mem_sphere_zero_iff_norm.mp hzS
  let x : ClosedDisk := ⟨e.symm z, mem_closedBall_zero_iff.mpr hrad.le⟩
  have hx : e x.val = z := e.apply_symm_apply z
  rcases le_total (e.symm z).im 0 with him | him
  · obtain ⟨u, hu⟩ := (range_lowerSemicircle.symm ▸ ⟨hrad, him⟩ : x ∈ range lowerSemicircle)
    exact (hzNot (Or.inl (Or.inl ⟨u, mem_univ _, by rw [hu, hx]⟩))).elim
  · obtain ⟨u, hu⟩ := (range_upperSemicircle.symm ▸ ⟨hrad, him⟩ : x ∈ range upperSemicircle)
    have hgt : C.a < (longitude u).val := lt_of_not_ge fun hle =>
      hzNot (Or.inl (Or.inr ⟨u, hle, by rw [hu, hx]⟩))
    have hlt : (longitude u).val < C.d := lt_of_not_ge fun hge =>
      hzNot (Or.inr ⟨u, hge, by rw [hu, hx]⟩)
    refine ⟨⟨(longitude u).val, hgt.le, hlt.le⟩, ?_⟩
    apply (E.disk C.i).injOn (sphere_subset_closedBall (C.edge_on_circle _)) (sphere_subset_closedBall hzS)
    rw [C.edge_read, ← (E.boundary C.i).upper_exact u, hu, hx]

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
  let f := (E.disk C.i).read
  let h := N.ρ ∘ f
  let J := range C.edge ∪ range C.curved
  let L := diskFrontierPreimage N f
  have hCarrSide := boundaryCutR2_carrier_side C M hDisk
  have hInSub : Schoenflies.inside J ⊆ C.carrier := C.inside_in_carrier.trans interior_subset
  have hJComp : IsCompact J := (isCompact_range C.edge_cont).union (isCompact_range C.curved.continuous)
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
  have hCurvSub : range C.curved ⊆ C.carrier := by
    obtain ⟨F, hFC, _, hFD, _, _⟩ := boundaryCutR2_schoenflies C
    exact fun z hz => hFD ▸ image_mono sphere_subset_closedBall (hFC.symm ▸ Or.inr hz)
  have hEdgeSub : range C.edge ⊆ C.carrier := by
    obtain ⟨F, hFC, _, hFD, _, _⟩ := boundaryCutR2_schoenflies C
    exact fun z hz => hFD ▸ image_mono sphere_subset_closedBall (hFC.symm ▸ Or.inl hz)
  have hPoint (p : C.carrier) :
      ∃ V : Set (Disk 2), IsOpen V ∧ p.val ∈ V ∧
        ∀ z ∈ (V ∩ cutDisk) \ C.carrier,
          (M.mode = .subtract → f z ∈ Xᶜ) ∧ (M.mode = .attach → f z ∈ interior X) := by
    by_cases hpIn : p.val ∈ Schoenflies.inside J
    · exact ⟨Schoenflies.inside J, Schoenflies.isOpen_inside, hpIn,
        fun z hz => (hz.2 (hInSub hz.1.1)).elim⟩
    · have hpJ : p.val ∈ J := by
        obtain ⟨F, hFC, hFB, hFD, _, _⟩ := boundaryCutR2_schoenflies C
        obtain ⟨u, hu, he⟩ := hFD.symm ▸ p.property
        have huNotB : u ∉ cutBall := fun hB => hpIn (hFB ▸ ⟨u, hB, he⟩)
        have huS : u ∈ cutCircle := mem_sphere_zero_iff_norm.mpr
          (le_antisymm (mem_closedBall_zero_iff.mp hu)
            (le_of_not_gt fun hlt => huNotB (mem_ball_zero_iff.mpr hlt)))
        exact hFC ▸ ⟨u, huS, he⟩
      by_cases hpCurv : p.val ∈ range C.curved
      · by_cases hpBall : p.val ∈ cutBall
        · -- Case 3a: interior point of `range C.curved`
          have hpL : h p.val = N.c := by
            obtain ⟨t, ht⟩ := hpCurv; rw [← ht]; exact (C.curved_level t).2
          have hSurj : Surjective (fderiv ℝ h p.val) := by
            obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp (hIntReg p.val hpBall hpL)
            have hNe : fderiv ℝ h p.val v ≠ 0 := by simpa using hv
            exact fun t => ⟨(t / fderiv ℝ h p.val v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hNe]⟩
          obtain ⟨Φ, hpΦ, hΦB, hFirst, hSecond⟩ :=
            DifferentialGeometry.Manifold.RegularZero.exists_coordinates (by simp) isOpen_ball
              (hfCont.mono ball_subset_closedBall) hpBall hSurj
          let K := (fderiv ℝ h p.val).ker
          have hCenterΦ : Φ p.val = (N.c, 0) := Prod.ext ((hFirst p.val).trans hpL) hSecond
          obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp Φ.open_target (Φ p.val) (Φ.map_source hpΦ)
          let box : Set (ℝ × K) := Ioo (N.c - ε) (N.c + ε) ×ˢ ball 0 ε
          have hBT : box ⊆ Φ.target := by
            rintro ⟨x, y⟩ ⟨hx, hy⟩
            apply hB
            rw [hCenterΦ, mem_ball, Prod.dist_eq, max_lt_iff]
            exact ⟨by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩, hy⟩
          let V := Φ.symm '' box
          have hVOpen : IsOpen V := Φ.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source
            (isOpen_Ioo.prod isOpen_ball) hBT
          have hpV : p.val ∈ V := ⟨Φ p.val, by rw [hCenterΦ]; exact ⟨⟨by linarith, by linarith⟩, mem_ball_self hε⟩,
            Φ.left_inv hpΦ⟩
          have hVBall : V ⊆ cutBall := by rintro _ ⟨w, hw, rfl⟩; exact hΦB (Φ.map_target (hBT hw))
          have hPhiH (w : ℝ × K) (hw : w ∈ box) : h (Φ.symm w) = w.1 :=
            (hFirst _).symm.trans (congrArg Prod.fst (Φ.right_inv (hBT hw)))
          have hLevelSub : Φ.symm '' ({N.c} ×ˢ ball (0 : K) ε) ⊆ C.carrier := by
            have hSegSub : ({N.c} : Set ℝ) ×ˢ ball (0 : K) ε ⊆ box := fun w hw =>
              ⟨⟨by rw [mem_singleton_iff.mp hw.1]; linarith, by rw [mem_singleton_iff.mp hw.1]; linarith⟩, hw.2⟩
            have hConn : IsPreconnected (Φ.symm '' ({N.c} ×ˢ ball (0 : K) ε)) :=
              (isPreconnected_singleton.prod (convex_ball (0 : K) ε).isPreconnected).image _
                (Φ.symm.toOpenPartialHomeomorph.continuousOn.mono (hSegSub.trans hBT))
            have hpSeg : p.val ∈ Φ.symm '' ({N.c} ×ˢ ball (0 : K) ε) :=
              ⟨Φ p.val, by rw [hCenterΦ]; exact ⟨rfl, mem_ball_self hε⟩, Φ.left_inv hpΦ⟩
            have hToL : Φ.symm '' ({N.c} ×ˢ ball (0 : K) ε) ⊆ L := by
              rintro _ ⟨w, hw, rfl⟩
              exact ⟨ball_subset_closedBall (hVBall ⟨w, hSegSub hw, rfl⟩),
                (hPhiH w (hSegSub hw)).trans (mem_singleton_iff.mp hw.1)⟩
            have hInComp : Φ.symm '' ({N.c} ×ˢ ball (0 : K) ε) ⊆ connectedComponentIn L p.val :=
              hConn.subset_connectedComponentIn hpSeg hToL
            have hEqComp : connectedComponentIn L p.val = range C.curved := by
              rw [boundaryCutR2_curved_is_component C]
              exact (connectedComponentIn_eq (show p.val ∈ connectedComponentIn L (C.curved 0) from
                boundaryCutR2_curved_is_component C ▸ hpCurv)).symm
            exact hInComp.trans (hEqComp ▸ hCurvSub)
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
          obtain ⟨q, hqV, hqIn⟩ := mem_closure_iff.mp (C.carrier_eq_inside ▸ p.property) V hVOpen hpV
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
              exact (connected_subset_inside_of_meets hJComp hHposConn hHposDisjJ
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
              exact (connected_subset_inside_of_meets hJComp hHnegConn hHnegDisjJ
                ⟨Φ.symm wq, ⟨wq, ⟨⟨hwq.1.1, hqLt⟩, hwq.2⟩, rfl⟩, hqIn⟩).trans hInSub
            have hgt : N.c < w.1 := lt_of_le_of_ne (le_of_not_gt fun hlt =>
              hzNotC (hNegIn ⟨w, ⟨⟨hw.1.1, hlt⟩, hw.2⟩, rfl⟩)) hne.symm
            exact (neat_interior_eq N).symm.subset (by change N.c < h (Φ.symm w); rw [hPhiH w hw]; exact hgt)
        · -- Case 3b: endpoint `p ∈ range C.curved ∩ cutCircle`
          have hpS : ‖p.val‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp (C.carrier_in p.property))
            (le_of_not_gt fun hlt => hpBall (mem_ball_zero_iff.mpr hlt))
          have hpPhi : φ p.val = p.val := reflectedDisk_circle a₀ hpS
          have hpL : g p.val = N.c := by
            change h (φ p.val) = N.c; rw [hpPhi]
            obtain ⟨t, ht⟩ := hpCurv; rw [← ht]; exact (C.curved_level t).2
          let Ψ : Disk 2 → ℝ × ℝ := fun w => (g w, ‖w‖ ^ 2)
          have hΨS : ContDiff ℝ ∞ Ψ := hg.prodMk (contDiff_norm_sq ℝ)
          have hΨF : fderiv ℝ Ψ p.val = (fderiv ℝ g p.val).prod (fderiv ℝ (fun v : Disk 2 => ‖v‖ ^ 2) p.val) :=
            ((hg.differentiable (by simp) p.val).hasFDerivAt.prodMk
              ((contDiff_norm_sq ℝ).differentiable (by simp) p.val).hasFDerivAt).fderiv
          have hΨInj : Injective (fderiv ℝ Ψ p.val) := by
            rw [hΨF]; exact radial_kernel_pair_injective hpS (hgReg p.val hpL) (hgRad p.val hpS hpL)
          have hΨBij : Bijective (fderiv ℝ Ψ p.val) :=
            ⟨hΨInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
              (by simp [Disk, Module.finrank_prod]) (f := (fderiv ℝ Ψ p.val).toLinearMap)).mp hΨInj⟩
          let L_eq : Disk 2 ≃L[ℝ] ℝ × ℝ :=
            (LinearEquiv.ofBijective (fderiv ℝ Ψ p.val).toLinearMap hΨBij).toContinuousLinearEquiv
          have hStrict : HasStrictFDerivAt Ψ (L_eq : Disk 2 →L[ℝ] ℝ × ℝ) p.val := by
            have h1 := (hΨS.contDiffAt (x := p.val)).hasStrictFDerivAt (by simp)
            convert h1 using 1
          let e := hStrict.toOpenPartialHomeomorph Ψ
          have hpE : p.val ∈ e.source := hStrict.mem_toOpenPartialHomeomorph_source
          have hEp : e p.val = (N.c, 1) := Prod.ext hpL (by simp [hpS])
          obtain ⟨ε₀, hε₀, hEB⟩ := Metric.isOpen_iff.mp e.open_target (e p.val) (e.map_source hpE)
          let ε : ℝ := min ε₀ (1 / 2)
          have hε : 0 < ε := lt_min hε₀ (by norm_num)
          let box : Set (ℝ × ℝ) := Ioo (N.c - ε) (N.c + ε) ×ˢ Ioo (1 - ε) (1 + ε)
          have hBT : box ⊆ e.target := by
            rintro ⟨x, y⟩ ⟨hx, hy⟩
            apply hEB
            rw [hEp, mem_ball, Prod.dist_eq, max_lt_iff]
            have hεle : ε ≤ ε₀ := min_le_left _ _
            exact ⟨by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩,
              by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
          let V₀ := e.symm '' box
          have hV₀Open : IsOpen V₀ := e.symm.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) hBT
          have hEVal (w : ℝ × ℝ) (hw : w ∈ box) : g (e.symm w) = w.1 ∧ ‖e.symm w‖ ^ 2 = w.2 := by
            have h1 : Ψ (e.symm w) = w := e.right_inv (hBT hw)
            exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
          -- Transfer `V₀ ∩ cutDisk` through homeomorphism `φ : cutDisk ≃ₜ cutDisk`.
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
          have hpV : p.val ∈ V := by
            have h1 : (⟨p.val, C.carrier_in p.property⟩ : cutDisk) ∈ Subtype.val ⁻¹' V := by
              rw [hVInter]
              refine ⟨⟨p.val, C.carrier_in p.property⟩, ?_, Subtype.ext hpPhi⟩
              exact ⟨e p.val, by rw [hEp]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, e.left_inv hpE⟩
            exact h1
          have hVMem (z : Disk 2) (hz : z ∈ V ∩ cutDisk) :
              ∃ w ∈ box, w.2 ≤ 1 ∧ φ (e.symm w) = z := by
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
            have hpIn0 : p.val ∈ φ '' (e.symm '' ({N.c} ×ˢ Ioc (1 - ε) 1)) :=
              ⟨p.val, ⟨e p.val, by rw [hEp]; exact ⟨rfl, by linarith, le_rfl⟩, e.left_inv hpE⟩, hpPhi⟩
            have hToL : φ '' (e.symm '' ({N.c} ×ˢ Ioc (1 - ε) 1)) ⊆ L := by
              rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
              exact ⟨reflectedDisk_maps ha₀ (mem_univ _), (hEVal w (hSubB hw)).1.trans (mem_singleton_iff.mp hw.1)⟩
            have hEqComp : connectedComponentIn L p.val = range C.curved := by
              rw [boundaryCutR2_curved_is_component C]
              exact (connectedComponentIn_eq (show p.val ∈ connectedComponentIn L (C.curved 0) from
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
          obtain ⟨q, hqV, hqIn⟩ := mem_closure_iff.mp (C.carrier_eq_inside ▸ p.property) V hVOpen hpV
          have hqBall : q ∈ cutBall :=
            (isOpen_ball.subset_interior_iff.mpr subset_rfl) (by
              have : Schoenflies.inside J ⊆ interior cutDisk :=
                interior_maximal (hInSub.trans C.carrier_in) Schoenflies.isOpen_inside
              rw [interior_closedBall (0 : Disk 2) one_ne_zero] at this; exact this hqIn)
          obtain ⟨wq, hwqB, hwqLe, hwqEq⟩ := hVMem q ⟨hqV, ball_subset_closedBall hqBall⟩
          have hwqLt : wq.2 < 1 := lt_of_le_of_ne hwqLe fun h1 => by
            have hns : ‖e.symm wq‖ = 1 := by
              have hsq : ‖e.symm wq‖ ^ 2 = 1 := (hEVal wq hwqB).2.trans h1
              nlinarith [norm_nonneg (e.symm wq)]
            have hqS : ‖q‖ = 1 := by rw [← hwqEq, reflectedDisk_circle a₀ hns, hns]
            exact (mem_ball_zero_iff.mp hqBall).ne hqS
          have hClMap {S : Set (ℝ × ℝ)} (_ : S ⊆ box) {w : ℝ × ℝ} (hw : w ∈ box) (hwCl : w ∈ closure S) :
              φ (e.symm w) ∈ closure (φ '' (e.symm '' S)) := by
            have hC' : ContinuousAt (fun x => φ (e.symm x)) w :=
              (reflectedDisk_smooth a₀).continuous.continuousAt.comp
                (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (hBT hw)))
            have hMem := mem_closure_image hC' hwCl
            simpa only [image_image] using hMem
          refine ⟨V, hVOpen, hpV, fun z ⟨⟨hzV, hzD⟩, hzNotC⟩ => ?_⟩
          obtain ⟨w, hwB, hwLe, hwEq⟩ := hVMem z ⟨hzV, hzD⟩
          have hne : w.1 ≠ N.c := fun he =>
            hzNotC (hwEq ▸ hQ0Sub ⟨e.symm w, ⟨w, ⟨he, hwB.2.1, hwLe⟩, rfl⟩, rfl⟩)
          have hwCl (T : Set ℝ) (hT : w.1 ∈ T) :
              w ∈ closure (T ×ˢ Ioo (1 - ε) 1) := by
            rw [closure_prod_eq]
            refine ⟨subset_closure hT, ?_⟩
            rw [closure_Ioo (by linarith : 1 - ε ≠ 1)]
            exact ⟨hwB.2.1.le, hwLe⟩
          constructor
          · intro hm
            have hQpIn : Qpos ⊆ Schoenflies.inside J := by
              have hqGt : N.c < wq.1 := by
                have h1 : N.c < h q := (neat_interior_eq N).subset ((hCarrSide.1 hm).2 ⟨_, hqIn, rfl⟩)
                rw [← hwqEq] at h1; exact (hEVal wq hwqB).1 ▸ h1
              exact connected_subset_inside_of_meets hJComp hQpConn hQpDisjJ
                ⟨q, ⟨e.symm wq, ⟨wq, ⟨⟨hqGt, hwqB.1.2⟩, ⟨hwqB.2.1, hwqLt⟩⟩, rfl⟩, hwqEq⟩, hqIn⟩
            have hlt : w.1 < N.c := lt_of_le_of_ne (le_of_not_gt fun hgt =>
              hzNotC (by
                rw [← hwEq, C.carrier_eq_inside]
                exact closure_mono hQpIn (hClMap hQpB hwB (hwCl (Ioo N.c (N.c + ε)) ⟨hgt, hwB.1.2⟩)))) hne
            intro hX
            exact not_lt_of_ge ((Set.ext_iff.mp N.eq _).mp hX)
              (by rw [← hwEq]; change g (e.symm w) < N.c; rw [(hEVal w hwB).1]; exact hlt)
          · intro hm
            have hQnIn : Qneg ⊆ Schoenflies.inside J := by
              have hqLt : wq.1 < N.c := by
                have hOut : f q ∉ X := (hCarrSide.2 hm).2 ⟨_, hqIn, rfl⟩
                have h1 : h q < N.c := not_le.mp fun hge => hOut ((Set.ext_iff.mp N.eq _).mpr hge)
                rw [← hwqEq] at h1; exact (hEVal wq hwqB).1 ▸ h1
              exact connected_subset_inside_of_meets hJComp hQnConn hQnDisjJ
                ⟨q, ⟨e.symm wq, ⟨wq, ⟨⟨hwqB.1.1, hqLt⟩, ⟨hwqB.2.1, hwqLt⟩⟩, rfl⟩, hwqEq⟩, hqIn⟩
            have hgt : N.c < w.1 := lt_of_le_of_ne (le_of_not_gt fun hlt =>
              hzNotC (by
                rw [← hwEq, C.carrier_eq_inside]
                exact closure_mono hQnIn (hClMap hQnB hwB (hwCl (Ioo (N.c - ε) N.c) ⟨hwB.1.1, hlt⟩)))) hne.symm
            exact (neat_interior_eq N).symm.subset
              (by rw [← hwEq]; change N.c < g (e.symm w); rw [(hEVal w hwB).1]; exact hgt)
      · -- Case 2: `p ∈ range C.edge \ range C.curved`
        have hpEdge : p.val ∈ range C.edge := hpJ.resolve_right hpCurv
        obtain ⟨⟨t, ht⟩, hpt⟩ := hpEdge
        have htIoo : t ∈ Ioo C.a C.d := by
          refine ⟨lt_of_le_of_ne ht.1 fun ha => hpCurv ⟨0, ?_⟩, lt_of_le_of_ne ht.2 fun hd => hpCurv ⟨1, ?_⟩⟩
          · rw [C.curved.source, ← hpt]; congr 1; exact Subtype.ext ha
          · rw [C.curved.target, ← hpt]; congr 1; exact Subtype.ext hd.symm
        obtain ⟨W, hWOpen, hpW, hWS⟩ := edge_open_in_cutCircle C htIoo
        rw [hpt] at hpW
        have hOpen : IsOpen (W \ range C.curved) := hWOpen.sdiff (isCompact_range C.curved.continuous).isClosed
        obtain ⟨ε, hε, hBSub⟩ := Metric.isOpen_iff.mp hOpen p.val ⟨hpW, hpCurv⟩
        have hBallConn : IsPreconnected (ball p.val ε ∩ cutBall) :=
          ((convex_ball p.val ε).inter (convex_ball (0 : Disk 2) 1)).isPreconnected
        have hBallDisjJ : Disjoint (ball p.val ε ∩ cutBall) J := disjoint_left.mpr fun z hz hj => by
          rcases hj with ⟨u, hu⟩ | hu
          · exact (mem_ball_zero_iff.mp hz.2).ne (mem_sphere_zero_iff_norm.mp (hu ▸ C.edge_on_circle u))
          · exact (hBSub hz.1).2 hu
        have hBallMeet : ((ball p.val ε ∩ cutBall) ∩ Schoenflies.inside J).Nonempty := by
          obtain ⟨q, hqB, hqIn⟩ := mem_closure_iff.mp (C.carrier_eq_inside ▸ p.property)
            (ball p.val ε) isOpen_ball (mem_ball_self hε)
          have hqCB : q ∈ cutBall := by
            have : Schoenflies.inside J ⊆ interior cutDisk :=
              interior_maximal (hInSub.trans C.carrier_in) Schoenflies.isOpen_inside
            rw [interior_closedBall (0 : Disk 2) one_ne_zero] at this; exact this hqIn
          exact ⟨q, ⟨hqB, hqCB⟩, hqIn⟩
        have hBallIn : ball p.val ε ∩ cutBall ⊆ C.carrier :=
          (connected_subset_inside_of_meets hJComp hBallConn hBallDisjJ hBallMeet).trans hInSub
        refine ⟨ball p.val ε, isOpen_ball, mem_ball_self hε, fun z ⟨⟨hzB, hzD⟩, hzNotC⟩ => ?_⟩
        exfalso; apply hzNotC
        by_cases hzCB : z ∈ cutBall
        · exact hBallIn ⟨hzB, hzCB⟩
        · have hzS : z ∈ cutCircle := mem_sphere_zero_iff_norm.mpr
            (le_antisymm (mem_closedBall_zero_iff.mp hzD) (le_of_not_gt fun hlt => hzCB (mem_ball_zero_iff.mpr hlt)))
          exact hEdgeSub (hWS ⟨(hBSub hzB).1, hzS⟩)
  choose V hVOpen hpV hVProp using hPoint
  refine ⟨⋃ p : C.carrier, V p, isOpen_iUnion hVOpen,
    fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hpV ⟨z, hz⟩⟩, fun z ⟨⟨hzU, hzD⟩, hzNotC⟩ => ?_⟩
  obtain ⟨p, hzp⟩ := mem_iUnion.mp hzU
  exact hVProp p z ⟨⟨hzp, hzD⟩, hzNotC⟩

end Poincare4D.H1.Handle.I3W
