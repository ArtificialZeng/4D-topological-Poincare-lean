import NativeWhitneyLowerTwistIsolationTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyLowerTwistIsolation
open WholeWhitneyCollar (Plane lens diam lensDiam)
open ActualCollarImmersionBridge (planeCoordinates isCompact_lens)
open ActualNativeWhitneyLowerTwistChart
  (lowerTwistCenter lowerTwistBox lowerTwistBaseline)

private theorem closed_lower_lens_side {r t s : ℝ} (hr : r ≤ 1/8)
    (ht : t ∈ closedBall (1/2 : ℝ) r) (hs : s ∈ closedBall (0 : ℝ) r) :
    lowerTwistOriginalSource (t,s) ∈ planeCoordinates ⁻¹' lens ↔ 0 ≤ s := by
  change planeCoordinates (planeCoordinates.symm (t,s)) ∈ lens ↔ 0 ≤ s
  rw [planeCoordinates.apply_symm_apply]
  have hTime : |t - 1/2| ≤ r := by simpa only [mem_closedBall,Real.dist_eq] using ht
  have hInward : |s| ≤ r := by simpa only [mem_closedBall,Real.dist_eq,sub_zero] using hs
  rw [abs_le] at hTime hInward
  have hLeft : (3/8 : ℝ) ≤ t := by linarith [hTime.1]
  have hRight : (3/8 : ℝ) ≤ 1-t := by linarith [hTime.2]
  have hHeight : s ≤ t * (1-t) :=
    hInward.2.trans ((show r ≤ (3/8 : ℝ) * (3/8) by linarith).trans
      (mul_le_mul hLeft hRight (by norm_num) (by linarith)))
  change (t ∈ Icc (0 : ℝ) 1 ∧ s ∈ Icc 0 (t * (1-t))) ↔ 0 ≤ s
  exact ⟨fun h => h.2.1,fun h => ⟨⟨by linarith,by linarith⟩,h,hHeight⟩⟩

theorem nativeWhitneyLowerTwistIsolationTarget_holds : nativeWhitneyLowerTwistIsolationTarget := by
  intro X _ _ _ _ β ε Ψ tubeTarget forbidden hβ hClean hε hSource hTube hOpenTube hForbidden hRead
  let z₀ := planeCoordinates.symm (diam (1/2))
  have hzRoom : z₀ ∈ lowerTwistDiskRoom ε :=
    ⟨(1/2,0),⟨mem_ball_self hε,mem_ball_self hε⟩,rfl⟩
  have hzFrontier : z₀ ∈ planeCoordinates ⁻¹' frontier lens := by
    change planeCoordinates (planeCoordinates.symm (diam (1/2))) ∈ frontier lens
    rw [planeCoordinates.apply_symm_apply]
    let t : unitInterval := ⟨1/2,by norm_num⟩
    exact (CollarFillingInsertion.lens_frontier_iff (lensDiam t)).mpr (Or.inl rfl)
  have hRoomEq : lowerTwistDiskRoom ε =
      planeCoordinates ⁻¹' (ball (1/2 : ℝ) ε ×ˢ ball (0 : ℝ) ε) := by
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      change planeCoordinates (planeCoordinates.symm q) ∈ ball (1/2 : ℝ) ε ×ˢ ball (0 : ℝ) ε
      rw [planeCoordinates.apply_symm_apply]
      exact hq
    · intro hz
      exact ⟨planeCoordinates z,hz,planeCoordinates.symm_apply_apply z⟩
  have hRoomOpen : IsOpen (lowerTwistDiskRoom ε) := by
    rw [hRoomEq]
    exact (isOpen_ball.prod isOpen_ball).preimage planeCoordinates.continuous
  have hDiskCompact : IsCompact (planeCoordinates ⁻¹' lens) := by
    have hEq : planeCoordinates ⁻¹' lens = planeCoordinates.symm '' lens := by
      ext z
      constructor
      · intro hz
        exact ⟨planeCoordinates z,hz,planeCoordinates.symm_apply_apply z⟩
      · rintro ⟨q,hq,rfl⟩
        change planeCoordinates (planeCoordinates.symm q) ∈ lens
        rw [planeCoordinates.apply_symm_apply]
        exact hq
    rw [hEq]
    exact isCompact_lens.image planeCoordinates.symm.continuous
  let exterior := β '' ((planeCoordinates ⁻¹' lens) \ lowerTwistDiskRoom ε)
  have hExteriorClosed : IsClosed exterior :=
    ((hDiskCompact.inter_right hRoomOpen.isClosed_compl).image hβ).isClosed
  have hzExterior : β z₀ ∉ exterior := by
    rintro ⟨y,hy,he⟩
    exact hy.2 ((hClean z₀ hzFrontier y hy.1 he.symm) ▸ hzRoom)
  have hCenter : lowerTwistCenter ∈ Ψ.source := by
    rw [hSource]
    exact ⟨⟨mem_ball_self hε,mem_ball_self hε⟩,mem_ball_self hε,mem_ball_self hε⟩
  have hCenterRead : Ψ lowerTwistCenter = β z₀ :=
    (hRead (1/2) (mem_ball_self hε) 0 (mem_ball_self hε)).1
  let V := exteriorᶜ ∩ tubeTarget
  have hVOpen : IsOpen V := hExteriorClosed.isOpen_compl.inter hOpenTube
  have hzV : β z₀ ∈ V := ⟨hzExterior,hTube (hCenterRead ▸ Ψ.map_source hCenter)⟩
  have hVTube : V ⊆ tubeTarget := fun _ h => h.2
  have hVExterior : Disjoint V exterior := disjoint_compl_left.mono_left (fun _ h => h.1)
  have hVForbidden : Disjoint V forbidden := hForbidden.mono_left hVTube
  have hContAt := Ψ.contMDiffOn.continuousOn.continuousAt (Ψ.open_source.mem_nhds hCenter)
  have hNear : Ψ ⁻¹' V ∈ 𝓝 lowerTwistCenter :=
    hContAt.preimage_mem_nhds (hVOpen.mem_nhds (hCenterRead.symm ▸ hzV))
  obtain ⟨a,ha,hNearBox⟩ := Metric.mem_nhds_iff.mp hNear
  let r := min (ε/2) (min (a/2) (1/8))
  have hr : 0 < r := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hra : r < a := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hrEight : r ≤ 1/8 := (min_le_right _ _).trans (min_le_right _ _)
  have hSub : lowerTwistClosedBox r ⊆ Ψ.source := by
    intro q hq
    rw [hSource]
    exact ⟨⟨hq.1.1.trans_lt hrε,hq.1.2.trans_lt hrε⟩,
      hq.2.1.trans_lt hrε,hq.2.2.trans_lt hrε⟩
  have hCompact : IsCompact (Ψ '' lowerTwistClosedBox r) :=
    (((isCompact_closedBall (1/2 : ℝ) r).prod (isCompact_closedBall (0 : ℝ) r)).prod
      ((isCompact_closedBall (0 : ℝ) r).prod (isCompact_closedBall (0 : ℝ) r))).image_of_continuousOn
        (Ψ.contMDiffOn.continuousOn.mono hSub)
  have hImage : Ψ '' lowerTwistClosedBox r ⊆ V := by
    rintro _ ⟨q,hq,rfl⟩
    apply hNearBox
    change dist q lowerTwistCenter < a
    apply lt_of_le_of_lt _ hra
    change max (max (dist q.1.1 (1/2)) (dist q.1.2 0))
      (max (dist q.2.1 0) (dist q.2.2 0)) ≤ r
    exact max_le (max_le hq.1.1 hq.1.2) (max_le hq.2.1 hq.2.2)
  refine ⟨r,V,hr,hrε,hrEight,hVOpen,hzV,hVTube,hVExterior,hVForbidden,hSub,hCompact,hImage,?_,?_⟩
  · intro t ht s hs
    exact ⟨closed_lower_lens_side hrEight ht hs,hRead t (ht.trans_lt hrε) s (hs.trans_lt hrε)⟩
  · intro q hq
    constructor
    · rintro ⟨z,hz,he⟩
      have hzRoom' : z ∈ lowerTwistDiskRoom ε := by
        by_contra hzOut
        exact (hImage ⟨q,hq,rfl⟩).1 ⟨z,⟨hz,hzOut⟩,he⟩
      obtain ⟨⟨t,s⟩,hts,rfl⟩ := hzRoom'
      have hqInv := (hRead t hts.1 s hts.2).2
      rw [he] at hqInv
      have hqEq : q = lowerTwistBaseline t s := (Ψ.left_inv (hSub hq)).symm.trans hqInv
      have hSide : (t,s) ∈ lens := by
        change planeCoordinates (planeCoordinates.symm (t,s)) ∈ lens at hz
        rwa [planeCoordinates.apply_symm_apply] at hz
      rw [hqEq]
      exact ⟨rfl,rfl,hSide.2.1⟩
    · rintro ⟨hv,hw,hs⟩
      have hqBase : q = lowerTwistBaseline q.1.1 q.2.1 :=
        Prod.ext (Prod.ext rfl hv) (Prod.ext rfl hw)
      refine ⟨lowerTwistOriginalSource (q.1.1,q.2.1),
        (closed_lower_lens_side hrEight hq.1.1 hq.2.1).mpr hs,?_⟩
      exact ((hRead q.1.1 (hq.1.1.trans_lt hrε) q.2.1 (hq.2.1.trans_lt hrε)).1.symm).trans
        (congrArg Ψ hqBase.symm)

theorem nativeWhitneyOriginalLowerTwistIsolationTarget_holds :
    nativeWhitneyOriginalLowerTwistIsolationTarget := by
  intro hChart X _ _ _ _ S Γ e β H H₀ H₁ P K η δ Φ W A ρ l u ν forbidden
    hη hηSmall hδ hl hu hβ hK hEq hPatch γ hEdge hJet hMiddle hClean hForbidden U F
  obtain ⟨ε,Ψ,hε,hSource,hTube,hCenter,hChartRead,hSheet,hBaseline,hDerivative⟩ :=
    hChart X S Γ e β H H₀ H₁ P K η δ Φ W A ρ l u ν
      hη hηSmall hδ hl hu hβ hK hEq hPatch hEdge hJet hMiddle
  refine ⟨ε,Ψ,hε,hSource,hTube,hCenter,hChartRead,hSheet,hBaseline,hDerivative,?_⟩
  apply nativeWhitneyLowerTwistIsolationTarget_holds X β ε Ψ Φ.target forbidden
    hβ.continuous hClean hε hSource hTube Φ.open_target hForbidden
  intro t ht s hs
  have h := hBaseline t ht s hs
  exact ⟨h.2.2.1.trans h.2.2.2.1, (congrArg Ψ.symm h.2.2.2.1).symm.trans h.2.2.2.2⟩

end Poincare4D.ActualNativeWhitneyLowerTwistIsolation
#print axioms Poincare4D.ActualNativeWhitneyLowerTwistIsolation.nativeWhitneyLowerTwistIsolationTarget_holds
#print axioms Poincare4D.ActualNativeWhitneyLowerTwistIsolation.nativeWhitneyOriginalLowerTwistIsolationTarget_holds
