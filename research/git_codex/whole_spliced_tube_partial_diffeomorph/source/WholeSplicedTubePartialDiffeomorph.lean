import WholeSplicedTubeControl

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace Poincare4D.WholeSplicedTubePartialDiffeomorph
open ManifoldArcRealization LocalSameTubeLevelCalibration

/-- Joint-inverse gluing on ONE actual open source. The injectivity and local
charts here are intermediate data; the whole-tube terminal proves them from
actual smoothness/axis/normal identities, not from inverse certificates. -/
theorem exists_joint_partial_diffeomorph
    {G : ArcParameters → ArcParameters} (hG : ContDiff ℝ ∞ G)
    {S : Set ArcParameters} (hS : IsOpen S) (hInj : InjOn G S)
    (hloc : ∀ x ∈ S,
      ∃ C : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞,
        x ∈ C.source ∧ C.source ⊆ S ∧ ∀ z, C z = G z) :
    ∃ C : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞,
      C.source = S ∧ C.target = G '' S ∧ ∀ z, C z = G z := by
  let e : PartialEquiv ArcParameters ArcParameters := hInj.toPartialEquiv G S
  have htarget : IsOpen (G '' S) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨C, hxC, hCS, heq⟩ := hloc x hx
    have hyC : G x ∈ C.target := by
      rw [← heq x]
      exact C.toPartialEquiv.map_source hxC
    apply Filter.mem_of_superset (C.open_target.mem_nhds hyC)
    intro z hz
    refine ⟨C.symm z, hCS (C.toPartialEquiv.map_target hz), ?_⟩
    rw [← heq]
    exact C.toPartialEquiv.right_inv hz
  have hGm : ContMDiff ArcModel ArcModel ∞ G := by
    dsimp only [ArcModel]
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hG.contMDiff
  have hinv : ContMDiffOn ArcModel ArcModel ∞ e.symm e.target := by
    intro y hy
    change y ∈ G '' S at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨C, hxC, hCS, heq⟩ := hloc x hx
    have hyC : G x ∈ C.target := by
      rw [← heq x]
      exact C.toPartialEquiv.map_source hxC
    have hinveq : ∀ z ∈ C.target, e.symm z = C.symm z := by
      intro z hz
      have hmem : C.symm z ∈ e.source := hCS (C.toPartialEquiv.map_target hz)
      have hright : G (C.symm z) = z := by
        rw [← heq]
        exact C.toPartialEquiv.right_inv hz
      calc
        e.symm z = e.symm (G (C.symm z)) := congrArg e.symm hright.symm
        _ = C.symm z := e.left_inv hmem
    have hgerm : e.symm =ᶠ[𝓝 (G x)] C.symm :=
      Filter.eventually_of_mem (C.open_target.mem_nhds hyC) hinveq
    have hlocalSmooth := C.symm.contMDiffOn.contMDiffAt (C.open_target.mem_nhds hyC)
    exact (hlocalSmooth.congr_of_eventuallyEq hgerm).contMDiffWithinAt
  let C : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞ :=
    { toPartialEquiv := e
      open_source := hS
      open_target := htarget
      contMDiffOn_toFun := hGm.contMDiffOn
      contMDiffOn_invFun := hinv }
  exact ⟨C, rfl, rfl, fun _ => rfl⟩

/-- A single genuine ambient partial diffeomorphism around the WHOLE closed
cylinder is internally constructed from the actual global spliced map.
The source is contained in arbitrary prescribed safe open O, every time in
[0,1] and every closed normal vector of one positive radius lie in it, and
its total forward map is literally G. No global inverse, injectivity,
positive-derivative or local-chart certificate is a final premise. -/
theorem exists_whole_spliced_tube_partial_diffeomorph
    (G : ArcParameters → ArcParameters) (hG : ContDiff ℝ ∞ G)
    (hnormal : ∀ z, (G z).2 = z.2)
    (haxis : ∀ t : ℝ, G (t,0) = (t,0))
    (O : Set ArcParameters) (hO : IsOpen O)
    (haxisO : ∀ t ∈ Icc (0 : ℝ) 1, (t,(0 : Fin 3 → ℝ)) ∈ O) :
    ∃ r : ℝ, 0 < r ∧
      ∃ C : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞,
        C.source ⊆ O ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ v : Fin 3 → ℝ,
          ‖v‖ ≤ r → (t,v) ∈ C.source) ∧
        (∀ z, C z = G z) := by
  obtain ⟨s, hs, hsafe⟩ := exists_safe_positive_open_cylinder hG haxis hO haxisO
  have hpos : ∀ z ∈ openCylinder s,
      0 < fderiv ℝ (fun w => (G w).1) z ((1 : ℝ),0) :=
    fun z hz => (hsafe z hz).2
  have hInj : InjOn G (openCylinder s) :=
    injOn_of_positive_time_derivative hG hnormal s hpos
  obtain ⟨C, hsource, _, heq⟩ := exists_joint_partial_diffeomorph hG
    (openCylinder_isOpen s) hInj
    (fun x hx => exists_local_spliced_coordinates hG hnormal (openCylinder_isOpen s)
      hpos x hx)
  refine ⟨s/2, half_pos hs, C, ?_, ?_, heq⟩
  · rw [hsource]
    exact fun z hz => (hsafe z hz).1
  · intro t ht v hv
    rw [hsource]
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact hv.trans_lt (half_lt_self hs)

end Poincare4D.WholeSplicedTubePartialDiffeomorph
