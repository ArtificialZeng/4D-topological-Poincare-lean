import B7SpliceRankRead

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace Poincare4D.B7SpliceRank

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage SmoothStage)
open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4)
open GlobalPlumbingInteriorAtlas (ambientEquiv)
open ThreeStageSmoothAtlas (logMap expMap_zero contDiffOn_logMap)
open SmoothStageLead SSRimCharts
open SSLeafCrossing (crossingPatch)
open B7SectorSplice (Scale Fits domain formula)

variable {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
  {s' : SeamIndex S n} {s : SeamIndex Q m}
variable {P : Scale} {r η : ℝ}

theorem outer_contMDiffOn (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) (τ θ : ℝ)
    (A' : SmoothStage S n) (A : SmoothStage Q m)
    (hSource : rimChart C' τ θ ∈ A'.charts.atlas) (hHost : (crossingPatch C τ).half ∈ A.charts.atlas) :
    letI := A'.charts
    letI := A.charts
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (formula C' C P r η) (outer C' η τ θ) := by
  let := A'.charts
  let := A.charts
  let _ : IsManifold (𝓡∂ 4) ∞ (Stage S n) := A'.manifold
  let _ : IsManifold (𝓡∂ 4) ∞ (Stage Q m) := A.manifold
  let e := rimChart C' τ θ
  let f := (crossingPatch C τ).half
  have he : e ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (Stage S n) := IsManifold.subset_maximalAtlas hSource
  have hf : f ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (Stage Q m) := IsManifold.subset_maximalAtlas hHost
  have hs : outer C' η τ θ ⊆ e.source := fun _ hx => hx.1.2
  have ht : MapsTo (formula C' C P r η) (outer C' η τ θ) f.source :=
    fun _ hx => (host_read C' C F τ θ hx.1).1
  apply (contMDiffOn_iff_of_mem_maximalAtlas' he hf hs ht).mpr
  have hcont : ContDiffOn ℝ ∞ (hostOut P r) ((e.extend (𝓡∂ 4)) '' outer C' η τ θ) := by
    rintro _ ⟨x,hx,rfl⟩
    apply (hostOut_contDiffAt P r (rounded_mem_half (e x)) ?_).contDiffWithinAt
    intro h
    exact hx.2 (by change SSLeafPow.pow32 (B7RimGerm.normal (e x).val) = 0; simp [h,SSLeafPow.pow32])
  apply hcont.congr
  rintro _ ⟨x,hx,rfl⟩
  have hleft : (e.extend (𝓡∂ 4)).symm (e.extend (𝓡∂ 4) x) = x :=
    (e.extend (𝓡∂ 4)).left_inv (by simpa using hx.1.2)
  change (f (formula C' C P r η ((e.extend (𝓡∂ 4)).symm (e.extend (𝓡∂ 4) x)))).val =
    hostOut P r (e x).val
  rw [hleft]
  exact (host_read C' C F τ θ hx.1).2

private def decode (z : E4) : Ambient := ambientEquiv.symm (logMap z)

private theorem decode_hostOut (P : Scale) (r : ℝ) (w : E4) :
    decode (hostOut P r w) = polarLift P r w := by
  rw [decode,hostOut,AmbientPatch.logMap_expMap,ContinuousLinearEquiv.symm_apply_apply]

private theorem decode_contDiffAt {z : E4} (hz : 0 < z 0) : ContDiffAt ℝ ∞ decode z := by
  have hlog : ContDiffAt ℝ ∞ logMap z := contDiffOn_logMap.contDiffAt
    ((isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous)).mem_nhds hz)
  exact ambientEquiv.symm.contDiff.contDiffAt.comp z (f := logMap) hlog

/-- The admitted charts read a local smooth left inverse of the full
four-dimensional map, with no restriction to interior source points. -/
theorem outer_smooth_left_inverse (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) (τ θ : ℝ)
    (A' : SmoothStage S n) (A : SmoothStage Q m)
    (hHost : (crossingPatch C τ).half ∈ A.charts.atlas)
    {x : Stage S n} (hx : x ∈ outer C' η τ θ) :
    letI := A'.charts
    letI := A.charts
    ∃ L : Stage Q m → E4,
      ContMDiffAt (𝓡∂ 4) (𝓘(ℝ, E4)) ∞ L (formula C' C P r η x) ∧
        (rimChart C' τ θ).extend (𝓡∂ 4) =ᶠ[𝓝 x] L ∘ formula C' C P r η := by
  let := A'.charts
  let := A.charts
  let _ : IsManifold (𝓡∂ 4) ∞ (Stage S n) := A'.manifold
  let _ : IsManifold (𝓡∂ 4) ∞ (Stage Q m) := A.manifold
  let e := rimChart C' τ θ
  let f := (crossingPatch C τ).half
  let M := formula C' C P r η
  let w := (e x).val
  let u := rawNormal C' τ θ x
  let q := polarLift P r w
  have hu : u ∈ SSLeafPow.sector := SSLeafPow.pow32_mem (rounded_mem_half (e x))
  obtain ⟨inv,hinv,hinvEq⟩ := exists_smooth_inverse P hu hx.2
  have hV := hinvEq.eq_of_nhds
  have hr := polarLift_radius_pos C' C F τ θ hx.1
  have harg := patch_angle C' τ θ hx.1
  have hslit : q.2 * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane := by
    change polar (r + (wNormal P w).re) (w 3) * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane
    rw [polar_rotate]
    exact polar_mem_slitPlane hr harg
  have hrad : B7RimGerm.radialDepth r q = B7SectorSplice.normal P u := polarLift_normal P r hr
  have hh : ContDiffAt ℝ ∞ (readBack inv r θ) q := by
    apply readBack_contDiffAt inv r θ hslit
    · rwa [hrad]
    · rw [hrad,hV]; exact hu
    · rw [hrad,hV]; exact hx.2
  have hfx := host_read C' C F τ θ hx.1
  have hread : f.extend (𝓡∂ 4) (M x) = hostOut P r w := hfx.2
  have hzpos : 0 < (f.extend (𝓡∂ 4) (M x)) 0 := by
    rw [hread,hostOut,expMap_zero]
    exact Real.exp_pos _
  have hdecode : decode (f.extend (𝓡∂ 4) (M x)) = q := by
    rw [hread,decode_hostOut]
  let g := readBack inv r θ ∘ decode
  let L : Stage Q m → E4 := g ∘ f.extend (𝓡∂ 4)
  have hg : ContDiffAt ℝ ∞ g (f.extend (𝓡∂ 4) (M x)) := by
    apply ContDiffAt.comp _ _ (decode_contDiffAt hzpos)
    rwa [hdecode]
  have hfExt : ContMDiffAt (𝓡∂ 4) (𝓘(ℝ, E4)) ∞ (f.extend (𝓡∂ 4)) (M x) :=
    f.contMDiffAt_extend (IsManifold.subset_maximalAtlas hHost) hfx.1
  have hL : ContMDiffAt (𝓡∂ 4) (𝓘(ℝ, E4)) ∞ L (M x) :=
    hg.contMDiffAt.comp (M x) hfExt
  have hraw : ContinuousAt (rawNormal C' τ θ) x :=
    ((continuousOn_rawNormal C' τ θ) x hx.1.2).continuousAt (e.open_source.mem_nhds hx.1.2)
  have he : (e.extend (𝓡∂ 4) : Stage S n → E4) =ᶠ[𝓝 x] L ∘ M := by
    filter_upwards [(patch_open C' η τ θ).mem_nhds hx.1, hraw.eventually hinvEq] with y hy hv
    have hout : f.extend (𝓡∂ 4) (M y) = hostOut P r (e y).val :=
      (host_read C' C F τ θ hy).2
    change (e y).val = readBack inv r θ (decode (f.extend (𝓡∂ 4) (M y)))
    rw [hout,decode_hostOut]
    exact (readBack_polarLift P r θ (polarLift_radius_pos C' C F τ θ hy)
      (patch_angle C' τ θ hy) (rounded_mem_half (e y)) hv).symm
  exact ⟨L,hL,he⟩

theorem outer_mfderiv_injective (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) (τ θ : ℝ)
    (A' : SmoothStage S n) (A : SmoothStage Q m)
    (hSource : rimChart C' τ θ ∈ A'.charts.atlas) (hHost : (crossingPatch C τ).half ∈ A.charts.atlas)
    {x : Stage S n} (hx : x ∈ outer C' η τ θ) :
    letI := A'.charts
    letI := A.charts
    Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (formula C' C P r η) x) := by
  let := A'.charts
  let := A.charts
  let _ : IsManifold (𝓡∂ 4) ∞ (Stage S n) := A'.manifold
  let _ : IsManifold (𝓡∂ 4) ∞ (Stage Q m) := A.manifold
  let M := formula C' C P r η
  obtain ⟨L,hL,he⟩ := outer_smooth_left_inverse C' C F τ θ A' A hHost hx
  have hM : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) M x :=
    ((outer_contMDiffOn C' C F τ θ A' A hSource hHost).contMDiffAt
      ((outer_open C' η τ θ).mem_nhds hx)).mdifferentiableAt (by simp)
  have hL' := hL.mdifferentiableAt (by simp)
  have hcomp := ((hL'.hasMFDerivAt.comp x hM.hasMFDerivAt).congr_of_eventuallyEq he).mfderiv
  have hE : rimChart C' τ θ ∈ IsManifold.maximalAtlas (𝓡∂ 4) 1 (Stage S n) :=
    IsManifold.subset_maximalAtlas hSource
  have hE' := (isInvertible_mfderiv_extend hE hx.1.2).injective
  intro a b hab
  apply hE'
  rw [hcomp]
  exact congrArg (mfderiv (𝓡∂ 4) (𝓘(ℝ, E4)) L (M x)) hab

theorem point_on_patch (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) (τ θ : ℝ)
    (A' : SmoothStage S n) (A : SmoothStage Q m)
    (hSource : rimChart C' τ θ ∈ A'.charts.atlas) (hHost : (crossingPatch C τ).half ∈ A.charts.atlas)
    {x : Stage S n} (hx : x ∈ patch C' η τ θ) :
    letI := A'.charts
    letI := A.charts
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (formula C' C P r η) x ∧
      Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (formula C' C P r η) x) := by
  let := A'.charts
  let := A.charts
  by_cases hzero : rawNormal C' τ θ x = 0
  · have hi : x ∈ inner C' P η τ θ := ⟨hx,by simpa [hzero] using P.a_pos⟩
    have hU : inner C' P η τ θ ∈ 𝓝 x := (inner_open C' P η τ θ).mem_nhds hi
    have horig := (inner_read C' C F τ θ hi).1
    have he : formula C' C P r η =ᶠ[𝓝 x] B7RimGerm.localFormula C' C τ θ r P.c := by
      filter_upwards [hU] with y hy
      exact (inner_read C' C F τ θ hy).2
    constructor
    · exact ((B7RimGerm.localFormula_contMDiffOn C' C τ θ r P.c A' A hSource hHost).contMDiffAt
        ((B7RimGerm.sourceDomain_open C' C τ θ r P.c).mem_nhds horig)).congr_of_eventuallyEq he
    · rw [he.mfderiv_eq]
      exact B7RimGerm.localFormula_mfderiv_injective C' C τ θ r P.c P.c_pos.ne' A' A hSource hHost ⟨x,horig⟩
  · have ho : x ∈ outer C' η τ θ := ⟨hx,hzero⟩
    exact ⟨(outer_contMDiffOn C' C F τ θ A' A hSource hHost).contMDiffAt
      ((outer_open C' η τ θ).mem_nhds ho),outer_mfderiv_injective C' C F τ θ A' A hSource hHost ho⟩

theorem rankTarget_holds : rankTarget := by
  intro S Q n m B' B s' s P r η C' C F A' A hSource hHost
  let := A'.charts
  let := A.charts
  have h (x : Stage S n) (hx : x ∈ domain C' η) :=
    patch_covers C' C F hx
  constructor
  · intro x hx
    obtain ⟨τ,θ,hh⟩ := h x hx
    exact (point_on_patch C' C F τ θ A' A (hSource τ θ) (hHost τ) hh).1.contMDiffWithinAt
  · intro x hx
    obtain ⟨τ,θ,hh⟩ := h x hx
    exact (point_on_patch C' C F τ θ A' A (hSource τ θ) (hHost τ) hh).2

theorem originalRankTarget_holds : originalRankTarget := by
  intro h41 Q G pin p P η
  dsimp only
  intro F A' A hSource hHost
  exact rankTarget_holds _ _ F A' A hSource hHost

end Poincare4D.B7SpliceRank
