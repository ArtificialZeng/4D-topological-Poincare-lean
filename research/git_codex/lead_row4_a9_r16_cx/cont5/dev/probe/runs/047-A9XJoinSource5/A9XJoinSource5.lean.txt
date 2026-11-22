import A9XJoinStageRank5
import A9XJoinTrack5
import A9XJoinDisjoint5
import A9XPolarSource4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open DifferentialGeometry.Topology (loopCircle)

def ordinarySourceOffset (j : Bool) : ℝ := if j then Real.pi else 0

def ordinarySourceSlope (j : Bool) : ℝ := if j then 2*Real.pi else -(2*Real.pi)

theorem ordinarySourceSlope_ne_zero (j : Bool) : ordinarySourceSlope j ≠ 0 := by
  cases j <;> simp [ordinarySourceSlope,Real.pi_ne_zero]

theorem ordinarySourcePoint_polar {Q : LevelTree} (a : PortIndex Q 1) (j : Bool)
    (u : unitInterval) (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2)) :
    bendSourcePoint (ordinaryJoinMark a j s) u =
      polarCoreSource (FiniteKinkPorts.outerRadius (childCount Q 1 a))
        (ordinarySourceOffset j) (ordinarySourceSlope j) (u.val,s.val) := by
  unfold bendSourcePoint polarCoreSource
  change u.val⁻¹ • ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm
    (ordinaryJoinPhase j s.val)).val = _
  rw [ordinaryJoinPhase_eq,FiniteOuterCoordinates.circleCoordinate_symm_coe,
    AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
  rw [smul_smul]
  have h : FiniteKinkPorts.outerRadius (childCount Q 1 a) / u.val =
      u.val⁻¹ * FiniteKinkPorts.outerRadius (childCount Q 1 a) := div_eq_inv_mul _ _
  rw [h]
  have he : 2*Real.pi / 1 * (if j then (1/2:ℝ)+s.val else -s.val) =
      ordinarySourceOffset j + ordinarySourceSlope j * s.val := by
    cases j <;> simp [ordinarySourceOffset,ordinarySourceSlope] <;> ring
  simpa only [div_one] using congrArg (fun x : ℝ => (u.val⁻¹ *
    FiniteKinkPorts.outerRadius (childCount Q 1 a)) • (Circle.exp x : ℂ)) he

theorem joinedCore_ordinary_read {Q : LevelTree} (a : PortIndex Q 1) (j : Bool)
    (u : unitInterval) (hu₀ : 0 < u.val) (hu₁ : u.val < 1)
    (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2)) :
    (joinedCore a (bendSourcePoint (ordinaryJoinMark a j s) u)).val =
      portBlockRead a j (ordinaryTerminalRaw (ordinaryPort a j) (Q.sign 1 a.1 a.2))
        (u.val,s.val) := by
  let q : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a)) :=
    ⟨bendSourcePoint (ordinaryJoinMark a j s) u,bendSourcePoint_mem_exterior _ _ hu₀⟩
  change (joinTrack a (1,q.val)).val = _
  rw [joinTrack_cylinder a 1 q,bendSourcePoint_coordinates _ _ hu₀,joinCylinderTrack_on_ordinary a j,
    ordinaryTerminalStage_read a j u hu₁ s]

theorem regular_of_plane_source_read {Q : LevelTree} (S : SmoothStage Q 2)
    (f : Plane → Stage Q 2) (Φ : ℝ × ℝ → Plane) (G : ℝ × ℝ → Stage Q 2) (p : ℝ × ℝ)
    (hΦ : ContDiffAt ℝ ∞ Φ p) (hD : Function.Bijective (fderiv ℝ Φ p))
    (hread : f ∘ Φ =ᶠ[𝓝 p] G)
    (hG : letI := S.charts
      ContMDiffAt 𝓘(ℝ,ℝ × ℝ) (𝓡∂ 4) ∞ G p ∧
      Function.Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) (𝓡∂ 4) G p)) :
    letI := S.charts
    ContMDiffAt 𝓘(ℝ,Plane) (𝓡∂ 4) ∞ f (Φ p) ∧
      Function.Injective (mfderiv 𝓘(ℝ,Plane) (𝓡∂ 4) f (Φ p)) := by
  letI := S.charts
  letI := S.manifold
  let L := (LinearEquiv.ofBijective (fderiv ℝ Φ p).toLinearMap hD).toContinuousLinearEquiv
  have hd : HasFDerivAt Φ (L : (ℝ × ℝ) →L[ℝ] Plane) p :=
    (hΦ.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hΦ.toOpenPartialHomeomorph Φ hd hn
  have ht : Φ p ∈ e.target := hΦ.image_mem_toOpenPartialHomeomorph_target hd hn
  have hpt : e.symm (Φ p) = p := hΦ.localInverse_apply_image hd hn
  have heInv : ContDiffAt ℝ ∞ e.symm (Φ p) := hΦ.to_localInverse hd hn
  have heD : HasFDerivAt e.symm (L.symm : Plane →L[ℝ] (ℝ × ℝ)) (Φ p) :=
    ((hΦ.hasStrictFDerivAt' hd hn).to_localInverse).hasFDerivAt
  have hE : f =ᶠ[𝓝 (Φ p)] G ∘ e.symm := by
    have hnear : ∀ᶠ z in 𝓝 (Φ p), e.symm z ∈ {x | (f ∘ Φ) x = G x} := by
      apply heInv.continuousAt.preimage_mem_nhds
      rwa [hpt]
    filter_upwards [hnear,e.open_target.mem_nhds ht] with z hz htz
    have hr := e.right_inv htz
    change Φ (e.symm z) = z at hr
    change f (Φ (e.symm z)) = G (e.symm z) at hz
    exact (congrArg f hr.symm).trans hz
  have hm : ContMDiffAt 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ × ℝ) ∞ e.symm (Φ p) :=
    contMDiffAt_iff_contDiffAt.mpr heInv
  have hG' : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) (𝓡∂ 4) ∞ G (e.symm (Φ p)) := hpt.symm ▸ hG.1
  refine ⟨(hG'.comp (Φ p) hm).congr_of_eventuallyEq hE,?_⟩
  rw [hE.mfderiv_eq,
    mfderiv_comp (Φ p) (hG'.mdifferentiableAt (by simp)) (hm.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,heD.fderiv]
  exact (tangentSpaceCast (𝓡∂ 4) ((G ∘ e.symm) (Φ p)) (f (Φ p))).injective.comp
    ((show Function.Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) (𝓡∂ 4) G (e.symm (Φ p))) from
      hpt.symm ▸ hG.2).comp L.symm.injective)

/-- Rank two in the original source plane for every strict cylinder time,
including across both cutoffs of the ordinary join taper. -/
theorem joinedCore_regular_at_ordinary {Q : LevelTree} (S : SmoothStage Q 2)
    (a : PortIndex Q 1) (j : Bool) (u : unitInterval) (hu₀ : 0 < u.val) (hu₁ : u.val < 1)
    (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2))
    (hs : |s.val| < joinBandWidth (Q.sign 1 a.1 a.2)) :
    letI := S.charts
    let f := fun z : Plane => (joinedCore a z).val
    let z := bendSourcePoint (ordinaryJoinMark a j s) u
    ContMDiffAt 𝓘(ℝ,Plane) (𝓡∂ 4) ∞ f z ∧
      Function.Injective (mfderiv 𝓘(ℝ,Plane) (𝓡∂ 4) f z) := by
  letI := S.charts
  let r := FiniteKinkPorts.outerRadius (childCount Q 1 a)
  let f := fun z : Plane => (joinedCore a z).val
  let Φ := polarCoreSource r (ordinarySourceOffset j) (ordinarySourceSlope j)
  let G := portBlockRead a j (ordinaryTerminalRaw (ordinaryPort a j) (Q.sign 1 a.1 a.2))
  have he : bendSourcePoint (ordinaryJoinMark a j s) u = Φ (u.val,s.val) :=
    ordinarySourcePoint_polar a j u s
  change ContMDiffAt 𝓘(ℝ,Plane) (𝓡∂ 4) ∞ f (bendSourcePoint (ordinaryJoinMark a j s) u) ∧ _
  rw [he]
  obtain ⟨hΦ,hD⟩ := polarCoreSource_regular r _ _ (FiniteKinkPorts.outerRadius_pos _)
    (ordinarySourceSlope_ne_zero j) (u.val,s.val) hu₀
  apply regular_of_plane_source_read S f Φ G (u.val,s.val) hΦ hD
  · have hband : (u.val,s.val) ∈ Ioo (0 : ℝ) 1 ×ˢ ordinaryOpenBand (Q.sign 1 a.1 a.2) :=
      ⟨⟨hu₀,hu₁⟩,abs_lt.mp hs⟩
    apply Filter.eventuallyEq_of_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hband)
    rintro ⟨t,x⟩ h
    let t' : unitInterval := ⟨t,h.1.1.le,h.1.2.le⟩
    let x' : OrdinaryJoinParameter (Q.sign 1 a.1 a.2) := ⟨x,h.2.1.le,h.2.2.le⟩
    change (joinedCore a (Φ (t'.val,x'.val))).val = G (t'.val,x'.val)
    have he' : bendSourcePoint (ordinaryJoinMark a j x') t' = Φ (t'.val,x'.val) :=
      ordinarySourcePoint_polar a j t' x'
    rw [← he']
    exact joinedCore_ordinary_read a j t' h.1.1 h.1.2 x'
  · exact ordinaryTerminalStage_regular S a j u hu₀ hu₁ s

end Poincare4D.A9X
