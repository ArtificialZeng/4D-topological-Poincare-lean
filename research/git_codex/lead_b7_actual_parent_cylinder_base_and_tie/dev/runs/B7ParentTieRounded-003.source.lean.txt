import B7ParentTieObstruction

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function Filter
open scoped ContDiff Manifold
open DifferentialGeometry.Topology unitInterval
namespace Poincare4D.B7ParentTie

open InteriorHalfSpace (E4)
open GlobalSelfPlumbing (Ambient normalRadius)
open BlockSpineConstruction (localCoordinates localRun)
open B7CylinderRim
open B7Thinning B7RetainedScale B7IdentityScale SmoothStageLead
open B7AngularRepair (Rooms)
open B7OuterCollar (CylinderCoords OuterRooms)
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open SSRimCharts (rimChart)
open ThreeStageSmoothAtlas (blockSrc diskChart_diskPoint diskPoint)

variable {Q : LevelTree} {k : RootPort Q}

def localAffine (k : RootPort Q) (q : Ambient) : Ambient :=
  q + (FiniteKinkPorts.center (k,false),0)

theorem localAffine_smooth (k : RootPort Q) : ContDiff ℝ ∞ (localAffine k) :=
  contDiff_id.add contDiff_const

theorem localAffine_source (k : RootPort Q) {q : Ambient} (hq : q ∈ smallCross) :
    localAffine k q ∈ blockSrc (some (k,false)) := by
  change dist (q.1+FiniteKinkPorts.center (k,false)) (FiniteKinkPorts.center (k,false)) < 1/2 ∧
    ‖q.2 + 0‖ < N
  rw [dist_eq_norm,add_sub_cancel_right,add_zero]
  exact ⟨hq.1.trans (by norm_num [N,normalRadius]),hq.2⟩

def localStage (k : RootPort Q) (p : GlobalSelfPlumbing.LocalPatch (RootSign Q k)) : Stage Q 3 :=
  rootIn Q (FiniteKinkPlumbing.localInclusion (RootSign Q) k p)

theorem localStage_carrier (k : RootPort Q) (p : GlobalSelfPlumbing.LocalPatch (RootSign Q k))
    (hp : (localCoordinates (RootSign Q k) p : Ambient) ∈ smallCross) :
    localStage k p = carrierPoint (some (k,false))
      ⟨localAffine k (localCoordinates (RootSign Q k) p),localAffine_source k hp⟩ := by
  have he : diskPoint (RootSign Q) (k,false) p =
      localAffine k (localCoordinates (RootSign Q k) p) := rfl
  have h := diskChart_diskPoint (RootSign Q) (k,false) p (he.symm ▸ localAffine_source k hp)
  exact (congrArg (rootIn Q) h).symm

def roundedFromLocal (k : RootPort Q) (τ : ℝ) : Ambient → E4 :=
  chartChange (rootCarrierChart (some (k,false))) (rimChart (collar Q k) τ 0) ∘
    encode ∘ localAffine k

theorem roundedFromLocal_read (k : RootPort Q) (τ : ℝ)
    (p : GlobalSelfPlumbing.LocalPatch (RootSign Q k))
    (hp : (localCoordinates (RootSign Q k) p : Ambient) ∈ smallCross) :
    roundedFromLocal k τ (localCoordinates (RootSign Q k) p) =
      ((rimChart (collar Q k) τ 0) (localStage k p)).val := by
  let q := localAffine k (localCoordinates (RootSign Q k) p)
  have h := localStage_carrier k p hp
  have he : localStage k p ∈ (rootCarrierChart (some (k,false))).source :=
    h.symm ▸ carrier_chart_source (some (k,false)) ⟨q,localAffine_source k hp⟩
  have hc : ((rootCarrierChart (some (k,false))) (localStage k p)).val = encode q :=
    h.symm ▸ carrier_chart_read (some (k,false)) ⟨q,localAffine_source k hp⟩
  change chartChange (rootCarrierChart (some (k,false))) (rimChart (collar Q k) τ 0) (encode q) = _
  rw [← hc]
  exact chartChange_read he

theorem roundedFromLocal_smoothAt (k : RootPort Q) (τ : ℝ)
    (p : GlobalSelfPlumbing.LocalPatch (RootSign Q k))
    (hp : (localCoordinates (RootSign Q k) p : Ambient) ∈ smallCross)
    (hr : localStage k p ∈ (rimChart (collar Q k) τ 0).source) :
    ContDiffAt ℝ ∞ (roundedFromLocal k τ) (localCoordinates (RootSign Q k) p) := by
  let q := localAffine k (localCoordinates (RootSign Q k) p)
  have h := localStage_carrier k p hp
  have he : localStage k p ∈ (rootCarrierChart (some (k,false))).source :=
    h.symm ▸ carrier_chart_source (some (k,false)) ⟨q,localAffine_source k hp⟩
  have hc : ((rootCarrierChart (some (k,false))) (localStage k p)).val = encode q :=
    h.symm ▸ carrier_chart_read (some (k,false)) ⟨q,localAffine_source k hp⟩
  have hpos : 0 < ((rootCarrierChart (some (k,false))) (localStage k p)).val 0 :=
    hc.symm ▸ encode_pos q
  have H := chartChange_smoothAt (carrier_rim_compat (some (k,false)) k τ 0) he hr hpos
  have H' : ContDiffAt ℝ ∞ (chartChange (rootCarrierChart (some (k,false)))
      (rimChart (collar Q k) τ 0)) (encode q) := hc ▸ H
  have henc : ContDiffAt ℝ ∞ (encode ∘ localAffine k) (localCoordinates (RootSign Q k) p) :=
    encode_contDiff.contDiffAt.comp _ (localAffine_smooth k).contDiffAt
  have hcomp := H'.comp (localCoordinates (RootSign Q k) p : Ambient)
    (f := encode ∘ localAffine k) henc
  exact hcomp

variable {J : Rooms Q} {W : OuterRooms J} {E : Extension Q k}
  {A : Band W k E} {G : GeometricTower Q 3} {τ d c : ℝ} {hc : 0 < c}
  {hc' : c < 1} {t : unitInterval}

def ReadsRoundedHeightOn (τ d scale : ℝ) (g : E4 → CylinderCoords) : Prop :=
  ∀ (b : baseWindow A τ) (s : unitInterval), (b,s) ∈ parameterWindow A τ d scale →
    (g ((rimChart (collar Q k) τ 0) (nativePoint A G τ (b,s))).val).2 = s.val

theorem ActualTie.no_rounded_window_inverse (v : ActualTie A G τ d c hc hc' t) (pin : BlockPin G)
    (hd : d ≤ windowSize A) (scale : ℝ) (hs : 0 < scale) (hs' : scale ≤ 1)
    (hr : nativePoint A G τ (centerBase A τ,constTime scale hs.le hs' t) ∈
      (rimChart (collar Q k) τ 0).source)
    (g : E4 → CylinderCoords) (read : ReadsRoundedHeightOn (A := A) (G := G) τ d scale g) :
    ¬ DifferentiableAt ℝ g
      ((rimChart (collar Q k) τ 0) (nativePoint A G τ (centerBase A τ,constTime scale hs.le hs' t))).val := by
  let s := constTime scale hs.le hs' t
  let p := (localRun (RootSign Q) s (localBase v.base)).2
  have hz := local_tie_persists s (localBase v.base) v.base_rim v.base_tie
  have hlt : s.val*N < N := mul_lt_of_lt_one_left N_pos
    ((mul_lt_of_lt_one_right hs v.time_lt).trans_le hs')
  have hp : (localCoordinates (RootSign Q k) p : Ambient) ∈ smallCross :=
    ⟨hz.1.symm ▸ hlt,hz.2.symm ▸ hlt⟩
  have he : nativePoint A G τ (centerBase A τ,s) = localStage k p :=
    congrArg (rootIn Q) (local_flow G pin _ s (localBase v.base) v.base_eq)
  have H := roundedFromLocal_smoothAt k τ p hp (he ▸ hr)
  have hH := roundedFromLocal_read k τ p hp
  rw [← he] at hH
  intro hg
  apply v.no_window_inverse pin hd scale hs hs' (g ∘ roundedFromLocal k τ) ?_
  · exact (hH.symm ▸ hg).comp _ (H.differentiableAt (by simp))
  · intro b s' hb p' hp' he'
    change (g (roundedFromLocal k τ (localCoordinates (RootSign Q k) p'))).2 = s'.val
    rw [roundedFromLocal_read k τ p' hp',← show nativePoint A G τ (b,s') = localStage k p'
      from congrArg (rootIn Q) he']
    exact read b s' hb

theorem ActualTie.no_rounded_source_or_image_inverse (v : ActualTie A G τ d c hc hc' t)
    (pin : BlockPin G) (hd : d ≤ windowSize A) (g₀ g₁ : E4 → CylinderCoords)
    (r₀ : ReadsRoundedHeightOn (A := A) (G := G) τ d 1 g₀)
    (r₁ : ReadsRoundedHeightOn (A := A) (G := G) τ d c g₁) :
    (¬ DifferentiableAt ℝ g₀ ((rimChart (collar Q k) τ 0)
      (nativePoint A G τ (centerBase A τ,t))).val) ∧
    (¬ DifferentiableAt ℝ g₁ ((rimChart (collar Q k) τ 0)
      (nativePoint A G τ (centerBase A τ,constTime c hc.le hc'.le t))).val) := by
  have he : constTime 1 zero_le_one le_rfl t = t := Subtype.ext (one_mul _)
  have hr : nativePoint A G τ (centerBase A τ,constTime 1 zero_le_one le_rfl t) ∈
      (rimChart (collar Q k) τ 0).source := by rw [he]; exact v.source_mem
  refine ⟨?_,v.no_rounded_window_inverse pin hd c hc hc'.le v.image_mem g₁ r₁⟩
  have h := v.no_rounded_window_inverse pin hd 1 zero_lt_one le_rfl hr g₀ r₀
  rwa [he] at h

end Poincare4D.B7ParentTie
