import PairedCapTarget
import CompactLocalTarget
import TwoLiftWhitneyLoopCore
import TwoLiftOpposingAvoidance
import TwoLiftOpposingNativeCore
import TwoLiftNativeRadialCore
import TwoLiftCentralHit
import TwoLiftCapSigns

/-! # CL-ACTUAL-C3-PAIRED-CAP-LEDGER: the compact/local core, with the producer fields retained

This adapts root's `CompactLocalCore.lean` (`5478f334b`) in this scope; root's file is not modified.
- There is ONE global compact source `Y` for the incidence ledger, and a separate local map `g` for the retained
  tangent. The compact `Sum` is not given a manifold structure.
- The collar radius is chosen AFTER the opposing map. Then ONE call to `actualTwoLiftCompressionTarget_holds` fixes
  `d, ε, a, b, θ, ell` and the sphere `S`.
- From that SAME call this core also RETAINS fields that root's core discards: the cap-disk rank, the full collar
  agreement and both `jointCap` formulas.
- From the SAME data, root's `actual_cap_pair_paths_null` gives `CapPairPathsNull`, as in root's
  `TwoLiftOpposingWhitneyMain`.
- Root's generic `capIncidenceHomeomorph`, applied to THIS `S`, gives the paired cap incidences. Its reflection law
  comes from the retained `SignedPair`.
- No sphere is rebuilt, and no existential witnesses from different producer calls are identified. -/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualC3PairedCapLedger
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage
open ActualIncomingNativeCutNextSpec ActualPhaseLiftCompression
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- The retained `SignedPair` gives the reflection law on BOTH caps. -/
theorem reflect_law_of_signed_pairs {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {ε : ℝ} (S : CellBoundary 3 → X) (hpair : ∀ q, q∈lowerCore ε → SignedPair S q) :
    ∀ q, q∈lowerCore ε ∪ upperCore ε → S (capReflect q)=S q := by
  intro q hq
  rcases hq with hq | hq
  · obtain ⟨_,_,_,_,_,_,he,-⟩ := hpair q hq
    exact he
  · have hq' : capReflect q∈lowerCore ε :=
      (reflect_lower_iff ε (capReflect q)).mpr (by rw [reflect_involutive q]; exact hq)
    obtain ⟨_,_,_,_,_,_,he,-⟩ := hpair _ hq'
    rw [reflect_involutive q] at he
    exact he.symm

/-- **The core, with the producer fields retained.** -/
theorem compactLocalPairedCap (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1) :
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (u β : Circle) (δ ρ : ℝ),
      0<δ → δ<Real.pi/4 → 0<ρ →
      ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y]
        (f : Y→ieSet T v) (y0 : Y) (g : E2→ieSet T v) (x0 : E2),
        Continuous f →
        OriginalSingleTorusIncidence (ieMarkedChart T v hT j) u β f y0 →
        NativeSheetTransverse 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E2)
          (originalTorusPatch (ieMarkedChart T v hT j) u β) g 0 x0 →
      ∃ (d : ℂ→ieSet T v) (ε a b : ℝ) (θ ell : ℝ→ℝ),
        0<ε ∧ ε<TorusNeighborhood.collarWidth/2 ∧ ε<ρ ∧
        0<a ∧ a<b ∧ b<1/2 ∧ ContMDiff IPlane JFour ∞ d ∧
        ContMDiff 𝓘(ℝ,E2) JFour ∞ (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
        (∀ p,Injective (mfderiv 𝓘(ℝ,E2) JFour
          (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
        (lowerCore ε).Nonempty ∧ (upperCore ε).Nonempty ∧
        (∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour d z)) ∧
        (∀ z:ℂ,|‖z‖-1|<ε → d z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ))) ∧
        (let S := twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell
         (∀ q,q∈lowerCore ε → SignedPair S q) ∧
         (∀ q:CellBoundary 3,CompressionSphere.sh q≤-b →
           S q=jointCap (ieMarkedChart T v hT j) d ε β (δ,CompressionSphere.capCoord q)) ∧
         (∀ q:CellBoundary 3,b≤CompressionSphere.sh q →
           S q=jointCap (ieMarkedChart T v hT j) d ε β (-δ,CompressionSphere.capCoord q)) ∧
         (∃ hS : Continuous S,CapPairPathsNull ⟨S,hS⟩ ε) ∧
         (∀ q,q∈lowerCore ε ↔ capReflect q∈upperCore ε) ∧
         (∀ q,q∈lowerCore ε ∪ upperCore ε → capReflect q≠q) ∧ Function.Involutive capReflect ∧
         (∃ H : ↥(capIncidences (lowerCore ε) S f) ≃ₜ ↥(capIncidences (upperCore ε) S f),
           ∀ x,(H x).val=(capReflect x.val.1,x.val.2) ∧ S (H x).val.1=S x.val.1) ∧
         ∃ p : CellBoundary 3,p∉lowerCore ε ∪ upperCore ε ∧ S p=f y0 ∧
           NativeNormalTransverse S (originalRadialDisk (ieMarkedChart T v hT j) u β) p ∧
           NativeSheetTransverse 𝓘(ℝ,E2) 𝓘(ℝ,E2) S g p x0 ∧
           ∀ (q : CellBoundary 3) (y : Y),
             (S q=f y ∧ q∉lowerCore ε ∪ upperCore ε ↔ q=p ∧ y=y0)) := by
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j u β δ ρ hδ0 hδ hρ Y _ _ f y0 g x0 hf hi hTorus
  let c:=ieMarkedChart T v hT j
  have hR : 0<TorusNeighborhood.collarWidth/2 := by norm_num [TorusNeighborhood.collarWidth]
  have hunit : ∀ z : ℂ × ℂ, ‖z.1‖=1 → ‖z.2‖=1 → z∈c.source := by
    intro z h1 h2
    apply incoming_marked_chart_annulus T hT v j
    constructor <;> simpa only [h1,h2,sub_self,abs_zero] using hR
  obtain ⟨r,hr,havoid⟩:=exists_transition_annulus_avoiding_opposing c u β f y0 hf hunit hi
  -- ONE producer call; every field below refers to this d, ε, a, b, θ, ell
  obtain ⟨d,ε,a,b,θ,ell,hε,hεR,hεmin,hd,hdrank,hcol,ha,hab,hbh,hθ,hell,
    _hpos,hlow,hhigh,hclock,hleft,hright,houter,hinner,hm,hs,hsi,hlo,hup,hmid⟩:=
    actualTwoLiftCompressionTarget_holds T hT v j β δ (min ρ r) hδ0
      (by linarith [Real.pi_pos]) (lt_min hρ hr)
  have hερ : ε<ρ:=hεmin.trans_le (min_le_left _ _)
  have hεr : ε<r:=hεmin.trans_le (min_le_right _ _)
  let S:=twoLiftCompressionMap c d ε β θ ell
  have hε2 : ε≤2 := by norm_num [TorusNeighborhood.collarWidth] at hεR;linarith
  obtain ⟨hln,hun⟩:=cores_nonempty hε2
  have hpair : ∀ q,q∈lowerCore ε → SignedPair S q := by
    intro q hq
    exact signed_pair_from_cap_markings T hT v j β δ ε b d S (-δ)
      hε hεR hd hcol hbh hlo hup q hq.1 hq.2
  obtain ⟨_hmono,hbounds⟩:=clock_monotone_of_actual_data
    (by linarith [Real.pi_pos]) (ha.trans hab) hθ.continuous hlow hhigh hclock
  obtain ⟨p,hp,hu⟩:=unique_central_opposite_hit c d hR
    (incoming_marked_chart_annulus T hT v j) hδ0 hδ ha hab hbh β θ ell hθ hclock hleft hright hbounds hmid u
  have hpn : p∉lowerCore ε ∪ upperCore ε := by
    intro hc
    have hh:=abs_lt.mp hp.1
    rcases hc with hc|hc <;> have hheight:=hc.1 <;> linarith
  have hpy : S p=f y0:=hp.2.trans hi.1.symm
  have htrans : NativeNormalTransverse S (originalRadialDisk c u β) p :=
    native_transverse_from_central c S hR (incoming_marked_chart_annulus T hT v j)
      u β θ hmid p hp.1 (hs.mdifferentiableAt (by simp)) (hsi p) hp.2
  have hactual : NativeSheetTransverse 𝓘(ℝ,E2) 𝓘(ℝ,E2) S g p x0 :=
    native_opposing_transverse_from_central 𝓘(ℝ,E2) c S g x0 hR (incoming_marked_chart_annulus T hT v j)
      u β θ hmid p hp.1 (hs.mdifferentiableAt (by simp)) (hsi p) hp.2 hTorus
  -- the null cap-pair paths of the SAME sphere (as in root's TwoLiftOpposingWhitneyMain)
  have hsmall:ε<1/4:=by norm_num [TorusNeighborhood.collarWidth] at hεR;linarith
  have hJ:=jointCap_smooth c hR hε hεR hsmall
    (incoming_marked_chart_annulus T hT v j) β d hcol hd
  have hnull:=actual_cap_pair_paths_null T hT v j d ε a b δ β θ ell
    hε ha hab hbh hθ.continuous hell.continuous hlow hhigh houter hinner hm hcol hJ.continuous hs.continuous
  -- the paired cap incidences of the SAME sphere with the SAME opposing map
  have hrefl := reflect_law_of_signed_pairs S hpair
  refine ⟨d,ε,a,b,θ,ell,hε,hεR,hερ,ha,hab,hbh,hd,hs,hsi,hln,hun,hdrank,hcol,hpair,hlo,hup,
    ⟨hs.continuous,hnull⟩,reflect_lower_iff ε,fun q hq => reflect_ne_of_mem hq,reflect_involutive,
    ⟨capIncidenceHomeomorph S f hrefl,capIncidenceHomeomorph_parameters S f hrefl⟩,
    p,hpn,hpy,htrans,hactual,?_⟩
  intro q y
  constructor
  · rintro ⟨hmap,hqn⟩
    have hqmid : |CompressionSphere.sh q|<a := by
      by_contra hn
      obtain ⟨z,hz,he,hpos⟩:=actual_noncentral_positive_coordinates c d hε hεr hδ0 hδ
        ha hab hbh β θ ell hθ.continuous hlow hhigh hclock hleft hright houter hm q hqn (le_of_not_gt hn)
      exact havoid z hz hpos y (he.symm.trans hmap)
    have hcyl := hmid q hqmid.le
    have hnorm : ‖(β:ℂ)*phase (θ (CompressionSphere.sh q))‖=1 := by
      simp only [norm_mul,Circle.norm_coe,phase_norm,mul_one]
    obtain ⟨hz,hy⟩:=hi.2 ((CompressionSphere.cylDir q:ℂ),(β:ℂ)*phase (θ (CompressionSphere.sh q)))
      (Circle.norm_coe _) hnorm y (hcyl.symm.trans hmap)
    have hqhit : S q=c.toPartialEquiv ((u:ℂ),-(β:ℂ)) := by
      rw [←hz]
      exact hcyl
    exact ⟨hu q ⟨hqmid,hqhit⟩,hy⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨hpy,hpn⟩

end Poincare4D.ActualC3PairedCapLedger
#print axioms Poincare4D.ActualC3PairedCapLedger.compactLocalPairedCap
