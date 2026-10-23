import ExteriorPortRaysTarget
import OriginalPortRayAllPorts
import OriginalPortRayNegative
import MultiportAnnular

/-!
# CL-ACTUAL-EXTERIOR-PORT-RAYS: proof

All on the original block, the original `blockRay`/`positiveRay`, root's local `positivePortRay` (`ed9cc6236`) and my
annular `exterior` (`f8e988d4f`):
1. `exterior_avoids`. No core point, by `positiveRay_away`. No port-center ray: at time 0 the center ray is a core
   point; at positive time root's `blockRay_positive_base_eq` (from `positiveRay_injective`) would make the base the
   center, but every center lies in its `wideOpen` (`center_mem_wideOpen`, via my `originalTube_eq_chart`).
2. `cover_off_spine`. Root's block `positiveRay_cover` gives a base and a positive time. The base is exterior, or in
   some `wideOpen k` at a NONZERO normal point (then root's `positivePortRay_cover` over the punctured disk), or at the
   center (then the point is on the port spine, which is excluded).
3. `exterior_collision`. `positiveRay_injective` gives equal base and equal time. The exterior base forces the
   retimed normal norm `R·x ≥ R`, hence old `x = 1`. Then root's `outer_edge` and injectivity of `toSquare` give
   `(u,t) = (1,s')`. So `u = 1` and `s = t`, and the base is literally `e_k (z, normalPoint … θ 1)`.
4. `negative_mem_exterior`: root's whole-chart `widePositiveChart_not_negative`.

No cover, injection, avoidance or collision input.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualExteriorPortRaysProof
open Set Metric Topology Function DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane)
open ActualStageSpineRelativeCollapse (widePositiveChart originalOpenCoordinates isOpenEmbedding_widePositiveChart)
open ActualKinkyBlockMappingCylinder (blockRay blockRay_zero blockProjection positiveRay positiveRay_injective
  positiveRay_away positiveRay_cover)
open ActualOriginalPortRay (PositiveCoordinates NormalDirection positivePortRay normalPoint diskInclusion
  positivePortRay_cover)
open PortPositiveRetimingNext (PosTime PuncturedClosedDisk)
open PortPositiveRetimingProof (toUnit)
open ActualMultiportAnnularNext (exterior wideOpen)

variable {n : ℕ} (sign : Fin n → Bool) (W R : Fin n → ℝ)
  (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k)
  (hscope : ∀ k, univ ×ˢ closedBall (0 : Plane) (W k) ⊆ originalOpenCoordinates sign k)

include hr hRW in
/-- Every original port center circle lies in its `wideOpen`. -/
theorem center_mem_wideOpen (k : Fin n) (z : loopCircle) :
    ActualAttachingCoreNDR.originalPositiveTube sign k (z,ExplicitFiniteGeneratorTubes.center sign k) ∈
      wideOpen sign W R hscope k := by
  have hrW := (hr k).trans (hRW k)
  refine ⟨_,?_,(ActualMultiportAnnularProof.originalTube_eq_chart sign W hscope k hrW z _).symm⟩
  change ‖((ExplicitFiniteGeneratorTubes.center sign k : closedBall (0:Plane) _) : Plane)‖ < R k
  change ‖(0 : Plane)‖ < R k
  rw [norm_zero]
  exact (ExplicitFiniteGeneratorTubes.radius_pos sign k).trans (hr k)

include hr hRW in
/-- **Clause 1.** -/
theorem exterior_avoids (b : ActualReembeddingContract.PositiveBoundary sign) (hb : b ∈ exterior sign W R hscope)
    (t : PosTime) : blockRay sign (b,toUnit t) ∉ ActualMultiportCoreNDR.allPortSpine sign := by
  have haw : blockRay sign (b,toUnit t) ∉ range (FiniteKinkCore.coreDisk sign) := positiveRay_away sign (b,t)
  rintro (hc|⟨j,z,t',he⟩)
  · exact haw hc
  · by_cases ht : (t' : ℝ) = 0
    · have ht' : t' = 0 := Subtype.ext ht
      rw [ht',blockRay_zero] at he
      exact haw (he ▸ (blockProjection sign
        (ActualAttachingCoreNDR.originalPositiveTube sign j (z,ExplicitFiniteGeneratorTubes.center sign j))).property)
    · have htp : (0:ℝ) < t' := lt_of_le_of_ne t'.property.1 (Ne.symm ht)
      have hbase := ActualOriginalPortRay.blockRay_positive_base_eq sign _ b t' (toUnit t) htp t.property.1 he
      apply hb
      refine mem_iUnion.mpr ⟨j,?_⟩
      rw [← hbase]
      exact center_mem_wideOpen sign W R hr hRW hscope j z

include hr hRW in
/-- **Clause 2.** -/
theorem cover_off_spine (x : ActualReembeddingContract.Block sign)
    (hx : x ∉ ActualMultiportCoreNDR.allPortSpine sign) :
    (∃ b ∈ exterior sign W R hscope, ∃ t : PosTime, blockRay sign (b,toUnit t) = x) ∨
      (∃ (k : Fin n) (p : PositiveCoordinates),
        positivePortRay sign k (W k) (R k) (hscope k)
          ((ExplicitFiniteGeneratorTubes.radius_pos sign k).trans (hr k)) (hRW k) (hr k) p = x) := by
  have hcore : x ∉ range (FiniteKinkCore.coreDisk sign) := fun h => hx (Or.inl h)
  obtain ⟨⟨b,s⟩,rfl⟩ := positiveRay_cover sign x hcore
  by_cases hb : b ∈ exterior sign W R hscope
  · exact Or.inl ⟨b,hb,s,rfl⟩
  · right
    obtain ⟨k,hk⟩ := mem_iUnion.mp (not_not.mp hb)
    obtain ⟨⟨z,w⟩,hw,rfl⟩ := hk
    by_cases h0 : (w : Plane) = 0
    · exfalso
      apply hx
      refine Or.inr ⟨k,z,ActualPlumbingMappingCylinder.unitTime s,?_⟩
      change blockRay sign (ActualAttachingCoreNDR.originalPositiveTube sign k
          (z,ExplicitFiniteGeneratorTubes.center sign k),ActualPlumbingMappingCylinder.unitTime s) =
        blockRay sign (widePositiveChart sign k (W k) (hscope k) (z,w),ActualPlumbingMappingCylinder.unitTime s)
      rw [ActualMultiportAnnularProof.originalTube_eq_chart sign W hscope k ((hr k).trans (hRW k)) z]
      congr 3
      exact Prod.ext rfl (Subtype.ext h0.symm)
    · let pd : PuncturedClosedDisk (R k) := ⟨(w : Plane),norm_pos_iff.mpr h0,(le_of_lt hw)⟩
      obtain ⟨q,hq⟩ := positivePortRay_cover sign k (W k) (R k) (hscope k)
        ((ExplicitFiniteGeneratorTubes.radius_pos sign k).trans (hr k)) (hRW k) (hr k) (z,(pd,s))
      exact ⟨k,q,hq⟩

/-- **Clause 4.** -/
theorem negative_mem_exterior (b : ActualReembeddingContract.PositiveBoundary sign)
    (hb : b.val ∈ ActualReembeddingContract.negativeFace sign) : b ∈ exterior sign W R hscope := by
  intro hw
  obtain ⟨k,p,_,rfl⟩ := mem_iUnion.mp hw
  exact ActualOriginalPortRay.widePositiveChart_not_negative sign k (W k) (hscope k) p hb

/-- **Clause 3.** -/
theorem exterior_collision (b : ActualReembeddingContract.PositiveBoundary sign) (hb : b ∈ exterior sign W R hscope)
    (s : PosTime) (k : Fin n) (z : loopCircle) (θ : NormalDirection) (u : unitInterval) (t : PosTime)
    (he : blockRay sign (b,toUnit s) =
      positivePortRay sign k (W k) (R k) (hscope k)
        ((ExplicitFiniteGeneratorTubes.radius_pos sign k).trans (hr k)) (hRW k) (hr k) (z,(θ,(u,t)))) :
    u = 1 ∧ s = t ∧
      b = widePositiveChart sign k (W k) (hscope k)
        (z,normalPoint (W k) (R k) ((ExplicitFiniteGeneratorTubes.radius_pos sign k).trans (hr k)) (hRW k) θ 1) := by
  have hR : 0 < R k := (ExplicitFiniteGeneratorTubes.radius_pos sign k).trans (hr k)
  set a := ExplicitFiniteGeneratorTubes.radius sign k / R k with ha_def
  have ha : 0 < a := div_pos (ExplicitFiniteGeneratorTubes.radius_pos sign k) hR
  have ha1 : a < 1 := (div_lt_one hR).mpr (hr k)
  set sq := ActualPortRaySquare.toSquare a ha ha1 (u,toUnit t) with hsq_def
  have hpos : 0 < (sq.1 : ℝ) ∧ 0 < (sq.2 : ℝ) :=
    ActualPortRaySquare.positive_coordinates a ha ha1 u (toUnit t) t.property.1
  let wpt : ball (0 : Plane) (W k) :=
    ⟨(R k * (sq.1 : ℝ)) • (θ : Plane),by
      rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hR hpos.1),
        ActualOriginalPortRay.norm_direction,mul_one]
      exact (mul_le_of_le_one_right hR.le sq.1.property.2).trans_lt (hRW k)⟩
  let sp : PosTime := ⟨(sq.2 : ℝ),hpos.2,sq.2.property.2⟩
  have he' : positiveRay sign (b,s) = positiveRay sign (widePositiveChart sign k (W k) (hscope k) (z,wpt),sp) := he
  have hi := positiveRay_injective sign he'
  have hb' : b = widePositiveChart sign k (W k) (hscope k) (z,wpt) := congrArg Prod.fst hi
  have hs : s = sp := congrArg Prod.snd hi
  have hx1 : (sq.1 : ℝ) = 1 := by
    by_contra hne
    have hlt : (sq.1 : ℝ) < 1 := lt_of_le_of_ne sq.1.property.2 hne
    apply hb
    refine mem_iUnion.mpr ⟨k,(z,wpt),?_,hb'.symm⟩
    change ‖(R k * (sq.1 : ℝ)) • (θ : Plane)‖ < R k
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hR hpos.1),ActualOriginalPortRay.norm_direction,mul_one]
    nlinarith
  have hsq : sq = ActualPortRaySquare.toSquare a ha ha1 (1,sq.2) := by
    apply Prod.ext <;> apply Subtype.ext
    · rw [hx1]
      exact (congrArg Prod.fst (ActualPortRaySquare.outer_edge a (sq.2 : ℝ))).symm
    · exact (congrArg Prod.snd (ActualPortRaySquare.outer_edge a (sq.2 : ℝ))).symm
  have hinj := (ActualPortRaySquare.bijective_toSquare a ha ha1).1 hsq
  have hu : u = 1 := congrArg Prod.fst hinj
  have ht : toUnit t = sq.2 := congrArg Prod.snd hinj
  refine ⟨hu,?_,?_⟩
  · rw [hs]
    apply Subtype.ext
    exact (congrArg Subtype.val ht).symm
  · rw [hb']
    congr 2
    apply Subtype.ext
    change (R k * (sq.1 : ℝ)) • (θ : Plane) = (R k * ((1 : unitInterval) : ℝ)) • (θ : Plane)
    rw [hx1]
    rfl

end Poincare4D.ActualExteriorPortRaysProof

namespace Poincare4D.ActualExteriorPortRaysProof
open Poincare4D.ActualExteriorPortRaysNext

/-- **The frozen target.** -/
theorem exteriorPortRaysTarget_holds : exteriorPortRaysTarget := by
  intro n sign W R hr hRW hscope
  exact ⟨exterior_avoids sign W R hr hRW hscope,cover_off_spine sign W R hr hRW hscope,
    exterior_collision sign W R hr hRW hscope,negative_mem_exterior sign W R hscope⟩

end Poincare4D.ActualExteriorPortRaysProof

#print axioms Poincare4D.ActualExteriorPortRaysProof.exteriorPortRaysTarget_holds
