import HTP2EndProduct
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap Classical
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The top product uses U as base and height 1 minus physical height. -/
def htp2_top_product (u0 : U) : HTP2EndProduct U U .top := by
  let e := openSubtypePartialDiffeomorph 𝓘(ℝ,Euclidean4) U ⟨u0⟩
  let A : Set (W U) := {w | 1/2 < haHeight U w ∧ haPi U w ∈ U}
  have hA : IsOpen A := (isOpen_Ioi.preimage haHeight_smooth.continuous).inter
    (U.isOpen.preimage haPi_smooth.continuous)
  have htarget {p : P} (hp : p ∈ U) : p ∈ e.target := by
    rw [openSubtypePartialDiffeomorph_target]; exact hp
  have hsource (u : U) : u ∈ e.source := by
    rw [openSubtypePartialDiffeomorph_source]; exact mem_univ _
  refine {
    A := A
    open_A := hA
    pi := fun w => e.symm (haPi U w)
    height := fun w => 1-haHeight U w
    embed := haIt U
    pi_smooth := e.contMDiffOn_invFun.comp haPi_smooth.contMDiffOn (fun y hy => htarget hy.2)
    height_smooth := contMDiff_const.sub haHeight_smooth
    embed_smooth := (haIt_smooth (U:=U)).mono (fun q hq =>
      ⟨hq.1,hq.2.1,hq.2.2.le.trans (by norm_num)⟩)
    embed_continuous := ?_
    embed_props := ?_
    inverse_props := ?_
    side := ?_
    off_side := ?_ }
  · exact Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_fst).prodMk (Continuous.subtype_mk (by fun_prop) _)) _
  · intro u t ht0 ht1
    have hh := haHeight_haIt (U:=U) (u,t) ht0 (ht1.le.trans (by norm_num))
    refine ⟨?_,?_,?_⟩
    · exact e.left_inv (hsource u)
    · change 1-haHeight U (haIt U (u,t)) = t
      rw [hh]; ring
    · change 1/2 < haHeight U (haIt U (u,t)) ∧ (u : P) ∈ U
      exact ⟨by rw [hh]; linarith,u.property⟩
  · intro w hw
    have h0 : 0 ≤ haHeight U w := w.val.2.2.1
    have h1 : haHeight U w ≤ 1 := w.val.2.2.2
    refine ⟨by linarith,by linarith [hw.1],?_⟩
    have hp : (e.symm (haPi U w) : P) = haPi U w := e.right_inv (htarget hw.2)
    refine Subtype.ext (Prod.ext hp (Subtype.ext ?_))
    change max 0 (min 1 (1-(1-haHeight U w))) = haHeight U w
    rw [show 1-(1-haHeight U w) = haHeight U w by ring,min_eq_right h1,max_eq_right h0]
  · intro w _ hw
    change w ∈ range (top (U : Set P))
    rw [ha_range_top]
    change haHeight U w = 1
    linarith
  · intro w hw ht
    apply ha_mem_interiorStratum
    · have h : 0 < haHeight U w := lt_trans (by norm_num) hw.1
      exact ne_of_gt h
    · have h : haHeight U w < 1 := by linarith
      exact ne_of_lt h
end Poincare4D.H1.Handle
