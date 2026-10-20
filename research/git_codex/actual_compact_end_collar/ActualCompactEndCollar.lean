import LiteralCompactEndCollar

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualCompactEndCollar
open ProperCobordism ProperMorseSlabCrossing OriginalCountableMorseDecomposition

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {K : Type*} [TopologicalSpace K]

/-- An output collar of the entire prescribed compact bottom map. The native
coordinate equations fix its actual map, not just its boundary germ. -/
structure BottomCompactCollar (R : OriginalRealization U) (h : K→P) where
  width : ℝ
  width_pos : 0<width
  width_le_half : width≤1/2
  map : K×unitInterval→CappedCylinder (U:Set P)
  continuous : Continuous map
  native_base : ∀q,(map q).val.1=h q.1
  native_time : ∀q,((map q).val.2:ℝ)=width*(q.2:ℝ)
  zero : ∀z,map (z,0)=bottom (U:Set P) (h z)
  in_neighborhood : ∀q,map q∈R.data.bottom_neighborhood
  height : ∀q,R.function (map q)=R.bottom_function (h q.1)+width*(q.2:ℝ)
  recover_time : ∀q,((map q).val.2:ℝ)/width=(q.2:ℝ)
  mem_bottom : ∀q,map q∈range (bottom (U:Set P)) ↔ q.2=0
  not_top : ∀q,map q∉range (top (U:Set P))
  closed_embedding : IsClosedEmbedding h → IsClosedEmbedding map

/-- SAME original top, typed on U. Its inward native coordinate is 1−width*s,
and its ORIGINAL Morse height is f₁+width*s, with a plus sign. -/
structure TopCompactCollar (R : OriginalRealization U) (h : K→U) where
  width : ℝ
  width_pos : 0<width
  width_le_half : width≤1/2
  map : K×unitInterval→CappedCylinder (U:Set P)
  continuous : Continuous map
  native_base : ∀q,(map q).val.1=(h q.1).val
  native_time : ∀q,((map q).val.2:ℝ)=1-width*(q.2:ℝ)
  zero : ∀z,map (z,0)=top (U:Set P) (h z)
  in_neighborhood : ∀q,map q∈R.data.top_neighborhood
  height : ∀q,R.function (map q)=R.top_function (h q.1)+width*(q.2:ℝ)
  recover_time : ∀q,(1-((map q).val.2:ℝ))/width=(q.2:ℝ)
  mem_top : ∀q,map q∈range (top (U:Set P)) ↔ q.2=0
  not_bottom : ∀q,map q∉range (bottom (U:Set P))
  closed_embedding : IsClosedEmbedding h → IsClosedEmbedding map

/-- The literal native-coordinate equations uniquely determine the whole map. -/
theorem BottomCompactCollar.map_unique {R : OriginalRealization U} {h : K→P}
    (C : BottomCompactCollar R h) (q : K×unitInterval)
    (w : CappedCylinder (U:Set P))
    (hb : w.val.1=h q.1) (ht : (w.val.2:ℝ)=C.width*(q.2:ℝ)) : C.map q=w := by
  apply Subtype.ext
  refine Prod.ext ((C.native_base q).trans hb.symm) ?_
  apply Subtype.ext
  exact (C.native_time q).trans ht.symm

theorem TopCompactCollar.map_unique {R : OriginalRealization U} {h : K→U}
    (C : TopCompactCollar R h) (q : K×unitInterval)
    (w : CappedCylinder (U:Set P))
    (hb : w.val.1=(h q.1).val) (ht : (w.val.2:ℝ)=1-C.width*(q.2:ℝ)) : C.map q=w := by
  apply Subtype.ext
  refine Prod.ext ((C.native_base q).trans hb.symm) ?_
  apply Subtype.ext
  exact (C.native_time q).trans ht.symm

/-- No width, band, collar map, embedding or smooth-lift certificate is input.
Only the prescribed compact base and its genuine continuity are used. -/
theorem exists_original_bottom_compact_collar [CompactSpace K]
    (R : OriginalRealization U) (h : K→P) (hc : Continuous h) :
    Nonempty (BottomCompactCollar R h) := by
  have hF : Continuous (bottomRay U h) := by unfold bottomRay; fun_prop
  have hz (z : K) : bottomRay U h (z,0)∈R.data.bottom_neighborhood := by
    have heq : bottomRay U h (z,0)=bottom (U:Set P) (h z) := by
      apply Subtype.ext
      refine Prod.ext rfl ?_
      apply Subtype.ext
      norm_num [bottomRay,bottom]
    rw [heq]
    exact R.data.bottom_in ⟨h z,rfl⟩
  obtain ⟨e,he,he1,heO⟩ := exists_uniform_time_in_open (bottomRay U h) hF
    R.data.bottom_neighborhood R.data.bottom_open hz
  have hO (q : K×unitInterval) : bottomHalf U h e q∈R.data.bottom_neighborhood := heO q
  refine ⟨{
    width := (e:ℝ)/2
    width_pos := half_pos he
    width_le_half := by linarith [e.property.2]
    map := bottomHalf U h e
    continuous := bottomHalf_continuous U hc e
    native_base := fun _ => rfl
    native_time := ?_
    zero := bottomHalf_zero U h e
    in_neighborhood := hO
    height := ?_
    recover_time := bottomHalf_time_recovery U h e he
    mem_bottom := bottomHalf_mem_bottom_iff U h e he
    not_top := bottomHalf_not_top U h e
    closed_embedding := fun hh => isClosedEmbedding_bottomHalf U h hc hh.injective e he }⟩
  · intro q
    change (e:ℝ)*(q.2:ℝ)/2=((e:ℝ)/2)*(q.2:ℝ)
    ring
  · intro q
    rw [R.data.bottom_form (hO q)]
    change R.bottom_function (h q.1)+(e:ℝ)*(q.2:ℝ)/2=
      R.bottom_function (h q.1)+((e:ℝ)/2)*(q.2:ℝ)
    ring

/-- Genuine whole compact top collar on the SAME W, with the original plus
height readout and the actual U-valued prescribed base. -/
theorem exists_original_top_compact_collar [CompactSpace K]
    (R : OriginalRealization U) (h : K→U) (hc : Continuous h) :
    Nonempty (TopCompactCollar R h) := by
  classical
  have hF : Continuous (topRay U h) := by unfold topRay; fun_prop
  have hz (z : K) : topRay U h (z,0)∈R.data.top_neighborhood := by
    have heq : topRay U h (z,0)=top (U:Set P) (h z) := by
      apply Subtype.ext
      refine Prod.ext rfl ?_
      apply Subtype.ext
      norm_num [topRay,top]
    rw [heq]
    exact R.data.top_in ⟨h z,rfl⟩
  obtain ⟨e,he,he1,heO⟩ := exists_uniform_time_in_open (topRay U h) hF
    R.data.top_neighborhood R.data.top_open hz
  have hO (q : K×unitInterval) : topHalf U h e q∈R.data.top_neighborhood := heO q
  refine ⟨{
    width := (e:ℝ)/2
    width_pos := half_pos he
    width_le_half := by linarith [e.property.2]
    map := topHalf U h e
    continuous := topHalf_continuous U hc e
    native_base := fun _ => rfl
    native_time := ?_
    zero := topHalf_zero U h e
    in_neighborhood := hO
    height := ?_
    recover_time := topHalf_time_recovery U h e he
    mem_top := topHalf_mem_top_iff U h e he
    not_bottom := topHalf_not_bottom U h e
    closed_embedding := fun hh => isClosedEmbedding_topHalf U h hc hh.injective e he }⟩
  · intro q
    change 1-(e:ℝ)*(q.2:ℝ)/2=1-((e:ℝ)/2)*(q.2:ℝ)
    ring
  · intro q
    rw [R.data.top_form (hO q)]
    change (if hp:(h q.1).val∈U then
      R.top_function ⟨(h q.1).val,hp⟩+(1-(1-(e:ℝ)*(q.2:ℝ)/2)) else 0)=
        R.top_function (h q.1)+((e:ℝ)/2)*(q.2:ℝ)
    rw [dite_eq_left (h q.1).property]
    ring

end Poincare4D.ActualCompactEndCollar
