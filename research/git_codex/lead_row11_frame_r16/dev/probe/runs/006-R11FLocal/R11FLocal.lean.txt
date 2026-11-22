import R11FGeometry
import CompactChartTopMain
import WhitneyIsotopyDiffeomorph

noncomputable section

namespace Poincare4D.R11F

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open ReferenceWhitneyIsotopy CoreReembedding.WhitneyIsotopyDiffeomorph
open ActualAdaptedWhitneyMove (standard_intersection standard_points_distinct)
open ActualCompactChartTopExtension

variable {S : Type} [TopologicalSpace S] {D A : Set S} {p q : S}

/-- A topological level motion obtained in the SAME adapted chart. Support
is controlled before the separate extension to the five-dimensional W. -/
structure PairMove (c : AdaptedPair S D A p q) where
  motion : unitInterval → S ≃ₜ S
  joint : Continuous (fun tz : unitInterval × S => motion tz.1 tz.2)
  joint_inv : Continuous (fun tz : unitInterval × S => (motion tz.1).symm tz.2)
  initial : ∀ x, motion 0 x = x
  support : Set S
  compact : IsCompact support
  in_room : support ⊆ c.chart '' whitneyDom 4 c.η
  fixed : ∀ t x, x ∉ support → motion t x = x
  pair_in : p ∈ D ∩ A ∧ q ∈ D ∩ A
  distinct : p ≠ q
  result : motion 1 '' D ∩ A = (D ∩ A) \ {p,q}

/-- The reference Whitney move needs only topological conjugation in the
ambient level. Requiring differentiability across the disk interior would
lose the Casson-handle application. -/
theorem pairMove_nonempty [T2Space S] (c : AdaptedPair S D A p q) :
    Nonempty (PairMove c) := by
  obtain ⟨K,hK,hKs,F,hF,hFi,hfix,hzero,_,havoid⟩ := exists_whitney_diffeomorph c.eta_pos
  let G : unitInterval → Standard ≃ₜ Standard := fun t => (F t.val).toHomeomorph
  have hj : Continuous (fun tz : unitInterval × Standard => G tz.1 tz.2) :=
    hF.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hji : Continuous (fun tz : unitInterval × Standard => (G tz.1).symm tz.2) :=
    hFi.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨L⟩ := compactChartTopExtensionTarget_holds Standard S unitInterval c.chart G hj hji K hK
    (hKs.trans c.room) (fun t y hy => (hfix t.val y hy).1)
  have hml : ∀ y ∈ modelD ∩ modelA, y ∈ c.chart.source :=
    fun y hy => c.room (intersection_in_domain c.eta_pos hy.1 hy.2)
  have hStdP : whitneyPt 4 (-1) ∈ modelD ∩ modelA := by rw [standard_intersection]; simp
  have hStdQ : whitneyPt 4 1 ∈ modelD ∩ modelA := by rw [standard_intersection]; simp
  have hps := hml _ hStdP
  have hqs := hml _ hStdQ
  have hp : p ∈ D ∩ A := by
    have hp' : c.chart (whitneyPt 4 (-1)) ∈ D ∩ A :=
      ⟨(c.d_read _ hps).2 hStdP.1, (c.a_read _ hps).2 hStdP.2⟩
    exact c.first ▸ hp'
  have hq : q ∈ D ∩ A := by
    have hq' : c.chart (whitneyPt 4 1) ∈ D ∩ A :=
      ⟨(c.d_read _ hqs).2 hStdQ.1, (c.a_read _ hqs).2 hStdQ.2⟩
    exact c.second ▸ hq'

  have hpt : p ∈ c.chart.target := by
    have h := c.chart.map_source hps
    rw [c.first] at h
    exact h
  have hqt : q ∈ c.chart.target := by
    have h := c.chart.map_source hqs
    rw [c.second] at h
    exact h
  have hne : p ≠ q := by
    intro h
    exact standard_points_distinct (c.chart.injOn hps hqs (c.first.trans (h.trans c.second.symm)))
  have hlocal (x : S) (hx : x ∈ D ∩ A) (ht : x ∈ c.chart.target) : x ∈ ({p,q} : Set S) := by
    have hys := c.chart.map_target ht
    have hy : c.chart.symm x ∈ modelD ∩ modelA := by
      refine ⟨(c.d_read _ hys).1 ?_, (c.a_read _ hys).1 ?_⟩
      · rw [c.chart.right_inv ht]; exact hx.1
      · rw [c.chart.right_inv ht]; exact hx.2
    rw [standard_intersection, mem_insert_iff, mem_singleton_iff] at hy
    rw [mem_insert_iff, mem_singleton_iff, ← c.chart.right_inv ht]
    exact hy.imp (fun h => (congrArg c.chart h).trans c.first)
      (fun h => (congrArg c.chart h).trans c.second)
  have hvoid (x : S) (hx : x ∈ L.H 1 '' D ∩ A) (ht : x ∈ c.chart.target) : False := by
    obtain ⟨y,hy,rfl⟩ := hx.1
    have hys : y ∈ c.chart.target := by
      have hxs := c.chart.map_target ht
      have he := L.conjugate_inverse 1 _ hxs
      rw [c.chart.right_inv ht, (L.H 1).symm_apply_apply] at he
      rw [he]
      exact c.chart.map_source (L.coordinate_inverse_source 1 hxs)
    have hsrc := c.chart.map_target hys
    have hD : c.chart.symm y ∈ modelD :=
      (c.d_read _ hsrc).mp (by rwa [c.chart.right_inv hys])
    have hA := (c.a_read _ (L.coordinate_source 1 hsrc)).mp
      (by rw [← L.conjugate 1 _ hsrc, c.chart.right_inv hys]; exact hx.2)
    exact havoid (c.chart.symm y) hD hA
  have hinit : G 0 = Homeomorph.refl Standard := by
    apply Homeomorph.ext
    intro y
    exact hzero 0 le_rfl y
  refine ⟨⟨L.H,L.joint_forward,L.joint_inverse,?_,c.chart '' K,L.support_compact,
    image_mono hKs,fun t x hx => (L.outside_support t x hx).1,⟨hp,hq⟩,hne,?_⟩⟩
  · intro x
    rw [L.identity 0 hinit]
    rfl
  · ext x
    by_cases ht : x ∈ c.chart.target
    · exact ⟨fun hx => (hvoid x hx ht).elim, fun hx => (hx.2 (hlocal x hx.1 ht)).elim⟩
    · have hoff := L.outside_support 1 x (fun hx => ht (L.support_in_target hx))
      have hm : x ∈ L.H 1 '' D ↔ x ∈ D := by
        constructor
        · rintro ⟨y, hy, he⟩
          have he' : y = x := (L.H 1).injective (he.trans hoff.1.symm)
          exact he' ▸ hy
        · exact fun hx => ⟨x, hx, hoff.1⟩
      have hpair : x ∉ ({p,q} : Set S) := by
        rw [mem_insert_iff, mem_singleton_iff]
        exact fun h => h.elim (fun h => ht (h ▸ hpt)) (fun h => ht (h ▸ hqt))
      exact ⟨fun hx => ⟨⟨hm.mp hx.1,hx.2⟩,hpair⟩,
        fun hx => ⟨hm.mpr hx.1.1,hx.1.2⟩⟩

end Poincare4D.R11F
