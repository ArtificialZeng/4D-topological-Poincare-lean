import R11FModelFit

noncomputable section

namespace Poincare4D.R11F

open Set Function Topology TopologicalSpace
open scoped ContinuousMap unitInterval
open Section10Skeleton ReferenceWhitneyIsotopy

private def latitude (p : Sphere2) (x : Sphere2) (i : Fin 4) : ℝ :=
  if h : i.val < 3 then x.val ⟨i.val,h⟩ - p.val ⟨i.val,h⟩ else 0

private theorem latitude_continuous (p : Sphere2) : Continuous (latitude p) := by
  apply continuous_pi
  intro i
  unfold latitude
  split
  · exact ((EuclideanSpace.proj _).continuous.comp continuous_subtype_val).sub continuous_const
  · exact continuous_const

private theorem latitude_injective (p : Sphere2) : Injective (latitude p) := by
  intro x y h
  apply Subtype.ext
  ext i
  let j : Fin 4 := ⟨i.val, i.isLt.trans (by decide)⟩
  have hj := congrFun h j
  simp only [latitude, j, dite_eq_left i.isLt, sub_left_inj] at hj
  exact hj

private def sphereThrough (p : Sphere2) (x : Standard) : C(Sphere2,Standard) :=
  ⟨fun s => x + latitude p s,continuous_const.add (latitude_continuous p)⟩

private theorem sphereThrough_injective (p : Sphere2) (x : Standard) :
    Injective (sphereThrough p x) :=
  fun _ _ h => latitude_injective p (add_left_cancel h)

private theorem sphereThrough_hit (p : Sphere2) (x : Standard) : sphereThrough p x p = x := by
  ext i
  change x i + latitude p p i = x i
  unfold latitude
  split <;> simp

private def sectionAt (z : ℝ) : C(Standard,Standard × ℝ) :=
  ⟨fun x => (x,z),continuous_id.prodMk continuous_const⟩

private def vertical (t : ℝ) (x : Standard × ℝ) : Standard × ℝ := (x.1,x.2 + t)

private theorem vertical_continuous : Continuous (fun tx : ℝ × (Standard × ℝ) =>
    vertical tx.1 tx.2) :=
  (continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).add continuous_fst)

private theorem vertical_add (s t : ℝ) (x : Standard × ℝ) :
    vertical s (vertical t x) = vertical (s + t) x := by
  apply Prod.ext
  · rfl
  · change x.2 + t + s = x.2 + (s + t)
    ring

private abbrev BEndpoint := whitneyPt 4 (-1)

/-- Test the active movie and the two source conventions in one ambient model.
The two time shifts travel through the same vertical flow to the same level. -/
structure VerticalBeltModel where
  fit : FittedAmbientModel
  witness : Sphere2
  sphere : C(Sphere2,Standard)
  at_hit : sphere witness = BEndpoint
  source_embedded : IsClosedEmbedding sphere
  plus : C(Sphere2,Standard × ℝ)
  minus : C(Sphere2,Standard × ℝ)
  plus_embedded : IsClosedEmbedding plus
  minus_embedded : IsClosedEmbedding minus
  plus_level : ∀ s, (plus s).2 = 2
  minus_level : ∀ s, (minus s).2 = 2
  plus_segment : ∀ (t : unitInterval) s, (vertical (-2 * t.val) (sphere s,4)).2 ∈ Icc 2 4
  minus_segment : ∀ (t : unitInterval) s,
    (vertical (2 * t.val) (fit.localModel.motion 1 (sphere s,0))).2 ∈ Icc 0 2
  plus_transport : ∀ s, plus s = vertical (-2) (sphere s,4)
  minus_transport : ∀ s, minus s = vertical 2 (fit.localModel.motion 1 (sphere s,0))
  minus_active : minus witness ≠ vertical 2 (sphere witness,0)

/-- The model flow is continuous and its time shifts compose additively. -/
theorem verticalBelt_flow_laws :
    Continuous (fun tx : ℝ × (Standard × ℝ) => vertical tx.1 tx.2) ∧
      ∀ s t x, vertical s (vertical t x) = vertical (s + t) x :=
  ⟨vertical_continuous,vertical_add⟩

theorem verticalBeltModel_nonempty : Nonempty VerticalBeltModel := by
  obtain ⟨M⟩ := fittedAmbientModel_nonempty
  let p : Sphere2 := ⟨EuclideanSpace.single (0 : Fin 3) 1,
    mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let f := sphereThrough p BEndpoint
  let m := M.localModel
  let g : C(Standard,Standard) := ⟨m.marked.move.motion 1,(m.marked.move.motion 1).continuous⟩
  let plus := (sectionAt 2).comp f
  let minus := (sectionAt 2).comp (g.comp f)
  have hi : Injective f := sphereThrough_injective p BEndpoint
  have hs : Injective (sectionAt 2) := fun _ _ h => congrArg Prod.fst h
  refine ⟨⟨M,p,f,sphereThrough_hit p _,f.continuous.isClosedEmbedding hi,plus,minus,
    plus.continuous.isClosedEmbedding (hs.comp hi),
    minus.continuous.isClosedEmbedding (hs.comp ((m.marked.move.motion 1).injective.comp hi)),
    fun _ => rfl,fun _ => rfl,?_,?_,?_,?_,?_⟩⟩
  · intro t _
    change (4 : ℝ) + (-2) * t.val ∈ Icc 2 4
    exact ⟨by linarith [t.property.2],by linarith [t.property.1]⟩
  · intro t s
    change (m.motion 1 (f s,0)).2 + 2 * t.val ∈ Icc 0 2
    rw [m.preserves_clock]
    exact ⟨by linarith [t.property.1],by linarith [t.property.2]⟩
  · intro s
    change (f s,(2 : ℝ)) = (f s,4 + (-2))
    norm_num
  · intro s
    rw [m.same_level]
    change (g (f s),(2 : ℝ)) = (g (f s),0 + 2)
    norm_num
  · intro h
    have hm : m.marked.move.motion 1 (f p) = f p := congrArg Prod.fst h
    rw [sphereThrough_hit] at hm
    exact m.marked.move.first_moves hm

end Poincare4D.R11F
