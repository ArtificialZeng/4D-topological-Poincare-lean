import H2KRawMotions
import H2KSlitGerms

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

private theorem surj_of_real_tails {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ)
    (hx : ∀ x, a ≤ |x| → f x = x) : Surjective f := by
  intro y
  let l := min y (-a)
  let r := max y a
  have hl : l ≤ y := min_le_left _ _
  have hr : y ≤ r := le_max_left _ _
  have hal : a ≤ |l| := (show a ≤ -l by
    have hh : l ≤ -a := min_le_right _ _
    linarith).trans (neg_le_abs l)
  have he : y ∈ Icc (f l) (f r) := by
    rw [hx l hal,hx r ((le_max_right y a).trans (le_abs_self r))]
    exact ⟨hl,hr⟩
  obtain ⟨x,_,hh⟩ := intermediate_value_Icc (hl.trans hr) hf.continuousOn he
  exact ⟨x,hh⟩

theorem planeProfile_surj_of_second {r : ℝ} (F : PlaneProfile r) (t : unitInterval)
    (hs : ∀ p, (F.change (t,p)).2 = p.2) : Surjective (fun p => F.change (t,p)) := by
  intro q
  have hcont := F.change.continuous.fst.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const) :
      Continuous (fun x : ℝ => (t,(x,q.2))))
  obtain ⟨x,hx⟩ := surj_of_real_tails hcont (8*r)
    (fun x hx => congrArg Prod.fst (F.fixed t (x,q.2) (Or.inl hx))) q.1
  exact ⟨(x,q.2),Prod.ext hx (hs _)⟩

theorem diagonalProfile_surj {r : ℝ} (hr : 0 < r) (t : unitInterval) :
    Surjective (fun p => (diagonalProfile hr).change (t,p)) := by
  intro q
  let δ := q.1-q.2
  let F := diagonalProfile hr
  have hcont := F.change.continuous.fst.comp
    (continuous_const.prodMk (continuous_id.prodMk (continuous_id.sub continuous_const)) :
      Continuous (fun x : ℝ => (t,(x,x-δ))))
  obtain ⟨x,hx⟩ := surj_of_real_tails hcont (8*r)
    (fun x hx => congrArg Prod.fst (F.fixed t (x,x-δ) (Or.inl hx))) q.1
  refine ⟨(x,x-δ),Prod.ext hx ?_⟩
  have he : (F.change (t,(x,x-δ))).1 - (F.change (t,(x,x-δ))).2 = δ := by
    change x+(t:ℝ)*diagonalDisplacement r (x,x-δ) -
      ((x-δ)+(t:ℝ)*diagonalDisplacement r (x,x-δ)) = δ
    ring
  change (F.change (t,(x,x-δ))).2 = q.2
  change (F.change (t,(x,x-δ))).1 = q.1 at hx
  change (F.change (t,(x,x-δ))).1 - (F.change (t,(x,x-δ))).2 = q.1-q.2 at he
  linarith only [hx,he]

theorem conjProfile_surj {r : ℝ} (F : PlaneProfile r)
    (E : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) {hE : ∀ p : ℝ × ℝ, 8*r ≤ |p.1| ∨ 8*r ≤ |p.2| →
      8*r ≤ |(E p).1| ∨ 8*r ≤ |(E p).2|} (t : unitInterval)
    (hF : Surjective (fun p => F.change (t,p))) :
    Surjective (fun p => (conjProfile F E hE).change (t,p)) :=
  E.symm.surjective.comp (hF.comp E.surjective)

theorem profileLift_surj {A : Type} [TopologicalSpace A] [T2Space A]
    {d : A → ℝ × ℝ} {K C : Set A} {a r : ℝ}
    (D : ProductFlowData d K C a) (hK : IsCompact K) (hr : 8*r < a)
    (F : PlaneProfile r) (t : unitInterval) (hF : Surjective (fun p => F.change (t,p))) :
    Surjective (fun x => (profileLift D hK hr F).paste (t,x)) := by
  let E := D.prodChart
  let M := profileLift D hK hr F
  intro y
  by_cases hy : y ∈ E.source
  · obtain ⟨p,hp⟩ := hF (d y)
    let z : K × (ℝ × ℝ) := ((E y).1,p)
    have he : M.move (t,z) = E y := Prod.ext rfl hp
    have hz : z ∈ E.target := by
      by_contra h
      have hfix := M.fixed t z (fun hn => h (M.support_in hn))
      exact h (by rw [← hfix,he]; exact E.map_source hy)
    refine ⟨E.symm z,?_⟩
    have hx := E.map_target hz
    change M.paste (t,E.symm z) = y
    rw [show M.paste (t,E.symm z) = E.symm (M.move (t,E (E.symm z))) from M.paste_on_chart t hx,
      E.right_inv hz,he,E.left_inv hy]
  · exact ⟨y,M.paste_off_support t (fun h => hy (M.cylinderSupport_in h))⟩

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem profileFor_surj (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole)
    {r : ℝ} (hr : 0 < r) (t : unitInterval) :
    Surjective (fun p => (profileFor O i j hr).change (t,p)) := by
  unfold profileFor
  split
  · cases j.2
    · exact diagonalProfile_surj hr t
    · exact conjProfile_surj _ _ t (planeProfile_surj_of_second _ t (fun _ => rfl))
    · exact conjProfile_surj _ _ t (diagonalProfile_surj hr t)
  · exact conjProfile_surj _ _ t (planeProfile_surj_of_second _ t (fun _ => rfl))

theorem rawPatch_surj (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole) (t : unitInterval) :
    Surjective (fun x => (rawPatch O i j).move (t,x)) := by
  unfold rawPatch
  split
  · let B := chosenBox O i j ‹_›
    exact profileLift_surj B.localBox _ _ _ t (profileFor_surj O i j B.radius_pos t)
  · exact surjective_id

private theorem closedMap_of_fixed {A : Type} [TopologicalSpace A] [T2Space A]
    {f : A → A} (hf : Continuous f) {C : Set A} (hC : IsCompact C)
    (hfix : ∀ x ∉ C, f x = x) : IsClosedMap f := by
  intro S hS
  have he : closure Cᶜ ⊆ {x | f x = x} := closure_minimal hfix (isClosed_eq hf continuous_id)
  rw [closure_compl] at he
  have hh : f '' S = (S ∩ (interior C)ᶜ) ∪ f '' (S ∩ C) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      by_cases h : x ∈ C
      · exact Or.inr ⟨x,⟨hx,h⟩,rfl⟩
      · have hc : x ∈ (interior C)ᶜ := fun hn => h (interior_subset hn)
        rw [hfix x h]
        exact Or.inl ⟨hx,hc⟩
    · rintro (⟨hy,h⟩ | ⟨x,hx,rfl⟩)
      · exact ⟨y,hy,he h⟩
      · exact ⟨x,hx.1,rfl⟩
  rw [hh]
  exact (hS.inter isOpen_interior.isClosed_compl).union
    ((hC.inter_left hS).image hf).isClosed

theorem rawPatch_open (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole) (t : unitInterval) :
    IsOpenMap (fun x => (rawPatch O i j).move (t,x)) := by
  let F := rawPatch O i j
  let f := fun x => F.move (t,x)
  have hc : Continuous f := F.move.continuous.comp (continuous_const.prodMk continuous_id)
  let E := (Equiv.ofBijective f ⟨F.injective t,rawPatch_surj O i j t⟩).toHomeomorphOfContinuousClosed hc
    (closedMap_of_fixed hc (chosenClearance_spec O i j).1 (fun _ hx => rawPatch_off O i j t hx))
  exact E.isOpenMap

theorem rawMotionAt_open (O : AnchoredOutput seed) (i : ℕ) (t : unitInterval) :
    IsOpenMap (fun x => (rawMotionAt O i).move (t,x)) := by
  unfold rawMotionAt
  suffices h : ∀ l : List (Bool × CutRole),
      IsOpenMap (fun x => (RawMotion.compose (l.map (rawPatch O i))).move (t,x)) by exact h _
  intro l
  induction l with
  | nil =>
    intro S hS
    change IsOpen (id '' S)
    rwa [image_id]
  | cons j l ih =>
    exact (rawPatch_open O i j t).comp ih

end Poincare4D.H2K
