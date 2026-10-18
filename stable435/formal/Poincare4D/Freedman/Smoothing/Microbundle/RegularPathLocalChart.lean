import Poincare4D.Freedman.Smoothing.Microbundle.SupportedConstantFamilyRaise

/-! A constant base path admits one original microbundle chart on a whole
nearby time strip. Raising through that same chart retains the original
physical total-space point whenever the two base images agree. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle

open Set Topology TopologicalSpace
open scoped ContinuousMap

variable {E A B T X : Type*} [TopologicalSpace E] [Zero E]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace T]
  [TopologicalSpace X]

private def originalPullbackChart (ζ : Microbundle E B T) (f : C(X, B))
    (c : OpenPartialHomeomorph T (B × E))
    (hp : ∀ y ∈ c.source, (c y).1 = ζ.projection y) :
    OpenPartialHomeomorph (PullbackTotal ζ f) (X × E) :=
  (pullbackChart ζ (trivial E B) f c hp).trans
    (pullbackTrivialHomeomorph f).toOpenPartialHomeomorph

private theorem originalPullbackChart_source (ζ : Microbundle E B T) (f : C(X, B))
    (c : OpenPartialHomeomorph T (B × E))
    (hp : ∀ y ∈ c.source, (c y).1 = ζ.projection y) :
    (originalPullbackChart ζ f c hp).source = {z | z.val.2 ∈ c.source} := by
  simp only [originalPullbackChart, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
  rfl

private theorem originalPullbackChart_apply (ζ : Microbundle E B T) (f : C(X, B))
    (c : OpenPartialHomeomorph T (B × E))
    (hp : ∀ y ∈ c.source, (c y).1 = ζ.projection y)
    (z : PullbackTotal ζ f) (hz : z.val.2 ∈ c.source) :
    originalPullbackChart ζ f c hp z = (z.val.1, (c z.val.2).2) := by
  apply Prod.ext (pullbackChart_first ζ (trivial E B) f c hp z)
  exact congrArg (fun p : B × E ↦ p.2) (pullbackChart_second ζ (trivial E B) f c hp z hz)

private def originalPullbackTrivialization (ζ : Microbundle E B T) (f : C(X, B))
    (c : OpenPartialHomeomorph T (B × E))
    (hp : ∀ y ∈ c.source, (c y).1 = ζ.projection y)
    (hs : ∀ x, ζ.sectionMap (f x) ∈ c.source)
    (hz : ∀ x, c (ζ.sectionMap (f x)) = (f x, 0)) :
    GermEquiv (pullback ζ f) (trivial E X) where
  chart := originalPullbackChart ζ f c hp
  section_mem_source x := by
    rw [originalPullbackChart_source]
    exact hs x
  map_section x := by
    rw [originalPullbackChart_apply ζ f c hp _ (hs x)]
    change (x, (c (ζ.sectionMap (f x))).2) = (x, 0)
    rw [hz x]
  projection_eq z _ := pullbackChart_first ζ (trivial E B) f c hp z

private def constantTrivialization (X : Type*) [TopologicalSpace X] :
    GermEquiv (pullback (trivial E X)
      (ContinuousMap.fst : C(X × unitInterval, X)))
      (trivial E (X × unitInterval)) where
  chart := (pullbackTrivialHomeomorph (E := E)
    (ContinuousMap.fst : C(X × unitInterval, X))).toOpenPartialHomeomorph
  section_mem_source _ := mem_univ _
  map_section _ := rfl
  projection_eq _ _ := rfl

private def restrictedOriginalTrivialization (ζ : Microbundle E B T)
    (H : C(A × unitInterval, B)) (V : Opens A)
    (c : OpenPartialHomeomorph T (B × E))
    (hp : ∀ y ∈ c.source, (c y).1 = ζ.projection y)
    (hs : ∀ p : V × unitInterval, ζ.sectionMap (H (p.1, p.2)) ∈ c.source)
    (hz : ∀ p : V × unitInterval, c (ζ.sectionMap (H (p.1, p.2))) =
      (H (p.1, p.2), 0)) :
    GermEquiv (pullback (pullback ζ H) (intervalNeighbourhoodInclusion V))
      (trivial E (V × unitInterval)) :=
  (pullbackCompositionGermEquiv ζ H (intervalNeighbourhoodInclusion V)).trans
    (originalPullbackTrivialization ζ (H.comp (intervalNeighbourhoodInclusion V)) c hp hs hz)

private theorem restrictedOriginalTrivialization_source (ζ : Microbundle E B T)
    (H : C(A × unitInterval, B)) (V : Opens A)
    (c : OpenPartialHomeomorph T (B × E))
    (hp : ∀ y ∈ c.source, (c y).1 = ζ.projection y)
    (hs : ∀ p : V × unitInterval, ζ.sectionMap (H (p.1, p.2)) ∈ c.source)
    (hz : ∀ p : V × unitInterval, c (ζ.sectionMap (H (p.1, p.2))) =
      (H (p.1, p.2), 0)) :
    (restrictedOriginalTrivialization ζ H V c hp hs hz).chart.source =
      {z | z.val.2.val.2 ∈ c.source} := by
  simp only [restrictedOriginalTrivialization, GermEquiv.trans,
    OpenPartialHomeomorph.trans_source,
    pullbackCompositionGermEquiv, Homeomorph.toOpenPartialHomeomorph_source,
    univ_inter, originalPullbackTrivialization, originalPullbackChart_source]
  rfl

private theorem restrictedOriginalTrivialization_apply (ζ : Microbundle E B T)
    (H : C(A × unitInterval, B)) (V : Opens A)
    (c : OpenPartialHomeomorph T (B × E))
    (hp : ∀ y ∈ c.source, (c y).1 = ζ.projection y)
    (hs : ∀ p : V × unitInterval, ζ.sectionMap (H (p.1, p.2)) ∈ c.source)
    (hz : ∀ p : V × unitInterval, c (ζ.sectionMap (H (p.1, p.2))) =
      (H (p.1, p.2), 0))
    (z : PullbackTotal (pullback ζ H) (intervalNeighbourhoodInclusion V))
    (hy : z.val.2.val.2 ∈ c.source) :
    (restrictedOriginalTrivialization ζ H V c hp hs hz).chart z =
      (z.val.1, (c z.val.2.val.2).2) :=
  originalPullbackChart_apply ζ (H.comp (intervalNeighbourhoodInclusion V)) c hp
    ((pullbackCompositionHomeomorph ζ H (intervalNeighbourhoodInclusion V)) z) hy

/-- Near a constant base path, a single original microbundle chart produces a
constant-family equivalence on the whole time strip. On every actual raising
source, equality of base images implies equality of the original physical
points of `ζ`, even though the pullback time tags change. -/
theorem exists_local_regular_constantFamily_raise (ζ : Microbundle E B T)
    (H : C(A × unitInterval, B)) (a₀ : A)
    (hconstant : ∀ t : unitInterval, H (a₀, t) = H (a₀, 0)) :
    ∃ (V : Opens A), a₀ ∈ V ∧
      ∃ e : GermEquiv (pullback (trivial E V)
        (ContinuousMap.fst : C(V × unitInterval, V)))
        (pullback (pullback ζ H) (intervalNeighbourhoodInclusion V)),
      ∀ (lam : C(V, unitInterval))
        (z : PullbackTotal (pullback ζ H) (intervalNeighbourhoodInclusion V)),
        z ∈ (e.intervalRaiseLift lam).source →
        H ((z.val.1.1 : A), max z.val.1.2 (lam z.val.1.1)) =
          H ((z.val.1.1 : A), z.val.1.2) →
        ((e.intervalRaiseLift lam).toFun z).val.2.val.2 = z.val.2.val.2 := by
  obtain ⟨U, c, ha, hs, _, hp, hz, _⟩ := ζ.localChart (H (a₀, 0))
  have hopen : IsOpen (H ⁻¹' (U : Set B)) := U.isOpen.preimage H.continuous
  have hstrip : ({a₀} : Set A) ×ˢ (univ : Set unitInterval) ⊆ H ⁻¹' U := by
    rintro ⟨a, t⟩ ⟨ha', _⟩
    have ha' : a = a₀ := ha'
    subst a
    change H (a₀, t) ∈ U
    rw [hconstant t]
    exact ha
  obtain ⟨V₀, J, hV, _, haV, hJ, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hopen hstrip
  let V : Opens A := ⟨V₀, hV⟩
  have hwhole (p : V × unitInterval) : H (p.1, p.2) ∈ U :=
    hprod ⟨p.1.property, hJ (mem_univ p.2)⟩
  let g := restrictedOriginalTrivialization ζ H V c hp
    (fun p ↦ hs _ (hwhole p)) (fun p ↦ hz _ (hwhole p))
  let k := constantTrivialization (E := E) V
  let e := k.trans g.symm
  refine ⟨V, haV (mem_singleton a₀), e, ?_⟩
  intro lam z hzs hH
  let x := e.chart.symm z
  let x' := constantFamilyRaise (trivial E V) lam x
  let y := (e.intervalRaiseLift lam).toFun z
  have hx : x ∈ e.chart.source := e.chart.map_target hzs.1
  have hx' : x' ∈ e.chart.source := hzs.2
  have hgz : z ∈ g.chart.source := hzs.1.1
  have hgy : y ∈ g.chart.source := g.chart.map_target hx'.2
  have hcZ : z.val.2.val.2 ∈ c.source := by
    change z ∈ (restrictedOriginalTrivialization ζ H V c hp _ _).chart.source at hgz
    rw [restrictedOriginalTrivialization_source] at hgz
    exact hgz
  have hcY : y.val.2.val.2 ∈ c.source := by
    change y ∈ (restrictedOriginalTrivialization ζ H V c hp _ _).chart.source at hgy
    rw [restrictedOriginalTrivialization_source] at hgy
    exact hgy
  have hgZ : g.chart z = k.chart x := by
    change g.chart z = k.chart (k.chart.symm (g.chart z))
    exact (k.chart.right_inv hzs.1.2).symm
  have hgY : g.chart y = k.chart x' := g.chart.right_inv hx'.2
  have hnormal : (c y.val.2.val.2).2 = (c z.val.2.val.2).2 := by
    have hyform := restrictedOriginalTrivialization_apply ζ H V c hp
      (fun p ↦ hs _ (hwhole p)) (fun p ↦ hz _ (hwhole p)) y hcY
    have hzform := restrictedOriginalTrivialization_apply ζ H V c hp
      (fun p ↦ hs _ (hwhole p)) (fun p ↦ hz _ (hwhole p)) z hcZ
    have hy' := congrArg (fun p : (V × unitInterval) × E ↦ p.2) hgY
    have hz' := congrArg (fun p : (V × unitInterval) × E ↦ p.2) hgZ
    rw [hyform] at hy'
    rw [hzform] at hz'
    exact hy'.trans hz'.symm
  have hbase := (e.intervalRaiseLift lam).projection_eq z hzs
  have hζY : ζ.projection y.val.2.val.2 = H ((y.val.1.1 : A), y.val.1.2) := by
    exact y.val.2.property.symm.trans (congrArg H y.property.symm)
  have hζZ : ζ.projection z.val.2.val.2 = H ((z.val.1.1 : A), z.val.1.2) := by
    exact z.val.2.property.symm.trans (congrArg H z.property.symm)
  apply c.injOn hcY hcZ
  apply Prod.ext
  · rw [hp _ hcY, hp _ hcZ, hζY, hζZ]
    change y.val.1 = intervalRaise lam z.val.1 at hbase
    rw [hbase]
    exact hH
  · exact hnormal

end PunctureSmoothing.Microbundle
