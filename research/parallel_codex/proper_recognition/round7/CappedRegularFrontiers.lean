import CommonRegularLevels
import DifferentialGeometry.Topology.Manifold.LocalExtrema

/-! Actual relative frontier formulas on literal W. At a native boundary
point local extrema are tested along the FULL boundary face; at an interior
point they are tested in P × ℝ. Ambient regularity alone is not substituted
for tangential regularity at the two faces. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.RegularProperEnds
open Set Topology Filter Manifold ProperCobordism
open scoped Manifold ContDiff ContinuousMap
universe u

private theorem localExtr_of_map_nhds
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : X → Y) (f : Y → ℝ) (x : X) (hmap : map g (𝓝 x) = 𝓝 (g x))
    (h : IsLocalExtr (f ∘ g) x) : IsLocalExtr f (g x) := by
  rcases h with h | h
  · left
    change ∀ᶠ y in 𝓝 (g x), f (g x) ≤ f y
    rw [← hmap]
    exact h
  · right
    change ∀ᶠ y in 𝓝 (g x), f y ≤ f (g x)
    rw [← hmap]
    exact h

private theorem boundaryless_extr_deriv_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    {f : X → ℝ} {x : X} (h : IsLocalExtr f x) : mfderiv I 𝓘(ℝ,ℝ) f x = 0 := by
  rcases h with h | h
  · ext v
    exact congrArg (fun A : E →L[ℝ] ℝ => A v)
      (IsLocalMin.mvfderiv_eq_zero (I := I) h BoundarylessManifold.isInteriorPoint)
  · ext v
    exact congrArg (fun A : E →L[ℝ] ℝ => A v)
      (IsLocalMax.mvfderiv_eq_zero (I := I) h BoundarylessManifold.isInteriorPoint)

variable {P : Type u} [TopologicalSpace P] [ChartedSpace Euclidean4 P]

private theorem no_localExtr_capped
    (U : TopologicalSpace.Opens P) (f : P × ℝ → ℝ) (r : ℝ)
    (ha : ∀ z, f z = r → mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) f z ≠ 0)
    (h0 : ∀ x, f (x,0) = r → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,0)) x ≠ 0)
    (h1 : ∀ x, f (x,1) = r → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,1)) x ≠ 0)
    (w : CappedCylinder (U : Set P)) (hw : f (ambientInclusion U w) = r) :
    ¬ IsLocalExtr (fun z => f (ambientInclusion U z)) w := by
  intro hex
  let F : P × unitInterval → ℝ := fun z => f (z.1,(z.2 : ℝ))
  have hexC : IsLocalExtr F w.val := localExtr_of_map_nhds Subtype.val F w
    ((isOpen_capped U.isOpen).isOpenEmbedding_subtypeVal.map_nhds_eq w) hex
  let face : P → P × unitInterval := fun x => (x,w.val.2)
  have hexFace : IsLocalExtr (fun x => f (x,(w.val.2 : ℝ))) w.val.1 :=
    IsLocalExtr.comp_continuous (g := face) (b := w.val.1) hexC (by fun_prop)
  by_cases hz : (w.val.2 : ℝ) = 0
  · have hd := boundaryless_extr_deriv_zero (𝓘(ℝ,Euclidean4)) hexFace
    rw [hz] at hd
    exact h0 w.val.1 (by simpa [ambientInclusion,hz] using hw) hd
  by_cases ho : (w.val.2 : ℝ) = 1
  · have hd := boundaryless_extr_deriv_zero (𝓘(ℝ,Euclidean4)) hexFace
    rw [ho] at hd
    exact h1 w.val.1 (by simpa [ambientInclusion,ho] using hw) hd
  let g : P × unitInterval → P × ℝ := fun z => (z.1,(z.2 : ℝ))
  have hg : IsEmbedding g := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have hgn : range g ∈ 𝓝 (g w.val) := by
    have hpos : 0 < (w.val.2 : ℝ) := lt_of_le_of_ne w.val.2.property.1 (Ne.symm hz)
    have hlt : (w.val.2 : ℝ) < 1 := lt_of_le_of_ne w.val.2.property.2 ho
    have hopen : IsOpen {z : P × ℝ | 0 < z.2 ∧ z.2 < 1} :=
      (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
    apply Filter.mem_of_superset (hopen.mem_nhds ⟨hpos,hlt⟩)
    intro z hz'
    exact ⟨(z.1,⟨z.2,hz'.1.le,hz'.2.le⟩),rfl⟩
  have hexA : IsLocalExtr f (g w.val) :=
    localExtr_of_map_nhds g f w.val (hg.map_nhds_of_mem _ hgn) hexC
  exact ha _ hw (boundaryless_extr_deriv_zero _ hexA)

/-- Relative interior, closure and frontier formulas on the ACTUAL W, with
both tangential regularity conditions used at the included boundary faces. -/
theorem capped_regular_frontier_formulas
    (U : TopologicalSpace.Opens P) (f : P × ℝ → ℝ) (hf : Continuous f) (r : ℝ)
    (ha : ∀ z, f z = r → mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) f z ≠ 0)
    (h0 : ∀ x, f (x,0) = r → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,0)) x ≠ 0)
    (h1 : ∀ x, f (x,1) = r → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,1)) x ≠ 0) :
    interior {z | r ≤ f (ambientInclusion U z)} = {z | r < f (ambientInclusion U z)} ∧
    closure {z | r < f (ambientInclusion U z)} = {z | r ≤ f (ambientInclusion U z)} ∧
    frontier {z | r ≤ f (ambientInclusion U z)} = {z | f (ambientInclusion U z) = r} := by
  let F : CappedCylinder (U : Set P) → ℝ := fun z => f (ambientInclusion U z)
  have hF : Continuous F := hf.comp (ambientInclusion U).continuous
  have hclosed : IsClosed {z | r ≤ F z} := isClosed_le continuous_const hF
  have hi : interior {z | r ≤ F z} = {z | r < F z} := by
    apply subset_antisymm
    · intro z hz
      have hle : r ≤ F z := (interior_subset : interior {y | r ≤ F y} ⊆ {y | r ≤ F y}) hz
      apply lt_of_le_of_ne hle
      intro heq
      have hmin : IsLocalMin F z := by
        filter_upwards [mem_interior_iff_mem_nhds.mp hz] with y hy
        exact heq ▸ hy
      exact no_localExtr_capped U f r ha h0 h1 z heq.symm (Or.inl hmin)
    · exact interior_maximal (fun _ (h : r < F _) => h.le) (isOpen_lt continuous_const hF)
  have hcl : closure {z | r < F z} = {z | r ≤ F z} := by
    apply subset_antisymm
    · exact closure_minimal (fun _ (h : r < F _) => h.le) hclosed
    · intro z hz
      by_contra hn
      have hle : F z ≤ r := le_of_not_gt (fun h => hn (subset_closure h))
      have heq : F z = r := hle.antisymm hz
      have hmax : IsLocalMax F z := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
        rw [heq]
        exact le_of_not_gt (fun h => hy (subset_closure h))
      exact no_localExtr_capped U f r ha h0 h1 z heq (Or.inr hmax)
  refine ⟨hi,hcl,?_⟩
  rw [frontier,hclosed.closure_eq,hi]
  ext z
  change (r ≤ F z ∧ ¬ r < F z) ↔ F z = r
  exact ⟨fun h => (le_of_not_gt h.2).antisymm h.1,fun h => ⟨h.ge,not_lt_of_ge h.le⟩⟩

end Poincare4D.RegularProperEnds
