import H2LPushedCorner

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2L
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F NativeComparisonTransport DifferentialGeometry.Topology
open CompactTriadInterface (triadModel)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem quadrant_frontier {C : Set (W U)}
    (E : PartialDiffeomorph nativeModel shellEuclidean (W U) ShellE ∞)
    (hC : ∀ y ∈ E.source, y ∈ C ↔ E y ∈ range triadModel) {z : ShellE}
    (hz : z ∈ E.target) (hq : z ∈ range triadModel)
    (haxis : z.1 0 = 0 ∨ z.2 0 = 0) : E.symm z ∈ frontier C := by
  have hmem : E.symm z ∈ C := (hC _ (E.map_target hz)).2 ((E.right_inv hz).symm ▸ hq)
  refine ⟨subset_closure hmem,?_⟩
  intro hi
  have hNear : ∀ᶠ u in 𝓝 z, E.symm u ∈ C :=
    (E.toOpenPartialHomeomorph.symm.continuousOn.continuousAt (E.open_target.mem_nhds hz))
      (mem_interior_iff_mem_nhds.mp hi)
  have hLocal : range (triadModel : ModelWithCorners ℝ ShellE _) ∈ 𝓝 z := by
    filter_upwards [hNear,E.open_target.mem_nhds hz] with u hu hut
    have he := E.right_inv hut
    exact he ▸ (hC _ (E.map_target hut)).1 hu
  have hh := mem_interior_iff_mem_nhds.mpr hLocal
  rw [interior_quadrant] at hh
  exact haxis.elim hh.1.ne' hh.2.ne'

private theorem quadrant_const_critical {C : Set (W U)} {x : W U} {c : ℝ}
    (E : PartialDiffeomorph nativeModel shellEuclidean (W U) ShellE ∞)
    (hx : x ∈ E.source) (h₁ : (E x).1 0 = 0) (h₂ : (E x).2 0 = 0)
    (hC : ∀ y ∈ E.source, y ∈ C ↔ E y ∈ range triadModel) {f : W U → ℝ}
    (hf : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f)
    (he : ∀ y ∈ E.source, y ∈ frontier C → f y = c) : Morse.IsCriticalPointAt nativeModel f x := by
  let g : ShellE → ℝ := f ∘ E.symm
  have htarget : E x ∈ E.target := E.map_source hx
  have hgc : ContMDiffOn shellEuclidean 𝓘(ℝ) ∞ g E.target :=
    hf.comp_contMDiffOn E.symm.contMDiffOn
  have hgd : DifferentiableAt ℝ g (E x) :=
    (contMDiffAt_iff_contDiffAt.mp
      (hgc.contMDiffAt (E.open_target.mem_nhds htarget))).differentiableAt (by simp)
  have ha (z : ShellE) (hz : z ∈ E.target) (hq : z ∈ range triadModel)
      (haxis : z.1 0 = 0 ∨ z.2 0 = 0) : g z - c = 0 :=
    sub_eq_zero.mpr (he _ (E.map_target hz) (quadrant_frontier E hC hz hq haxis))
  have hzero := cornerHeight_zero (hgd.sub_const c) E.open_target htarget h₁ h₂ ha
  rw [fderiv_sub_const] at hzero
  have heq : g ∘ E =ᶠ[𝓝 x] f := by
    filter_upwards [E.open_source.mem_nhds hx] with y hy
    exact congrArg f (E.left_inv hy)
  have heD := (E.contMDiffOn.contMDiffAt (E.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hcomp := mvfderiv_comp x hgd.mdifferentiableAt heD
  rw [mvfderiv_eq_fderiv,hzero] at hcomp
  unfold Morse.IsCriticalPointAt
  apply ContinuousLinearMap.ext
  intro v
  have hh := congrArg (fun L : ShellE →L[ℝ] ℝ => L v) (heq.mfderiv_eq
    (I := nativeModel) (I' := 𝓘(ℝ)))
  exact hh.symm.trans (congrArg (fun L : ShellE →L[ℝ] ℝ => L v) hcomp)

/-- On a literal quadrant any regular prescription covering its frontier
requires the side to approach the vertex, regardless of the marks chosen. -/
theorem side_accumulates_at_quadrant {Z : RelTriad U} {x : W U}
    (D : B2S.BoundaryData Z) (hmarks : frontier Z.carrier ⊆ Z.boundary)
    (E : PartialDiffeomorph nativeModel shellEuclidean (W U) ShellE ∞)
    (hx : x ∈ E.source) (h₁ : (E x).1 0 = 0) (h₂ : (E x).2 0 = 0)
    (hC : ∀ y ∈ E.source, y ∈ Z.carrier ↔ E y ∈ range triadModel) : x ∈ closure Z.side := by
  by_contra hxSide
  have hq : E x ∈ range triadModel := (mem_triad_range _).2 ⟨h₁.ge,h₂.ge⟩
  have hf : x ∈ frontier Z.carrier := (E.left_inv hx) ▸
    quadrant_frontier E hC (E.map_source hx) hq (Or.inl h₁)
  have split {y : W U} (hy : y ∈ frontier Z.carrier) (hys : y ∉ closure Z.side) :
      D.base y = 0 ∨ D.base y = 1 := by
    have hm := hmarks hy
    rw [Z.boundary_eq] at hm
    rcases hm with (hl | hs) | hu
    · exact Or.inl (D.lower y hl)
    · exact False.elim (hys (subset_closure hs))
    · exact Or.inr (D.upper y hu)
  have hv := split hf hxSide
  let R : Set (W U) := (closure Z.side)ᶜ ∩ D.base ⁻¹' Metric.ball (D.base x) (1/2)
  have hR : IsOpen R := isClosed_closure.isOpen_compl.inter
    (Metric.isOpen_ball.preimage D.smooth.continuous)
  have hxR : x ∈ R := ⟨hxSide,Metric.mem_ball_self (by norm_num)⟩
  let E' := PartialDiffeomorph.restrict E R hR
  have hcritical : Morse.IsCriticalPointAt nativeModel D.base x := by
    apply quadrant_const_critical E' (c := D.base x) (show x ∈ E'.source from ⟨hx,hxR⟩) h₁ h₂
      (fun y hy => hC y hy.1) D.smooth
    intro y hy hyf
    have hRy : y ∈ R := hy.2
    have hd : dist (D.base y) (D.base x) < 1/2 := hRy.2
    rcases split hyf hRy.1 with hy0 | hy1 <;> rcases hv with hx0 | hx1
    · exact hy0.trans hx0.symm
    · rw [hy0,hx1] at hd
      norm_num [Real.dist_eq] at hd
    · rw [hy1,hx0] at hd
      norm_num [Real.dist_eq] at hd
    · exact hy1.trans hx1.symm
  exact (D.regular x ⟨D.faces_in (hmarks hf),Z.compact.isClosed.frontier_subset hf⟩) hcritical

/-- The necessary side condition is tested on an actual cut of the anchored
H1 sequence. It applies to every marking of that literal Q carrier. -/
theorem canonicalQ_side_required (O : AnchoredOutput seed) :
    ∃ x : W U, x ∈ frontier (canonicalQ O 0).carrier ∧
      ∀ (Z : RelTriad U), Z.carrier = (canonicalQ O 0).carrier →
        frontier Z.carrier ⊆ Z.boundary → B2S.BoundaryData Z → x ∈ closure Z.side := by
  obtain ⟨x,E,hx,h₁,h₂,hC,_⟩ := canonicalQ_marked_quadrant O
  have hq : E x ∈ range triadModel := (mem_triad_range _).2 ⟨h₁.ge,h₂.ge⟩
  refine ⟨x,(E.left_inv hx) ▸ quadrant_frontier E hC (E.map_source hx) hq (Or.inl h₁),?_⟩
  intro Z hZ hm D
  exact side_accumulates_at_quadrant D hm E hx h₁ h₂ (fun y hy => by rw [hZ]; exact hC y hy)

end Poincare4D.H2L
