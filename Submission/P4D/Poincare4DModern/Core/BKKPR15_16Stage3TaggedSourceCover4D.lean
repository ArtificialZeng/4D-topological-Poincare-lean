import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ActualHitPatches4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ExcludedSource4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3GuideTaggedSources4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Closed exclusion obstacle for a Whitney disc against the actual
original sheets, leaving only its own arbitrarily narrow guide strips
and the finitely selected exact exterior source patches. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section ActualExclusion
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  {n : ℕ} (source : Fin n → SheetDom ι)
  (surf : Fin n → Euc 2 → M) (c : Fin n → Euc 2) (rad : Fin n → ℝ)

/-- Each exact source chart covers an open source neighborhood centered
at its selected point, and every point in that neighborhood is represented
in the open chosen chart ball. -/
theorem stage3_exists_external_tagged_source_cover
    (hmap : ∀ j, surf j = stage3ActualSourceChartMap S (source j))
    (hc : ∀ j, c j = stage3ActualSourceChartCenter (source j))
    (hrad : ∀ j, 0 < rad j)
    (hdom : ∀ j, Metric.closedBall (c j) (rad j) ⊆ stage3ActualSourceChartDomain (source j)) :
    ∃ U_F : ι → Set ClosedD2, ∃ U_G : ι → Set SphereS2,
      (∀ i, IsOpen (U_F i)) ∧ (∀ i, IsOpen (U_G i)) ∧
      (∀ j, match source j with
        | Sum.inl (i,x) => x ∈ U_F i
        | Sum.inr (i,u) => u ∈ U_G i) ∧
      (∀ i, ∀ x ∈ U_F i, ∃ j, ∃ q ∈ Metric.ball (c j) (rad j), stage3ActualSourceChartLift (source j) q = Sum.inl (i,x)) ∧
      (∀ i, ∀ u ∈ U_G i, ∃ j, ∃ q ∈ Metric.ball (c j) (rad j), stage3ActualSourceChartLift (source j) q = Sum.inr (i,u)) := by
  classical
  have hs (j : Fin n) : ∃ VF : ι → Set ClosedD2, ∃ VG : ι → Set SphereS2,
      (∀ i, IsOpen (VF i)) ∧ (∀ i, IsOpen (VG i)) ∧
      (match source j with
        | Sum.inl (i,x) => x ∈ VF i
        | Sum.inr (i,u) => u ∈ VG i) ∧
      (∀ i, ∀ x ∈ VF i, ∃ q ∈ Metric.ball (c j) (rad j), stage3ActualSourceChartLift (source j) q = Sum.inl (i,x)) ∧
      (∀ i, ∀ u ∈ VG i, ∃ q ∈ Metric.ball (c j) (rad j), stage3ActualSourceChartLift (source j) q = Sum.inr (i,u)) := by
    cases hsrc : source j with
    | inl ix =>
      rcases ix with ⟨i,x⟩
      have hc' : c j = x.1 := by rw [hc,hsrc,stage3ActualSourceChartCenter_disc]
      have hmap' : surf j = discCoreMap4D (S.F₁ i) := by rw [hmap,hsrc,stage3ActualSourceChartMap_disc]
      let V : Set ClosedD2 := Subtype.val ⁻¹' Metric.ball (c j) (rad j)
      let VF : ι → Set ClosedD2 := fun l => if l=i then V else ∅
      refine ⟨VF,fun _ => ∅,?_,fun _ => isOpen_empty,?_,?_,?_⟩
      · intro l; by_cases hl : l=i
        · simp only [VF,if_pos hl]; exact Metric.isOpen_ball.preimage continuous_subtype_val
        · simp only [VF,if_neg hl]; exact isOpen_empty
      · change x ∈ VF i
        simp only [VF,if_pos rfl]
        change x.1 ∈ Metric.ball (c j) (rad j)
        rw [hc']; exact Metric.mem_ball_self (hrad j)
      · intro l y hy
        have hl : l=i := by by_contra h; simpa [VF,h] using hy
        subst l
        have hy' : y.1 ∈ Metric.ball (c j) (rad j) := by
          have hh : y ∈ V := by simpa only [VF,if_pos rfl] using hy
          exact hh
        refine ⟨y.1,hy',?_⟩
        apply stage3ActualSourceChartLift_disc
        have h := hdom j (Metric.ball_subset_closedBall hy')
        rw [hsrc] at h
        exact h
      · intro l u hu; exact False.elim hu
    | inr iu =>
      rcases iu with ⟨i,u⟩
      have hc' : c j = sphereLocalCoord4D u := by rw [hc,hsrc,stage3ActualSourceChartCenter_sphere]
      have hmap' : surf j = sphereLocalCoreMap4D (S.G₁ i) u := by rw [hmap,hsrc,stage3ActualSourceChartMap_sphere]
      obtain ⟨V,hV,huV,hp⟩ := stage3_exists_open_sphere_source_patch u (hrad j)
      let VG : ι → Set SphereS2 := fun l => if l=i then V else ∅
      refine ⟨fun _ => ∅,VG,fun _ => isOpen_empty,?_,?_,?_,?_⟩
      · intro l; by_cases hl : l=i
        · simpa only [VG,if_pos hl] using hV
        · simp only [VG,if_neg hl]; exact isOpen_empty
      · change u ∈ VG i; simpa only [VG,if_pos rfl] using huV
      · intro l x hx; exact False.elim hx
      · intro l y hy
        have hl : l=i := by by_contra h; simpa [VG,h] using hy
        subst l
        have hy' : y ∈ V := by simpa only [VG,if_pos rfl] using hy
        obtain ⟨q,hq,hqy⟩ := hp y hy'
        refine ⟨q,by rw [hc']; exact hq,?_⟩
        exact stage3ActualSourceChartLift_sphere i u y hqy
  choose VF VG hVF hVG hC hFm hGm using hs
  let UF : ι → Set ClosedD2 := fun i => ⋃ j, VF j i
  let UG : ι → Set SphereS2 := fun i => ⋃ j, VG j i
  refine ⟨UF,UG,fun i => isOpen_iUnion (fun j => hVF j i),fun i => isOpen_iUnion (fun j => hVG j i),?_,?_,?_⟩
  · intro j
    cases h : source j with
    | inl ix =>
      rcases ix with ⟨i,x⟩
      have hm := hC j
      rw [h] at hm
      exact Set.mem_iUnion.mpr ⟨j,hm⟩
    | inr iu =>
      rcases iu with ⟨i,u⟩
      have hm := hC j
      rw [h] at hm
      exact Set.mem_iUnion.mpr ⟨j,hm⟩
  · intro i x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    obtain ⟨q,hq,he⟩ := hFm j i x hj
    exact ⟨j,q,hq,he⟩
  · intro i u hu
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hu
    obtain ⟨q,hq,he⟩ := hGm j i u hj
    exact ⟨j,q,hq,he⟩


theorem Stage3MixedWhitneyArcs.exists_actual_tagged_source_exclusion
    (D : Stage3MixedWhitneyArcs S) (k : D.κ) (b : Bool)
    {δW : ControlRadius} {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
    (hboundary : W.wCore '' (parabLens2D \ parabLensInt2D) ⊆ D.image k)
    (hmap : ∀ j, surf j = stage3ActualSourceChartMap S (source j))
    (hc : ∀ j, c j = stage3ActualSourceChartCenter (source j))
    (hrad : ∀ j, 0 < rad j)
    (hdom : ∀ j, Metric.closedBall (c j) (rad j) ⊆ stage3ActualSourceChartDomain (source j))
    (hcover : ∀ p ∈ parabLensInt2D, ∀ z : SheetDom ι,
      W.wCore p = sheetCore S.F₁ S.G₁ z → ∃ j, source j = z)
    {a : ℝ} (ha : 0 < a) (haR : a ≤ D.stripRadius k) :
    ∃ Q : Set M, IsClosed Q ∧ (K ∪ ⋃ i, Set.range (P.boundary i).map) ⊆ Q ∧
      Disjoint (W.wCore '' parabLens2D) Q ∧
      (∀ i (x : ClosedD2), (S.F₁ i).core x ∉ Q →
        (i = (D.pair k).disc ∧ ∃ p : Euc 2, |p 0| < 1+a ∧ |p 1| < a ∧
          D.orientedDiscStripMap k b (euc2ProdToEuc4 (p,0)) = (S.F₁ i).core x ∧
          D.discStripBase k (flipEuc2 b p) = x.1) ∨
        ∃ j, ∃ q ∈ Metric.ball (c j) (rad j), stage3ActualSourceChartLift (source j) q = Sum.inl (i,x)) ∧
      (∀ i (u : SphereS2), (S.G₁ i).core u ∉ Q →
        (i = (D.pair k).sphere ∧ ∃ p : Euc 2, |p 1| < 1+a ∧ |p 0| < a ∧
          D.sphereStripMap k (euc2ProdToEuc4 (p,0)) = (S.G₁ i).core u ∧
          D.sphereStripParam k p = u) ∨
        ∃ j, ∃ q ∈ Metric.ball (c j) (rad j), stage3ActualSourceChartLift (source j) q = Sum.inr (i,u)) := by
  classical
  obtain ⟨UF,UG,hUF,hUG,hC,hFm,hGm⟩ :=
    stage3_exists_external_tagged_source_cover source surf c rad hmap hc hrad hdom
  obtain ⟨VF,VG,hVF,hVG,hα,hβ,hFv,hGv⟩ := D.exists_guiding_source_patches k b ha
  let AF (i : ι) := (if i=(D.pair k).disc then VF else ∅) ∪ UF i
  let AG (i : ι) := (if i=(D.pair k).sphere then VG else ∅) ∪ UG i
  have hAF (i : ι) : IsOpen (AF i) := by
    apply IsOpen.union _ (hUF i)
    by_cases h : i=(D.pair k).disc
    · simpa only [if_pos h] using hVF
    · simp only [if_neg h]; exact isOpen_empty
  have hAG (i : ι) : IsOpen (AG i) := by
    apply IsOpen.union _ (hUG i)
    by_cases h : i=(D.pair k).sphere
    · simpa only [if_pos h] using hVG
    · simp only [if_neg h]; exact isOpen_empty
  have hK : Disjoint (W.wCore '' parabLens2D) (K ∪ ⋃ i, Set.range (P.boundary i).map) := by
    refine W.disj_K.mono_left ?_
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0],
      Metric.self_subset_thickening W.hrW_pos _ ⟨rfl,rfl,hp.1,hp.2.1,hp.2.2⟩,rfl⟩
  have hFcover (i : ι) (x : ClosedD2) (hm : (S.F₁ i).core x ∈ W.wCore '' parabLens2D) : x ∈ AF i := by
    obtain ⟨p,hp,he⟩ := hm
    by_cases hint : p ∈ parabLensInt2D
    · obtain ⟨j,hj⟩ := hcover p hint (Sum.inl (i,x)) he
      have h := hC j
      rw [hj] at h
      exact Or.inr h
    · have hmem := hboundary ⟨p,⟨hp,hint⟩,he⟩
      rcases hmem with ⟨t,ht⟩|⟨t,ht⟩
      · have hh := D.discArc_core_hit ht
        have hi := congrArg Prod.fst hh
        have hx := congrArg Prod.snd hh
        change (D.pair k).disc=i at hi
        subst i
        change D.α k t = x at hx
        rw [← hx]
        exact Or.inl (by simpa using hα ⟨t,rfl⟩)
      · obtain ⟨e,ht',hh⟩ := D.sphereArc_discCore_hit ht
        have hi := congrArg Prod.fst hh
        have hx := congrArg Prod.snd hh
        change (D.pair k).disc=i at hi
        subst i
        change (D.pair k).discPoint e = x at hx
        rw [← hx,← D.α_end]
        exact Or.inl (by simpa using hα ⟨endParam e,rfl⟩)
  have hGcover (i : ι) (u : SphereS2) (hm : (S.G₁ i).core u ∈ W.wCore '' parabLens2D) : u ∈ AG i := by
    obtain ⟨p,hp,he⟩ := hm
    by_cases hint : p ∈ parabLensInt2D
    · obtain ⟨j,hj⟩ := hcover p hint (Sum.inr (i,u)) he
      have h := hC j
      rw [hj] at h
      exact Or.inr h
    · have hmem := hboundary ⟨p,⟨hp,hint⟩,he⟩
      rcases hmem with ⟨t,ht⟩|⟨t,ht⟩
      · obtain ⟨e,ht',hh⟩ := D.discArc_sphereCore_hit ht
        have hi := congrArg Prod.fst hh
        have hu := congrArg Prod.snd hh
        change (D.pair k).sphere=i at hi
        subst i
        change (D.pair k).spherePoint e = u at hu
        rw [← hu,← D.β_end]
        exact Or.inl (by simpa using hβ ⟨endParam e,rfl⟩)
      · have hh := D.sphereArc_core_hit ht
        have hi := congrArg Prod.fst hh
        have hu := congrArg Prod.snd hh
        change (D.pair k).sphere=i at hi
        subst i
        change D.β k t = u at hu
        rw [← hu]
        exact Or.inl (by simpa using hβ ⟨t,rfl⟩)
  obtain ⟨Q,hQ,hKQ,hdis,hFC,hGC⟩ :=
    stage3_exists_closed_source_exclusion S hAF hAG hK hFcover hGcover
  refine ⟨Q,hQ,hKQ,hdis,?_,?_⟩
  · intro i x hx
    rcases hFC i x hx with hv|hu
    · have hi : i=(D.pair k).disc := by by_contra h; simpa [h] using hv
      subst i
      obtain ⟨q,h0,h1,he⟩ := hFv x (by simpa using hv)
      have htag := D.orientedDiscStripMap_unique_source k b q (by linarith) (by linarith) _ x he
      exact Or.inl ⟨rfl,q,h0,h1,he,htag.2⟩
    · exact Or.inr (hFm i x hu)
  · intro i u hu
    rcases hGC i u hu with hv|hf
    · have hi : i=(D.pair k).sphere := by by_contra h; simpa [h] using hv
      subst i
      obtain ⟨q,h1,h0,he⟩ := hGv u (by simpa using hv)
      have htag := D.sphereStripMap_unique_source k q (by linarith) (by linarith) _ u he
      exact Or.inl ⟨rfl,q,h1,h0,he,congrArg Prod.snd htag⟩
    · exact Or.inr (hGm i u hf)


#print axioms Stage3MixedWhitneyArcs.exists_actual_tagged_source_exclusion

end ActualExclusion
#print axioms stage3_exists_external_tagged_source_cover
end Poincare4DModern.Core
