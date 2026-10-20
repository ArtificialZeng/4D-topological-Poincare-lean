import NegativeTubePieces
import ActualForcedTailExcursion

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalOutsideTubePieces
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes
  ActualOriginalTransverseEndTubes RegularArcSubtube ActualForcedTailExcursion
variable {M:Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M]

/-- SAME actual transverse family plus genuinely positive NEGATIVE-LEVEL
subTube pieces. Every piece is a deterministic restriction of its parent. -/
structure NegativeLevelTubeFamily {f:M→ℝ}{a:ℝ}{N:ℕ}{D:Set M}
    {p q:Fin N→M}{γ:Fin N→ℝ→M}{V:Fin N→Set M}
    {T:∀i,RegularArcTube D (p i) (q i)}(B:TransverseTubeFamily f a D p q γ V T) where
  pieces : ∀i,NegativeTubePieces f a (V i) ((B.push i).outgoing (B.regions i).2.2)
  disjoint : Pairwise fun (x y:Σi:Fin N,Fin (pieces i).count)=>
    Disjoint (tubeRange ((pieces x.1).piece x.2)) (tubeRange ((pieces y.1).piece y.2))

/-- Actual finite-family assembly. Negative witnesses are only an intermediate
premise here; the original-R terminal derives them from physical separation. -/
theorem exists_negative_level_family_for_same_transverse_tubes
    {f:M→ℝ}(hf:ContMDiff 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) ∞ f)
    {a:ℝ}{N:ℕ}{D:Set M}{p q:Fin N→M}{γ:Fin N→ℝ→M}{V:Fin N→Set M}
    {T:∀i,RegularArcTube D (p i) (q i)}(B:TransverseTubeFamily f a D p q γ V T)
    (h0:∀i,a<f (p i))(h1:∀i,a<f (q i))
    (hneg:∀i,∃t∈Ioo (0:ℝ) 1,f (((B.push i).outgoing (B.regions i).2.2).center t)<a) :
    Nonempty (NegativeLevelTubeFamily B) := by
  classical
  have hex (i:Fin N) : Nonempty
      (NegativeTubePieces f a (V i) ((B.push i).outgoing (B.regions i).2.2)) :=
    exists_negative_tube_pieces hf a _ (B.outgoing_ranges i)
      ((B.push i).outgoing_transverse (B.regions i).2.2) (h0 i) (h1 i) (hneg i)
  let C := fun i=>(hex i).some
  exact ⟨⟨C,family_pieces_disjoint _ V C B.outgoing_disjoint⟩⟩

/-- Exact original chart, original normal labels, original radius and actual
ambient push are retained through every actual excursion restriction. -/
theorem NegativeLevelTubeFamily.original_map {f:M→ℝ}{a:ℝ}{N:ℕ}{D:Set M}
    {p q:Fin N→M}{γ:Fin N→ℝ→M}{V:Fin N→Set M}
    {T:∀i,RegularArcTube D (p i) (q i)}{B:TransverseTubeFamily f a D p q γ V T}
    (C:NegativeLevelTubeFamily B)(i:Fin N)(k:Fin (C.pieces i).count)
    (z:ClosedArcTubeDomain (T i).radius) :
    arcTubeMap 𝓘(ℝ,Euclidean4) ((C.pieces i).piece k).chart (T i).radius z=
      (B.push i).ambient ((T i).chart
        (affineTime ((C.pieces i).left k) ((C.pieces i).right k) z.1.val,z.2.val)) := rfl

theorem NegativeLevelTubeFamily.original_center {f:M→ℝ}{a:ℝ}{N:ℕ}{D:Set M}
    {p q:Fin N→M}{γ:Fin N→ℝ→M}{V:Fin N→Set M}
    {T:∀i,RegularArcTube D (p i) (q i)}{B:TransverseTubeFamily f a D p q γ V T}
    (C:NegativeLevelTubeFamily B)(i:Fin N)(k:Fin (C.pieces i).count)(t:ℝ) :
    ((C.pieces i).piece k).center t=(B.push i).ambient
      (γ i (affineTime ((C.pieces i).left k) ((C.pieces i).right k) t)) := by
  change (B.push i).ambient ((T i).center _)=(B.push i).ambient (γ i _)
  rw [B.original_center i]

open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
variable {P:Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U:Opens P}

/-- True one-way geometric inclusion. No converse is asserted: a deleted
compact raw-tail island may have height above this original level. -/
theorem original_below_level_not_retained (R:OriginalRealization U)(m:ℕ)
    (x:CappedCylinder (U:Set P))(hx:R.function x<R.inputs.level m) :
    x∉retainedSet R m := fun h=>(not_le_of_gt hx) h.1

/-- ONE j/k on BOTH original ends. Genuine distinct middle PHYSICAL retained
components force actual negative points internally, hence POSITIVE lists of
SAME outgoing NEGATIVE-LEVEL tube pieces. This covers exactly scalar f<a,
NOT the entire complement of retainedSet. Original level feet are not asserted
to belong to retainedSet. No witness/list/desired subTube is a final input. -/
theorem exists_original_negative_level_tube_pieces (R:OriginalRealization U) :
    ∃j k:ℕ→ℕ,j 0=0 ∧ StrictMono j ∧ (∀m:ℕ,∃n:ℕ,m<j n) ∧
      (∀n:ℕ,j n<k n ∧ k n<j (n+1)) ∧ ∀n:ℕ,
      (∀{N:ℕ}(p q:Fin N→P),Injective (FiniteDisjointRegularArcFamily.endpoint p q) →
        (∀i,bottom (U:Set P) (p i)∈retainedSet R (j (n+1))) →
        (∀i,bottom (U:Set P) (q i)∈connectedComponentIn (retainedSet R (j (n+1)))
          (bottom (U:Set P) (p i))) →
        (∀i,q i∉connectedComponentIn {z:P|bottom (U:Set P) z∈retainedSet R (k n)} (p i)) →
        ∃(γ:Fin N→ℝ→P)(V:Fin N→Set P)
          (T:∀i,RegularArcTube {z:P|bottom (U:Set P) z∈interior (retainedSet R (j n))}
            (p i) (q i))
          (B:TransverseTubeFamily R.bottom_function (R.inputs.level (k n))
            {z:P|bottom (U:Set P) z∈interior (retainedSet R (j n))} p q γ V T),
          Nonempty (NegativeLevelTubeFamily B)) ∧
      (∀{N:ℕ}(p q:Fin N→U),Injective (FiniteDisjointRegularArcFamily.endpoint p q) →
        (∀i,top (U:Set P) (p i)∈retainedSet R (j (n+1))) →
        (∀i,top (U:Set P) (q i)∈connectedComponentIn (retainedSet R (j (n+1)))
          (top (U:Set P) (p i))) →
        (∀i,q i∉connectedComponentIn {z:U|top (U:Set P) z∈retainedSet R (k n)} (p i)) →
        ∃(γ:Fin N→ℝ→U)(V:Fin N→Set U)
          (T:∀i,RegularArcTube {z:U|top (U:Set P) z∈interior (retainedSet R (j n))}
            (p i) (q i))
          (B:TransverseTubeFamily R.top_function (R.inputs.level (k n))
            {z:U|top (U:Set P) z∈interior (retainedSet R (j n))} p q γ V T),
          Nonempty (NegativeLevelTubeFamily B)) := by
  obtain ⟨j,k,hj0,hjmono,hjcofinal,hjk,hfamilies⟩ :=
    exists_original_interleaved_transverse_end_tubes R
  have hlevels : StrictMono R.inputs.level := strictMono_nat_of_lt_succ
    (fun m=>(R.inputs.lower m).trans (R.inputs.upper m))
  refine ⟨j,k,hj0,hjmono,hjcofinal,hjk,?_⟩
  intro n
  have hlt : R.inputs.level (k n)<R.inputs.level (j (n+1)) := hlevels (hjk n).2
  have hsub : retainedSet R (j (n+1))⊆retainedSet R (k n) :=
    original_retained_antitone R (hjk n).2.le
  constructor
  · intro N p q hend hp hq hsep
    obtain ⟨γ,V,T,⟨B⟩⟩ := (hfamilies n).1 p q hend hp hq
    let S := fun i=>(B.push i).outgoing (B.regions i).2.2
    have hheight (x:P)(hx:bottom (U:Set P) x∈retainedSet R (j (n+1))) :
        R.inputs.level (k n)<R.bottom_function x := by
      have hlo : R.inputs.level (j (n+1))≤R.function (bottom (U:Set P) x) := hx.1
      rw [R.bottom_baseline] at hlo
      exact hlt.trans_le hlo
    have hnegative (i:Fin N) : ∃t∈Ioo (0:ℝ) 1,
        R.bottom_function ((S i).center t)<R.inputs.level (k n) :=
      exists_bottom_negative_excursion R (k n) (p i) (q i) (S i).center
        (S i).smooth.continuous (S i).initial (S i).terminal
        (hsub (hp i)) (hsub (connectedComponentIn_subset _ _ (hq i))) (hsep i)
    refine ⟨γ,V,T,B,?_⟩
    exact exists_negative_level_family_for_same_transverse_tubes R.data.bottom_smooth B
      (fun i=>hheight _ (hp i))
      (fun i=>hheight _ (connectedComponentIn_subset _ _ (hq i))) hnegative
  · intro N p q hend hp hq hsep
    obtain ⟨γ,V,T,⟨B⟩⟩ := (hfamilies n).2 p q hend hp hq
    let S := fun i=>(B.push i).outgoing (B.regions i).2.2
    have hheight (x:U)(hx:top (U:Set P) x∈retainedSet R (j (n+1))) :
        R.inputs.level (k n)<R.top_function x := by
      have hlo : R.inputs.level (j (n+1))≤R.function (top (U:Set P) x) := hx.1
      rw [R.top_baseline] at hlo
      exact hlt.trans_le hlo
    have hnegative (i:Fin N) : ∃t∈Ioo (0:ℝ) 1,
        R.top_function ((S i).center t)<R.inputs.level (k n) :=
      exists_top_negative_excursion R (k n) (p i) (q i) (S i).center
        (S i).smooth.continuous (S i).initial (S i).terminal
        (hsub (hp i)) (hsub (connectedComponentIn_subset _ _ (hq i))) (hsep i)
    refine ⟨γ,V,T,B,?_⟩
    exact exists_negative_level_family_for_same_transverse_tubes R.data.top_smooth B
      (fun i=>hheight _ (hp i))
      (fun i=>hheight _ (connectedComponentIn_subset _ _ (hq i))) hnegative
end Poincare4D.ActualOriginalOutsideTubePieces
