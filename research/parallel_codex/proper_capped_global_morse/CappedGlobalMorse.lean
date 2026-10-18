import RelativeGlobalMorse
import BoundaryCompatibleSeed
import VerticalMorse

/-! One genuine global proper Morse function on the literal capped W,
with prescribed close smooth functions on both complete ends. The normal
forms, boundary neighborhood and stationary interior correction are produced.
Existence of a compatible smoothing on the original puncture remains separate. -/
noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.CappedGlobalMorse
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Morse ProperCobordism
open BoundaryCompatibleSeed RelativeGlobalMorse ProperVerticalMorse
universe u
variable {P : Type u} [TopologicalSpace P] [T2Space P]
  [ChartedSpace Euclidean4 P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
  [SecondCountableTopology P] (U : Opens P)
local instance : ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1))
    (CappedCylinder (U : Set P)) := CappedBoundary.cappedChartedSpace U
local instance : IsManifold ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞
    (CappedCylinder (U : Set P)) := CappedBoundary.isManifold_capped U

/-- Actual whole-W construction, with no boundaryless premise. End functions
are kept exactly; hence their previously proved global Morse properties can
be transported through the two final function equalities. -/
theorem exists_global_morse_with_prescribed_ends
    {f : W U → ℝ}
    (hf : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ f)
    (hp : IsProperMap f) (fBottom : P → ℝ) (fTop : U → ℝ)
    (hfBottom : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ fBottom)
    (hfTop : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ fTop)
    (hBottom : ∀ x, dist (fBottom x) (f (bottom (U : Set P) x)) < 1)
    (hTop : ∀ x, dist (fTop x) (f (top (U : Set P) x)) < 1) :
    ∃ g : W U → ℝ,
      ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g ∧
      IsProperMap g ∧ (∀ z, dist (g z) (f z) < 3) ∧
      (∀z,IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g z →
        IsNondegenerateCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g z) ∧
      g ∘ bottom (U : Set P) = fBottom ∧ g ∘ top (U : Set P) = fTop ∧
      (∃ O : Set (W U),IsOpen O ∧
        ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary (W U) ⊆ O ∧
        ∀z∈O,¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g z) ∧
      (∀K : Set (W U),IsCompact K →
        {z | z∈K ∧ IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g z}.Finite) ∧
      ∃ NB NT : Set (W U),IsOpen NB ∧ IsOpen NT ∧
        range (bottom (U : Set P)) ⊆ NB ∧ range (top (U : Set P)) ⊆ NT ∧
        EqOn g (bottomForm U fBottom) NB ∧
        (∀z∈NT,z.val.1∈U) ∧ EqOn g (topForm U fTop) NT := by
  let I := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  let : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Euclidean4 P
  let : LocallyCompactSpace (W U) := (isOpen_capped U.isOpen).locallyCompactSpace
  let : SigmaCompactSpace (W U) := inferInstance
  obtain ⟨s,hs,hps,hclose,NB,NT,hNB,hNT,hBottomNB,hTopNT,_,heB,hTU,heT,hsB,hsT⟩ :=
    exists_boundary_compatible_seed U hf hp fBottom fTop hfBottom hfTop hBottom hTop
  have hN : IsOpen (NB ∪ NT) := hNB.union hNT
  have hBN : I.boundary (W U) ⊆ NB ∪ NT := by
    change ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary (W U) ⊆ _
    rw [CappedBoundary.boundary_eq_ends]
    exact union_subset_union hBottomNB hTopNT
  have hsNC : ∀z∈NB ∪ NT,¬IsCriticalPointAt I s z := by
    intro z hz
    rcases hz with hz | hz
    · apply capped_bottom_germ_noncritical U hs fBottom z
      exact heB.eventuallyEq_of_mem (hNB.mem_nhds hz)
    · apply capped_top_germ_noncritical U hs fTop z (hTU z hz)
      exact heT.eventuallyEq_of_mem (hNT.mem_nhds hz)
  obtain ⟨g,hg,hpg,hgs,hgm,O,hO,hBO,hOs⟩ :=
    exists_global_proper_morse_preserving_boundary hs hps hN hBN
      (fun z hz _ hc => (hsNC z hz hc).elim)
  have hgNC : ∀z∈O ∩ (NB ∪ NT),¬IsCriticalPointAt I g z := by
    intro z hz hc
    have heq : g =ᶠ[𝓝 z] s := hOs.eventuallyEq_of_mem (hO.mem_nhds hz.1)
    exact hsNC z hz.2 (heq.mfderiv_eq.symm.trans hc)
  have hBO' : I.boundary (W U) ⊆ O ∩ (NB ∪ NT) :=
    subset_inter hBO hBN
  have hM (z : W U) : IsCriticalPointAt I g z → IsNondegenerateCriticalPointAt I g z := by
    by_cases hz : I.IsInteriorPoint z
    · exact hgm z hz
    · intro hc
      exact (hgNC z (hBO' ((I.isBoundaryPoint_iff_not_isInteriorPoint z).mpr hz)) hc).elim
  refine ⟨g,hg,hpg,?_,hM,?_,?_,⟨O ∩ (NB ∪ NT),hO.inter hN,hBO',hgNC⟩,?_,?_⟩
  · intro z
    exact (dist_triangle (g z) (s z) (f z)).trans_lt
      (by linarith [hgs z,hclose z])
  · funext x
    have hxB : bottom (U : Set P) x ∈ I.boundary (W U) := by
      change bottom (U : Set P) x ∈ ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary (W U)
      rw [CappedBoundary.boundary_eq_ends]
      exact Or.inl (mem_range_self x)
    exact (hOs (hBO hxB)).trans (congrFun hsB x)
  · funext x
    have hxT : top (U : Set P) x ∈ I.boundary (W U) := by
      change top (U : Set P) x ∈ ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary (W U)
      rw [CappedBoundary.boundary_eq_ends]
      exact Or.inr (mem_range_self x)
    exact (hOs (hBO hxT)).trans (congrFun hsT x)
  · intro K hK
    have hKI : ∀z∈K \ (O ∩ (NB ∪ NT)),I.IsInteriorPoint z := by
      intro z hz
      by_contra hn
      exact hz.2 (hBO' ((I.isBoundaryPoint_iff_not_isInteriorPoint z).mpr hn))
    have hfin := finite_criticalPoints_inter_of_isCompact hg
      (hK.inter_right (hO.inter hN).isClosed_compl) hKI (fun z _ => hM z)
    apply hfin.subset
    intro z hz
    exact ⟨⟨hz.1,fun hn => hgNC z hn hz.2⟩,hz.2⟩
  · refine ⟨O ∩ NB,O ∩ NT,hO.inter hNB,hO.inter hNT,?_,?_,?_,?_,?_⟩
    · intro z hz
      refine ⟨hBO ?_,hBottomNB hz⟩
      change z∈((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary (W U)
      rw [CappedBoundary.boundary_eq_ends]
      exact Or.inl hz
    · intro z hz
      refine ⟨hBO ?_,hTopNT hz⟩
      change z∈((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary (W U)
      rw [CappedBoundary.boundary_eq_ends]
      exact Or.inr hz
    · intro z hz
      exact (hOs hz.1).trans (heB hz.2)
    · intro z hz
      exact hTU z hz.2
    · intro z hz
      exact (hOs hz.1).trans (heT hz.2)

end Poincare4D.CappedGlobalMorse
