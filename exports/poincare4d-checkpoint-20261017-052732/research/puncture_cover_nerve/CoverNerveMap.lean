import Mathlib.Topology.PartitionOfUnity
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Geometry.Convex.ConvexSpace.Topology

/-! The actual finite-face barycentric map of a subordinate partition of unity.
The ambient infinite simplex carries Mathlib's coinduced finite-simplex topology,
not the product topology on coordinates. Local finite-face factorization proves
continuity into that topology. No nerve equivalence or CW structure is assumed. -/

noncomputable section
set_option autoImplicit false

open Set Topology Filter Function Convexity
open scoped BigOperators

namespace Poincare4D.PunctureCoverNerve

universe u v

/-- Nonempty finite sets of cover indices whose members have a common point. -/
def nerve {ι : Type u} {X : Type v} (U : ι → Set X) : PreAbstractSimplicialComplex ι where
  faces := {s | s.Nonempty ∧ ∃ x, ∀ i ∈ s, x ∈ U i}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, ?_⟩
    intro t hts ht
    obtain ⟨x, hx⟩ := hs.2
    exact ⟨ht, x, fun i hi => hx i (hts hi)⟩

/-- If every cover member is nonempty, its nerve contains every singleton. -/
def abstractNerve {ι : Type u} {X : Type v} (U : ι → Set X)
    (hne : ∀ i, (U i).Nonempty) : AbstractSimplicialComplex ι where
  toPreAbstractSimplicialComplex := nerve U
  singleton_mem i := by
    obtain ⟨x, hx⟩ := hne i
    exact ⟨Finset.singleton_nonempty i, x, fun j hj => by simpa using
      (Finset.mem_singleton.mp hj) ▸ hx⟩

/-- A concrete barycentric carrier inside Mathlib's genuine weak infinite simplex.
No `CWComplex` instance is supplied by this definition. -/
def Realization {ι : Type u} (K : PreAbstractSimplicialComplex ι) :=
  {t : StdSimplex ℝ ι // t.weights.support ∈ K}

instance realizationTopologicalSpace {ι : Type u} (K : PreAbstractSimplicialComplex ι) :
    TopologicalSpace (Realization K) :=
  inferInstanceAs (TopologicalSpace {t : StdSimplex ℝ ι // t.weights.support ∈ K})

def simplex {ι : Type u} {X : Type v} [TopologicalSpace X]
    (ρ : PartitionOfUnity ι X univ) (x : X) : StdSimplex ℝ ι where
  weights := Finsupp.ofSupportFinite (fun i => ρ i x) (ρ.locallyFinite.point_finite x)
  nonneg i := ρ.nonneg i x
  total := by
    change ∑ i ∈ ρ.finsupport x, ρ i x = 1
    exact ρ.sum_finsupport (mem_univ x)

@[simp] theorem simplex_weights {ι : Type u} {X : Type v} [TopologicalSpace X]
    (ρ : PartitionOfUnity ι X univ) (x : X) (i : ι) : (simplex ρ x).weights i = ρ i x := rfl

@[simp] theorem simplex_support {ι : Type u} {X : Type v} [TopologicalSpace X]
    (ρ : PartitionOfUnity ι X univ) (x : X) :
    (simplex ρ x).weights.support = ρ.finsupport x := rfl

theorem simplex_support_face {ι : Type u} {X : Type v} [TopologicalSpace X]
    (U : ι → Set X) (ρ : PartitionOfUnity ι X univ) (hρ : ρ.IsSubordinate U) (x : X) :
    (simplex ρ x).weights.support ∈ nerve U := by
  refine ⟨(simplex ρ x).support_weights_nonempty, x, ?_⟩
  intro i hi
  exact hρ i (subset_closure (show x ∈ support (ρ i) from
    (Finsupp.mem_support_iff.mp hi)))

/-- The closed-support face at a point controls all nearby active indices. -/
theorem fintsupport_face {ι : Type u} {X : Type v} [TopologicalSpace X]
    (U : ι → Set X) (ρ : PartitionOfUnity ι X univ) (hρ : ρ.IsSubordinate U) (x : X) :
    ρ.fintsupport x ∈ nerve U := by
  obtain ⟨i, hi⟩ := (simplex ρ x).support_weights_nonempty
  refine ⟨⟨i, ρ.finsupport_subset_fintsupport x hi⟩, x, ?_⟩
  intro j hj
  exact hρ j ((ρ.mem_fintsupport_iff x j).mp hj)

/-- Every closed-support index at `x` labels a cover set containing `x`. -/
theorem fintsupport_common_point {ι : Type u} {X : Type v} [TopologicalSpace X]
    (U : ι → Set X) (ρ : PartitionOfUnity ι X univ) (hρ : ρ.IsSubordinate U) (x : X) :
    ∀ i ∈ ρ.fintsupport x, x ∈ U i := by
  intro i hi
  exact hρ i ((ρ.mem_fintsupport_iff x i).mp hi)

/-- Restrict the actual weights to a single finite face on a neighborhood
where all active weights lie in that face. -/
def localSimplex {ι : Type u} {X : Type v} [TopologicalSpace X]
    (ρ : PartitionOfUnity ι X univ) (s : Finset ι) (V : Set X)
    (hV : ∀ y : V, ρ.finsupport y.val ⊆ s) (y : V) : StdSimplex ℝ s where
  weights := Finsupp.equivFunOnFinite.symm (fun i : s => ρ i.val y.val)
  nonneg i := by simpa using ρ.nonneg i.val y.val
  total := by
    classical
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    change (∑ i : s, ρ i.val y.val) = 1
    exact (Finset.sum_coe_sort s (fun i => ρ i y.val)).trans
      (ρ.sum_finsupport' (mem_univ y.val) (hV y))

theorem continuous_localSimplex {ι : Type u} {X : Type v} [TopologicalSpace X]
    (ρ : PartitionOfUnity ι X univ) (s : Finset ι) (V : Set X)
    (hV : ∀ y : V, ρ.finsupport y.val ⊆ s) : Continuous (localSimplex ρ s V hV) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ s).continuous_iff]
  exact continuous_pi fun i => (ρ i.val).continuous.comp continuous_subtype_val

theorem map_localSimplex {ι : Type u} {X : Type v} [TopologicalSpace X]
    (ρ : PartitionOfUnity ι X univ) (s : Finset ι) (V : Set X)
    (hV : ∀ y : V, ρ.finsupport y.val ⊆ s) (y : V) :
    StdSimplex.map Subtype.val (localSimplex ρ s V hV y) = simplex ρ y.val := by
  classical
  apply StdSimplex.ext
  ext i
  change Finsupp.mapDomain Subtype.val (localSimplex ρ s V hV y).weights i = ρ i y.val
  by_cases hi : i ∈ s
  · exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ ⟨i, hi⟩
  · rw [Finsupp.mapDomain_of_notMem_range _ i (by simpa using hi)]
    symm
    by_contra hne
    exact hi (hV y ((ρ.mem_finsupport y.val).mpr hne))

theorem exists_local_face_factorization {ι : Type u} {X : Type v} [TopologicalSpace X]
    (U : ι → Set X) (ρ : PartitionOfUnity ι X univ) (hρ : ρ.IsSubordinate U) (x : X) :
    ∃ (s : Finset ι), s ∈ nerve U ∧
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
        ∃ L : C(V, StdSimplex ℝ s),
          ∀ y : V, StdSimplex.map Subtype.val (L y) = simplex ρ y.val := by
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp (ρ.eventually_finsupport_subset x)
  let hv (y : V) : ρ.finsupport y.val ⊆ ρ.fintsupport x := hV y.property
  exact ⟨ρ.fintsupport x, fintsupport_face U ρ hρ x, V, hVo, hxV,
    ⟨localSimplex ρ _ V hv, continuous_localSimplex ρ _ V hv⟩,
    fun y => map_localSimplex ρ _ V hv y⟩

/-- Continuity is into the genuine coinduced finite-simplex topology. -/
theorem continuous_simplex {ι : Type u} {X : Type v} [TopologicalSpace X]
    (ρ : PartitionOfUnity ι X univ) : Continuous (simplex ρ) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp (ρ.eventually_finsupport_subset x)
  let hv (y : V) : ρ.finsupport y.val ⊆ ρ.fintsupport x := hV y.property
  have hc : Continuous (fun y : V => StdSimplex.map Subtype.val (localSimplex ρ _ V hv y)) :=
    (StdSimplex.continuous_map ℝ Subtype.val).comp (continuous_localSimplex ρ _ V hv)
  have hr : Continuous (fun y : V => simplex ρ y.val) :=
    hc.congr (fun y => map_localSimplex ρ _ V hv y)
  exact (continuousOn_iff_continuous_domRestrict.mpr hr).continuousAt (hVo.mem_nhds hxV)

def barycentricMap {ι : Type u} {X : Type v} [TopologicalSpace X]
    (U : ι → Set X) (ρ : PartitionOfUnity ι X univ) (hρ : ρ.IsSubordinate U) :
    C(X, Realization (nerve U)) :=
  ⟨fun x => ⟨simplex ρ x, simplex_support_face U ρ hρ x⟩,
    (continuous_simplex ρ).subtype_mk _⟩

@[simp] theorem barycentricMap_weights {ι : Type u} {X : Type v} [TopologicalSpace X]
    (U : ι → Set X) (ρ : PartitionOfUnity ι X univ) (hρ : ρ.IsSubordinate U)
    (x : X) (i : ι) : ((barycentricMap U ρ hρ x).val).weights i = ρ i x := rfl

theorem barycentricMap_nonneg {ι : Type u} {X : Type v} [TopologicalSpace X]
    (U : ι → Set X) (ρ : PartitionOfUnity ι X univ) (hρ : ρ.IsSubordinate U)
    (x : X) (i : ι) : 0 ≤ ((barycentricMap U ρ hρ x).val).weights i :=
  ρ.nonneg i x

theorem barycentricMap_total {ι : Type u} {X : Type v} [TopologicalSpace X]
    (U : ι → Set X) (ρ : PartitionOfUnity ι X univ) (hρ : ρ.IsSubordinate U) (x : X) :
    ((barycentricMap U ρ hρ x).val).weights.sum (fun _ r => r) = 1 :=
  (simplex ρ x).total

/-- Active vertices have the original point as a common cover point. -/
theorem barycentricMap_active_mem {ι : Type u} {X : Type v} [TopologicalSpace X]
    (U : ι → Set X) (ρ : PartitionOfUnity ι X univ) (hρ : ρ.IsSubordinate U)
    (x : X) (i : ι) (hi : ((barycentricMap U ρ hρ x).val).weights i ≠ 0) : x ∈ U i :=
  hρ i (subset_closure hi)

end Poincare4D.PunctureCoverNerve
