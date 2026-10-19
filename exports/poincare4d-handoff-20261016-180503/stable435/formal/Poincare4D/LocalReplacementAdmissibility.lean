import Poincare4D.LocalReplacementSingular
import Poincare4D.FlatNeighborhoodOperations
import Poincare4D.FlatCellSelection
import Poincare4D.FlatAvoidance
import Mathlib.Topology.Constructions.SumProd

/-!
# Regularity and separation of the three replacement singular parts

The three sets are the explicit sets in the proved singular-partition formula.
Their sigma-compactness, flat neighborhoods, nowhere density, and mutual
closure separation are derived from the old parts and concrete cell geometry.
This module does not assume that the new parts are admissible.
-/

noncomputable section

open Set Metric Topology

namespace Poincare4D.LocalReplacementAdmissibility

universe u

section General

variable {Z : Type u} [TopologicalSpace Z]

/-- Each set misses the closure of the other. -/
def MutuallySeparated (S T : Set Z) : Prop :=
  Disjoint (closure S) T ∧ Disjoint S (closure T)

theorem MutuallySeparated.symm {S T : Set Z} (h : MutuallySeparated S T) :
    MutuallySeparated T S := ⟨h.2.symm, h.1.symm⟩

theorem MutuallySeparated.mono {S T S' T' : Set Z} (h : MutuallySeparated S T)
    (hS : S' ⊆ S) (hT : T' ⊆ T) : MutuallySeparated S' T' :=
  ⟨h.1.mono (closure_mono hS) hT, h.2.mono hS (closure_mono hT)⟩

theorem MutuallySeparated.union_left {S T R : Set Z}
    (hS : MutuallySeparated S T) (hR : MutuallySeparated R T) :
    MutuallySeparated (S ∪ R) T := by
  constructor
  · rw [closure_union, disjoint_union_left]
    exact ⟨hS.1, hR.1⟩
  · exact disjoint_union_left.mpr ⟨hS.2, hR.2⟩

theorem MutuallySeparated.union_right {S T R : Set Z}
    (hS : MutuallySeparated S T) (hR : MutuallySeparated S R) :
    MutuallySeparated S (T ∪ R) := (hS.symm.union_left hR.symm).symm

/-- Continuous maps pull mutual closure separation back to their sources. -/
theorem MutuallySeparated.preimage {X : Type*} [TopologicalSpace X]
    {S T : Set Z} (h : MutuallySeparated S T) {r : X → Z} (hr : Continuous r) :
    MutuallySeparated (r ⁻¹' S) (r ⁻¹' T) := by
  have hS : closure (r ⁻¹' S) ⊆ r ⁻¹' closure S :=
    closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage hr)
  have hT : closure (r ⁻¹' T) ⊆ r ⁻¹' closure T :=
    closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage hr)
  exact ⟨(h.1.preimage r).mono_left hS, (h.2.preimage r).mono_right hT⟩

/-- The two separated pieces are genuinely clopen in their union. This is the
topological gluing condition, derived from closure separation. -/
theorem relative_isClopen {S T : Set Z} (h : MutuallySeparated S T) :
    IsClopen (Subtype.val ⁻¹' S : Set ↥(S ∪ T)) := by
  have hclosedEq : (Subtype.val ⁻¹' S : Set ↥(S ∪ T)) = Subtype.val ⁻¹' closure S := by
    ext x
    constructor
    · exact fun hx => subset_closure hx
    · intro hx
      rcases x.property with hxS | hxT
      · exact hxS
      · exact False.elim (disjoint_left.mp h.1 hx hxT)
  have hopenEq : (Subtype.val ⁻¹' S : Set ↥(S ∪ T)) = Subtype.val ⁻¹' (closure T)ᶜ := by
    ext x
    constructor
    · exact fun hx => fun hc => disjoint_left.mp h.2 hx hc
    · intro hx
      exact x.property.resolve_right (fun hxT => hx (subset_closure hxT))
  constructor
  · rw [hclosedEq]
    exact isClosed_closure.preimage continuous_subtype_val
  · rw [hopenEq]
    exact isClosed_closure.isOpen_compl.preimage continuous_subtype_val

/-- A union of mutually separated subspaces is actually homeomorphic to their
topological disjoint sum. Its inverse continuity follows from the proved
relative open embeddings, rather than from a set-theoretic bijection alone. -/
def separatedUnionHomeomorph {S T : Set Z} (h : MutuallySeparated S T) :
    S ⊕ T ≃ₜ ↥(S ∪ T) := by
  classical
  let e : S ⊕ T ≃ ↥(S ∪ T) := (Equiv.Set.union (h.1.mono_left subset_closure)).symm
  have hc : Continuous e := by
    apply continuous_sum_dom.mpr
    exact ⟨continuous_subtype_val.subtype_mk _, continuous_subtype_val.subtype_mk _⟩
  have hopenS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ T)) := (relative_isClopen h).isOpen
  have hopenT : IsOpen (Subtype.val ⁻¹' T : Set ↥(S ∪ T)) := by
    have heq : (Subtype.val ⁻¹' T : Set ↥(S ∪ T)) = Subtype.val ⁻¹' (closure S)ᶜ := by
      ext x
      constructor
      · exact fun hx => fun hc => disjoint_left.mp h.1 hc hx
      · intro hx
        exact x.property.resolve_left (fun hxS => hx (subset_closure hxS))
    rw [heq]
    exact isClosed_closure.isOpen_compl.preimage continuous_subtype_val
  have ho : IsOpenMap e := by
    apply isOpenMap_sum.mpr
    exact ⟨(IsOpenEmbedding.inclusion subset_union_left hopenS).isOpenMap,
      (IsOpenEmbedding.inclusion subset_union_right hopenT).isOpenMap⟩
  exact e.toHomeomorphOfContinuousOpen hc ho

/-- Actual homeomorphisms on two separated inverse-image pieces glue to an
actual homeomorphism on their full union. Both relative clopen decompositions
are proved from the continuous base maps and base-set separation. -/
def gluePreimageHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {r : X → Z} {s : Y → Z} (hr : Continuous r) (hs : Continuous s)
    {C D : Set Z} (hCD : MutuallySeparated C D)
    (kC : (r ⁻¹' C) ≃ₜ (s ⁻¹' C)) (kD : (r ⁻¹' D) ≃ₜ (s ⁻¹' D)) :
    (r ⁻¹' (C ∪ D)) ≃ₜ (s ⁻¹' (C ∪ D)) :=
  ((separatedUnionHomeomorph (hCD.preimage hr)).symm.trans (kC.sumCongr kD)).trans
    (separatedUnionHomeomorph (hCD.preimage hs))

@[simp] theorem gluePreimageHomeomorph_apply_left
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {r : X → Z} {s : Y → Z} (hr : Continuous r) (hs : Continuous s)
    {C D : Set Z} (hCD : MutuallySeparated C D)
    (kC : (r ⁻¹' C) ≃ₜ (s ⁻¹' C)) (kD : (r ⁻¹' D) ≃ₜ (s ⁻¹' D)) (x : r ⁻¹' C) :
    (gluePreimageHomeomorph hr hs hCD kC kD ⟨x.1, Or.inl x.2⟩).1 = (kC x).1 := by
  classical
  change ((Equiv.Set.union ((hCD.preimage hs).1.mono_left subset_closure)).symm
    (Sum.map kC kD ((Equiv.Set.union ((hCD.preimage hr).1.mono_left subset_closure))
      ⟨x.1, Or.inl x.2⟩))).1 = (kC x).1
  rw [Equiv.Set.union_apply_left _ x.2]
  rfl

@[simp] theorem gluePreimageHomeomorph_apply_right
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {r : X → Z} {s : Y → Z} (hr : Continuous r) (hs : Continuous s)
    {C D : Set Z} (hCD : MutuallySeparated C D)
    (kC : (r ⁻¹' C) ≃ₜ (s ⁻¹' C)) (kD : (r ⁻¹' D) ≃ₜ (s ⁻¹' D)) (x : r ⁻¹' D) :
    (gluePreimageHomeomorph hr hs hCD kC kD ⟨x.1, Or.inr x.2⟩).1 = (kD x).1 := by
  classical
  change ((Equiv.Set.union ((hCD.preimage hs).1.mono_left subset_closure)).symm
    (Sum.map kC kD ((Equiv.Set.union ((hCD.preimage hr).1.mono_left subset_closure))
      ⟨x.1, Or.inr x.2⟩))).1 = (kD x).1
  rw [Equiv.Set.union_apply_right _ x.2]
  rfl

/-- The old protected common-part homeomorphism and the actual new core
homeomorphism glue on their whole union. Relative clopen separation, and hence
continuity of the gluing, is derived from the old `A`/`C` separation. -/
def localReplacementCommonHomeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (r : X → Z) (s : Y → Z) (B B' U A C : Set Z) (i : Z ≃ₜ Z)
    (j : {x : X // r x ∈ B'} ≃ₜ {y : Y // s y ∈ B})
    (hr : Continuous r) (hnew : Continuous (localReplacementBase r s B B' i j))
    (hUB : U ⊆ B) (hiU : ∀ a ∈ U, i a = a) (hiB : i '' B = B')
    (hCB : Disjoint C B) (hAC : MutuallySeparated A C)
    (kC : (r ⁻¹' C) ≃ₜ (s ⁻¹' C)) :
    (r ⁻¹' (C ∪ (A ∩ U))) ≃ₜ
      ((localReplacementBase r s B B' i j) ⁻¹' (C ∪ (A ∩ U))) :=
  gluePreimageHomeomorph hr hnew (hAC.symm.mono Subset.rfl inter_subset_left)
    (localReplacementProtectedHomeomorph r s B B' i j hiB C hCB kC)
    (localReplacementCoreHomeomorph r s B B' i j U (A ∩ U)
      inter_subset_right hUB hiU hiB)

/-- A closed support avoiding the other set's closure supplies both directions
of separation for all subsets of the support. -/
theorem mutuallySeparated_of_closed_support {B F : Set Z} (hB : IsClosed B)
    (hBF : Disjoint B (closure F)) : MutuallySeparated B F := by
  refine ⟨?_, hBF⟩
  rw [hB.closure_eq]
  exact hBF.mono_right subset_closure

/-- A boundary avoiding `E` puts every retained `E` point
strictly inside the retaining region. -/
theorem core_subset_interior {E U : Set Z}
    (hboundary : Disjoint (frontier U) E) : E ∩ U ⊆ interior U := by
  intro x hx
  by_contra hnot
  exact disjoint_left.mp hboundary
    ((mem_frontier_iff_notMem_interior hx.2).mpr hnot) hx.1

/-- Closedness of the retaining region and strict interior containment of the
core separate every outside part from that core, in both closure directions. -/
theorem mutuallySeparated_outside_core {T R U : Set Z} (hU : IsClosed U)
    (hT : T ⊆ Uᶜ) (hR : R ⊆ interior U) : MutuallySeparated T R := by
  have hclT : closure T ⊆ (interior U)ᶜ :=
    closure_minimal (fun x hx hxin => hT hx (interior_subset hxin))
      isOpen_interior.isClosed_compl
  have hclR : closure R ⊆ U := closure_minimal (hR.trans interior_subset) hU
  exact ⟨disjoint_left.mpr (fun x hxT hxR => hclT hxT (hR hxR)),
    disjoint_left.mpr (fun x hxT hxR => hT hxT (hclR hxR))⟩

/-- A compact decomposition may be intersected with a closed set termwise. -/
theorem isSigmaCompact_inter_closed {S U : Set Z} (hS : IsSigmaCompact S)
    (hU : IsClosed U) : IsSigmaCompact (S ∩ U) := by
  obtain ⟨K, hK, hKS⟩ := hS
  refine ⟨fun n => K n ∩ U, fun n => (hK n).inter_right hU, ?_⟩
  rw [← iUnion_inter, hKS]

/-- A finite union of sigma-compact sets is sigma-compact. -/
theorem isSigmaCompact_union {S T : Set Z} (hS : IsSigmaCompact S)
    (hT : IsSigmaCompact T) : IsSigmaCompact (S ∪ T) := by
  obtain ⟨K, hK, hKS⟩ := hS
  obtain ⟨L, hL, hLT⟩ := hT
  refine ⟨fun n => K n ∪ L n, fun n => (hK n).union (hL n), ?_⟩
  rw [iUnion_union_distrib, hKS, hLT]

/-- The three regularity properties needed for each singular part. -/
def RegularPart (S : Set Z) : Prop :=
  IsSigmaCompact S ∧ HasFlatCellNeighborhoods S ∧ IsNowhereDense S

theorem RegularPart.union {S T : Set Z} (hS : RegularPart S) (hT : RegularPart T)
    (hsep : MutuallySeparated S T) : RegularPart (S ∪ T) :=
  ⟨isSigmaCompact_union hS.1 hT.1,
    hS.2.1.union_of_mutually_separated hT.2.1 hsep.1 hsep.2,
    hS.2.2.union hT.2.2⟩

/-- Retaining the closed core preserves all three part properties. -/
theorem RegularPart.inter_closed {S U : Set Z} (hS : RegularPart S) (hU : IsClosed U) :
    RegularPart (S ∩ U) :=
  ⟨isSigmaCompact_inter_closed hS.1 hU, hS.2.1.mono inter_subset_left,
    IsNowhereDense.mono inter_subset_left hS.2.2⟩

/-- An actual ambient homeomorphism preserves the three properties. -/
theorem RegularPart.preimage {S : Set Z} (hS : RegularPart S) (i : Z ≃ₜ Z) :
    RegularPart (i ⁻¹' S) := by
  refine ⟨i.isSigmaCompact_preimage.mpr hS.1, hS.2.1.preimage i, ?_⟩
  have h := i.symm.isInducing.isNowhereDense_image hS.2.2
  simpa only [i.image_symm] using h

/-- Concrete containment of the old singular closure in the expanded cell
puts its transported values in the original closed cell. -/
theorem preimage_subset_cell {E B : Set Z} (i : Z ≃ₜ Z)
    (hEB : closure E ⊆ interior (i '' B)) : i ⁻¹' E ⊆ B := by
  intro x hx
  obtain ⟨b, hb, hbx⟩ := interior_subset (hEB (subset_closure hx))
  exact (i.injective hbx) ▸ hb

end General

section Metric

variable {Z : Type u} [MetricSpace Z]

/-- Removing a closed retaining region preserves all three part properties. -/
theorem RegularPart.sdiff_closed {S U : Set Z} (hS : RegularPart S) (hU : IsClosed U) :
    RegularPart (S \ U) := by
  refine ⟨?_, hS.2.1.mono sdiff_subset, IsNowhereDense.mono sdiff_subset hS.2.2⟩
  simpa only [sdiff_eq] using FlatAvoidance.isSigmaCompact_inter_open hS.1 hU.isOpen_compl

/-- All regularity and separation obligations for the three explicit new
singular parts follow from old part data and the actual cell/perturbation
geometry. The hypotheses do not assert regularity of any new part. -/
theorem replacement_parts_regular_and_separated
    {A Beta C B U : Set Z} (i : Z ≃ₜ Z)
    (hA : RegularPart A) (hBeta : RegularPart Beta) (hC : RegularPart C)
    (hABeta : MutuallySeparated A Beta)
    (hAC : MutuallySeparated A C) (hBetaC : MutuallySeparated Beta C)
    (hB : IsClosed B) (hU : IsClosed U)
    (hboundary : Disjoint (frontier U) (A ∪ C))
    (hBF : Disjoint B (closure (Beta ∪ C)))
    (hEB : closure (A ∪ C) ⊆ interior (i '' B))
    (hperturb : MutuallySeparated ((A ∪ C) \ U) ((i ⁻¹' (A ∪ C)) \ U)) :
    RegularPart (A \ U) ∧
    RegularPart (Beta ∪ ((i ⁻¹' (A ∪ C)) \ U)) ∧
    RegularPart (C ∪ (A ∩ U)) ∧
    MutuallySeparated (A \ U) (Beta ∪ ((i ⁻¹' (A ∪ C)) \ U)) ∧
    MutuallySeparated (A \ U) (C ∪ (A ∩ U)) ∧
    MutuallySeparated (Beta ∪ ((i ⁻¹' (A ∪ C)) \ U)) (C ∪ (A ∩ U)) := by
  let P : Set Z := (i ⁻¹' (A ∪ C)) \ U
  have hP : RegularPart P := ((hA.union hC hAC).preimage i).sdiff_closed hU
  have hPB : P ⊆ B := sdiff_subset.trans (preimage_subset_cell i hEB)
  have hPF : MutuallySeparated P (Beta ∪ C) :=
    (mutuallySeparated_of_closed_support hB hBF).mono hPB Subset.rfl
  have hBetaP : MutuallySeparated Beta P :=
    (hPF.mono Subset.rfl subset_union_left).symm
  have hPC : MutuallySeparated P C := hPF.mono Subset.rfl subset_union_right
  have hcoreInt : A ∩ U ⊆ interior U := fun x hx =>
    core_subset_interior hboundary ⟨Or.inl hx.1, hx.2⟩
  have hAoutCore : MutuallySeparated (A \ U) (A ∩ U) :=
    mutuallySeparated_outside_core hU (fun _ hx => hx.2) hcoreInt
  have hPCore : MutuallySeparated P (A ∩ U) :=
    mutuallySeparated_outside_core hU (fun _ hx => hx.2) hcoreInt
  have hCCore : MutuallySeparated C (A ∩ U) :=
    hAC.symm.mono Subset.rfl inter_subset_left
  have hBetaCore : MutuallySeparated Beta (A ∩ U) :=
    hABeta.symm.mono Subset.rfl inter_subset_left
  have hAoutP : MutuallySeparated (A \ U) P :=
    hperturb.mono (fun _ hx => ⟨Or.inl hx.1, hx.2⟩) Subset.rfl
  exact ⟨hA.sdiff_closed hU, hBeta.union hP hBetaP,
    hC.union (hA.inter_closed hU) hCCore,
    (hABeta.mono sdiff_subset Subset.rfl).union_right hAoutP,
    (hAC.mono sdiff_subset Subset.rfl).union_right hAoutCore,
    (hBetaC.union_right hBetaCore).union_left (hPC.union_right hPCore)⟩

end Metric

end Poincare4D.LocalReplacementAdmissibility
