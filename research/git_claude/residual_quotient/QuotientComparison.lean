import ResidualRegions

/-!
# CL-ACTUAL-RESIDUAL-QUOTIENT, CP1 (generic): comparison of two EXISTING nonshrinking decomposition quotients

Root dispatch `8b41c350a`. A `Comparison` consists of:
- actual and standard EXISTING library `Regions` with the same parent map (`NestedDecomposition`);
- a supported family (design complement) whose source and target sets are the level unions of the regions;
- the same-label setwise image law at every depth `≤ D`;
- strict nesting of both region systems.

There is NO shrinking, nullity, or desired-map hypothesis. The quotient maps and equivalences are the PRE-EXISTING
`quotientMap` and `Related`.

* `fwdFun` sends an actual exterior point to the standard class of the exterior homeomorphism, and an actual residual
  point to the standard `endPoint` of its unique branch (library `exists_unique_branch`). It respects `Related`.
  **`continuous_fwdFun`** is proved as follows:
  - on the exterior it is locally `quotientMap ∘ G D`;
  - at a residual point, every open neighbourhood of the standard end contains a finite standard region
    (library `quotient_region_basis`). By strict nesting the point lies in the interior of the actual region of the
    same label and depth. Every point of that interior lands in the standard region: exterior points by the setwise
    law at a large escape depth, and residual points by same-level disjointness of the branch labels.
* `toQuot := Quotient.lift fwdFun`. The inverse is `toQuot` of the reversed comparison, so continuity is not duplicated.
* **`quotientHomeomorph C : C.SA.Space ≃ₜ C.SS.Space`** has both inverse identities and both continuities, and these
  exact laws:
  - `quotientHomeomorph_exterior`: an exterior class goes to the class of the exterior homeomorphism;
  - `quotientHomeomorph_endPoint`: `endPoint b ↦ endPoint b` for EVERY branch `b`;
  - `quotientHomeomorph_branchFiber`: the WHOLE branch fiber goes to that single class.

Not claimed: any ambient extension across the residual sets, nullity, cellularity or shrinkability.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualResidualQuotient

open Set Topology Function Filter
open Poincare4D.ActualDesignComplement (SupportedFamily)
open CassonDecompositionEnds

universe u v

/-- **A quotient comparison datum** for two EXISTING nonshrinking region systems with the same parent map. -/
structure Comparison {width : ℕ → ℕ} (parent : ∀ n, Fin (width (n + 1)) → Fin (width n)) (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] where
  SA : Regions parent X
  SS : Regions parent Y
  F : SupportedFamily X Y
  hA : ∀ D, F.A D = ⋃ w, SA.region D w
  hS : ∀ D, F.S D = ⋃ w, SS.region D w
  setwise : ∀ D, ∀ d ≤ D, ∀ w, F.G D '' SA.region d w = SS.region d w
  strictA : ∀ n w, SA.region (n + 1) w ⊆ interior (SA.region n (parent n w))
  strictS : ∀ n w, SS.region (n + 1) w ⊆ interior (SS.region n (parent n w))

namespace Comparison

variable {width : ℕ → ℕ} {parent : ∀ n, Fin (width (n + 1)) → Fin (width n)}
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable (C : Comparison parent X Y)

theorem limitA_eq : C.SA.limitSet = C.F.endsA := by
  simp only [Regions.limitSet, SupportedFamily.endsA, C.hA]

theorem limitS_eq : C.SS.limitSet = C.F.endsS := by
  simp only [Regions.limitSet, SupportedFamily.endsS, C.hS]

theorem extA_of {x : X} (hx : x ∉ C.SA.limitSet) : x ∈ C.F.extA :=
  fun h => hx (by rw [C.limitA_eq]; exact h)

theorem not_mem_limit_of_escape {x : X} {D : ℕ} (hx : x ∉ C.F.A D) : x ∉ C.SA.limitSet := by
  rw [C.limitA_eq]
  exact fun h => hx (mem_iInter.1 h D)

/-- The unique branch of an actual residual point (library `exists_unique_branch`). -/
def branchA {x : X} (hx : x ∈ C.SA.limitSet) : Branch parent :=
  (C.SA.exists_unique_branch hx).exists.choose

theorem branchA_mem {x : X} (hx : x ∈ C.SA.limitSet) : x ∈ C.SA.branchFiber (C.branchA hx) :=
  (C.SA.exists_unique_branch hx).exists.choose_spec

theorem branchA_unique {x : X} (hx : x ∈ C.SA.limitSet) {b : Branch parent} (hb : x ∈ C.SA.branchFiber b) :
    b = C.branchA hx :=
  (C.SA.exists_unique_branch hx).unique hb (C.branchA_mem hx)

section Forward

variable [T2Space Y]

open Classical in
/-- The forward value on the actual space. -/
def fwdFun (x : X) : C.SS.Space :=
  if hx : x ∈ C.SA.limitSet then C.SS.endPoint (C.branchA hx)
  else C.SS.quotientMap (C.F.exteriorHomeomorph ⟨x, C.extA_of hx⟩).val

theorem fwdFun_of_mem {x : X} (hx : x ∈ C.SA.limitSet) : C.fwdFun x = C.SS.endPoint (C.branchA hx) := by
  unfold fwdFun
  split_ifs
  rfl

theorem fwdFun_of_not_mem {x : X} (hx : x ∉ C.SA.limitSet) :
    C.fwdFun x = C.SS.quotientMap (C.F.exteriorHomeomorph ⟨x, C.extA_of hx⟩).val := by
  unfold fwdFun
  split_ifs
  rfl

theorem fwdFun_escape {x : X} {D : ℕ} (hx : x ∉ C.F.A D) : C.fwdFun x = C.SS.quotientMap (C.F.G D x) := by
  rw [C.fwdFun_of_not_mem (C.not_mem_limit_of_escape hx), C.F.exteriorHomeomorph_apply _ D hx]

theorem fwdFun_respects (x y : X) (h : C.SA.Related x y) : C.fwdFun x = C.fwdFun y := by
  rcases h with rfl | h
  · rfl
  · have hx : x ∈ C.SA.limitSet := mem_iInter.2 fun n => by
      obtain ⟨v, hv, -⟩ := h n
      exact mem_iUnion.2 ⟨v, hv⟩
    have hy : y ∈ C.SA.limitSet := mem_iInter.2 fun n => by
      obtain ⟨v, -, hv⟩ := h n
      exact mem_iUnion.2 ⟨v, hv⟩
    rw [C.fwdFun_of_mem hx, C.fwdFun_of_mem hy]
    congr 1
    apply C.branchA_unique hy
    apply mem_iInter.2
    intro n
    obtain ⟨v, hxv, hyv⟩ := h n
    have hb := mem_iInter.1 (C.branchA_mem hx) n
    have hv : v = (C.branchA hx).val n := by
      by_contra hne
      exact disjoint_left.mp (C.SA.disjoint n hne) hxv hb
    rw [← hv]
    exact hyv

/-- **Continuity of the forward value**, including at every residual point. -/
theorem continuous_fwdFun : Continuous C.fwdFun := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ C.SA.limitSet
  · rw [ContinuousAt, C.fwdFun_of_mem hx, (nhds_basis_opens _).tendsto_right_iff]
    rintro U ⟨hbU, hU⟩
    set b := C.branchA hx with hbdef
    obtain ⟨n, hn⟩ := C.SS.quotient_region_basis b hU hbU
    have hxint : x ∈ interior (C.SA.region n (b.val n)) := by
      have h1 := C.strictA n (b.val (n + 1)) (mem_iInter.1 (C.branchA_mem hx) (n + 1))
      rwa [b.property n] at h1
    filter_upwards [isOpen_interior.mem_nhds hxint] with y hy
    have hyR : y ∈ C.SA.region n (b.val n) := interior_subset hy
    apply hn
    by_cases hyl : y ∈ C.SA.limitSet
    · rw [C.fwdFun_of_mem hyl]
      have hcn : (C.branchA hyl).val n = b.val n := by
        by_contra hne
        exact disjoint_left.mp (C.SA.disjoint n hne) (mem_iInter.1 (C.branchA_mem hyl) n) hyR
      refine ⟨C.SS.branchPoint (C.branchA hyl), ?_, rfl⟩
      rw [← hcn]
      exact mem_iInter.1 (C.SS.branchPoint_mem _) n
    · obtain ⟨D₀, hD₀⟩ := C.F.exists_escape ⟨y, C.extA_of hyl⟩
      have hD : y ∉ C.F.A (max D₀ n) := fun h => hD₀ (C.F.A_antitone (le_max_left _ _) h)
      rw [C.fwdFun_escape hD]
      refine ⟨C.F.G (max D₀ n) y, ?_, rfl⟩
      rw [← C.setwise (max D₀ n) n (le_max_right _ _) (b.val n)]
      exact mem_image_of_mem _ hyR
  · obtain ⟨D, hD⟩ := C.F.exists_escape ⟨x, C.extA_of hx⟩
    have hU : IsOpen (C.F.A D)ᶜ := (C.F.isClosed_A D).isOpen_compl
    have hev : (fun y => C.SS.quotientMap (C.F.G D y)) =ᶠ[𝓝 x] C.fwdFun :=
      eventually_of_mem (hU.mem_nhds hD) (fun y hy => (C.fwdFun_escape hy).symm)
    exact ((C.SS.continuous_quotientMap.comp (C.F.G D).continuous).continuousAt).congr hev

/-- The comparison map on the EXISTING actual quotient space. -/
def toQuot : C.SA.Space → C.SS.Space := Quotient.lift C.fwdFun (fun x y h => C.fwdFun_respects x y h)

theorem toQuot_mk (x : X) : C.toQuot (C.SA.quotientMap x) = C.fwdFun x := rfl

theorem continuous_toQuot : Continuous C.toQuot := C.continuous_fwdFun.quotient_lift _

end Forward

variable [T2Space X] [T2Space Y]

theorem toQuot_endPoint (b : Branch parent) : C.toQuot (C.SA.endPoint b) = C.SS.endPoint b := by
  have hmem : C.SA.branchPoint b ∈ C.SA.limitSet := C.SA.branchFiber_subset_limit b (C.SA.branchPoint_mem b)
  change C.toQuot (C.SA.quotientMap (C.SA.branchPoint b)) = _
  rw [C.toQuot_mk, C.fwdFun_of_mem hmem, ← C.branchA_unique hmem (C.SA.branchPoint_mem b)]

/-! ### The reversed comparison -/

/-- The reversed supported family. -/
def reverseFamily : SupportedFamily Y X where
  G D := (C.F.G D).symm
  A := C.F.S
  S := C.F.A
  isClosed_A := C.F.isClosed_S
  isClosed_S := C.F.isClosed_A
  A_succ := C.F.S_succ
  S_succ := C.F.A_succ
  image D := by
    rw [← C.F.image D]
    exact (C.F.G D).symm_image_image _
  support D x hx := by
    have hs := C.F.stable hx (D + 1) (Nat.le_succ D)
    rw [Homeomorph.symm_symm, ← hs, Homeomorph.symm_apply_apply]

/-- The reversed comparison. -/
def reverse : Comparison parent Y X where
  SA := C.SS
  SS := C.SA
  F := C.reverseFamily
  hA := C.hS
  hS := C.hA
  setwise D d hd w := by
    change (C.F.G D).symm '' C.SS.region d w = C.SA.region d w
    rw [← C.setwise D d hd w]
    exact (C.F.G D).symm_image_image _
  strictA := C.strictS
  strictS := C.strictA

theorem left_inv_mk (x : X) : C.reverse.toQuot (C.toQuot (C.SA.quotientMap x)) = C.SA.quotientMap x := by
  by_cases hx : x ∈ C.SA.limitSet
  · rw [C.toQuot_mk, C.fwdFun_of_mem hx]
    refine (C.reverse.toQuot_endPoint (C.branchA hx)).trans ?_
    exact (C.SA.quotientMap_eq_iff _ _).2 ((C.SA.related_branchPoint_iff _ x).2 (C.branchA_mem hx))
  · obtain ⟨D, hD⟩ := C.F.exists_escape ⟨x, C.extA_of hx⟩
    rw [C.toQuot_mk, C.fwdFun_escape hD]
    have hy : C.F.G D x ∉ C.reverse.F.A D := fun h => hD ((C.F.mem_S_iff D x).1 h)
    change C.reverse.toQuot (C.reverse.SA.quotientMap (C.F.G D x)) = _
    rw [C.reverse.toQuot_mk, C.reverse.fwdFun_escape hy]
    change C.SA.quotientMap ((C.F.G D).symm (C.F.G D x)) = _
    rw [Homeomorph.symm_apply_apply]

theorem right_inv_mk (y : Y) : C.toQuot (C.reverse.toQuot (C.SS.quotientMap y)) = C.SS.quotientMap y := by
  by_cases hy : y ∈ C.SS.limitSet
  · change C.toQuot (C.reverse.toQuot (C.reverse.SA.quotientMap y)) = _
    rw [C.reverse.toQuot_mk, C.reverse.fwdFun_of_mem hy]
    refine (C.toQuot_endPoint (C.reverse.branchA hy)).trans ?_
    exact (C.SS.quotientMap_eq_iff _ _).2 ((C.SS.related_branchPoint_iff _ y).2 (C.reverse.branchA_mem hy))
  · obtain ⟨D, hD⟩ := C.reverse.F.exists_escape ⟨y, C.reverse.extA_of hy⟩
    change C.toQuot (C.reverse.toQuot (C.reverse.SA.quotientMap y)) = _
    rw [C.reverse.toQuot_mk, C.reverse.fwdFun_escape hD]
    have hx : (C.F.G D).symm y ∉ C.F.A D := by
      intro h
      apply hD
      have h' := (C.F.mem_S_iff D _).2 h
      rwa [Homeomorph.apply_symm_apply] at h'
    change C.toQuot (C.SA.quotientMap ((C.F.G D).symm y)) = _
    rw [C.toQuot_mk, C.fwdFun_escape hx, Homeomorph.apply_symm_apply]

/-- **The genuine homeomorphism of the two EXISTING decomposition quotient spaces.** -/
def quotientHomeomorph : C.SA.Space ≃ₜ C.SS.Space where
  toFun := C.toQuot
  invFun := C.reverse.toQuot
  left_inv q := Quotient.inductionOn q fun x => C.left_inv_mk x
  right_inv q := Quotient.inductionOn q fun y => C.right_inv_mk y
  continuous_toFun := C.continuous_toQuot
  continuous_invFun := C.reverse.continuous_toQuot

/-- **Exterior law**: an actual exterior class goes to the class of the exterior homeomorphism. -/
theorem quotientHomeomorph_exterior (x : X) (hx : x ∈ C.F.extA) :
    C.quotientHomeomorph (C.SA.quotientMap x) = C.SS.quotientMap (C.F.exteriorHomeomorph ⟨x, hx⟩).val := by
  have hxl : x ∉ C.SA.limitSet := by
    rw [C.limitA_eq]
    exact hx
  exact C.fwdFun_of_not_mem hxl

/-- **End law**: for EVERY branch, the actual `endPoint` goes to the standard `endPoint`. -/
theorem quotientHomeomorph_endPoint (b : Branch parent) :
    C.quotientHomeomorph (C.SA.endPoint b) = C.SS.endPoint b :=
  C.toQuot_endPoint b

/-- The WHOLE actual branch fiber goes to the single standard class of that branch. -/
theorem quotientHomeomorph_branchFiber (b : Branch parent) {x : X} (hx : x ∈ C.SA.branchFiber b) :
    C.quotientHomeomorph (C.SA.quotientMap x) = C.SS.endPoint b := by
  have he : C.SA.quotientMap x = C.SA.endPoint b :=
    ((C.SA.quotientMap_eq_iff _ _).2 ((C.SA.related_branchPoint_iff b x).2 hx)).symm
  rw [he, C.quotientHomeomorph_endPoint]

/-- Inverse exterior law. -/
theorem quotientHomeomorph_symm_exterior (y : Y) (hy : y ∈ C.F.extS) :
    C.quotientHomeomorph.symm (C.SS.quotientMap y) = C.SA.quotientMap (C.F.exteriorHomeomorph.symm ⟨y, hy⟩).val := by
  apply C.quotientHomeomorph.injective
  rw [Homeomorph.apply_symm_apply, C.quotientHomeomorph_exterior _ (C.F.exteriorHomeomorph.symm ⟨y, hy⟩).2]
  simp only [Subtype.coe_eta, Homeomorph.apply_symm_apply]

/-- Inverse end law. -/
theorem quotientHomeomorph_symm_endPoint (b : Branch parent) :
    C.quotientHomeomorph.symm (C.SS.endPoint b) = C.SA.endPoint b := by
  rw [Homeomorph.symm_apply_eq, C.quotientHomeomorph_endPoint]

end Comparison

end Poincare4D.ActualResidualQuotient
