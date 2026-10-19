import DifferentialGeometry.Topology.ClosedBall.RadialCompression
import DifferentialGeometry.Topology.Homeomorph.CompactSupportExtension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.GDelta.Basic

/-!
# Actual compactly supported moves in collared open cells

The chart in this file is an open embedding of the entire Euclidean space.  Thus the
compact set being compressed and the target point have an outer collar in chart
coordinates.  The ambient homeomorphism is constructed from radial compression
and extension by the identity, rather than postulated as chart data.
-/

noncomputable section

open Set Metric Topology

namespace Poincare4D.CellMoves

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable {X : Type v} [TopologicalSpace X] [T2Space X]

/-- A compact subset of an open cell can be carried into any open set meeting
that cell.  The support is contained in an explicitly compact subset of the cell.
The target need not be centered at the original chart origin. -/
theorem exists_compression_of_openEmbedding {φ : E → X}
    (hφ : IsOpenEmbedding φ) {K W : Set X}
    (hK : IsCompact K) (hKφ : K ⊆ range φ)
    (hW : IsOpen W) (hWφ : ∃ a, φ a ∈ W) :
    ∃ (H : X ≃ₜ X) (C : Set X),
      IsCompact C ∧ C ⊆ range φ ∧
      (∀ x ∉ C, H x = x) ∧ MapsTo H K W := by
  obtain ⟨a, ha⟩ := hWφ
  let j : E → X := fun y => φ (y + a)
  have hj : IsOpenEmbedding j := hφ.comp (Homeomorph.addRight a).isOpenEmbedding
  have hKj : K ⊆ range j := by
    intro x hx
    obtain ⟨y, hy⟩ := hKφ hx
    exact ⟨y - a, by simpa [j] using hy⟩
  have hKpre : IsCompact (j ⁻¹' K) := hj.isInducing.isCompact_preimage' hK hKj
  have hj0 : j 0 ∈ W := by simpa [j] using ha
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp
    ((hW.preimage hj.continuous).mem_nhds hj0)
  obtain ⟨R, hrR, hKR⟩ := hKpre.isBounded.subset_closedBall_lt r 0
  obtain ⟨e, -, heK, hefix⟩ :=
    DifferentialGeometry.Topology.exists_radial_compression_supported
      (E := E) (δ := r / 2) (ε := r) (R := R) (S := R + 1)
      (by positivity) (by linarith) hrR (by linarith)
  obtain ⟨H, hH, hHfix, -⟩ :=
    DifferentialGeometry.Topology.exists_homeomorph_extension_of_isOpenEmbedding
      hj e (isCompact_closedBall (0 : E) (R + 1)) (by
        intro y hy
        apply hefix
        have : ¬ ‖y‖ ≤ R + 1 := by simpa only [mem_closedBall_zero_iff] using hy
        exact (lt_of_not_ge this).le)
  refine ⟨H, j '' closedBall 0 (R + 1),
    (isCompact_closedBall (0 : E) (R + 1)).image hj.continuous, ?_, hHfix, ?_⟩
  · rintro x ⟨y, -, rfl⟩
    exact ⟨y + a, rfl⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := hKj hx
    rw [hH]
    exact hrW (heK (hKR hx))

/-- Forgetting the particular compact support still gives exact identity outside
the open cell. -/
theorem exists_compression_supported_in_cell {φ : E → X}
    (hφ : IsOpenEmbedding φ) {K W : Set X}
    (hK : IsCompact K) (hKφ : K ⊆ range φ)
    (hW : IsOpen W) (hWφ : ∃ a, φ a ∈ W) :
    ∃ H : X ≃ₜ X, (∀ x ∉ range φ, H x = x) ∧ MapsTo H K W := by
  obtain ⟨H, C, -, hCφ, hHfix, hHK⟩ :=
    exists_compression_of_openEmbedding hφ hK hKφ hW hWφ
  exact ⟨H, fun x hx => hHfix x (fun h => hx (hCφ h)), hHK⟩

/-- Compressing a compact obstacle into an actual open hole of a nowhere dense
set, then taking the inverse, moves that set off the obstacle. -/
theorem exists_avoidance_of_openEmbedding {φ : E → X}
    (hφ : IsOpenEmbedding φ) {K B : Set X}
    (hK : IsCompact K) (hKφ : K ⊆ range φ) (hB : IsNowhereDense B) :
    ∃ H : X ≃ₜ X, (∀ x ∉ range φ, H x = x) ∧ Disjoint (H '' B) K := by
  have hdense : Dense (closure B)ᶜ := interior_eq_empty_iff_dense_compl.mp hB
  obtain ⟨y, hyφ, hyB⟩ := hdense.inter_open_nonempty (range φ)
    hφ.isOpen_range ⟨φ 0, mem_range_self 0⟩
  obtain ⟨a, rfl⟩ := hyφ
  obtain ⟨F, hFfix, hFK⟩ := exists_compression_supported_in_cell
    hφ hK hKφ (hφ.isOpen_range.inter isClosed_closure.isOpen_compl)
    ⟨a, mem_range_self a, hyB⟩
  refine ⟨F.symm, ?_, disjoint_left.mpr ?_⟩
  · intro x hx
    apply F.injective
    rw [F.apply_symm_apply, hFfix x hx]
  · rintro x ⟨b, hb, rfl⟩ hxK
    have hx := hFK hxK
    rw [F.apply_symm_apply] at hx
    exact hx.2 (subset_closure hb)

omit [T2Space X] in
/-- An invariant region follows from fixing its complement, without any
additional geometric assumption about the homeomorphism. -/
theorem mapsTo_region_of_fixing_complement (H : X ≃ₜ X) {U : Set X}
    (hfix : ∀ x ∉ U, H x = x) : MapsTo H U U := by
  intro x hx
  by_contra hh
  have heq := hfix (H x) hh
  exact hh ((H.injective heq).symm ▸ hx)

omit [T2Space X] in
/-- Fixing the complement is symmetric under inversion. -/
theorem inverse_fixes_complement (H : X ≃ₜ X) {U : Set X}
    (hfix : ∀ x ∉ U, H x = x) : ∀ x ∉ U, H.symm x = x := by
  intro x hx
  apply H.injective
  rw [H.apply_symm_apply, hfix x hx]

omit [T2Space X] in
/-- A move avoiding all target points inside its support region preserves
previous avoidance and adds that region to the covered set.  This permits
successive chart moves even when the charts overlap. -/
theorem avoidance_union_of_local (H : X ≃ₜ X) {A B D V : Set X}
    (hfix : ∀ x ∉ V, H x = x)
    (hprev : Disjoint B (A ∩ D)) (hnew : Disjoint (H '' B) (A ∩ V)) :
    Disjoint (H '' B) (A ∩ (D ∪ V)) := by
  refine disjoint_left.mpr ?_
  intro x hximage hx
  by_cases hxV : x ∈ V
  · exact disjoint_left.mp hnew hximage ⟨hx.1, hxV⟩
  · obtain ⟨b, hb, hbx⟩ := hximage
    have hxb : x = b := by
      apply H.injective
      rw [hfix x hxV, hbx]
    have hxD : x ∈ D := hx.2.resolve_right hxV
    exact disjoint_left.mp hprev (hxb ▸ hb) ⟨hx.1, hxD⟩

/-- Finitely many chart moves avoid the target set throughout their union.
Their chart images may overlap: each new move removes all target points in its
own chart while preserving avoidance outside that chart. -/
theorem exists_avoidance_of_finset_openEmbeddings {ι : Type*}
    (s : Finset ι) (φ : ι → E → X) (hφ : ∀ i, IsOpenEmbedding (φ i))
    {A B : Set X} (hA : ∀ i, IsCompact (A ∩ range (φ i)))
    (hB : IsNowhereDense B) :
    ∃ H : X ≃ₜ X,
      (∀ x ∉ ⋃ i ∈ s, range (φ i), H x = x) ∧
      Disjoint (H '' B) (A ∩ ⋃ i ∈ s, range (φ i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Homeomorph.refl X, ?_, ?_⟩
    · intro x _
      rfl
    · simp
  | @insert i s hi ih =>
    obtain ⟨H, hHfix, hHavoid⟩ := ih
    obtain ⟨G, hGfix, hGavoid⟩ := exists_avoidance_of_openEmbedding
      (hφ i) (hA i) inter_subset_right (H.isInducing.isNowhereDense_image hB)
    have hUnion : (⋃ j ∈ insert i s, range (φ j)) =
        (⋃ j ∈ s, range (φ j)) ∪ range (φ i) := by
      ext x
      simp only [mem_iUnion, Finset.mem_insert, mem_union]
      aesop
    refine ⟨H.trans G, ?_, ?_⟩
    · intro x hx
      rw [hUnion] at hx
      rw [Homeomorph.trans_apply, hHfix x (fun hm => hx (Or.inl hm)),
        hGfix x (fun hm => hx (Or.inr hm))]
    · rw [hUnion]
      change Disjoint ((fun x => G (H x)) '' B)
        (A ∩ ((⋃ j ∈ s, range (φ j)) ∪ range (φ i)))
      rw [← image_image]
      exact avoidance_union_of_local G hGfix hHavoid hGavoid

omit [T2Space X] in
/-- Homeomorphisms supported in pairwise disjoint regions assemble into a
single homeomorphism agreeing with each local map, and with each local inverse,
on its region. -/
theorem exists_homeomorph_of_disjoint_supports {ι : Type*}
    (s : Finset ι) (O : ι → Set X)
    (hdisj : Pairwise (fun i j => Disjoint (O i) (O j)))
    (e : ι → X ≃ₜ X) (hfix : ∀ i x, x ∉ O i → e i x = x) :
    ∃ H : X ≃ₜ X,
      (∀ i ∈ s, ∀ x ∈ O i, H x = e i x ∧ H.symm x = (e i).symm x) ∧
      (∀ x ∉ ⋃ i ∈ s, O i, H x = x) := by
  classical
  have hexists : ∃ H : X ≃ₜ X,
      (∀ i ∈ s, ∀ x ∈ O i, H x = e i x) ∧
      (∀ x ∉ ⋃ i ∈ s, O i, H x = x) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Homeomorph.refl X, by simp, fun _ _ => rfl⟩
    | @insert i s hi ih =>
      obtain ⟨H, hH, hHfix⟩ := ih
      have hUnion : (⋃ j ∈ insert i s, O j) = (⋃ j ∈ s, O j) ∪ O i := by
        ext x
        simp only [mem_iUnion, Finset.mem_insert, mem_union]
        aesop
      refine ⟨H.trans (e i), ?_, ?_⟩
      · intro j hj x hx
        rcases Finset.mem_insert.mp hj with hjiEq | hjs
        · subst j
          have hxold : x ∉ ⋃ j ∈ s, O j := by
            simp only [mem_iUnion, not_exists]
            intro j hjs hxj
            have hji : j ≠ i := fun h => hi (h ▸ hjs)
            exact disjoint_left.mp (hdisj hji) hxj hx
          rw [Homeomorph.trans_apply, hHfix x hxold]
        · have hji : j ≠ i := fun h => hi (h ▸ hjs)
          have hHxi : H x ∉ O i := by
            rw [hH j hjs x hx]
            exact fun hxEi => disjoint_left.mp (hdisj hji)
              (mapsTo_region_of_fixing_complement (e j) (hfix j) hx) hxEi
          rw [Homeomorph.trans_apply, hfix i (H x) hHxi, hH j hjs x hx]
      · intro x hx
        rw [hUnion] at hx
        rw [Homeomorph.trans_apply, hHfix x (fun hm => hx (Or.inl hm)),
          hfix i x (fun hm => hx (Or.inr hm))]
  obtain ⟨H, hH, hHfix⟩ := hexists
  refine ⟨H, ?_, hHfix⟩
  intro i hi x hx
  refine ⟨hH i hi x hx, ?_⟩
  have hxinv : (e i).symm x ∈ O i :=
    mapsTo_region_of_fixing_complement (e i).symm
      (inverse_fixes_complement (e i) (hfix i)) hx
  apply H.injective
  rw [H.apply_symm_apply, hH i hi ((e i).symm x) hxinv,
    (e i).apply_symm_apply]

section Metric

variable [MetricSpace X]

omit [T2Space X] in
/-- Both the forward and inverse displacement are bounded by the diameter of a
region containing the support.  A strict point-pair bound avoids requiring that
the region be closed or that its diameter be attained. -/
theorem displacement_lt_of_supported (H : X ≃ₜ X) {U : Set X} {ε : ℝ}
    (hε : 0 < ε) (hfix : ∀ x ∉ U, H x = x)
    (hdiam : ∀ x ∈ U, ∀ y ∈ U, dist x y < ε) :
    (∀ x, dist (H x) x < ε) ∧ (∀ x, dist (H.symm x) x < ε) := by
  have hinv := inverse_fixes_complement H hfix
  constructor
  · intro x
    by_cases hx : x ∈ U
    · exact hdiam (H x) (mapsTo_region_of_fixing_complement H hfix hx) x hx
    · rw [hfix x hx, dist_self]
      exact hε
  · intro x
    by_cases hx : x ∈ U
    · exact hdiam (H.symm x) (mapsTo_region_of_fixing_complement H.symm hinv hx) x hx
    · rw [hinv x hx, dist_self]
      exact hε

/-- A supported avoidance move inside a cell contained in a small region has
simultaneously small forward and inverse displacement. -/
theorem exists_small_avoidance_of_openEmbedding {φ : E → X}
    (hφ : IsOpenEmbedding φ) {K B U : Set X} {ε : ℝ}
    (hK : IsCompact K) (hKφ : K ⊆ range φ) (hB : IsNowhereDense B)
    (hφU : range φ ⊆ U) (hε : 0 < ε)
    (hdiam : ∀ x ∈ U, ∀ y ∈ U, dist x y < ε) :
    ∃ H : X ≃ₜ X,
      (∀ x ∉ range φ, H x = x) ∧ Disjoint (H '' B) K ∧
      (∀ x, dist (H x) x < ε) ∧ (∀ x, dist (H.symm x) x < ε) := by
  obtain ⟨H, hfix, havoid⟩ := exists_avoidance_of_openEmbedding hφ hK hKφ hB
  have hfixU : ∀ x ∉ U, H x = x := fun x hx =>
    hfix x (fun hm => hx (hφU hm))
  have hsmall := displacement_lt_of_supported H hε hfixU hdiam
  exact ⟨H, hfix, havoid, hsmall⟩

omit [T2Space X] in
/-- Local avoidance maps on finitely many disjoint small regions produce global
avoidance with the same displacement bound, independent of the number of regions. -/
theorem exists_small_avoidance_of_disjoint_supports {ι : Type*}
    (s : Finset ι) (O : ι → Set X)
    (hdisj : Pairwise (fun i j => Disjoint (O i) (O j)))
    (e : ι → X ≃ₜ X) (hfix : ∀ i x, x ∉ O i → e i x = x)
    {A B : Set X} (havoid : ∀ i ∈ s, Disjoint (e i '' B) (A ∩ O i))
    {ε : ℝ} (hε : 0 < ε)
    (hdiam : ∀ i ∈ s, ∀ x ∈ O i, ∀ y ∈ O i, dist x y < ε) :
    ∃ H : X ≃ₜ X,
      (∀ x ∉ ⋃ i ∈ s, O i, H x = x) ∧
      Disjoint (H '' B) (A ∩ ⋃ i ∈ s, O i) ∧
      (∀ x, dist (H x) x < ε) ∧ (∀ x, dist (H.symm x) x < ε) := by
  obtain ⟨H, hHagree, hHfix⟩ := exists_homeomorph_of_disjoint_supports s O hdisj e hfix
  refine ⟨H, hHfix, disjoint_left.mpr ?_, ?_, ?_⟩
  · rintro x ⟨b, hb, rfl⟩ hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx.2
    obtain ⟨hi, hxOi⟩ := mem_iUnion.mp hxi
    have hinv := (hHagree i hi (H b) hxOi).2
    have hpre : (e i).symm (H b) ∈ B := by
      rw [← hinv, H.symm_apply_apply]
      exact hb
    exact disjoint_left.mp (havoid i hi)
      ⟨(e i).symm (H b), hpre, (e i).apply_symm_apply (H b)⟩ ⟨hx.1, hxOi⟩
  · intro x
    by_cases hx : x ∈ ⋃ i ∈ s, O i
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      obtain ⟨hi, hxOi⟩ := mem_iUnion.mp hxi
      rw [(hHagree i hi x hxOi).1]
      exact hdiam i hi (e i x)
        (mapsTo_region_of_fixing_complement (e i) (hfix i) hxOi) x hxOi
    · rw [hHfix x hx, dist_self]
      exact hε
  · intro x
    by_cases hx : x ∈ ⋃ i ∈ s, O i
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      obtain ⟨hi, hxOi⟩ := mem_iUnion.mp hxi
      rw [(hHagree i hi x hxOi).2]
      exact hdiam i hi ((e i).symm x)
        (mapsTo_region_of_fixing_complement (e i).symm
          (inverse_fixes_complement (e i) (hfix i)) hxOi) x hxOi
    · rw [inverse_fixes_complement H hHfix x hx, dist_self]
      exact hε

end Metric

end Poincare4D.CellMoves
