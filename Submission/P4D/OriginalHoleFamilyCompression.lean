import Submission.P4D.Port436
import Submission.P4D.LocalOriginalBallCompression
import Submission.P4D.DifferentialGeometry.Topology.ClosedCover

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Simultaneous compression of the SAME original closed holes. Forward and
inverse maps are actually pasted on a locally finite closed cover. -/
noncomputable section
set_option autoImplicit false
namespace OriginalHoleFamilyCompression
open Set Metric Topology

/-- Homeomorphisms supported in disjoint locally finite closed carriers paste to
one actual ambient homeomorphism; BOTH maps are glued, without infinite iteration. -/
theorem exists_paste_disjoint_carriers {M ι : Type*} [TopologicalSpace M]
    (C O : ι → Set M) (hC : ∀ i, IsClosed (C i)) (hLF : LocallyFinite C)
    (hdisj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hO : ∀ i, IsOpen (O i)) (hOC : ∀ i, O i ⊆ C i)
    (e : ι → M ≃ₜ M) (hfix : ∀ i x, x ∉ O i → e i x = x) :
    ∃ H : M ≃ₜ M,
      (∀ i x, x ∈ C i → H x = e i x) ∧
      (∀ x, x ∉ ⋃ i, C i → H x = x) := by
  have hmem (i : ι) (x : M) : x ∈ C i ↔ e i x ∈ C i := by
    have hout (x : M) (hx : x ∉ C i) : e i x = x :=
      hfix i x (fun h => hx (hOC i h))
    constructor
    · intro hx
      by_contra hn
      have he : e i x = x := (e i).injective (hout (e i x) hn)
      exact hn (he.symm ▸ hx)
    · intro hx
      by_contra hn
      exact hn (hout x hn ▸ hx)
  have hinvfix (i : ι) (x : M) (hx : x ∉ O i) : (e i).symm x = x := by
    apply (e i).injective
    rw [(e i).apply_symm_apply, hfix i x hx]
  let D : Option ι → Set M := Option.elim' (⋃ i, O i)ᶜ C
  have hDc (a : Option ι) : IsClosed (D a) := by
    cases a with
    | none => exact (isOpen_iUnion hO).isClosed_compl
    | some i => exact hC i
  have hDlf : LocallyFinite D := hLF.option_elim' _
  have hDcov : ⋃ a, D a = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ ⋃ i, O i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨some i, hOC i hi⟩
    · exact mem_iUnion.mpr ⟨none, hx⟩
  let φ : ∀ a, D a ≃ₜ D a := fun a => by
    cases a with
    | none => exact Homeomorph.refl _
    | some i => exact (e i).subtype (hmem i)
  have he : ∀ (a b : Option ι) (x : M) (ha : x ∈ D a) (hb : x ∈ D b),
      (φ a ⟨x, ha⟩ : M) = (φ b ⟨x, hb⟩ : M) := by
    intro a b x ha hb
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j =>
        exact (hfix j x (fun hx => ha (mem_iUnion.mpr ⟨j, hx⟩))).symm
    | some i =>
      cases b with
      | none => exact hfix i x (fun hx => hb (mem_iUnion.mpr ⟨i, hx⟩))
      | some j =>
        by_cases hij : i = j
        · subst j; rfl
        · exact False.elim (Set.disjoint_left.mp (hdisj hij) ha hb)
  have he' : ∀ (a b : Option ι) (x : M) (ha : x ∈ D a) (hb : x ∈ D b),
      ((φ a).symm ⟨x, ha⟩ : M) = ((φ b).symm ⟨x, hb⟩ : M) := by
    intro a b x ha hb
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j => exact (hinvfix j x (fun hx => ha (mem_iUnion.mpr ⟨j, hx⟩))).symm
    | some i =>
      cases b with
      | none => exact hinvfix i x (fun hx => hb (mem_iUnion.mpr ⟨i, hx⟩))
      | some j =>
        by_cases hij : i = j
        · subst j; rfl
        · exact False.elim (Set.disjoint_left.mp (hdisj hij) ha hb)
  let H := Homeomorph.liftClosedCover D D φ he he' hDcov hDc hDlf hDcov hDc hDlf
  have hH (a : Option ι) (x : M) (hx : x ∈ D a) :
      H x = (φ a ⟨x, hx⟩ : M) :=
    Homeomorph.liftClosedCover_coe (⟨x, hx⟩ : D a)
  refine ⟨H, fun i x hx => hH (some i) x hx, ?_⟩
  intro x hx
  exact hH none x (fun hm => hx (by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    exact mem_iUnion.mpr ⟨i, hOC i hi⟩))

/-- Whole ORIGINAL closed unit chart balls are simultaneously compressed into the
prescribed open neighborhoods. Original centers are fixed, each original larger
carrier is preserved, and the exterior of their union is fixed. -/
theorem exists_locallyFinite_original_ball_compression {M ι : Type*}
    [TopologicalSpace M] [T2Space M]
    (c : ι → OpenPartialHomeomorph E4 M)
    (hc : ∀ i, closedBall (0 : E4) 2 ⊆ (c i).source)
    (hsep : Pairwise (fun i j => Disjoint
      (c i '' closedBall (0 : E4) 2) (c j '' closedBall (0 : E4) 2)))
    (hLF : LocallyFinite (fun i => c i '' closedBall (0 : E4) 2))
    (W : ι → Set M) (hW : ∀ i, IsOpen (W i)) (hcenter : ∀ i, c i 0 ∈ W i) :
    ∃ H : M ≃ₜ M,
      (∀ i, H '' (c i '' closedBall (0 : E4) 1) ⊆ W i) ∧
      (∀ i, H (c i 0) = c i 0) ∧
      (∀ i, H '' (c i '' closedBall (0 : E4) 2) = c i '' closedBall (0 : E4) 2) ∧
      (∀ x, x ∉ ⋃ i, c i '' closedBall (0 : E4) 2 → H x = x) := by
  classical
  have hlocal (i : ι) := exists_local_original_ball_compression (c i) (hc i)
    (W i) (hW i) (hcenter i)
  choose e heSmall heCenter heFix heCarrier using hlocal
  let C : ι → Set M := fun i => c i '' closedBall (0 : E4) 2
  let O : ι → Set M := fun i => c i '' ball (0 : E4) 2
  have hC (i : ι) : IsClosed (C i) :=
    ((isCompact_closedBall (0 : E4) 2).image_of_continuousOn
      ((c i).continuousOn.mono (hc i))).isClosed
  have hO (i : ι) : IsOpen (O i) :=
    (c i).isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans (hc i))
  have hOC (i : ι) : O i ⊆ C i := image_mono ball_subset_closedBall
  obtain ⟨H, hPiece, hOutside⟩ := exists_paste_disjoint_carriers C O hC hLF hsep hO hOC e heFix
  refine ⟨H, ?_, ?_, ?_, hOutside⟩
  · rintro i _ ⟨x, hx, rfl⟩
    rw [hPiece i x (image_mono (closedBall_subset_closedBall (by norm_num)) hx)]
    exact heSmall i (mem_image_of_mem (e i) hx)
  · intro i
    rw [hPiece i (c i 0) (mem_image_of_mem (c i) (by simp)), heCenter i]
  · intro i
    calc H '' C i = e i '' C i := image_congr (fun x hx => hPiece i x hx)
      _ = C i := heCarrier i

/-- Nonempty whole-ball calibration, with a genuinely smaller target. -/
theorem singleton_whole_ball_calibration :
    ∃ H : E4 ≃ₜ E4,
      H '' closedBall (0 : E4) 1 ⊆ ball (0 : E4) (1 / 4) ∧ H 0 = 0 ∧
      (∀ x : E4, 2 < ‖x‖ → H x = x) := by
  let c : Unit → OpenPartialHomeomorph E4 E4 := fun _ =>
    (Homeomorph.refl E4).toOpenPartialHomeomorph
  obtain ⟨H, hs, hc, _, ho⟩ := exists_locallyFinite_original_ball_compression c
    (fun _ => subset_univ _) (by intro i j hij; exact (hij (Subsingleton.elim _ _)).elim)
    (locallyFinite_of_finite _) (fun _ => ball (0 : E4) (1 / 4))
    (fun _ => isOpen_ball) (fun _ => mem_ball_self (by norm_num))
  refine ⟨H, ?_, ?_, ?_⟩
  · have hh := hs ()
    change H '' (id '' closedBall (0 : E4) 1) ⊆ ball (0 : E4) (1 / 4) at hh
    simpa only [image_id] using hh
  · exact hc ()
  · intro x hx
    apply ho
    intro hxU
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
    change x ∈ id '' closedBall (0 : E4) 2 at hi
    have hb : x ∈ closedBall (0 : E4) 2 := by simpa only [image_id] using hi
    exact (not_le_of_gt hx) (mem_closedBall_zero_iff.mp hb)
end OriginalHoleFamilyCompression
