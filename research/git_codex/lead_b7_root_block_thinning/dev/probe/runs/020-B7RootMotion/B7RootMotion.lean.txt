import B7RootPatchFamily

/-! The simultaneous angular motion on the actual positive root face. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.B7Thinning
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount rootVertex rootVertex_unique)
open PlacementContractR3 (Stage blockIn rootMark)
open PlacementContract (Block negativeFace positiveFace PositiveBoundary)
open SmoothStageLead SeamCompression B7BBranch

section FiniteComposition
variable {ι Y : Type} [TopologicalSpace Y]
variable (F : ι → Y ≃ₜ Y) (K : ι → Set Y)
variable (hfix : ∀ i y, y ∉ K i → F i y = y)

private def composeList (L : List ι) : Y ≃ₜ Y :=
  List.foldr (fun i g => g.trans (F i)) (Homeomorph.refl _) L

include hfix

private theorem composeList_off (L : List ι) (y : Y)
    (hy : ∀ i ∈ L, y ∉ K i) : composeList F L y = y := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change F i (composeList F L y) = y
    rw [ih (fun j hj => hy j (List.mem_cons_of_mem _ hj))]
    exact hfix i y (hy i (List.mem_cons_self ..))

private theorem mem_iff_of_fix (i : ι) (y : Y) : F i y ∈ K i ↔ y ∈ K i := by
  constructor
  · intro hy
    by_contra hn
    rw [hfix i y hn] at hy
    exact hn hy
  · intro hy
    by_contra hn
    have he : F i y = y := (F i).injective (hfix i (F i y) hn)
    exact hn (he.symm ▸ hy)

private theorem composeList_on (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    (L : List ι) (hN : L.Nodup) {i : ι} (hi : i ∈ L) {y : Y} (hy : y ∈ K i) :
    composeList F L y = F i y := by
  induction L generalizing i with
  | nil => simp at hi
  | cons j L ih =>
    have hn := List.nodup_cons.mp hN
    by_cases he : i = j
    · subst i
      change F j (composeList F L y) = F j y
      rw [composeList_off F K hfix L y]
      intro k hk hky
      have hjk : j ≠ k := fun e => hn.1 (e.symm ▸ hk)
      exact disjoint_left.mp (hd hjk) hy hky
    · have hm := (List.mem_cons.mp hi).resolve_left he
      change F j (composeList F L y) = F i y
      rw [ih hn.2 hm hy]
      exact hfix j _ fun hj => disjoint_left.mp (hd he) ((mem_iff_of_fix F K hfix i y).2 hy) hj

end FiniteComposition

private def positivePair (Q : LevelTree) : (unitInterval × RootPositive Q) ≃ₜ
    {p : unitInterval × RootBoundary Q // p.2.val ∈ positiveFace (RootSign Q)} where
  toFun p := ⟨(p.1, positiveIn Q p.2), p.2.property⟩
  invFun p := (p.val.1, ⟨p.val.2.val, p.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.prodMk ((positiveIn Q).continuous.comp continuous_snd)).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)

/-- Joint positive-face motion with exact terminal marks and pointwise protected faces. -/
structure RootMotion (Q : LevelTree) (lam : PortIndex Q 0 → ℝ)
    (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1) where
  move : (unitInterval × RootPositive Q) ≃ₜ (unitInterval × RootPositive Q)
  time : ∀ p, (move p).1 = p.1
  zero : ∀ a, move (0, a) = (0, a)
  negative : ∀ u a, a.val ∈ negativeFace (RootSign Q) → move (u, a) = (u, a)
  mark : ∀ k p, move (1,rootAttach Q k p) =
    (1,rootAttach Q k (compressMark (lam (rootPort Q k)) (hp _) (hl _) p))
  normal_zero : ∀ u k p, (p.2 : ℂ) = 0 → move (u,rootAttach Q k p) = (u,rootAttach Q k p)

/-- Assemble all actual finite patch motions and restrict to the original positive face. -/
def rootMotion {Q : LevelTree} {B : StageBase Q 3} (C : ∀ i : B7Parent.RootSeam Q 3, SeamCollar B i.val)
    (lam : PortIndex Q 0 → ℝ) (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1) :
    RootMotion Q lam hp hl := by
  classical
  let D := rootTiles C lam hp hl
  let L : List (RootPort Q) := Finset.univ.toList
  let F := composeList D.move L
  have hOn (k : RootPort Q) (p : unitInterval × RootBoundary Q) (hm : p ∈ D.support k) :
      F p = D.move k p :=
    composeList_on D.move D.support D.outside D.disjoint L (Finset.nodup_toList _) (by simp [L]) hm
  have hOff (p : unitInterval × RootBoundary Q) (hm : ∀ k, p ∉ D.support k) : F p = p :=
    composeList_off D.move D.support D.outside L p (fun k _ => hm k)
  have hPres (p : unitInterval × RootBoundary Q) :
      p.2.val ∈ positiveFace (RootSign Q) ↔ (F p).2.val ∈ positiveFace (RootSign Q) := by
    by_cases hm : ∃ k, p ∈ D.support k
    · obtain ⟨k,hk⟩ := hm
      rw [hOn k p hk]
      exact iff_of_true (D.strict_positive k p hk).1
        (D.strict_positive k (D.move k p) ((mem_iff_of_fix D.move D.support D.outside k p).2 hk)).1
    · rw [hOff p (fun k hk => hm ⟨k,hk⟩)]
  let M := (positivePair Q).trans ((F.subtype hPres).trans (positivePair Q).symm)
  have hM (p : unitInterval × RootPositive Q) :
      (positivePair Q (M p)).val = F (p.1, positiveIn Q p.2) :=
    congrArg Subtype.val ((positivePair Q).apply_symm_apply _)
  refine ⟨M, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    have he := congrArg Prod.fst (hM p)
    change (M p).1 = _ at he
    rw [he]
    by_cases hm : ∃ k, (p.1,positiveIn Q p.2) ∈ D.support k
    · obtain ⟨k,hk⟩ := hm
      rw [hOn k _ hk, D.time]
    · rw [hOff _ (fun k hk => hm ⟨k,hk⟩)]
  · intro a
    apply (positivePair Q).injective
    apply Subtype.ext
    rw [hM]
    change F (0,positiveIn Q a) = (0,positiveIn Q a)
    by_cases hm : ∃ k, (0,positiveIn Q a) ∈ D.support k
    · obtain ⟨k,hk⟩ := hm
      rw [hOn k _ hk, D.zero]
    · rw [hOff _ (fun k hk => hm ⟨k,hk⟩)]
  · intro u a ha
    apply (positivePair Q).injective
    apply Subtype.ext
    rw [hM]
    exact hOff _ (fun k hk => (D.strict_positive k _ hk).2 ha)
  · intro k p
    apply (positivePair Q).injective
    apply Subtype.ext
    rw [hM, hOn k _ (D.mark_mem 1 k p)]
    exact D.mark k p
  · intro u k p hz
    apply (positivePair Q).injective
    apply Subtype.ext
    rw [hM, hOn k _ (D.mark_mem u k p)]
    exact D.normal_zero u k p hz

end Poincare4D.B7Thinning
