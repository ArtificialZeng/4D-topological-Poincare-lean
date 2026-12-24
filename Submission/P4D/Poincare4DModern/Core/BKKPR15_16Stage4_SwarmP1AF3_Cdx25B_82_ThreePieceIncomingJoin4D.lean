import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_81_BaseOuterThinning4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A pointwise three-piece join preserving the exact attaching
parameters and every clearance, including cross-piece separation
from the yet-unjoined shell departure. No assumption of a common
chart for the whole corridor is used. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical


variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- Smooth two full regular frames. The closed image avoids Z and the
given sphere interior S; the open image also avoids a closed later
piece N. The second piece avoids the whole sphere frame Sbar, so that
the smoothing at the actual seam has an open allowable neighborhood. -/
theorem cdx25B_join_clear_to_next
    (A E : Cdx25B2RegularAnnulus M)
    {Room Z S Sbar N : Set M}
    (hRoom : IsOpen Room) (hZ : IsClosed Z) (hSbar : IsClosed Sbar) (hN : IsClosed N)
    (hSS : S ⊆ Sbar)
    (hAroom : A.F '' cdx25B_annulus ⊆ Room) (hEroom : E.F '' cdx25B_annulus ⊆ Room)
    (hAZ : Disjoint (A.F '' cdx25B_annulus) Z) (hEZ : Disjoint (E.F '' cdx25B_annulus) Z)
    (hAS : Disjoint (A.F '' cdx25B_annulus) S)
    (hES : Disjoint (E.F '' cdx25B_annulus) Sbar)
    (hAN : Disjoint (A.F '' cdx25B_annulus) N)
    (hEN : Disjoint (E.F '' cdx25B_openAnnulus) N)
    (hSeam : ∀ q : attachingRegion,
      A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) = E.F (handleToEuc4 q.1))
    (hSep : Disjoint (A.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus)) :
    ∃ C : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, C.F (handleToEuc4 q.1) = A.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion, C.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        E.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1))) ∧
      C.F '' cdx25B_annulus ⊆ Room ∧
      Disjoint (C.F '' cdx25B_annulus) Z ∧
      Disjoint (C.F '' cdx25B_annulus) S ∧
      Disjoint (C.F '' cdx25B_openAnnulus) N := by
  let V := Room ∩ (Z ∪ Sbar ∪ N)ᶜ
  have hV : IsOpen V := hRoom.inter ((hZ.union hSbar).union hN).isOpen_compl
  have hVC : Disjoint V (Z ∪ Sbar ∪ N) := Set.disjoint_left.mpr fun _ h => h.2
  have hS (q : attachingRegion) : E.F (handleToEuc4 q.1) ∈ V := by
    have hE : E.F (handleToEuc4 q.1) ∈ E.F '' cdx25B_annulus :=
      ⟨_,by simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1:ℝ) ≤ 1) (by norm_num) q,rfl⟩
    have hA : E.F (handleToEuc4 q.1) ∈ A.F '' cdx25B_annulus :=
      ⟨_,cdx25B2_param_mem (by norm_num) le_rfl q,hSeam q⟩
    refine ⟨hEroom hE,?_⟩
    rintro ((hz|hs)|hn)
    · exact Set.disjoint_left.mp hEZ hE hz
    · exact Set.disjoint_left.mp hES hE hs
    · exact Set.disjoint_left.mp hAN hA hn
  obtain ⟨C,hIn,hOut,hC,hCo⟩ := cdx25B2_join_annuli A E hV hSeam hSep hS
  have hVZ : Disjoint V Z := hVC.mono_right (subset_union_left.trans subset_union_left)
  have hVS : Disjoint V S := hVC.mono_right (hSS.trans (subset_union_right.trans subset_union_left))
  have hVN : Disjoint V N := hVC.mono_right subset_union_right
  refine ⟨C,hIn,hOut,hC.trans (union_subset (union_subset hAroom inter_subset_left) hEroom),
    (Disjoint.union_left (Disjoint.union_left hAZ hVZ) hEZ).mono_left hC,
    (Disjoint.union_left (Disjoint.union_left hAS hVS) (hES.mono_right hSS)).mono_left hC,
    (Disjoint.union_left (Disjoint.union_left hAN hVN) hEN).mono_left hCo⟩

/-- The two joins keep the later closed shell-departure image excluded.
This uses actual full-frame boundary equations at each seam. -/
theorem cdx25B_join_three_clear_to_shell
    (A E T : Cdx25B2RegularAnnulus M)
    {Room Z S Sbar N : Set M}
    (hRoom : IsOpen Room) (hZ : IsClosed Z) (hSbar : IsClosed Sbar) (hN : IsClosed N)
    (hSS : S ⊆ Sbar)
    (hAroom : A.F '' cdx25B_annulus ⊆ Room)
    (hEroom : E.F '' cdx25B_annulus ⊆ Room)
    (hTroom : T.F '' cdx25B_annulus ⊆ Room)
    (hAZ : Disjoint (A.F '' cdx25B_annulus) Z)
    (hEZ : Disjoint (E.F '' cdx25B_annulus) Z)
    (hTZ : Disjoint (T.F '' cdx25B_annulus) Z)
    (hAS : Disjoint (A.F '' cdx25B_annulus) S)
    (hES : Disjoint (E.F '' cdx25B_annulus) Sbar)
    (hTS : Disjoint (T.F '' cdx25B_annulus) Sbar)
    (hAN : Disjoint (A.F '' cdx25B_annulus) N)
    (hEN : Disjoint (E.F '' cdx25B_annulus) N)
    (hTN : Disjoint (T.F '' cdx25B_openAnnulus) N)
    (hAE : ∀ q : attachingRegion,
      A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) = E.F (handleToEuc4 q.1))
    (hET : ∀ q : attachingRegion,
      E.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) = T.F (handleToEuc4 q.1))
    (hSepAE : Disjoint (A.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus))
    (hSepAT : Disjoint (A.F '' cdx25B_annulus) (T.F '' cdx25B_annulus))
    (hSepET : Disjoint (E.F '' cdx25B_openAnnulus) (T.F '' cdx25B_annulus)) :
    ∃ C : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, C.F (handleToEuc4 q.1) = A.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion, C.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        T.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1))) ∧
      C.F '' cdx25B_annulus ⊆ Room ∧
      Disjoint (C.F '' cdx25B_annulus) Z ∧
      Disjoint (C.F '' cdx25B_annulus) S ∧
      Disjoint (C.F '' cdx25B_openAnnulus) N := by
  let cT := T.F '' cdx25B_annulus
  have hTcl : IsClosed cT := (cdx25B_regular_annulus_compact T).isClosed
  obtain ⟨B,hBin,hBout,hBr,hBz,hBs,hBT⟩ :=
    cdx25B_join_clear_to_next A E (Z := Z ∪ N) (N := cT) hRoom (hZ.union hN) hSbar hTcl hSS
      hAroom hEroom (hAZ.union_right hAN) (hEZ.union_right hEN) hAS hES hSepAT hSepET hAE hSepAE
  obtain ⟨C,hCin,hCout,hCr,hCz,hCs,hCN⟩ :=
    cdx25B_join_clear_to_next B T hRoom hZ hSbar hN hSS hBr hTroom
      (hBz.mono_right subset_union_left) hTZ hBs hTS (hBz.mono_right subset_union_right) hTN
      (fun q => (hBout q).trans (hET q)) hBT
  exact ⟨C,fun q => (hCin q).trans (hBin q),hCout,hCr,hCz,hCs,hCN⟩

#print axioms cdx25B_join_clear_to_next
#print axioms cdx25B_join_three_clear_to_shell
end Poincare4DModern.Core
