import HoleDirectionRel
import HoleSmallLevel
import HoleQuotientTools

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapCentre gapHalfWidth gapHalfWidth_pos)
namespace HoleMGeometry.SmallLevel
variable {P : List Bool → Set (List Step)} {theta : List Bool → List Step → ℝ × ℝ → ℝ}
    {e : List Bool} {p : List Step} {G : HoleMGeometry e p (theta e p)} (S : G.SmallLevel)
    {Xm : Type} [MetricSpace Xm] {qm : ↥coreK → Xm} {lam1 : ℝ}

theorem g_kernel (h1 : 1 < lam1) (hL : lam1 < G.L) (hqm : IsHoleModQuotient P theta e p lam1 qm)
    (z w : G.Base) : S.g qm z = S.g qm w ↔ G.DirectionRel P z w := by
  rw [Subtype.ext_iff]
  change qm (G.corePoint (S.model z)) = qm (G.corePoint (S.model w)) ↔ _
  rw [hqm.2.2]
  change HoleModRel P theta e p lam1 (G.F (bundlePolar (theta e p) (gapHalfWidth e) (z,S.rho)))
    (G.F (bundlePolar (theta e p) (gapHalfWidth e) (w,S.rho))) ↔ _
  rw [G.modRel_polar_iff rfl hL S.pos S.pos (S.lt_one.le.trans h1.le) (S.lt_one.le.trans h1.le) z w
    (S.source z) (S.source w)]
  simp

def quotientHeight (qm : ↥coreK → Xm) : S.QuotBase qm → ℝ :=
  surjectiveFactor (S.surjective_g qm) (bundleHoleHeight (theta e p) (gapHalfWidth e) (gapCentre e))

theorem quotientHeight_comp (h1 : 1 < lam1) (hL : lam1 < G.L) (hqm : IsHoleModQuotient P theta e p lam1 qm) :
    S.quotientHeight qm ∘ S.g qm = bundleHoleHeight (theta e p) (gapHalfWidth e) (gapCentre e) := by
  apply surjectiveFactor_comp
  intro z w he
  exact HoleMGeometry.DirectionRel.height_eq G P ((S.g_kernel h1 hL hqm z w).mp he)

theorem quotientHeight_spec (h1 : 1 < lam1) (hL : lam1 < G.L) (hqm : IsHoleModQuotient P theta e p lam1 qm) :
    UpperSemicontinuous (S.quotientHeight qm) ∧ ∀ z, S.quotientHeight qm z ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hq,hb,_⟩ := bundleHoleHeight_spec G.contH (gapHalfWidth_pos e) G.edgeH
  let : CompactSpace G.Base := G.compactBase
  refine ⟨upperSemicontinuous_surjectiveFactor (S.surjective_g qm) (S.continuous_g hqm.1).isClosedMap hq ?_,?_⟩
  · intro z w he
    exact HoleMGeometry.DirectionRel.height_eq G P ((S.g_kernel h1 hL hqm z w).mp he)
  · intro z
    exact hb (Function.surjInv (S.surjective_g qm) z)

/-- Exact positive-radius quotient fibres, with the same quotient base at every
radius occurring in the chart. -/
theorem quotient_polar_iff (h1 : 1 < lam1) (hL : lam1 < G.L) (hqm : IsHoleModQuotient P theta e p lam1 qm)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hr1 : r ≤ lam1) (hs1 : s ≤ lam1) (z w : G.Base)
    (hz : bundlePolar (theta e p) (gapHalfWidth e) (z,r) ∈ G.B)
    (hw : bundlePolar (theta e p) (gapHalfWidth e) (w,s) ∈ G.B) :
    qm (G.corePoint ⟨bundlePolar (theta e p) (gapHalfWidth e) (z,r),hz⟩) =
      qm (G.corePoint ⟨bundlePolar (theta e p) (gapHalfWidth e) (w,s),hw⟩) ↔
      r = s ∧ S.g qm z = S.g qm w := by
  rw [hqm.2.2]
  change HoleModRel P theta e p lam1
    (G.F (bundlePolar (theta e p) (gapHalfWidth e) (z,r)))
    (G.F (bundlePolar (theta e p) (gapHalfWidth e) (w,s))) ↔ _
  rw [G.modRel_polar_iff rfl hL hr hs hr1 hs1 z w hz hw,S.g_kernel h1 hL hqm]

end HoleMGeometry.SmallLevel
end Poincare4D.IdealDesign.HoleParam
