import HoleQuotientBase
import HoleFibreRadius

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

theorem exists_chart_radius (h1 : 1 < lam1) (hL : lam1 < G.L) (hqm : IsHoleModQuotient P theta e p lam1 qm) :
    ∃ r : S.QuotBase qm → ℝ, Continuous r ∧ (∀ z, S.quotientHeight qm z < r z) ∧
      (∀ z, 0 < r z ∧ r z < lam1 ∧ r z < 9/8) ∧
      ∀ z : G.Base, ∀ t ∈ Icc (0 : ℝ) (r (S.g qm z)), bundlePolar (theta e p) (gapHalfWidth e) (z,t) ∈ G.B := by
  let : CompactSpace G.Base := G.compactBase
  let O : Set (G.Base × ℝ) := {a | bundlePolar (theta e p) (gapHalfWidth e) a ∈ G.B ∧ a.2 < lam1 ∧ a.2 < 9/8}
  have hO : IsOpen O := (G.openB.preimage (continuous_bundlePolar G.contH _)).inter
    ((isOpen_lt continuous_snd continuous_const).inter (isOpen_lt continuous_snd continuous_const))
  obtain ⟨hq,hb⟩ := S.quotientHeight_spec h1 hL hqm
  have he := S.quotientHeight_comp h1 hL hqm
  have hseg : ∀ z : G.Base, ∀ t ∈ Icc (0 : ℝ) (S.quotientHeight qm (S.g qm z)), (z,t) ∈ O := by
    intro z t ht
    have hq0 : S.quotientHeight qm (S.g qm z) = bundleHoleHeight (theta e p) (gapHalfWidth e) (gapCentre e) z := congrFun he z
    have ht1 : t ≤ 1 := ht.2.trans (hb _).2
    refine ⟨?_,ht1.trans_lt h1,ht1.trans_lt (by norm_num)⟩
    by_cases ht0 : t = 0
    · subst t
      apply G.disk_source
      rw [bundleDisk_eq_zero _ (gapHalfWidth_pos e)]
      exact bundlePolar_zero_radius _ _ z
    · have hs := ((bundleHoleHeight_spec G.contH (gapHalfWidth_pos e) G.edgeH).2.2 z t).mpr
        ⟨ht.1,ht.2.trans_eq hq0⟩
      exact G.hole_source (hs.2.resolve_left ht0)
  obtain ⟨r,hr,hqr,hsrc⟩ := exists_continuous_fibre_radius (S.g qm) (S.continuous_g hqm.1) hq (fun z => (hb z).1) hO hseg
  refine ⟨r,hr,hqr,?_,fun z t ht => (hsrc z t ht).1⟩
  intro z
  have hp : 0 < r z := (hb z).1.trans_lt (hqr z)
  obtain ⟨a,rfl⟩ := S.surjective_g qm z
  exact ⟨hp,(hsrc a _ ⟨hp.le,le_rfl⟩).2⟩

end HoleMGeometry.SmallLevel
end Poincare4D.IdealDesign.HoleParam
