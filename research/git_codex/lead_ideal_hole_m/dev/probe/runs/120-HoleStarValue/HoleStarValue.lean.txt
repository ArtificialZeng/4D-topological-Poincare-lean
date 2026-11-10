import HoleChartRadius
import HoleStarResolution
import HoleModRadius

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking (closedStar)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapHalfWidth)
namespace HoleMGeometry.SmallLevel
variable {P : List Bool → Set (List Step)} {theta : List Bool → List Step → ℝ × ℝ → ℝ}
    {e : List Bool} {p : List Step} {G : HoleMGeometry e p (theta e p)} (S : G.SmallLevel)
    {Xm : Type} [MetricSpace Xm] (qm : ↥coreK → Xm) (lam1 : ℝ)

structure ChartRadius where
  r : S.QuotBase qm → ℝ
  continuous_r : Continuous r
  above : ∀ z, S.quotientHeight qm z < r z
  bounds : ∀ z, 0 < r z ∧ r z < lam1 ∧ r z < 9/8
  source : ∀ z : G.Base, ∀ t ∈ Icc (0 : ℝ) (r (S.g qm z)),
    bundlePolar (theta e p) (gapHalfWidth e) (z,t) ∈ G.B

theorem exists_chartRadius (h1 : 1 < lam1) (hL : lam1 < G.L) (hqm : IsHoleModQuotient P theta e p lam1 qm) :
    Nonempty (S.ChartRadius qm lam1) := by
  obtain ⟨r,hc,ha,hb,hs⟩ := S.exists_chart_radius h1 hL hqm
  exact ⟨⟨r,hc,ha,hb,hs⟩⟩

namespace ChartRadius
variable {S qm lam1} (C : S.ChartRadius qm lam1)

abbrev Resolution := StarResolution (S.g qm) C.r

def model (a : C.Resolution) : ↥G.B :=
  ⟨bundlePolar (theta e p) (gapHalfWidth e) a.val,C.source a.val.1 a.val.2 a.property⟩

def value (a : C.Resolution) : Xm := qm (G.corePoint (C.model a))

theorem continuous_model : Continuous C.model :=
  ((continuous_bundlePolar G.contH (gapHalfWidth e)).comp continuous_subtype_val).subtype_mk _

theorem continuous_value (hqm : Continuous qm) : Continuous C.value :=
  hqm.comp (G.continuous_corePoint.comp C.continuous_model)

theorem value_kernel (h1 : 1 < lam1) (hL : lam1 < G.L) (hqm : IsHoleModQuotient P theta e p lam1 qm)
    (a b : C.Resolution) : C.value a = C.value b ↔
      resolutionMap (S.g qm) C.r a = resolutionMap (S.g qm) C.r b := by
  have hac : a.val.2 < 9/8 := a.property.2.trans_lt (C.bounds _).2.2
  have hbc : b.val.2 < 9/8 := b.property.2.trans_lt (C.bounds _).2.2
  have ha1 : a.val.2 ≤ lam1 := (a.property.2.trans_lt (C.bounds _).2.1).le
  have hb1 : b.val.2 ≤ lam1 := (b.property.2.trans_lt (C.bounds _).2.1).le
  have haB := C.source a.val.1 a.val.2 a.property
  have hbB := C.source b.val.1 b.val.2 b.property
  rw [resolutionMap_kernel]
  constructor
  · intro he
    have hm := (hqm.2.2 (G.corePoint (C.model a)) (G.corePoint (C.model b))).mp he
    have hrad := G.modRel_radius_eq hL haB hbB hm
    rw [radius_bundlePolar _ _ _ a.property.1 hac,radius_bundlePolar _ _ _ b.property.1 hbc] at hrad
    by_cases ha0 : a.val.2 = 0
    · exact Or.inr ⟨ha0,hrad.symm.trans ha0⟩
    · have hap : 0 < a.val.2 := lt_of_le_of_ne a.property.1 (Ne.symm ha0)
      have hbp : 0 < b.val.2 := hrad ▸ hap
      have hp := (S.quotient_polar_iff h1 hL hqm hap hbp ha1 hb1 a.val.1 b.val.1 haB hbB).mp he
      exact Or.inl hp
  · rintro (⟨ht,hg⟩ | ⟨ha0,hb0⟩)
    · by_cases ha0 : a.val.2 = 0
      · apply (hqm.2.2 _ _).mpr
        refine Or.inr (Or.inl ⟨(G.F_disk_iff haB).mpr ?_,(G.F_disk_iff hbB).mpr ?_⟩)
        · rw [radius_bundlePolar _ _ _ a.property.1 hac,ha0]
        · rw [radius_bundlePolar _ _ _ b.property.1 hbc,← ht,ha0]
      · have hap : 0 < a.val.2 := lt_of_le_of_ne a.property.1 (Ne.symm ha0)
        have hbp : 0 < b.val.2 := ht ▸ hap
        exact (S.quotient_polar_iff h1 hL hqm hap hbp ha1 hb1 a.val.1 b.val.1 haB hbB).mpr ⟨ht,hg⟩
    · apply (hqm.2.2 _ _).mpr
      refine Or.inr (Or.inl ⟨(G.F_disk_iff haB).mpr ?_,(G.F_disk_iff hbB).mpr ?_⟩)
      · rw [radius_bundlePolar _ _ _ a.property.1 hac,ha0]
      · rw [radius_bundlePolar _ _ _ b.property.1 hbc,hb0]

end ChartRadius
end HoleMGeometry.SmallLevel
end Poincare4D.IdealDesign.HoleParam
