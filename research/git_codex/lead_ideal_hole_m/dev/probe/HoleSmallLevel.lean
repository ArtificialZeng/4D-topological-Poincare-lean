import HoleMGeometry
import HolePolarLaws

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapHalfWidth gapHalfWidth_pos)
namespace HoleMGeometry
variable {e : List Bool} {p : List Step} {H : ℝ × ℝ → ℝ} (G : HoleMGeometry e p H)

structure SmallLevel where
  rho : ℝ
  pos : 0 < rho
  lt_one : rho < 1
  source : ∀ z : G.Base, bundlePolar H (gapHalfWidth e) (z,rho) ∈ G.B

theorem exists_smallLevel : Nonempty G.SmallLevel := by
  obtain ⟨r,hp,hl,hs⟩ := G.exists_small_level
  exact ⟨⟨r,hp,hl,hs⟩⟩

def compactBase : CompactSpace G.Base := isCompact_iff_compactSpace.mp (compact_bundleBase G.contH (gapHalfWidth_pos e))

namespace SmallLevel
variable {G} (S : G.SmallLevel)

def model (z : G.Base) : ↥G.B := ⟨bundlePolar H (gapHalfWidth e) (z,S.rho),S.source z⟩

theorem continuous_model : Continuous S.model :=
  ((continuous_bundlePolar G.contH (gapHalfWidth e)).comp (continuous_id.prodMk continuous_const)).subtype_mk _

def baseRaw {X : Type} (qm : ↥coreK → X) : G.Base → X := qm ∘ G.corePoint ∘ S.model

theorem continuous_baseRaw {X : Type} [TopologicalSpace X] {qm : ↥coreK → X} (hqm : Continuous qm) :
    Continuous (S.baseRaw qm) := hqm.comp (G.continuous_corePoint.comp S.continuous_model)

def QuotBase {X : Type} (qm : ↥coreK → X) := Set.range (S.baseRaw qm)

def g {X : Type} (qm : ↥coreK → X) (z : G.Base) : S.QuotBase qm := ⟨S.baseRaw qm z,⟨z,rfl⟩⟩

theorem continuous_g {X : Type} [TopologicalSpace X] {qm : ↥coreK → X} (hqm : Continuous qm) :
    Continuous (S.g qm) := (S.continuous_baseRaw hqm).subtype_mk _

theorem surjective_g {X : Type} (qm : ↥coreK → X) : Function.Surjective (S.g qm) := by
  rintro ⟨x,⟨z,rfl⟩⟩
  exact ⟨z,rfl⟩

def compactQuotBase {X : Type} [TopologicalSpace X] {qm : ↥coreK → X} (hqm : Continuous qm) :
    CompactSpace (S.QuotBase qm) := by
  let : CompactSpace G.Base := G.compactBase
  exact isCompact_iff_compactSpace.mp (isCompact_range (S.continuous_baseRaw hqm))

theorem quotient_g {X : Type} [TopologicalSpace X] [T2Space X] {qm : ↥coreK → X} (hqm : Continuous qm) :
    IsQuotientMap (S.g qm) := by
  let : CompactSpace G.Base := G.compactBase
  exact (S.continuous_g hqm).isClosedMap.isQuotientMap (S.continuous_g hqm) (S.surjective_g qm)

end SmallLevel
end HoleMGeometry
end Poincare4D.IdealDesign.HoleParam
