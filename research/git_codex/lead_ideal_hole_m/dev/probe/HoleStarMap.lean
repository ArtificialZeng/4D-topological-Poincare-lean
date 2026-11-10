import HoleStarValue
import HoleApex
import HoleModelOpenStar

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapHalfWidth gapHalfWidth_pos)
namespace HoleMGeometry.SmallLevel.ChartRadius
variable {P : List Bool → Set (List Step)} {theta : List Bool → List Step → ℝ × ℝ → ℝ}
    {e : List Bool} {p : List Step} {G : HoleMGeometry e p (theta e p)} {S : G.SmallLevel}
    {Xm : Type} [MetricSpace Xm] {qm : ↥coreK → Xm} {lam1 : ℝ} (C : S.ChartRadius qm lam1)

def starMap : ↥(closedStar C.r) → Xm :=
  surjectiveFactor (surjective_resolutionMap (S.surjective_g qm) (fun z => (C.bounds z).1.le)) C.value

theorem starMap_resolution (h1 : 1 < lam1) (hL : lam1 < G.L) (hqm : IsHoleModQuotient P theta e p lam1 qm)
    (a : C.Resolution) : C.starMap (resolutionMap (S.g qm) C.r a) = C.value a := by
  exact congrFun (surjectiveFactor_comp
    (surjective_resolutionMap (S.surjective_g qm) (fun z => (C.bounds z).1.le)) C.value
    (fun a b h => (C.value_kernel h1 hL hqm a b).mpr h)) a

theorem closedEmbedding_starMap (h1 : 1 < lam1) (hL : lam1 < G.L) (hqm : IsHoleModQuotient P theta e p lam1 qm) :
    Topology.IsClosedEmbedding C.starMap := by
  let : CompactSpace G.Base := G.compactBase
  let : CompactSpace (S.QuotBase qm) := S.compactQuotBase hqm.1
  let : CompactSpace C.Resolution := isCompact_iff_compactSpace.mp
    (compact_starResolution (S.continuous_g hqm.1) C.continuous_r)
  exact compact_factor_embedding (resolutionMap (S.g qm) C.r) (continuous_resolutionMap (S.continuous_g hqm.1) C.r)
    (surjective_resolutionMap (S.surjective_g qm) (fun z => (C.bounds z).1.le))
    C.value (C.continuous_value hqm.1) (C.value_kernel h1 hL hqm)

def modelStar : Set Bundle := modelOpenStar (theta e p) (gapHalfWidth e) (C.r ∘ S.g qm)

theorem modelStar_source : C.modelStar ⊆ G.B := by
  rintro b (hb | ⟨z,t,ht,hr,rfl⟩)
  · exact G.disk_source hb
  · exact C.source z t ⟨ht.le,hr.le⟩

theorem open_modelStar (hqm : Continuous qm) : IsOpen C.modelStar := by
  let : Nonempty G.Base := ⟨G.basePoint⟩
  exact open_modelOpenStar G.contH (gapHalfWidth_pos e) (C.continuous_r.comp (S.continuous_g hqm))
    (fun z => (C.bounds _).1) (fun z => (C.bounds _).2.2)

theorem open_ambient_modelStar (hqm : Continuous qm) : IsOpen (G.F '' C.modelStar) := by
  have he : G.F '' C.modelStar = G.B.domRestrict G.F '' {b : ↥G.B | b.val ∈ C.modelStar} := by
    ext x
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨⟨b,C.modelStar_source hb⟩,hb,rfl⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨b.val,hb,rfl⟩
  rw [he]
  exact G.embedding.isOpenMap _ ((C.open_modelStar hqm).preimage continuous_subtype_val)

end HoleMGeometry.SmallLevel.ChartRadius
end Poincare4D.IdealDesign.HoleParam
