import ActualIdealRootComparisonTarget
import IdealDecompositionAdapter

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealAdapter
open Set Function
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualMultiChildFramed
open Poincare4D.ActualDepthDesign
open Poincare4D.ActualDesignComplement
open Poincare4D.ActualDesignDecomposition
open Poincare4D.CassonDesignRealization.ArbitraryFinite (CompactHandle)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

/-- The original attaching solid torus is disjoint from the new hosting support. -/
theorem attach_not_rootSupport (T : LevelTree) (x : BoundarySphere (rootN T))
    (hx : ‖((x.1 : CompactHandle (rootN T)).1 : ℂ)‖ = Poincare4D.FiniteKinkPorts.outerRadius (rootN T)) :
    x ∉ rootSupport T := by
  rintro ⟨a, ha, he⟩
  have hb : ‖(((rootCoface T a).1 : CompactHandle (rootN T)).1 : ℂ)‖ =
      Poincare4D.FiniteKinkPorts.outerRadius (rootN T) := he.symm ▸ hx
  have hba := boundaryP_of_cofaceBase (rootN T) a hb
  have hn := nodeSupport_norm_lt ha
  change ‖(a.2 : ℂ)‖ = 2 at hba
  linarith

/-- Standard tube-boundary points escape at the next stage. -/
theorem standardPoint_escape (T : LevelTree) (d : ℕ) (w : Vertex T d) (a : Parameters)
    (ha : a ∈ boundaryP) : standardPoint T d w a ∉ rootStdTubes T (d + 1) := by
  intro hm
  have hp : stdPath T d w a ∈ stdTubes T (d + 1) :=
    (rootCoface_mem_rootStdTubes_iff T (d + 1) (stdPath T d w a)).mp hm
  obtain ⟨v, hv⟩ := mem_iUnion.mp hp
  exact boundary_not_mem_deeper T d 0 w v a ha hv

/-- The actual-to-ideal comparison is the composition of two proved quotient
homeomorphisms, with the original actual relation unchanged. -/
theorem actualIdealRootComparison_holds : actualIdealRootComparisonTarget := by
  intro T
  obtain ⟨_, h1, he1, hp1, hr1, hc1⟩ := rootDecomposition_holds T
  obtain ⟨F, hF, h2, he2, hp2, hr2, hc2, hoff2⟩ := decompositionAdapter_holds T
  refine ⟨F, hF, h1.trans h2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change h2 (h1 (Quot.mk _ x.val)) = _
    rw [he1]
    exact he2 (standardExteriorIdentification T F hF (rootExteriorHomeomorph T x))
  · intro x hx
    obtain ⟨m, hm, hxm⟩ := hp1 x hx
    obtain ⟨y, hy, hmy⟩ := hp2 m hm
    exact ⟨y, hy, fun d w => (hxm d w).trans (hmy d w)⟩
  · intro y hy
    obtain ⟨m, hm, hmy⟩ := hr2 y hy
    obtain ⟨x, hx, hxm⟩ := hr1 m hm
    exact ⟨x, hx, fun d w => (hxm d w).trans (hmy d w)⟩
  · intro x hx y hy hxy
    obtain ⟨m, hm, hxm⟩ := hp1 x hx
    change h2 (h1 (Quot.mk _ x)) = _
    rw [hc1 x hx m hm hxm]
    exact hc2 m hm y hy (fun d w => (hxm d w).symm.trans (hxy d w))
  · intro x hx
    have he := he1 ⟨x, attach_mem_rootActualExterior T x hx⟩
    have hval : (rootExteriorHomeomorph T ⟨x, attach_mem_rootActualExterior T x hx⟩).val = x :=
      congrArg Subtype.val (rootExteriorHomeomorph_attach T x hx)
    rw [hval] at he
    change h2 (h1 (Quot.mk _ x)) = _
    rw [he]
    exact hoff2 x (attach_not_rootSupport T x hx)
  · intro d w a ha
    let x : rootActualExterior T := ⟨actualPoint T d w a, actualPoint_mem_exterior T d w a ha⟩
    have hmark : (rootExteriorHomeomorph T x).val = standardPoint T d w a :=
      rootExteriorHomeomorph_marking T d w a ha
    have h1mark := he1 x
    rw [hmark] at h1mark
    let z : F.extA := standardExteriorIdentification T F hF (rootExteriorHomeomorph T x)
    have hz : z.val = standardPoint T d w a := hmark
    have hesc : z.val ∉ F.A (d + 1) := by
      rw [hF.source_stages, hz]
      exact standardPoint_escape T d w a ha
    have h2mark := he2 z
    rw [F.exteriorHomeomorph_apply z (d + 1) hesc, hz] at h2mark
    change h2 (h1 (Quot.mk _ (actualPoint T d w a))) = _
    rw [h1mark]
    exact h2mark

end Poincare4D.IdealAdapter
