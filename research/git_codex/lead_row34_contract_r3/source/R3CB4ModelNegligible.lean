import R3CB4b
import R3CB4Model

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree)
open Thm51Rows34
open Poincare4D.ActualLowSpinePi1Proof

/-- The same B4b push-off proof with connectedness supplied directly. This
permits the original zero-kink block as a typed test of the proof. -/
theorem movedCores_negligible_of_connected_charts (hsimp : SimplePointChartsTarget) (hdual : DualPointChartsTarget)
    (hdbl : DoublePointChartsTarget) (Q : LevelTree) (hBpc : PathConnectedSpace (Complement Q))
    (E : Row3Geometry Q) (M : MovedCores E) : M.Negligible := by
  have hcl : IsClosed (movedUnion M) := isClosed_movedUnion M
  have hbasis := movedUnion_goodBasis hsimp hdual hdbl M
  have hne : (movedUnion M)ᶜ.Nonempty := by
    obtain ⟨x₀⟩ := hBpc.nonempty
    by_cases hx : x₀ ∈ movedUnion M
    · obtain ⟨F, ⟨k₀, rfl⟩, -, -⟩ := hbasis x₀ hx univ isOpen_univ trivial
      obtain ⟨p, -, hp, -⟩ := F.whisker k₀ univ isOpen_univ trivial
      exact ⟨p, hp⟩
    · exact ⟨x₀, hx⟩
  have hCpc : PathConnectedSpace ↥(movedUnion M)ᶜ := by
    refine ⟨by obtain ⟨x, hx⟩ := hne; exact ⟨⟨x, hx⟩⟩, fun a b => ?_⟩
    obtain ⟨δ', hδ', -⟩ := path_pushoff_of_flat hcl
      (fun x hx => by obtain ⟨F, hF, -, -⟩ := hbasis x hx univ isOpen_univ trivial; exact ⟨F, hF⟩)
      a.2 b.2 (PathConnectedSpace.somePath a.val b.val)
    exact ⟨liftOff δ' a.2 b.2 hδ'⟩
  have hval_bij : ∀ y : ↥(movedUnion M)ᶜ, Function.Bijective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(movedUnion M)ᶜ, Complement Q)) y) := by
    intro y; constructor
    · apply map_injective_of_paths
      intro γ hγ
      have h := gridPushoffTarget_holds (Complement Q) ↥(movedUnion M)ᶜ (movedUnion M)
        (ContinuousMap.id ↥(movedUnion M)ᶜ) hcl
        (fun x hx => by obtain ⟨F, hF, -, hL⟩ := hbasis x hx univ isOpen_univ trivial; exact ⟨_, F.emb.isOpen_range, hF, hL⟩)
        (fun x hx U hU hxU => by obtain ⟨F, hF, hsub, -⟩ := hbasis x hx U hU hxU; exact ⟨F, hF, hsub⟩)
        γ (Path.refl y) hγ
      rw [show γ.map (ContinuousMap.id ↥(movedUnion M)ᶜ).continuous = γ from Path.ext (funext fun _ => rfl),
        show (Path.refl y).map (ContinuousMap.id ↥(movedUnion M)ᶜ).continuous = Path.refl y from Path.ext (funext fun _ => rfl)] at h
      exact h
    · apply map_surjective_of_paths
      intro γ
      obtain ⟨δ', hδ', hh⟩ := path_pushoff_of_flat hcl
        (fun x hx => by obtain ⟨F, hF, -, -⟩ := hbasis x hx univ isOpen_univ trivial; exact ⟨F, hF⟩)
        y.2 y.2 γ
      refine ⟨liftOff δ' y.2 y.2 hδ', hh.symm⟩
  let e := spineComplHomeo M
  refine ⟨e.symm.pathConnectedSpace, fun x => ?_⟩
  let j : C(↥(movedUnion M)ᶜ, Complement Q) := ⟨Subtype.val, continuous_subtype_val⟩
  have hmap : FundamentalGroup.map (complInclusion M.spine_sub) x =
      (FundamentalGroup.map j (e x)).comp (FundamentalGroup.map e.toHomotopyEquiv.toFun x) := by
    ext z
    exact Path.Homotopic.Quotient.map_comp (p := z.asHom) (f := e.toHomotopyEquiv.toFun) (g := j)
  change Function.Bijective (FundamentalGroup.map (complInclusion M.spine_sub) x)
  rw [hmap]
  exact (hval_bij (e x)).comp (pi1_homeomorph_bijective e x)

theorem B4Model.zeroComplement_connected : PathConnectedSpace (Complement zeroTree) := by
  let e : Complement zeroTree ≃ₜ SpineComplement (SpinesR3Assembly.finiteSpines zeroTree 2) 0 :=
    Homeomorph.setCongr (congrArg Set.compl B4Model.zeroLowerSpines)
  let _ := ZeroNegligibility.core_pathConnected
  exact (e.trans (ZeroNegligibility.coreCoordinates 2 _)).symm.pathConnectedSpace

/-- Full proof run on the literal terminal model. Local occupied-sheet
and geometric-dual tests are supplied separately. -/
theorem B4Model.zeroMovedCores_negligible : B4Model.movedCores.Negligible :=
  movedCores_negligible_of_connected_charts simplePointChartsTarget_holds dualPointChartsTarget_holds
    doublePointChartsTarget_holds zeroTree B4Model.zeroComplement_connected
    B4Model.geometry B4Model.movedCores

end Poincare4D.Row34R3
