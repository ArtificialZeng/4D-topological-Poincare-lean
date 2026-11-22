import H3XTowerLeaves
import H3XProbeZero

/-! The frozen D target is vacuous on handle and tower work under master COMPARE. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5PortBridge H3
open FiniteBranchingPlumbingTower Consumers

private theorem pi1Negligible_empty {Y : Type} [TopologicalSpace Y] :
    Pi1Negligible (∅ : Set Y) := by
  have h : Pi1Iso (Set.univ : Set Y) Set.univ (subset_univ _) := by
    unfold Pi1Iso
    have he : inc (Set.univ : Set Y) Set.univ (subset_univ _) = ContinuousMap.id _ := by
      ext x
      rfl
    rw [he]
    refine ⟨fun y => ⟨y, Joined.refl y⟩, fun x y h => h, fun x => ?_⟩
    have hid (g : FundamentalGroup (Set.univ : Set Y) x) :
        FundamentalGroup.map (ContinuousMap.id _) x g = g := by
      rcases g with ⟨g⟩
      induction g using Path.Homotopic.Quotient.ind with
      | mk p => rfl
    exact ⟨fun g k h => (hid g).symm.trans (h.trans (hid k)), fun g => ⟨g, hid g⟩⟩
  unfold Pi1Negligible
  exact Eq.mpr
    (congrArg (fun A : Set Y => Pi1Iso A Set.univ (subset_univ A))
      (Set.compl_empty : (∅ : Set Y)ᶜ = Set.univ)) h

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {T : RawMiddle B.core} {a : H3aCertificateR3 T} {N : PassNormalization T}
  {C : PostPassConfiguration N} {Q : JointExportR4 B}

private abbrev emptyTowers (S : Set (W U)) : TowerFamily S where
  count := 0
  tree := Fin.elim0
  tower := fun j => j.elim0
  disjoint := fun j => j.elim0

private abbrev emptyExcessTowers (h : IsEmpty (Handle B.core)) : ExcessTowerFamily N C where
  XT i := emptyTowers (T.M2 i)
  pair _ j := j.elim0
  coverage i := by
    letI : IsEmpty (Fin ((emptyTowers (T.M2 i)).count) × Bool) := by
      change IsEmpty (Fin 0 × Bool)
      infer_instance
    letI : IsEmpty {e : IntersectionEvent N i // Excess C e} :=
      ⟨fun e => (no_x3 h i).false e.val.1⟩
    exact Equiv.equivOfIsEmpty _ _
  coverage_eq _ j := j.elim0

private abbrev emptyXFrames (h : IsEmpty (Handle B.core)) : XFrames (emptyExcessTowers (C := C) h) where
  target _ j := j.elim0
  tower_eq _ j := j.elim0
  attachment _ j := j.elim0

private theorem noBIndex (h : IsEmpty (Handle B.core)) (a : H3aCertificateR3 T) (i : ℕ)
    (j : Fin (T.Bconstructed i).count) : False :=
  (Fin.cast (no_B_tower_of_no_B3 a i (no_b3 h i)) j).elim0

theorem frozen_d_on_empty_labels (h : IsEmpty (Handle B.core)) : H3dTargetR4 B Q := by
  intro T a N C c _ _
  let D := emptyExcessTowers (C := C) h
  let DX := emptyXFrames (C := C) h
  let X := postPassTowers D DX
  have noX (i : ℕ) (j : Fin (X.XT i).count) : False := by
    change Fin 0 at j
    exact j.elim0
  let DB : BFrames T :=
    { source := fun i j => (noBIndex h a i j).elim
      target := fun i j => (noBIndex h a i j).elim
      source_eq := fun i j => (noBIndex h a i j).elim
      target_eq := fun i j => (noBIndex h a i j).elim }
  let L : RequestLevelLeaves Q.flowExport T X :=
    { Blevel := fun i j => (noBIndex h a i j).elim
      Xlevel := fun i j => (noX i j).elim
      Bparams := fun i j => (noBIndex h a i j).elim
      Xparams := fun i j => (noX i j).elim }
  let Pplus : PlusCollarLeaves Q.flowExport a (requests_of_levels DB L) :=
    { attach := fun i j => (noBIndex h a i j).elim
      disjoint := fun i j => (noBIndex h a i j).elim
      pushed := fun i j => (noBIndex h a i j).elim
      off := fun i j => (noBIndex h a i j).elim }
  let Pminus : MinusCollarLeaves Q.flowExport a X :=
    { request := fun i j => (noBIndex h a (i+1) j).elim
      source := fun i j => (noBIndex h a (i+1) j).elim
      target := fun i j => (noBIndex h a (i+1) j).elim
      attach := fun i j => (noBIndex h a (i+1) j).elim
      pushed := fun i j => (noBIndex h a (i+1) j).elim
      disjoint := fun i j => (noBIndex h a (i+1) j).elim
      flow := fun i j => (noBIndex h a (i+1) j).elim
      off := fun i j => (noBIndex h a (i+1) j).elim }
  have Z : XClearanceLeaves a X := by
    refine ⟨?_, fun i j => (noX i j).elim, fun i j => (noX i j).elim, fun i j => (noX i j).elim,
      fun i j => (noX i j).elim, fun i j => (noX i j).elim, fun i j => (noX i j).elim, fun i j => (noX i j).elim,
      fun i j => (noX i j).elim, fun i j => (noX i j).elim⟩
    intro i
    have hempty :
        {x : T.M2 i | (∃ k, x ∈ range (N.descending i k)) ∨
          (∃ α, x ∈ range (ascending T i α)) ∨
          ∃ t, x ∈ range ((X.XT i).tower t).e} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x (⟨k, _⟩ | ⟨α, _⟩ | ⟨t, _⟩)
      · exact (no_x3 h i).false k
      · exact (no_aIndex h a i).false α
      · exact noX i t
    rw [hempty]
    exact pi1Negligible_empty
  exact ⟨X, requests_of_levels DB L, ⟨h3d_of_named_leaves Q.flowExport a D DX DB L Pplus Pminus Z⟩⟩

theorem frozen_d_on_master_compare (cmp : H2F.CompareTargetR2 Q) : H3dTargetR4 B Q :=
  frozen_d_on_empty_labels (H345.R2.joint_compare_has_no_handles Q cmp)

#print axioms frozen_d_on_master_compare
end Poincare4D.H3X
