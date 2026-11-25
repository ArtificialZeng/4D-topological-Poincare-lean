import A9ZCollarInjective
import A9GComplementConn

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.style.haveILetI false

open Set Metric Topology Filter
open scoped ContDiff Manifold

namespace Poincare4D.A9G
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open Row4Design (NormalCrossings)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open FiniteKinkPorts (outerRadius)
open A9X A9Y

/-! ### Graded clause (c): general normal crossings for arbitrary child kink count -/

/-- Graded clause (c): `NormalCrossings` for `collarCoreImmersion` with arbitrary child kink count
`childCount Q 1 a` (including `0`, `1`, and `≥ 2`). -/
def collarCore_normalCrossings_general {Q : LevelTree} (S : SmoothStage Q 2) (hSeam : SeamRead S)
    (a : PortIndex Q 1)
    (C : OrientedCharts A9Y.FourSpace (Handle Q)) (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular) :
    NormalCrossings ((collarPortParams S hSeam a).collarCoreImmersion C hC hcover) :=
  let P := collarPortParams S hSeam a
  have hdisk_eq : ∀ {z : Plane}, ‖z‖ ≤ P.r → P.collarCore z = joinedCore a z := fun {z} hz =>
    Subtype.ext ((P.collarCore_disk ⟨z, mem_closedBall_zero_iff.mpr hz⟩).trans
      (joinTrack_disk a 1 ⟨z, mem_closedBall_zero_iff.mpr hz⟩).symm)
  have hlt_c : ∀ (k : Fin (childCount Q 1 a)) (j : Bool), ‖FiniteKinkPorts.center (k, j)‖ < P.r := fun k j => by
    have h1 := FiniteKinkPorts.norm_center_le (k, j); unfold CollarPortParams.r outerRadius; linarith
  { count := childCount Q 1 a
    first := fun k => FiniteKinkPorts.center (k, false)
    second := fun k => FiniteKinkPorts.center (k, true)
    distinct := fun k => child_centres_distinct k
    transverse := fun k => by
      have hmeet : P.collarCore (FiniteKinkPorts.center (k, false)) = P.collarCore (FiniteKinkPorts.center (k, true)) := by
        rw [hdisk_eq (hlt_c k false).le, hdisk_eq (hlt_c k true).le]
        exact joinedCore_child_centres_meet a k
      refine ⟨mem_univ _, mem_univ _, hmeet, ?_⟩
      unfold intersectionDerivative
      have hsheet : ∀ j : Bool,
          sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C)
            (standardCharts Plane) P.collarCore (FiniteKinkPorts.center (k, j))
            (P.collarCore (FiniteKinkPorts.center (k, false))) =ᶠ[𝓝 (FiniteKinkPorts.center (k, j))]
          fun w : Plane => C.chart (joinedCore a (FiniteKinkPorts.center (k, false))).val.val
            (joinedCore a w).val.val := fun j => by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (hlt_c k j)] with w hw
        change C.chart (P.collarCore (FiniteKinkPorts.center (k, false))).val.val (P.collarCore w).val.val = _
        rw [hdisk_eq (hlt_c k false).le, hdisk_eq hw.le]
      change LinearMap.det ((fderiv ℝ
        (sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C)
          (standardCharts Plane) P.collarCore (FiniteKinkPorts.center (k, false))
          (P.collarCore (FiniteKinkPorts.center (k, false)))) (FiniteKinkPorts.center (k, false))).coprod
        (fderiv ℝ (sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C)
          (standardCharts Plane) P.collarCore (FiniteKinkPorts.center (k, true))
          (P.collarCore (FiniteKinkPorts.center (k, false)))) (FiniteKinkPorts.center (k, true)))).toLinearMap ≠ 0
      rw [(hsheet false).fderiv_eq, (hsheet true).fderiv_eq]
      exact joinedCore_child_crossing_det S C hC hcover a k
    complete := fun x y hne => by
      constructor
      · intro hxy
        have hx : ‖x‖ ≤ P.r := le_of_not_gt fun hx => hne (P.collarCore_noExteriorDoublePoints x y (Or.inl hx) hxy)
        have hy : ‖y‖ ≤ P.r := le_of_not_gt fun hy => hne (P.collarCore_noExteriorDoublePoints x y (Or.inr hy) hxy)
        let X : FiniteKinkCore.SourceDisk (childCount Q 1 a) := ⟨x, mem_closedBall_zero_iff.mpr hx⟩
        let Y : FiniteKinkCore.SourceDisk (childCount Q 1 a) := ⟨y, mem_closedBall_zero_iff.mpr hy⟩
        let v := (Q.children 1).symm a
        have H : extendedCoreDiskStage Q a X = extendedCoreDiskStage Q a Y :=
          (P.collarCore_disk X).symm.trans ((congrArg Subtype.val hxy).trans (P.collarCore_disk Y))
        rcases childDisk_coincidence_classification (Q.sign 2 v) X Y
            (SmoothStageLead.blockIn_injective Q 2 2 le_rfl v H) with he | ⟨j, hj⟩
        · exact (hne (congrArg Subtype.val he)).elim
        · exact ⟨j, hj.imp (fun ⟨hx', hy'⟩ => ⟨hx'.symm, hy'.symm⟩) (fun ⟨hx', hy'⟩ => ⟨hy'.symm, hx'.symm⟩)⟩
      · rintro ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · rw [hdisk_eq (hlt_c k false).le, hdisk_eq (hlt_c k true).le]
          exact joinedCore_child_centres_meet a k
        · rw [hdisk_eq (hlt_c k false).le, hdisk_eq (hlt_c k true).le]
          exact (joinedCore_child_centres_meet a k).symm
    simple := fun i j hij => by
      by_contra hne
      have hcn : FiniteKinkPorts.center (i, false) ≠ FiniteKinkPorts.center (j, false) := fun he => by
        have hsep := FiniteKinkPorts.center_separation (i, false) (j, false)
          (fun h => hne (congrArg Prod.fst h))
        rw [he, dist_self] at hsep; linarith
      let X : FiniteKinkCore.SourceDisk (childCount Q 1 a) :=
        ⟨FiniteKinkPorts.center (i, false), mem_closedBall_zero_iff.mpr (hlt_c i false).le⟩
      let Y : FiniteKinkCore.SourceDisk (childCount Q 1 a) :=
        ⟨FiniteKinkPorts.center (j, false), mem_closedBall_zero_iff.mpr (hlt_c j false).le⟩
      let v := (Q.children 1).symm a
      have H : extendedCoreDiskStage Q a X = extendedCoreDiskStage Q a Y :=
        (P.collarCore_disk X).symm.trans ((congrArg Subtype.val hij).trans (P.collarCore_disk Y))
      rcases childDisk_coincidence_classification (Q.sign 2 v) X Y
          (SmoothStageLead.blockIn_injective Q 2 2 le_rfl v H) with he | ⟨k, ⟨_, hy⟩ | ⟨hx, _⟩⟩
      · exact hcn (congrArg Subtype.val he)
      · let k' : Fin (childCount Q 1 a) := k
        have hsep := FiniteKinkPorts.center_separation (j, false) (k', true)
          (fun h => Bool.false_ne_true (congrArg Prod.snd h))
        have hy' : FiniteKinkPorts.center (j, false) = FiniteKinkPorts.center (k', true) := hy
        rw [hy', dist_self] at hsep; linarith
      · let k' : Fin (childCount Q 1 a) := k
        have hsep := FiniteKinkPorts.center_separation (i, false) (k', true)
          (fun h => Bool.false_ne_true (congrArg Prod.snd h))
        have hx' : FiniteKinkPorts.center (i, false) = FiniteKinkPorts.center (k', true) := hx
        rw [hx', dist_self] at hsep; linarith }

/-! ### Graded clause (d): based collar cores in `Complement Q` -/

/-- Graded clause (d): every port's collar core is based at `(collarPortParams S hSeam a₀).collarCore 0`
in `Complement Q`, with no uniqueness or `LowNonterminal` hypothesis. -/
def collarCore_based {Q : LevelTree} (S : SmoothStage Q 2) (hSeam : SeamRead S)
    (a₀ a : PortIndex Q 1) :
    BasedSurface (collarPortParams S hSeam a).collarCore
      ((collarPortParams S hSeam a₀).collarCore 0) :=
  ⟨0, (complement_joined Q _ _).somePath, fun z => Path.segment (0 : ℂ) z⟩

end Poincare4D.A9G
