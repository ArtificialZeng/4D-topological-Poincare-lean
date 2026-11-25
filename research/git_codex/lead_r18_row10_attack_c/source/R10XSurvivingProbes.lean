import R10FNonVacuityR45
import R10FBetaCountableR42

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open Set Metric Topology Filter Function
open scoped OnePoint ContinuousMap

namespace Poincare4D.R10X

open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open IdealAdapter IdealDesign
open JointAssociation (unary OrderedAssociation startDepth)
open PlacementContractR3 (SBDefiningData GeometricTower physicalBoundary lowerSpine)
open ActualBetaDesignR4 (BetaPresentationR4 betaSphereMapR4)
open Poincare4D.R10F
open Poincare4D.R10F.R41
open Poincare4D.R10F.R42
open Poincare4D.R10F.R43
open Poincare4D.R10F.R44
open Poincare4D.R10F.R45

private theorem fin_ite_val_zero {P : Prop} [Decidable P] (x : Fin (if P then 1 else 0)) :
    x.val = 0 := by
  rcases x with ⟨xv, hx⟩
  by_cases h : P <;> simp [h] at hx
  exact hx

private def truncChildrenTo (d : ℕ) (x : Fin (if d + 1 ≤ 6 then 1 else 0)) :
    (_ : Fin (if d ≤ 6 then 1 else 0)) × Fin (if d ≤ 5 then 1 else 0) :=
  if hd : d ≤ 5 then
    ⟨⟨0, by simp [show d ≤ 6 by omega]⟩,
     ⟨0, by simp [hd]⟩⟩
  else
    False.elim (by
      rcases x with ⟨_, hx⟩
      have h1 : ¬ (d + 1 ≤ 6) := by omega
      simp [h1] at hx)

private def truncChildrenInv (d : ℕ)
    (p : (_ : Fin (if d ≤ 6 then 1 else 0)) × Fin (if d ≤ 5 then 1 else 0)) :
    Fin (if d + 1 ≤ 6 then 1 else 0) :=
  if hd : d ≤ 5 then
    ⟨0, by simp [show d + 1 ≤ 6 by omega]⟩
  else
    False.elim (by
      rcases p with ⟨_, _, hk⟩
      simp [hd] at hk)

private def truncChildren (d : ℕ) :
    Fin (if d + 1 ≤ 6 then 1 else 0) ≃
      (_ : Fin (if d ≤ 6 then 1 else 0)) × Fin (if d ≤ 5 then 1 else 0) where
  toFun := truncChildrenTo d
  invFun := truncChildrenInv d
  left_inv x := Fin.ext ((fin_ite_val_zero _).trans (fin_ite_val_zero x).symm)
  right_inv := by
    rintro ⟨v, k⟩
    generalize hq : truncChildrenTo d (truncChildrenInv d ⟨v, k⟩) = q
    rcases q with ⟨v', k'⟩
    have hv : v' = v := Fin.ext ((fin_ite_val_zero v').trans (fin_ite_val_zero v).symm)
    subst hv
    exact Sigma.ext rfl (heq_of_eq (Fin.ext ((fin_ite_val_zero k').trans (fin_ite_val_zero k).symm)))

/-- Degenerate finite tree terminating at depth 6 (`¬ NoTerminalVertices`), yet admitting
`GeometricTower _ 5` and `BlockPin`, probing `P` and `U` off nonterminal hosts. -/
def truncatedAfter5 : LevelTree where
  width d := if d ≤ 6 then 1 else 0
  width_zero := rfl
  kinkCount d _ := if d ≤ 5 then 1 else 0
  sign _ _ _ := false
  children := truncChildren

theorem truncatedAfter5_not_nonterminal : ¬ NoTerminalVertices truncatedAfter5 := by
  intro h
  have h6 := h 6 ⟨0, by decide⟩
  simp [truncatedAfter5] at h6

def truncatedAfter5Tower : GeometricTower truncatedAfter5 5 where
  nonterminal := fun d _ => by
    have hd5 : d.val ≤ 5 := Nat.lt_succ_iff.mp d.isLt
    simp [truncatedAfter5, hd5]
  calibration := PlacementContractR3.correctedCalibration
  spines := SpinesR3Assembly.finiteSpines truncatedAfter5 5
  smoothStage := ActualExplicitSeam.smoothStage truncatedAfter5 5

theorem truncatedAfter5_pin : Thm51Rows34.R2.BlockPin truncatedAfter5Tower :=
  SpinesR3Assembly.finiteSpines_block truncatedAfter5 5

theorem placement_and_upper_survive_on_truncatedAfter5 (P : PlacementFamilyLeaf)
    (U : ProtectedUpperChartLeaf P) :
    let pl := placed P truncatedAfter5Tower truncatedAfter5_pin
    (∀ v : Vertex pl.tree 12, 0 < pl.tree.kinkCount 12 v) ∧
    (∀ v, (protectedEngulfingR45 U truncatedAfter5 truncatedAfter5Tower
        truncatedAfter5_pin 1 zero_lt_one).move '' ActualMitosis.placedUpperSix pl.into v ⊆
      ((protectedEngulfingR45 U truncatedAfter5 truncatedAfter5Tower
        truncatedAfter5_pin 1 zero_lt_one).ball v).chart '' {z : FourBall | ‖z.val‖ < 1}) ∧
    (∀ v, range ((protectedEngulfingR45 U truncatedAfter5 truncatedAfter5Tower
        truncatedAfter5_pin 1 zero_lt_one).ball v).chart ⊆
      (physicalBoundary truncatedAfter5 5 ∪
        lowerSpine truncatedAfter5Tower.spines ⟨2, by decide⟩)ᶜ) :=
  ⟨(placed P truncatedAfter5Tower truncatedAfter5_pin).tower.nonterminal ⟨12, by decide⟩,
   protectedEngulfingR45_strict U truncatedAfter5 truncatedAfter5Tower truncatedAfter5_pin 1 zero_lt_one,
   protectedEngulfingR45_protected U truncatedAfter5 truncatedAfter5Tower truncatedAfter5_pin 1 zero_lt_one⟩

/-- Non-self-similar `packageTree` probe for `O`: `local_paths` only constrains depths `≤ 6`. -/
def switchedSignUnary : LevelTree := ActualAlphaDesign.unaryTree (fun d => decide (6 ≤ d))

theorem switchedSignUnary_nonterminal : NoTerminalVertices switchedSignUnary :=
  fun _ _ => Nat.zero_lt_succ 0

theorem switchedSignUnary_path_le6 :
    ∀ d ≤ 6, ∀ v : Vertex switchedSignUnary d,
      vertexPath switchedSignUnary d v = vertexPath unary d (0 : Fin 1) := by
  intro d hd
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro v
    have hd5 : ¬ (6 ≤ d) := by omega
    rw [vertexPath_succ, vertexPath_succ, ih (by omega) (parent switchedSignUnary d v)]
    have hp0 : parent unary d (0 : Fin 1) = (0 : Fin 1) := Fin.eq_zero _
    rw [hp0]
    have hs1 : vertexStep switchedSignUnary d v = Step.mk 1 0 false := by
      change Step.mk 1 (switchedSignUnary.children d v).2 (decide (6 ≤ d)) = Step.mk 1 0 false
      rw [Fin.eq_zero (switchedSignUnary.children d v).2]
      simp [hd5]
    have hs2 : vertexStep unary d (0 : Fin 1) = Step.mk 1 0 false := rfl
    rw [hs1, hs2]

private def oneSwitchedGenerator : Fin 1 ≃ Σ _i : Fin 1, PortIndex switchedSignUnary 5 where
  toFun _ := ⟨0, ⟨(0 : Fin 1), (0 : Fin 1)⟩⟩
  invFun _ := 0
  left_inv x := (Fin.eq_zero x).symm
  right_inv := by
    rintro ⟨i, v, k⟩
    have hi := Fin.eq_zero i; have hv := Fin.eq_zero v; have hk := Fin.eq_zero k
    subst i; subst v; subst k; rfl

def switchedPackageOrdered : OrderedAssociation unary where
  base_infinite := R4NonVacuity.unary_nonterminal
  trees _ := unary
  infinite _ := R4NonVacuity.unary_nonterminal
  prefix_coherent _ _ _ _ := rfl
  top _ _ _ := rfl
  count _ := 1
  rootOrder _ := Equiv.refl _
  packageTree _ _ := switchedSignUnary
  package_infinite _ _ := switchedSignUnary_nonterminal
  generatorCount _ := 1
  generatorOrder _ := oneSwitchedGenerator
  terminalOrder _ := Equiv.refl _
  childOrder _ _ := Equiv.refl _
  local_paths := by
    intro e d hd
    have hbase := JointAssociation.unaryOrdered.local_paths e d hd
    change range (vertexPath unary (startDepth e + d)) = _
    change range (vertexPath unary (startDepth e + d)) = _ at hbase
    rw [hbase]
    ext p; simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨i, _, ⟨v, rfl⟩, rfl⟩
      have hv0 : v = (0 : Fin 1) := Fin.eq_zero v
      subst v
      exact ⟨i, _, ⟨(0 : Fin 1), switchedSignUnary_path_le6 d hd (0 : Fin 1)⟩, rfl⟩
    · rintro ⟨i, _, ⟨v, rfl⟩, rfl⟩
      exact ⟨i, _, ⟨(0 : Fin 1), (switchedSignUnary_path_le6 d hd v).symm⟩, rfl⟩
  terminal_path := by
    intro e j
    exact JointAssociation.unaryOrdered.terminal_path e j
  child_path := by
    intro e b i
    exact JointAssociation.unaryOrdered.child_path e b i

/-- Probe of `SphereSource` & `B8`: `B.Interior` is independent of `B`, and `SphereResidualOn`
is completely invariant under replacing `SphereSource.chart` by any other homeomorphism! -/
theorem sphereSource_interior_indep {T : LevelTree} {D : SBDefiningData T}
    (B₁ B₂ : BetaPresentationR4 D) : B₁.Interior = B₂.Interior := rfl

theorem singularValues_betaSphereMap_indep {T : LevelTree} {D : SBDefiningData T}
    (B : BetaPresentationR4 D)
    (s₁ s₂ : OnePoint B.Interior ≃ₜ DiagramSphere)
    (t : B.SphereQuotient ≃ₜ DiagramSphere) :
    SingularValues (betaSphereMapR4 B s₁ t) = SingularValues (betaSphereMapR4 B s₂ t) := by
  ext z
  constructor
  · rintro ⟨x, y, hne, hx, hy⟩
    refine ⟨s₂ (s₁.symm x), s₂ (s₁.symm y),
      fun h => hne (s₁.symm.injective (s₂.injective h)), ?_, ?_⟩
    · change t (B.sphereQ (s₂.symm (s₂ (s₁.symm x)))) = z; rw [s₂.symm_apply_apply]; exact hx
    · change t (B.sphereQ (s₂.symm (s₂ (s₁.symm y)))) = z; rw [s₂.symm_apply_apply]; exact hy
  · rintro ⟨x, y, hne, hx, hy⟩
    refine ⟨s₁ (s₂.symm x), s₁ (s₂.symm y),
      fun h => hne (s₂.symm.injective (s₁.injective h)), ?_, ?_⟩
    · change t (B.sphereQ (s₁.symm (s₁ (s₂.symm x)))) = z; rw [s₁.symm_apply_apply]; exact hx
    · change t (B.sphereQ (s₁.symm (s₁ (s₂.symm y)))) = z; rw [s₁.symm_apply_apply]; exact hy

theorem sphereResidualOn_iff_of_other_chart {T : LevelTree} {D : SBDefiningData T}
    (B : BetaPresentationR4 D)
    (s₁ s₂ : OnePoint B.Interior ≃ₜ DiagramSphere)
    (t : B.SphereQuotient ≃ₜ DiagramSphere) :
    SphereResidualOn B s₁ t ↔ SphereResidualOn B s₂ t := by
  have aux : ∀ (a b : OnePoint B.Interior ≃ₜ DiagramSphere),
      (∀ δ : ℝ, 0 < δ → (LargeFiberValues (betaSphereMapR4 B a t) δ).Finite) →
      (∀ δ : ℝ, 0 < δ → (LargeFiberValues (betaSphereMapR4 B b t) δ).Finite) := by
    intro a b ha δ hδ
    have huc : UniformContinuous (a.symm.trans b) :=
      CompactSpace.uniformContinuous_of_continuous (a.symm.trans b).continuous
    obtain ⟨δ₁, hδ₁, hdist⟩ := Metric.uniformContinuous_iff.mp huc δ hδ
    refine (ha δ₁ hδ₁).subset ?_
    rintro y ⟨x, x', hx, hx', hxx'⟩
    let u := a (b.symm x)
    let u' := a (b.symm x')
    refine ⟨u, u', ?_, ?_, ?_⟩
    · change t (B.sphereQ (a.symm (a (b.symm x)))) = y; rw [a.symm_apply_apply]; exact hx
    · change t (B.sphereQ (a.symm (a (b.symm x')))) = y; rw [a.symm_apply_apply]; exact hx'
    · by_contra hlt
      have hd := hdist (lt_of_not_ge hlt)
      change dist (b (a.symm u)) (b (a.symm u')) < δ at hd
      simp only [u, u', a.symm_apply_apply, b.apply_symm_apply] at hd
      linarith
  constructor
  · rintro ⟨hL, hN⟩
    exact ⟨aux s₁ s₂ hL, singularValues_betaSphereMap_indep B s₁ s₂ t ▸ hN⟩
  · rintro ⟨hL, hN⟩
    exact ⟨aux s₂ s₁ hL, singularValues_betaSphereMap_indep B s₂ s₁ t ▸ hN⟩

/-- Consumer gap witness: Master Frame R4's `Corrected.row10Target` (4-spine `SourcePlacementR4`)
strictly implies `R41.row10Target` (3-spine `R41.SourcePlacement`), whereas `R41.row10Target`
omits the 4th spine required by `Corrected.ReturnedRequest`. -/
theorem row10Target_of_corrected_row10Target {N : Type} [TopologicalSpace N]
    {Q : LevelTree} {F : Corrected.FramedTower N Q} {hQ : NoTerminalVertices Q}
    (h : Corrected.row10Target F hQ) : R41.row10Target F hQ := by
  obtain ⟨S, A, L, ⟨std⟩⟩ := h
  let S' : R41.SourceChoice Q hQ := ⟨R41.SourcePlacement.ofR4 S.source, S.defining_actual⟩
  let L' : R41.CollarLift A.collar S'.source :=
    { collar := L.collar
      embedding := L.embedding
      root_eq := L.root_eq
      closedCollar := L.closedCollar
      closed_embedding := L.closed_embedding
      closed_eq := L.closed_eq
      restrict_eq := L.restrict_eq }
  exact ⟨S', A, L', ⟨std⟩⟩

end Poincare4D.R10X
