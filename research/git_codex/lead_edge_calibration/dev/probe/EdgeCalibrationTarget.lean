import PlacementGeometry

/-! Literal finite raw-edge calibration. All existence predicates here are unproved. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.EdgeCalibration
open PlacementContract FiniteBranchingPlumbingTower

abbrev Handle := CoreCassonTarget.StandardCompactHandle
abbrev Block {n : ℕ} (s : Fin n → Bool) := FiniteKinkPlumbing.Space s

def standardMark (n : ℕ) (a : FiniteKinkPorts.OuterTorus n) : Handle n :=
  (⟨a.1.val,sphere_subset_closedBall a.1.property⟩,a.2)

abbrev OneSource (s : Fin 1 → Bool) := Block s ⊕ Handle 1

def rawAttach (s σ : Fin 1 → Bool) : C(FiniteKinkPorts.OuterTorus 1,Block s) :=
  (FiniteKinkActualChildren.attachMap s (fun _ => 1) 0).comp
    ⟨FiniteCorrectedOuterMark.markingTwist σ, (FiniteCorrectedOuterMark.markingTwist σ).continuous⟩

def oneRelation (s σ : Fin 1 → Bool) (x y : OneSource s) : Prop :=
  ∃ a : FiniteKinkPorts.OuterTorus 1,
    (x = Sum.inl (rawAttach s σ a) ∧ y = Sum.inr (standardMark 1 a)) ∨
    (y = Sum.inl (rawAttach s σ a) ∧ x = Sum.inr (standardMark 1 a))

abbrev OneOneFilled (s σ : Fin 1 → Bool) := Quot (oneRelation s σ)

def parentMark (s σ : Fin 1 → Bool) (a : FiniteKinkPorts.OuterTorus 1) : OneOneFilled s σ :=
  Quot.mk _ (Sum.inl (FiniteCorrectedOuterMark.correctedMark s a))

def Calibrated (s σ : Fin 1 → Bool) : Prop :=
  ∃ e : OneOneFilled s σ ≃ₜ Handle 1, ∀ a, e (parentMark s σ a) = standardMark 1 a

def edgeCalibrationOneOneTarget : Prop := ∀ s σ : Fin 1 → Bool, Calibrated s σ

structure EdgeData where
  n : ℕ
  sign : Fin n → Bool
  count : Fin n → ℕ
  childSign : ∀ k, Fin (count k) → Bool

def oneData (s σ : Fin 1 → Bool) : EdgeData := ⟨1,s,(fun _ => 1),(fun _ => σ)⟩
def nodeData (T : LevelTree) (d : ℕ) (v : Vertex T d) : EdgeData :=
  ⟨T.kinkCount d v,T.sign d v,(fun k => childCount T d ⟨v,k⟩),
    (fun k => childSign T d ⟨v,k⟩)⟩

abbrev NativeSource (D : EdgeData) := Block D.sign ⊕ (Σ k : Fin D.n, Handle (D.count k))
def nativeRelation (D : EdgeData) (x y : NativeSource D) : Prop :=
  ∃ k : Fin D.n, ∃ a : FiniteKinkPorts.OuterTorus (D.count k),
    let p := FiniteKinkActualChildren.attachMap D.sign D.count k
      (FiniteCorrectedOuterMark.markingTwist (D.childSign k) a)
    let b := standardMark (D.count k) a
    (x = Sum.inl p ∧ y = Sum.inr ⟨k,b⟩) ∨ (y = Sum.inl p ∧ x = Sum.inr ⟨k,b⟩)
abbrev NativeFilled (D : EdgeData) := Quot (nativeRelation D)
def NativeCalibrated (D : EdgeData) : Prop :=
  ∃ e : NativeFilled D ≃ₜ Handle D.n,
    ∀ a, e (Quot.mk _ (Sum.inl (FiniteCorrectedOuterMark.correctedMark D.sign a))) =
      standardMark D.n a

/-- Exact restriction obligation, including every dependent count/sign identification. -/
def specializationStatement : Prop :=
  ∀ (T : LevelTree) (d : ℕ) (v : Vertex T d),
    PlacementContract.ZeroFramingCalibration T →
    ∀ s σ : Fin 1 → Bool, nodeData T d v = oneData s σ → Calibrated s σ

/-- Every arity-one / count-one datum has a literal oneData presentation. -/
def normalizationStatement : Prop :=
  ∀ D : EdgeData, D.n = 1 → (∀ k, D.count k = 1) →
    ∃ s σ : Fin 1 → Bool, D = oneData s σ

end Poincare4D.EdgeCalibration
