import BufferedCollarSeed

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.BufferedFiniteCriticalAttachments
open ProperCobordism ProperJointHandles OrderedInteriorSlabs
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open RegularCollarAttachment FiniteCommonCriticalAttachments ProtectedFiniteCriticalAttachments

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {s v a : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ s v N} {Y : Type} [TopologicalSpace Y]
  (e : Y≃ₜSublevelSpace g a)

/-- Actual product collar plus the complete protected original finite data.
The original-data producer below constructs both components internally. -/
structure BufferedFiniteData (F : JointFamily U g f₀ f₁ s v N) (a : ℝ)
    {Y : Type} [TopologicalSpace Y] (e : Y≃ₜSublevelSpace g a) where
  finite : ProtectedFiniteData F s v a
  collar : NativeCollarData U g a s finite.low_initial.le

namespace BufferedFiniteData
variable {e} (D : BufferedFiniteData F a e)
abbrev pieces := D.finite.data

def stages (k : ℕ) : (hk : k≤D.pieces.n)→
    CommonStage U g s (D.pieces.gapStart ⟨k,Nat.lt_succ_of_le hk⟩) :=
  Nat.rec (motive := fun k => (hk : k≤D.pieces.n)→
    CommonStage U g s (D.pieces.gapStart ⟨k,Nat.lt_succ_of_le hk⟩))
    (fun _ => (bufferedInitialStage e D.finite.low_initial D.collar).recast D.pieces.gapStart_zero.symm)
    (fun k ih hk =>
      let i : Fin D.pieces.n := ⟨k,by omega⟩
      let prev := ih (by omega)
      let before := (prev.transport (D.pieces.gap i.castSucc)).recast (D.pieces.gapEnd_castSucc i)
      ((D.pieces.crossing i).attach before).recast (D.pieces.gapStart_succ i).symm) k

theorem stages_depth_ge (k : ℕ) (hk : k≤D.pieces.n) : a≤(D.stages k hk).depth := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    let i : Fin D.pieces.n := ⟨k,by omega⟩
    change a≤min (min (D.stages k (by omega)).depth (D.pieces.gap i.castSucc).depth)
      (D.pieces.values i-(D.pieces.crossing i).scales.b)
    exact le_min (le_min (ih (by omega)) (D.finite.low_gap _)) (D.finite.low_crossing i)

def before (i : Fin D.pieces.n) : CommonStage U g s (D.pieces.crossing i).lowerCut :=
  ((D.stages i.val i.isLt.le).transport (D.pieces.gap i.castSucc)).recast (D.pieces.gapEnd_castSucc i)
def attachingAt (i : Fin D.pieces.n) : (D.pieces.crossing i).scales.cut.face→(D.before i).carrier :=
  (D.pieces.crossing i).attaching (D.before i)

/-- The old-source transition is DEFINED solely by the real collar lower copy
and successive literal complete-cell lower copies, never by a new inverse map. -/
def lower (k : ℕ) : (hk : k≤D.pieces.n)→Y→(D.stages k hk).carrier :=
  Nat.rec (motive := fun k => (hk : k≤D.pieces.n)→Y→(D.stages k hk).carrier)
    (fun _ => adjunctionLower (collarAttaching e))
    (fun k ih hk =>
      let i : Fin D.pieces.n := ⟨k,by omega⟩
      adjunctionLower (D.attachingAt i) ∘ ih (by omega)) k

theorem lower_continuous (k : ℕ) (hk : k≤D.pieces.n) : Continuous (D.lower k hk) := by
  induction k with
  | zero => exact continuous_adjunctionLower _ _
  | succ k ih =>
    let i : Fin D.pieces.n := ⟨k,by omega⟩
    exact (continuous_adjunctionLower (D.pieces.crossing i).scales.cut.inclusion
      (D.attachingAt i)).comp (ih (by omega))

/-- This is a PROVED coordinate identity after the literal transition has been
constructed, not its definition. The initial inverse belongs to the accepted
collar only, and its lower-face formula is already independently proved. -/
theorem lower_eq_base (k : ℕ) (hk : k≤D.pieces.n) (x : Y) :
    D.lower k hk x=(D.stages k hk).base
      ⟨(e x).val,(e x).property.trans D.finite.low_initial.le⟩ := by
  induction k with
  | zero => exact bufferedInitial_lower e D.finite.low_initial D.collar x
  | succ k ih =>
    let i : Fin D.pieces.n := ⟨k,by omega⟩
    change adjunctionLower (D.attachingAt i) (D.lower k (by omega) x)=
      adjunctionLower (D.attachingAt i) ((D.stages k (by omega)).base _)
    exact congrArg (adjunctionLower (D.attachingAt i)) (ih (by omega))

def terminal : CommonStage U g s v :=
  ((D.stages D.pieces.n le_rfl).transport (D.pieces.gap (Fin.last D.pieces.n))).recast D.pieces.gapEnd_last
abbrev model := D.terminal.carrier
def homeomorph : D.model≃ₜSublevelSpace g v := D.terminal.homeo
def transition : Y→D.model := D.lower D.pieces.n le_rfl
abbrev bottomTrace : Set D.model := D.terminal.bottomTrace
abbrev topTrace : Set D.model := D.terminal.topTrace

theorem terminal_depth_ge : a≤D.terminal.depth :=
  le_min (D.stages_depth_ge D.pieces.n le_rfl) (D.finite.low_gap _)

/-- EXACT compatibility at EVERY old source point. It is stronger than an
unspecified eventual-stability claim and retains the literal growing source. -/
theorem transition_point (x : Y) : (D.homeomorph (D.transition x)).val=(e x).val := by
  change (D.terminal.homeo (D.lower D.pieces.n le_rfl x)).val=_
  rw [D.lower_eq_base]
  exact D.terminal.deep_fixed _ ((e x).property.trans D.terminal_depth_ge)

theorem transition_continuous : Continuous D.transition := D.lower_continuous _ _

theorem transition_injective : Injective D.transition := by
  intro x y h
  apply e.injective
  apply Subtype.ext
  rw [←D.transition_point x,←D.transition_point y,h]

theorem inverse_old_point (y : SublevelSpace g v) (hy : g y.val≤a) :
    D.homeomorph.symm y=D.transition (e.symm ⟨y.val,hy⟩) := by
  apply D.homeomorph.injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  rw [D.transition_point]
  exact (congrArg Subtype.val (e.apply_symm_apply ⟨y.val,hy⟩)).symm

theorem homeomorph_ends (z : D.model) :
    ((D.homeomorph z).val∈range (bottom (U:Set P)) ↔ z∈D.bottomTrace) ∧
    ((D.homeomorph z).val∈range (top (U:Set P)) ↔ z∈D.topTrace) := D.terminal.ends z

theorem model_nonempty_iff : Nonempty D.model ↔ Nonempty (SublevelSpace g v) :=
  D.terminal.nonempty_iff

theorem model_of_no_values (h : D.pieces.n=0) :
    D.model=collarSource e D.finite.low_initial := by
  unfold model terminal
  change (D.stages D.pieces.n le_rfl).carrier=_
  have hz (k : ℕ) (hk : k≤D.pieces.n) (he : k=0) :
      (D.stages k hk).carrier=collarSource e D.finite.low_initial := by
    subst k
    rfl
  exact hz _ _ h

end BufferedFiniteData
end Poincare4D.BufferedFiniteCriticalAttachments
