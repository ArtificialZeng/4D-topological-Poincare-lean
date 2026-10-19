import ProtectedCommonCrossing

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ProtectedFiniteCriticalAttachments
open ProperCobordism ProperJointHandles OrderedInteriorSlabs
open DifferentialGeometry.Topology.Morse FiniteCommonCriticalAttachments

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v a b d : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N}

/-- Actual finite crossings and gaps together with the verified quantitative
bounds that protect one arbitrarily prescribed original lower cut. -/
structure ProtectedFiniteData (F : JointFamily U g f₀ f₁ u v N) (a b d : ℝ) where
  data : CommonFiniteData F a b
  low_initial : d<a
  low_crossing : ∀i, d≤data.values i-(data.crossing i).scales.b
  low_gap : ∀k, d≤(data.gap k).depth

/-- A NEW actual identity stage whose specified depth is d. The older finite
construction's a-1 depth is left unchanged and is never reinterpreted. -/
def initialProtectedStage (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
    (a d : ℝ) (hda : d<a) : CommonStage U g a a :=
  { CommonStage.initial U g a with
    depth := d
    depth_lt := hda
    deep_fixed := fun _ _ => rfl }

namespace ProtectedFiniteData
variable (D : ProtectedFiniteData F a b d)

/-- Literal original quotient recursion from the new d-initialized stage.
Only the established actual CommonStage transport and complete CommonCrossing
attachment constructors are used. -/
def stages (k : ℕ) : (hk : k≤D.data.n)→
    CommonStage U g a (D.data.gapStart ⟨k,Nat.lt_succ_of_le hk⟩) :=
  Nat.rec (motive := fun k => (hk : k≤D.data.n)→
    CommonStage U g a (D.data.gapStart ⟨k,Nat.lt_succ_of_le hk⟩))
    (fun _ => (initialProtectedStage U g a d D.low_initial).recast D.data.gapStart_zero.symm)
    (fun k ih hk =>
      let i : Fin D.data.n := ⟨k,by omega⟩
      let prev := ih (by omega)
      let before := (prev.transport (D.data.gap i.castSucc)).recast (D.data.gapEnd_castSucc i)
      ((D.data.crossing i).attach before).recast (D.data.gapStart_succ i).symm) k

/-- Every actual stage still fixes the requested original low cut, rather than
merely choosing a potentially smaller cut after the finite recursion. -/
theorem stages_depth_ge (k : ℕ) (hk : k≤D.data.n) : d≤(D.stages k hk).depth := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    let i : Fin D.data.n := ⟨k,by omega⟩
    change d≤min (min (D.stages k (by omega)).depth (D.data.gap i.castSucc).depth)
      (D.data.values i-(D.data.crossing i).scales.b)
    exact le_min (le_min (ih (by omega)) (D.low_gap _)) (D.low_crossing i)

def before (i : Fin D.data.n) : CommonStage U g a (D.data.crossing i).lowerCut :=
  ((D.stages i.val i.isLt.le).transport (D.data.gap i.castSucc)).recast (D.data.gapEnd_castSucc i)

def attachingAt (i : Fin D.data.n) : (D.data.crossing i).scales.cut.face→(D.before i).carrier :=
  (D.data.crossing i).attaching (D.before i)

def terminal : CommonStage U g a b :=
  ((D.stages D.data.n le_rfl).transport (D.data.gap (Fin.last D.data.n))).recast D.data.gapEnd_last

abbrev model := D.terminal.carrier
def homeomorph : D.model≃ₜSublevelSpace g b := D.terminal.homeo
def originalLower : SublevelSpace g a→D.model := D.terminal.base
abbrev bottomTrace : Set D.model := D.terminal.bottomTrace
abbrev topTrace : Set D.model := D.terminal.topTrace

theorem terminal_depth_ge : d≤D.terminal.depth :=
  le_min (D.stages_depth_ge D.data.n le_rfl) (D.low_gap _)

theorem deep_fixed (x : SublevelSpace g a) (hx : g x.val≤d) :
    (D.homeomorph (D.originalLower x)).val=x.val :=
  D.terminal.deep_fixed x (hx.trans D.terminal_depth_ge)

theorem inverse_deep (y : SublevelSpace g b) (hy : g y.val≤d) :
    ∃hx : g y.val≤a, D.homeomorph.symm y=D.originalLower ⟨y.val,hx⟩ := by
  have hx : g y.val≤a := hy.trans D.low_initial.le
  refine ⟨hx,?_⟩
  apply D.homeomorph.injective
  rw [Homeomorph.apply_symm_apply]
  exact (Subtype.ext (D.deep_fixed ⟨y.val,hx⟩ hy)).symm

theorem homeomorph_ends (z : D.model) :
    ((D.homeomorph z).val∈range (bottom (U:Set P)) ↔ z∈D.bottomTrace) ∧
    ((D.homeomorph z).val∈range (top (U:Set P)) ↔ z∈D.topTrace) := D.terminal.ends z

theorem model_nonempty_iff : Nonempty D.model ↔ Nonempty (SublevelSpace g b) :=
  D.terminal.nonempty_iff

theorem model_of_no_values (h : D.data.n=0) : D.model=SublevelSpace g a := by
  unfold model terminal
  change (D.stages D.data.n le_rfl).carrier=_
  have hz (k : ℕ) (hk : k≤D.data.n) (he : k=0) :
      (D.stages k hk).carrier=SublevelSpace g a := by
    subst k
    rfl
  exact hz _ _ h

end ProtectedFiniteData
end Poincare4D.ProtectedFiniteCriticalAttachments
