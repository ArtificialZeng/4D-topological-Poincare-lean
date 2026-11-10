import HoleCData

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign
open Set Metric
open Poincare4D.BingShrinking.Whitehead (Ambient stageT solidTorus)
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapCentre gapHalfWidth)

namespace HoleCData
variable {P : List Bool → Set (List Step)} {θ : List Bool → List Step → ℝ × ℝ → ℝ}
  {e : List Bool} {p : List Step} {lam₁ tol : ℝ}
  {Xc Xm : Type} [MetricSpace Xc] [MetricSpace Xm] {qc : ↥coreK → Xc} {qm : ↥coreK → Xm}
  {B : HoleCBase P θ e p lam₁ qc qm} (D : HoleCData B tol)

abbrev Idx := ↥(holeCLevelIdx P e p D.K)
def face (i : D.Idx) : Bool := i.1.1
def side (i : D.Idx) : Bool := i.1.2.1
def tube (i : D.Idx) : List Step := i.1.2.2.1
def step (i : D.Idx) : Step := i.1.2.2.2
def facePoint (i : D.Idx) (q : Ambient) : Ambient := chartFace (D.tube i) (D.step i) (holeCFaceLevel e (D.face i)) q
def ratio (i : D.Idx) (q : Ambient) : ℝ := D.window (D.side i) q.2.1
def chart (i : D.Idx) : OpenPartialHomeomorph Ambient Xc :=
  (holeChart e p (D.tube i) (D.step i) (holeCFaceLevel e (D.face i)) (HoleCBase.face_level_ne (e := e) (D.face i))
    (D.window (D.side i))).trans B.k

theorem chart_apply (i : D.Idx) (q : Ambient) :
    D.chart i q = holeCParam qc e p (D.ratio i q) (D.facePoint i q) := by
  rw [chart, OpenPartialHomeomorph.coe_trans, Function.comp_apply, B.k_apply, holeChart_apply]
  rfl

theorem ratio_mem (i : D.Idx) {q : Ambient} (hq : q ∈ solidTorus 1) :
    D.ratio i q ∈ Icc (D.n0 (D.side i)) (D.n3 (D.side i)) := by
  apply D.window_mem
  rw [← Real.norm_eq_abs]
  exact (norm_fst_le q.2).trans hq

theorem ratio_valid (i : D.Idx) {q : Ambient} (hq : q ∈ solidTorus 1) :
    0 < D.ratio i q ∧ D.ratio i q ≤ B.L ∧ D.ratio i q ≠ 1 := by
  apply D.window_valid
  rw [← Real.norm_eq_abs]
  exact (norm_fst_le q.2).trans hq

theorem facePoint_tube (i : D.Idx) {q : Ambient} (hq : q ∈ solidTorus 1) :
    ((D.facePoint i q).1, (D.facePoint i q).2.2) ∈ tube3 (D.tube i) := by
  exact mem_image_of_mem (pathMap (D.tube i))
    (openT_subset_stageT (outer_unit_mem_openT (D.step i) (x := (q.1,q.2.2)) ((norm_snd_le q.2).trans hq)))

theorem facePoint_height (i : D.Idx) (q : Ambient) : (D.facePoint i q).2.1 = holeCFaceLevel e (D.face i) := rfl

theorem facePoint_mem (hP : IsPathDesign P) (hp : p ∈ P e) (i : D.Idx) {q : Ambient} (hq : q ∈ solidTorus 1) :
    D.facePoint i q ∈ faceModel e ∧ ‖(D.facePoint i q).2.2‖ ≤ B.r₀ :=
  holeCChartFace_mem hP hp B.margin i.2.1 (D.step i) hq

theorem chart_source (hP : IsPathDesign P) (hp : p ∈ P e) (i : D.Idx) : solidTorus 1 ⊆ (D.chart i).source := by
  intro q hq
  rw [chart, OpenPartialHomeomorph.trans_source]
  have hw : ∀ t : ℝ, |t| ≤ 1 → 0 < D.window (D.side i) t ∧ D.window (D.side i) t < 1+(2-B.r₀)/4 := by
    intro t ht
    have hh := D.window_valid (D.side i) ht
    exact ⟨hh.1, hh.2.1.trans_lt B.L_lt⟩
  refine ⟨holeChart_source e p (D.tube i) (D.step i) _ _ _ B.r_lt
    (fun x hx => holeCModel_norm_le hP hp B.margin i.2.1 (mem_image_of_mem _ hx)) hw hq, ?_⟩
  rw [B.k_source]
  change holeChart e p (D.tube i) (D.step i) _ _ _ q ∈ holeCSingletonLocus P θ e p
  rw [holeChart_apply]
  obtain ⟨hX,hXr⟩ := D.facePoint_mem hP hp i hq
  obtain ⟨h0,hL,h1⟩ := D.ratio_valid i hq
  exact B.param_singleton hP h0 hL h1 hX hXr

/-- The explicit finite reindexing used in the level criterion. -/
def finEquiv (hP : IsPathDesign P) (hp : p ∈ P e) : Fin (Nat.card D.Idx) ≃ D.Idx := by
  haveI : Finite D.Idx := (finite_holeCLevelIdx hP hp D.K).to_subtype
  exact (Finite.equivFin D.Idx).symm
end HoleCData
end Poincare4D.IdealDesign
