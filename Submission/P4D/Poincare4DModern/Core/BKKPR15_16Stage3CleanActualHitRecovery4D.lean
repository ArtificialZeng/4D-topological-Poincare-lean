import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CleanExternalMerge4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CleanRebase4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3FullMasterSourceClassification4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SphereExteriorSigns4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Recover actual current source transversality and no-double-point
properties of a triple-cleaned Whitney core from its exact external
source patches. This is not a regularity assumption on a new W:
all actual hits are captured by the closed source exclusion obstacle. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Recovery
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι} {S : Stage2BalancedDETData P δ}
  {m : ℤ} {rW rt : ℝ} {Φ : Euc4 → M} {Q : Set M}
  {n : ℕ} {surf : Fin n → Euc 2 → M} {dom : Fin n → Set (Euc 2)}
  (C : CleanWhitneyState m rW rt Φ Q surf dom)
  (source : Fin n → SheetDom ι)

/-- Disc and sphere chart source tags cannot cross their summand, and
a disc-chart coordinate is its actual disc source value. -/
lemma stage3_lift_disc_case (a : SheetDom ι) (y : Euc 2)
    (hy : y∈stage3ActualSourceChartDomain a) (i : ι) (x : ClosedD2)
    (h : stage3ActualSourceChartLift a y=Sum.inl (i,x)) :
    ∃ x₀ : ClosedD2, a=Sum.inl (i,x₀) ∧ y=x.1 := by
  rcases a with ⟨j,x₀⟩|⟨j,u₀⟩
  · have hy' : y∈OpenD2 := hy
    let z : ClosedD2 := ⟨y,Metric.ball_subset_closedBall hy'⟩
    have hz : stage3ActualSourceChartLift (Sum.inl (j,x₀)) y=Sum.inl (j,z) :=
      stage3ActualSourceChartLift_disc j x₀ z hy'
    rw [hz] at h
    have hjx := Sum.inl.inj h
    obtain rfl : j=i := congrArg Prod.fst hjx
    exact ⟨x₀,rfl,congrArg (fun z : ι × ClosedD2 => z.2.1) hjx⟩
  · let u := stage3TaggedSphereParam u₀ y
    have hh := stage3ActualSourceChartLift_sphere j u₀ u (q:=y) rfl
    rw [hh] at h
    cases h

lemma stage3_lift_sphere_case (a : SheetDom ι) (y : Euc 2)
    (hy : y∈stage3ActualSourceChartDomain a) (i : ι) (u : SphereS2)
    (h : stage3ActualSourceChartLift a y=Sum.inr (i,u)) :
    ∃ u₀ : SphereS2, a=Sum.inr (i,u₀) ∧ stage3TaggedSphereParam u₀ y=u := by
  rcases a with ⟨j,x₀⟩|⟨j,u₀⟩
  · have hy' : y∈OpenD2 := hy
    let z : ClosedD2 := ⟨y,Metric.ball_subset_closedBall hy'⟩
    have hz : stage3ActualSourceChartLift (Sum.inl (j,x₀)) y=Sum.inl (j,z) :=
      stage3ActualSourceChartLift_disc j x₀ z hy'
    rw [hz] at h
    cases h
  · have hh := stage3ActualSourceChartLift_sphere j u₀ (stage3TaggedSphereParam u₀ y) (q:=y) rfl
    rw [hh] at h
    have hju := Sum.inr.inj h
    obtain rfl : j=i := congrArg Prod.fst hju
    exact ⟨u₀,rfl,congrArg Prod.snd hju⟩

/-- Exact source coverage after cleaning recovers every actual strict
original hit, with transversality and no sheet-double or active
Whitney-self-double at such a hit. -/
theorem CleanWhitneyState.recover_actual_hit_geometry
    (hmap : ∀ j, surf j = stage3ActualSourceChartMap S (source j))
    (hdom : ∀ j, dom j ⊆ stage3ActualSourceChartDomain (source j))
    (hcover : ∀ p∈parabLensInt2D, ∀ a : SheetDom ι,
      C.coreMap p=sheetCore S.F₁ S.G₁ a →
      ∃ j, ∃ y∈dom j, stage3ActualSourceChartLift (source j) y=a ∧ C.coreMap p=surf j y)
    (hClean : C.tripleSet=∅) :
    (∀ p∈parabLensInt2D, ∀ i (x : ClosedD2),
      IsManifoldTransverseAt 4 C.coreMap (discCoreMap4D (S.F₁ i)) p x.1) ∧
    (∀ p∈parabLensInt2D, ∀ i (u : SphereS2),
      IsManifoldTransverseAt 4 C.coreMap (sphereLocalCoreMap4D (S.G₁ i) u) p (sphereLocalCoord4D u)) ∧
    (∀ p∈parabLensInt2D, ∀ a b : SheetDom ι, a≠b →
      sheetCore S.F₁ S.G₁ a=sheetCore S.F₁ S.G₁ b → C.coreMap p≠sheetCore S.F₁ S.G₁ a) ∧
    {pa : Euc 2 × SheetDom ι | pa.1∈parabLensInt2D ∧ C.coreMap pa.1=sheetCore S.F₁ S.G₁ pa.2}.Finite ∧
    (∀ p∈parabLensInt2D, ∀ a : SheetDom ι, C.coreMap p=sheetCore S.F₁ S.G₁ a →
      ∀ q∈parabLens2D, p≠q → C.coreMap p≠C.coreMap q) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p hp i x he
    have hh : C.coreMap p=sheetCore S.F₁ S.G₁ (Sum.inl (i,x)) :=
      he.trans (discCoreMap4D_eq_core _ x)
    obtain ⟨j,y,hy,hL,hE⟩ := hcover p hp _ hh
    obtain ⟨x₀,hsrc,hyx⟩ := stage3_lift_disc_case (source j) y (hdom j hy) i x hL
    have htr : IsManifoldTransverseAt 4 C.coreMap (surf j) p y :=
      C.ext_tr j p (parabLensInt2D_subset_parabLens2D hp) y hy
    rw [hmap j,hsrc,stage3ActualSourceChartMap_disc,hyx] at htr
    exact htr he
  · intro p hp i u he
    have hLoc : sphereLocalCoreMap4D (S.G₁ i) u (sphereLocalCoord4D u)=(S.G₁ i).core u := by
      unfold sphereLocalCoreMap4D
      rw [sphereLocalParam4D_sphereLocalCoord4D]
      exact (S.G₁ i).extMap_eq u ⟨0,Metric.mem_closedBall_self zero_le_one⟩
    have hh : C.coreMap p=sheetCore S.F₁ S.G₁ (Sum.inr (i,u)) := he.trans hLoc
    obtain ⟨j,y,hy,hL,hE⟩ := hcover p hp _ hh
    obtain ⟨u₀,hsrc,hyu⟩ := stage3_lift_sphere_case (source j) y (hdom j hy) i u hL
    have htr : IsManifoldTransverseAt 4 C.coreMap (surf j) p y :=
      C.ext_tr j p (parabLensInt2D_subset_parabLens2D hp) y hy
    have hEq : C.coreMap p=sphereLocalCoreMap4D (S.G₁ i) u₀ y := by
      rwa [hmap j,hsrc,stage3ActualSourceChartMap_sphere] at hE
    rw [hmap j,hsrc,stage3ActualSourceChartMap_sphere] at htr
    have hn := (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mpr htr
    have hs := p1a_sphere_exterior_chart_sign P.orient (S.G₁ i) u₀ C.coreMap p y hEq
    change manifoldTransverseSign4D P.orient C.coreMap (sphereLocalCoreMap4D (S.G₁ i) u₀) p y =
      manifoldTransverseSign4D P.orient C.coreMap
        (sphereLocalCoreMap4D (S.G₁ i) (stage3TaggedSphereParam u₀ y)) p
        (sphereLocalCoord4D (stage3TaggedSphereParam u₀ y)) at hs
    rw [hs,hyu] at hn
    exact ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient he).mp hn) he
  · intro p hp a b hne hab ha
    obtain ⟨j,y,hy,hLa,hE⟩ := hcover p hp a ha
    obtain ⟨l,z,hz,hLb,hE'⟩ := hcover p hp b (ha.trans hab)
    have hne' : j≠l ∨ y≠z := by
      by_contra h
      push Not at h
      obtain ⟨rfl,rfl⟩ := h
      exact hne (hLa.symm.trans hLb)
    exact C.ext_no_dp_on_W j l y hy z hz hne' (hE.symm.trans hE') p
      (parabLensInt2D_subset_parabLens2D hp) hE
  · let A (j : Fin n) : Set (Euc 2 × Euc 2) :=
      {py | py.1∈parabLens2D ∧ py.2∈dom j ∧ C.coreMap py.1=surf j py.2}
    have hA (j : Fin n) : (A j).Finite := C.ext_fin j
    have hFin : (⋃ j, (fun py : Euc 2 × Euc 2 =>
        (py.1,stage3ActualSourceChartLift (source j) py.2)) '' A j).Finite :=
      Set.finite_iUnion fun j => (hA j).image _
    refine hFin.subset ?_
    intro pa hpa
    obtain ⟨j,y,hy,hL,hE⟩ := hcover pa.1 hpa.1 pa.2 hpa.2
    exact Set.mem_iUnion.mpr ⟨j,(pa.1,y),
      ⟨parabLensInt2D_subset_parabLens2D hpa.1,hy,hE⟩,Prod.ext rfl hL⟩
  · intro p hp a ha q hq hne he
    obtain ⟨j,y,hy,_,hE⟩ := hcover p hp a ha
    exact C.external_hit_unique_whitney_branch hClean p
      (parabLensInt2D_subset_parabLens2D hp) j y hy hE q hq hne.symm he.symm

/-- Weakening the closed obstacle does not alter a prepared clean
Whitney map, its widths, probes or exact compact carrier. -/
def CleanWhitneyState.weakenObstacle {Q' : Set M} (h : Q'⊆Q) :
    CleanWhitneyState m rW rt Φ Q' surf dom where
  rW_pos := C.rW_pos
  rtop_pos := C.rtop_pos
  rtop_le := C.rtop_le
  rtop_lt := C.rtop_lt
  Ψ_W := C.Ψ_W
  sm := C.sm
  bij := C.bij
  eq_top := C.eq_top
  img_sub := C.img_sub
  img_in := C.img_in
  disj_K := fun p hp hQ => C.disj_K p hp (h hQ)
  F_disj_int := C.F_disj_int
  self_tr := C.self_tr
  dp_fin := C.dp_fin
  dp_int := C.dp_int
  ext_int := C.ext_int
  ext_dom_int := C.ext_dom_int
  ext_tr := C.ext_tr
  ext_fin := C.ext_fin
  ext_no_dp_on_W := C.ext_no_dp_on_W

end Recovery
#print axioms stage3_lift_disc_case
#print axioms stage3_lift_sphere_case
#print axioms CleanWhitneyState.recover_actual_hit_geometry
#print axioms CleanWhitneyState.weakenObstacle
end Poincare4DModern.Core
