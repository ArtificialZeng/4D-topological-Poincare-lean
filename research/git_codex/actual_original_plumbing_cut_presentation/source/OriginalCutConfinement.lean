import OriginalCutTarget
import GlobalPlumbingConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPlumbingCutPresentation
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

open ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

open ActualPlumbingCollisionClassification DifferentialGeometry.Topology
variable {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}

theorem step_equations (G : CompatiblePlumbingData d S P) (i : P.representatives)
    {p q : Ambient} (h : stepAt G i p q) :
    (q.1-i.val.val.2)+(G.jets.right i).change.A q.2=(G.jets.left i).change.B p.2 ∧
    (G.jets.right i).change.B q.2=(p.1-i.val.val.1)+(G.jets.left i).change.A p.2 := by
  have he := congrArg (G.jets.right i).change.Lambda h.2.2
  change (G.jets.right i).change.Lambda (q.1-i.val.val.2,q.2)=
    (G.jets.right i).change.Lambda ((G.jets.right i).change.Lambda.symm
      (((G.jets.left i).change.Lambda (p.1-i.val.val.1,p.2)).swap)) at he
  rw [ContinuousLinearEquiv.apply_symm_apply,(G.jets.right i).change.formula,
    (G.jets.left i).change.formula] at he
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem finite_actual_operator_bound (G : CompatiblePlumbingData d S P) :
    ∃ M : ℝ,0<M ∧ ∀ i : P.representatives,
      ‖(G.jets.left i).change.B.toContinuousLinearMap‖+‖(G.jets.right i).change.A‖≤M ∧
      ‖(G.jets.right i).change.B.toContinuousLinearMap‖+‖(G.jets.left i).change.A‖≤M := by
  letI := P.representatives_finite.fintype
  let C := fun i : P.representatives=>‖(G.jets.left i).change.B.toContinuousLinearMap‖+
    ‖(G.jets.right i).change.A‖+‖(G.jets.right i).change.B.toContinuousLinearMap‖+
    ‖(G.jets.left i).change.A‖
  have hC : ∀ i,0≤C i := fun i=>by dsimp [C]; positivity
  let M := 1+∑ i : P.representatives,C i
  have hsum : 0≤∑ i : P.representatives,C i := Finset.sum_nonneg (fun i _=>hC i)
  refine ⟨M,by dsimp [M]; linarith,?_⟩
  intro i
  have hh : C i≤∑ j : P.representatives,C j := Finset.single_le_sum (fun j _=>hC j) (Finset.mem_univ i)
  dsimp [C,M] at *
  constructor <;> nlinarith [norm_nonneg ((G.jets.left i).change.B.toContinuousLinearMap),
    norm_nonneg ((G.jets.right i).change.A),norm_nonneg ((G.jets.right i).change.B.toContinuousLinearMap),
    norm_nonneg ((G.jets.left i).change.A)]

private theorem norm_sub_bound (A B : ℂ →L[ℝ] ℂ) (w t : ℂ) (n : ℝ)
    (hw : ‖w‖≤n) (ht : ‖t‖≤n) : ‖A w-B t‖≤(‖A‖+‖B‖)*n := by
  calc
    _≤‖A w‖+‖B t‖ := norm_sub_le _ _
    _≤‖A‖*‖w‖+‖B‖*‖t‖ := add_le_add (A.le_opNorm _) (B.le_opNorm _)
    _≤(‖A‖+‖B‖)*n := by
      nlinarith [mul_le_mul_of_nonneg_left hw (norm_nonneg A),mul_le_mul_of_nonneg_left ht (norm_nonneg B)]

theorem quantitative_step_bound (G : CompatiblePlumbingData d S P) (i : P.representatives)
    {r M : ℝ} (hr : 0≤r)
    (hM1 : ‖(G.jets.left i).change.B.toContinuousLinearMap‖+‖(G.jets.right i).change.A‖≤M)
    (hM2 : ‖(G.jets.right i).change.B.toContinuousLinearMap‖+‖(G.jets.left i).change.A‖≤M)
    (p q : CompactParameters S r) (h : stepAt G i p.val q.val) :
    dist p.val.1 i.val.val.1≤M*(r/2) ∧ dist q.val.1 i.val.val.2≤M*(r/2) := by
  obtain ⟨hv,hu⟩ := step_equations G i h
  have hw : ‖p.val.2‖≤r/2 := mem_closedBall_zero_iff.mp p.property.2
  have ht : ‖q.val.2‖≤r/2 := mem_closedBall_zero_iff.mp q.property.2
  have hu' : p.val.1-i.val.val.1=(G.jets.right i).change.B q.val.2-(G.jets.left i).change.A p.val.2 :=
    eq_sub_iff_add_eq.mpr hu.symm
  have hv' : q.val.1-i.val.val.2=(G.jets.left i).change.B p.val.2-(G.jets.right i).change.A q.val.2 :=
    eq_sub_iff_add_eq.mpr hv
  constructor
  · rw [dist_eq_norm,hu']
    exact (norm_sub_bound (G.jets.right i).change.B.toContinuousLinearMap (G.jets.left i).change.A _ _ _ ht hw).trans
      (mul_le_mul_of_nonneg_right hM2 (div_nonneg hr (by norm_num)))
  · rw [dist_eq_norm,hv']
    exact (norm_sub_bound (G.jets.left i).change.B.toContinuousLinearMap (G.jets.right i).change.A _ _ _ hw ht).trans
      (mul_le_mul_of_nonneg_right hM1 (div_nonneg hr (by norm_num)))

/-- Actual checkpoint1 construction, without a successful confinement input. -/
theorem actual_finite_confinement (G : CompatiblePlumbingData d S P) (rmax : ℝ) (hrmax : 0<rmax) :
    ∃ (a r : ℝ) (ha : CutRadius G a),0<r ∧ r<min rmax G.rho ∧
      ∀ (i : P.representatives) (p q : CompactParameters S r),stepAt G i p.val q.val →
        dist p.val.1 i.val.val.1<a/2 ∧ dist q.val.1 i.val.val.2<a/2 := by
  obtain ⟨M,hM,hbound⟩ := finite_actual_operator_bound G
  let a := G.delta/2
  have ha : CutRadius G a := ⟨half_pos G.delta_pos,half_lt_self G.delta_pos⟩
  let b := min rmax G.rho
  have hb : 0<b := lt_min hrmax G.rho_pos
  let r := min (b/2) (a/(2*M))
  have hr : 0<r := lt_min (half_pos hb) (div_pos ha.positive (by positivity))
  have hrr : r<b := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hb)
  have hm : M*(r/2)<a/2 := by
    have hh : r≤a/(2*M) := min_le_right _ _
    have he := (le_div_iff₀ (show 0<2*M by positivity)).mp hh
    nlinarith [ha.positive]
  refine ⟨a,r,ha,hr,hrr,?_⟩
  intro i p q hpq
  have hh := quantitative_step_bound G i hr.le (hbound i).1 (hbound i).2 p q hpq
  exact ⟨hh.1.trans_lt hm,hh.2.trans_lt hm⟩

end Poincare4D.ActualPlumbingCutPresentation
