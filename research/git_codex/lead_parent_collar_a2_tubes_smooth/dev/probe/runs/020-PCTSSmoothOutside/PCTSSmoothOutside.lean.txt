import PCTSSmoothCharts

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open GlobalSelfPlumbing (Ambient normalRadius)

def outsideNeg (δ ε τ₀ : ℝ) : Set Ambient :=
  negWindow δ ε τ₀ ∩ {q | 1/2 < q.1.re ∧ q.1.re < 1}

theorem isOpen_outsideNeg (δ ε τ₀ : ℝ) : IsOpen (outsideNeg δ ε τ₀) :=
  (isOpen_negWindow δ ε τ₀).inter
    ((isOpen_lt continuous_const contDiff_re_fst.continuous).inter
      (isOpen_lt contDiff_re_fst.continuous continuous_const))

theorem prepared_depth_pos {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (q : Ambient)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε) :
    0 < normalRadius + q.1.im := by
  have hd := (neg_le_abs q.1.im).trans_lt hq.1.1
  have hε := T.small.epsilon_bound
  have hη := T.small.eta_cap
  norm_num [etaCap, normalRadius] at *
  change -q.1.im < T.small.data.ε at hd
  linarith

/-- Actual extended outside piece in the canonical free-outside chart. -/
theorem outside_disk_formula {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (q : Ambient)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hn : q.1.im < 0) (ht : 1/2 < q.1.re ∧ q.1.re < 1) :
    ∃ hd : parentCoord sign k q ∈ FiniteNormalGerms.outsideSource n,
      pieceMap T.coordinates N q = FiniteNormalGerms.outsideChart sign ⟨_,hd⟩ := by
  have hu : |q.2.re| < BoundaryPeriodicFamily.outsideWidth :=
    (Complex.abs_re_le_norm _).trans_lt (hq.1.2.1.trans_le T.coordinates.outside_width)
  have hu16 : |q.2.re| ≤ 1/16 :=
    (Complex.abs_re_le_norm _).trans (hq.1.2.1.le.trans T.coordinates.small)
  have hb := (parent_base_free k (by constructor <;> linarith :
      2 - 2 * q.1.re ∈ Ioo (0 : ℝ) 1) hu hu16).2
  have hr : 0 < normalRadius + q.1.im := prepared_depth_pos T q hq
  have hw : ‖(parentCoord sign k q).2‖ < normalRadius := by
    simp only [parentCoord, norm_smul, Real.norm_eq_abs, Circle.norm_coe, mul_one, abs_of_pos hr]
    linarith
  have hd : parentCoord sign k q ∈ FiniteNormalGerms.outsideSource n := ⟨hb,hw⟩
  have hreg : 0 < regDepth T.coordinates.lam (-q.1.im) q.2 := by
    unfold regDepth
    apply Real.sqrt_pos.2
    nlinarith [sq_nonneg (T.coordinates.lam ‖q.2‖)]
  obtain ⟨o,ho,he⟩ := pieceMap_outside_formula T.coordinates N q hq hreg ht.1.le ht.2.le
  refine ⟨hd,he.trans ?_⟩
  change FiniteKinkPlumbing.outsideInclusion sign o =
    FiniteKinkPlumbing.outsideInclusion sign (FiniteNormalGerms.outsideLift ⟨_,hd⟩)
  apply congrArg (FiniteKinkPlumbing.outsideInclusion sign)
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst ho
  · apply Subtype.ext
    exact congrArg Prod.snd ho

/-- Both canonical transitions on the complete open outside phase piece of every
negative window. Its only geometric input is the existing actual injectivity predicate. -/
theorem outside_canonical_compat (hJ : junctionSmallTarget)
    (hI : FundamentalInjectivityProduced hJ) {n : ℕ} (sign : Fin n → Bool)
    (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) (τ₀ : ℝ)
    (i : Option (FiniteKinkPorts.Label n)) :
    let T := chosenTube hJ sign k ε₀ hε₀
    let S := outsideNeg (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε τ₀
    compatOn (fun q : S => producedMap hJ sign k N ε₀ hε₀ q)
      (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign)) ∧
    compatOn (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign))
      (fun q : S => producedMap hJ sign k N ε₀ hε₀ q) := by
  let T := chosenTube hJ sign k ε₀ hε₀
  let S := outsideNeg (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε τ₀
  have hd : ∀ q ∈ S, parentCoord sign k q ∈ FiniteNormalGerms.outsideSource n := by
    intro q hq
    exact (outside_disk_formula T N q hq.1.1.1 hq.1.2 hq.2).choose
  apply canonical_compat_of_chart sign S (isOpen_outsideNeg _ _ _) _ ?_ none
    (parentCoord sign k) (contDiff_parentCoord sign k).contDiffOn ?_ hd ?_ i
  · intro q q' he
    have hh := negWindow_injective hJ hI sign k N ε₀ hε₀ τ₀
      (a₁ := ⟨q,q.2.1⟩) (a₂ := ⟨q',q'.2.1⟩) he
    exact Subtype.ext (congrArg (fun x : negWindow (ExplicitFiniteGeneratorTubes.radius sign k)
      T.coordinates.ε τ₀ => (x : Ambient)) hh)
  · intro q hq
    apply fderiv_parentCoord_isInvertible sign k ⟨hq.2.1.le,hq.2.2.le⟩
    · exact (Complex.abs_re_le_norm _).trans_lt (hq.1.1.1.1.2.1.trans_le T.coordinates.small)
    · exact prepared_depth_pos T q hq.1.1.1
  · intro q
    exact (outside_disk_formula T N q q.2.1.1.1 q.2.1.2 q.2.2).choose_spec

end PCTS
end Poincare4D.ParentCollarLead
