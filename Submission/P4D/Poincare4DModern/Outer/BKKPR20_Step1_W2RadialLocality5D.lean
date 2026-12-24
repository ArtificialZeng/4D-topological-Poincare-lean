import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2LocalExtremalPreparation5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2GroundedChambers5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Uniform radial locality for the finite chamber and the compact
critical-value moves. No bound on the number of critical points is used. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

theorem w2_radial_lower_bound (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (x : CappedCylinder U) : -(1/8:ℝ) < S.r_sm x := by
  have h := (abs_lt.mp (S.r_sm_close x)).1
  linarith [(S.Wctrl.r x).2]

/-- Any two points in a grounded three-slab window differ radially by
less than four. -/
theorem w2_grounded_window_radius_bound
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n R : ℕ} (hR : R ≤ 1) {x y : CappedCylinder U}
    (hx : x ∈ slabWindow S n R) (hy : y ∈ slabWindow S n R) :
    |S.r_sm x-S.r_sm y| < 4 := by
  have hxhi := lt_of_le_of_lt hx.2 (S.slabCut_Ioo (n+R)).2
  have hyhi := lt_of_le_of_lt hy.2 (S.slabCut_Ioo (n+R)).2
  push_cast at hxhi hyhi
  by_cases hn : n ≤ R
  · have hn' : (n:ℝ) ≤ 1 := by exact_mod_cast hn.trans hR
    have hR' : (R:ℝ) ≤ 1 := by exact_mod_cast hR
    rw [abs_lt]
    constructor <;> linarith [w2_radial_lower_bound S x,w2_radial_lower_bound S y]
  · have hnr : R+1 ≤ n := by omega
    have hxlo := lt_of_lt_of_le (S.slabCut_Ioo (n-R-1)).1 (hx.1.resolve_left hn)
    have hylo := lt_of_lt_of_le (S.slabCut_Ioo (n-R-1)).1 (hy.1.resolve_left hn)
    have hcast : ((n-R-1:ℕ):ℝ) = (n:ℝ)-(R:ℝ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n-R),Nat.cast_sub (by omega : R≤n)]
      norm_num
    rw [hcast] at hxlo hylo
    have hR' : (R:ℝ) ≤ 1 := by exact_mod_cast hR
    rw [abs_lt]
    constructor <;> linarith

/-- A five-slab critical-value modification stays within radius six of
the critical point in its central primary slab. -/
theorem w2_slabO5_radius_bound
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (m : ℕ) {p x : CappedInterior U}
    (hp : p ∈ slabO1 S.r_sm S.slabCut m)
    (hx : x ∈ slabO5 S.r_sm S.slabCut m) :
    |S.r_sm x.1-S.r_sm p.1| ≤ 6 := by
  have hxb : x ∈ slabB5 S.r_sm S.slabCut m :=
    openWallWindow_subset_closed _ _ _ _ hx
  have hxhi := lt_of_le_of_lt (slabB5_r_le m hxb) (S.slabCut_Ioo (m+2)).2
  have hphi := (slabO1_r_lt m hp).trans (S.slabCut_Ioo m).2
  push_cast at hxhi
  by_cases hm : 3 ≤ m
  · have hpb : p ∈ slabB5 S.r_sm S.slabCut m := slabO1_subset_slabB5 S.slabCut_strictMono m hp
    have hxlo := (S.slabCut_Ioo (m-3)).1.trans_le (slabB5_r_ge hm hxb)
    have hplo := (S.slabCut_Ioo (m-3)).1.trans_le (slabB5_r_ge hm hpb)
    rw [Nat.cast_sub hm] at hxlo hplo
    push_cast at hxlo hplo
    rw [abs_le]
    constructor <;> linarith
  · have hm' : (m:ℝ) ≤ 2 := by exact_mod_cast (show m ≤ 2 by omega)
    rw [abs_le]
    constructor <;> linarith [w2_radial_lower_bound S x.1,w2_radial_lower_bound S p.1]

/-- A radial radius-twelve neighborhood of a critical point in primary
slab m is contained in the initial finite cutoff m+16. -/
theorem w2_radial_twelve_le_cut
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {m : ℕ} {p : CappedInterior U} (hp : p ∈ slabO1 S.r_sm S.slabCut m)
    {x : CappedInterior U} (hx : |S.r_sm x.1-S.r_sm p.1| ≤ 12) :
    S.r_sm x.1 ≤ S.slabCut (m+16) := by
  have h1 := (slabO1_r_lt m hp).trans (S.slabCut_Ioo m).2
  have h2 := (S.slabCut_Ioo (m+16)).1
  push_cast at h2
  linarith [(abs_le.mp hx).2]

/-- Primary-slab points belong to the corresponding closed slab and
the centered downward grounded chamber. -/
theorem w2_grounded_window_of_primary
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (H : W2DescendingGround5D S)
    (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    {p : CappedInterior U} {m : ℕ} (hp : p ∈ slabO1 S.r_sm S.slabCut m) :
    ∃ R : ℕ, R ≤ 1 ∧ Even (m+R) ∧ p.1 ∈ slabWindow S m R ∧
      ∀ x ∈ slabWindow S m R,
        (connectedComponentIn (slabWindow S m R) x ∩ Set.range (cappedBottom U)).Nonempty := by
  have hp' : p.1 ∈ slabWindow S m 0 := by
    cases m with
    | zero => exact ⟨Or.inl le_rfl,hp.le⟩
    | succ n => exact ⟨Or.inr (by simpa using hp.1.le),hp.2.le⟩
  rcases Nat.even_or_odd m with hm|hm
  · exact ⟨0,by omega,by simpa using hm,hp',fun x hx => w2_grounded_single_descending S H m hm x hx⟩
  · exact ⟨1,le_rfl,hm.add_odd (by decide : Odd 1),slabWindow_mono S (by omega : 0≤1) hp',
    fun x hx => w2_grounded_expanded_ascending S H hδ m hm x hx⟩

#print axioms w2_grounded_window_radius_bound
#print axioms w2_slabO5_radius_bound
#print axioms w2_radial_twelve_le_cut
#print axioms w2_grounded_window_of_primary
end Poincare4DModern.Outer
