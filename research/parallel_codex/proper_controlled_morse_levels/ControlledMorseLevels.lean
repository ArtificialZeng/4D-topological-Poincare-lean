import ActualCappedGlobalMorse
import ControlledSmoothBarriers
import Mathlib.Order.Interval.Set.Infinite

/-! Construct actual controlled sublevels of one fixed function.  The excluded
values are locally finite, rather than a preselected sequence of good values.
The original five controls are transferred using their proved monotonicity. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
namespace Poincare4D.ControlledMorseLevels
open ProperEndExhaustion RegularProperEnds
universe u v w

private theorem exists_avoiding_above (B : Set ℝ)
    (hB : ∀ a b : ℝ, (B ∩ Icc a b).Finite) (c : ℝ) :
    ∃ b : ℝ, c < b ∧ b ∉ B := by
  obtain ⟨b,hb,hnot⟩ := (Ioo_infinite (show c < c+1 by linarith)).exists_notMem_finite (hB c (c+1))
  exact ⟨b,hb.1,fun hn => hnot ⟨hn,hb.1.le,hb.2.le⟩⟩

/-- The same continuous function has a strictly increasing cofinal sequence
of good compact sublevels, with every original whole-time and loop control.
No chosen sequence or replacement function is an input. -/
theorem exists_controlled_sublevel_exhaustion
    {W : Type u} {P : Type v} {Q : Type w}
    [TopologicalSpace W] [TopologicalSpace P] [TopologicalSpace Q]
    (i : C(P,W)) (j : C(Q,W)) (H J : C(unitInterval × W,W))
    (K : CompactExhaustion W)
    (hK : ∀ n, StepControl i j H J (K n) (K (n+1)))
    (g : W → ℝ) (hg : Continuous g)
    (hcompact : ∀ c : ℝ, IsCompact {x | g x ≤ c})
    (B : Set ℝ) (hB : ∀ a b : ℝ, (B ∩ Icc a b).Finite) :
    ∃ (a : ℕ → ℝ) (D : CompactExhaustion W),
      StrictMono a ∧ (∀ n : ℕ, (n:ℝ) < a n ∧ a n ∉ B) ∧
      (∀ n, D n = {x | g x ≤ a n}) ∧
      (∀ n, K n ⊆ interior (D n)) ∧
      ∀ n, StepControl i j H J (D n) (D (n+1)) := by
  classical
  have hbelow (c : ℝ) : {x | g x < c} ⊆ interior {x | g x ≤ c} :=
    interior_maximal (fun x (hx : g x < c) => hx.le) (isOpen_lt hg continuous_const)
  have hnext (n : ℕ) (c : ℝ) : ∃ b : ℝ,
      c+1 < b ∧ (n+1:ℝ) < b ∧ b ∉ B ∧
      K (n+1) ⊆ {x | g x < b} ∧
      StepControl i j H J {x | g x ≤ c} {x | g x ≤ b} := by
    obtain ⟨m,hm⟩ := K.exists_superset_of_isCompact (hcompact c)
    obtain ⟨M,hM⟩ := ((K.isCompact (n+1)).union (K.isCompact (m+1))).bddAbove_image hg.continuousOn
    obtain ⟨b,hb,hbB⟩ := exists_avoiding_above B hB (max (c+1) (max (n+1:ℝ) M))
    have hMb : M < b := (le_max_right (n+1:ℝ) M).trans_lt ((le_max_right (c+1) _).trans_lt hb)
    have hnb : (n+1:ℝ) < b := (le_max_left (n+1:ℝ) M).trans_lt ((le_max_right (c+1) _).trans_lt hb)
    have hcapture : K (m+1) ⊆ {x | g x ≤ b} := by
      intro x hx
      exact (hM ⟨x,Or.inr hx,rfl⟩).trans hMb.le
    refine ⟨b,(le_max_left _ _).trans_lt hb,hnb,hbB,?_,?_⟩
    · intro x hx
      exact (hM ⟨x,Or.inl hx,rfl⟩).trans_lt hMb
    · exact stepControl_refine i j H J hm hcapture (hK m)
  obtain ⟨M,hM⟩ := (K.isCompact 0).bddAbove_image hg.continuousOn
  obtain ⟨a0,ha0,ha0B⟩ := exists_avoiding_above B hB (max 0 M)
  let next (n : ℕ) (c : ℝ) : ℝ := (hnext n c).choose
  let a : ℕ → ℝ := fun n => Nat.recOn n a0 next
  have hstep (n : ℕ) :
      a n+1 < a (n+1) ∧ (n+1:ℝ) < a (n+1) ∧ a (n+1) ∉ B ∧
      K (n+1) ⊆ {x | g x < a (n+1)} ∧
      StepControl i j H J {x | g x ≤ a n} {x | g x ≤ a (n+1)} :=
    (hnext n (a n)).choose_spec
  have hKbelow (n : ℕ) : K n ⊆ {x | g x < a n} := by
    cases n with
    | zero =>
      intro x hx
      exact (hM ⟨x,hx,rfl⟩).trans_lt ((le_max_right 0 M).trans_lt ha0)
    | succ n => exact (hstep n).2.2.2.1
  have hmono : StrictMono a := strictMono_nat_of_lt_succ (fun n => by linarith [(hstep n).1])
  let D : CompactExhaustion W := {
    toFun := fun n => {x | g x ≤ a n}
    isCompact' := fun n => hcompact (a n)
    subset_interior_succ' := fun n x hx => hbelow _ (hx.trans_lt (hmono (Nat.lt_succ_self n)))
    iUnion_eq' := iUnion_eq_univ_iff.mpr fun x => by
      obtain ⟨n,hn⟩ := K.exists_mem x
      exact ⟨n,show g x ≤ a n from (hKbelow n hn).le⟩ }
  refine ⟨a,D,hmono,?_,fun _ => rfl,fun n => (hKbelow n).trans (hbelow _),fun n => (hstep n).2.2.2.2⟩
  intro n
  cases n with
  | zero => simpa only [a,Nat.rec_zero,Nat.cast_zero] using And.intro ((le_max_left 0 M).trans_lt ha0) ha0B
  | succ n => exact ⟨by simpa only [Nat.cast_add,Nat.cast_one] using (hstep n).2.1,(hstep n).2.2.1⟩

section Capped
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse DifferentialGeometry.Morse
open ProperCobordism BoundaryCompatibleSeed
open scoped Manifold ContDiff
variable {P : Type u} [TopologicalSpace P]
  [ChartedSpace Euclidean4 P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
  (U : TopologicalSpace.Opens P)
local instance : ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U) :=
  CappedBoundary.cappedChartedSpace U
local instance : IsManifold ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞ (W U) :=
  CappedBoundary.isManifold_capped U

/-- Construct common regular levels for the fixed actual W function and both
fixed complete-end functions. Their actual bounded critical loci, not Sard
or a selected regular-value sequence, supply the finite excluded values. -/
theorem exists_capped_common_regular_controlled_levels
    (H J : C(unitInterval × W U,W U)) (K : CompactExhaustion (W U))
    (hK : ∀ n, StepControl (bottom (U : Set P)) (top (U : Set P)) H J (K n) (K (n+1)))
    {g : W U → ℝ}
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (hpg : IsProperMap g) (hsub : ∀ a : ℝ,IsCompact {z | g z≤a})
    (hfinite : ∀ C : Set (W U),IsCompact C →
      {z | z∈C ∧ IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g z}.Finite)
    {fBottom : P → ℝ} {fTop : U → ℝ}
    (hfBottom : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ fBottom)
    (hpBottom : IsProperMap fBottom)
    (hmBottom : ∀x,IsCriticalPointAt (𝓘(ℝ,Euclidean4)) fBottom x →
      IsNondegenerateCriticalPointAt (𝓘(ℝ,Euclidean4)) fBottom x)
    (hfTop : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ fTop)
    (hpTop : IsProperMap fTop)
    (hmTop : ∀x,IsCriticalPointAt (𝓘(ℝ,Euclidean4)) fTop x →
      IsNondegenerateCriticalPointAt (𝓘(ℝ,Euclidean4)) fTop x) :
    ∃ (a : ℕ → ℝ) (D : CompactExhaustion (W U)),
      StrictMono a ∧ (∀ n : ℕ,(n:ℝ)<a n) ∧
      (∀ n,D n={z | g z≤a n}) ∧ (∀ n,K n⊆interior (D n)) ∧
      (∀ n,StepControl (bottom (U : Set P)) (top (U : Set P)) H J (D n) (D (n+1))) ∧
      ∀ n,
        (∀ z,g z=a n → ¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g z) ∧
        (∀ x,fBottom x=a n → ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) fBottom x) ∧
        (∀ x,fTop x=a n → ¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) fTop x) := by
  classical
  let Bg : Set ℝ := g '' {z | IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g z}
  let B0 : Set ℝ := fBottom '' {x | IsCriticalPointAt (𝓘(ℝ,Euclidean4)) fBottom x}
  let B1 : Set ℝ := fTop '' {x | IsCriticalPointAt (𝓘(ℝ,Euclidean4)) fTop x}
  have hBg (a b : ℝ) : (Bg ∩ Icc a b).Finite := by
    apply ((hfinite _ (hpg.isCompact_preimage isCompact_Icc)).image g).subset
    rintro t ⟨⟨x,hx,hxt⟩,ht⟩
    exact ⟨x,⟨by simpa only [mem_preimage,hxt] using ht,hx⟩,hxt⟩
  have hB0 (a b : ℝ) : (B0 ∩ Icc a b).Finite := by
    have hfin := finite_criticalPoints_inter_of_isCompact hfBottom
      (hpBottom.isCompact_preimage (isCompact_Icc (a := a) (b := b)))
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun x _ => hmBottom x)
    apply (hfin.image fBottom).subset
    rintro t ⟨⟨x,hx,hxt⟩,ht⟩
    exact ⟨x,⟨by simpa only [mem_preimage,hxt] using ht,hx⟩,hxt⟩
  have hB1 (a b : ℝ) : (B1 ∩ Icc a b).Finite := by
    have hfin := finite_criticalPoints_inter_of_isCompact hfTop
      (hpTop.isCompact_preimage (isCompact_Icc (a := a) (b := b)))
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun x _ => hmTop x)
    apply (hfin.image fTop).subset
    rintro t ⟨⟨x,hx,hxt⟩,ht⟩
    exact ⟨x,⟨by simpa only [mem_preimage,hxt] using ht,hx⟩,hxt⟩
  let B := Bg ∪ B0 ∪ B1
  have hB (a b : ℝ) : (B ∩ Icc a b).Finite := by
    simpa only [B,union_inter_distrib_right] using ((hBg a b).union (hB0 a b)).union (hB1 a b)
  obtain ⟨a,D,ha,hbad,hD,hKD,hctrl⟩ :=
    exists_controlled_sublevel_exhaustion (bottom (U : Set P)) (top (U : Set P)) H J K hK
      g hg.continuous hsub B hB
  refine ⟨a,D,ha,fun n => (hbad n).1,hD,hKD,hctrl,?_⟩
  intro n
  refine ⟨?_,?_,?_⟩
  · intro z hz hc
    exact (hbad n).2 (Or.inl (Or.inl ⟨z,hc,hz⟩))
  · intro z hz hc
    exact (hbad n).2 (Or.inl (Or.inr ⟨z,hc,hz⟩))
  · intro z hz hc
    exact (hbad n).2 (Or.inr ⟨z,hc,hz⟩)

end Capped
end Poincare4D.ControlledMorseLevels

