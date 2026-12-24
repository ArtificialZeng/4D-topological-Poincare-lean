import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_BlockState5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_BatchTubeAssembly5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_GenericHalfControl5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Convert between the global upper-block state and the per-column paste
data, and shrink the actual globally marked upper half without changing
its annular attaching spheres or its intersection matrix. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section Transfer

variable {W_hi M_mid M₁ ι κ : Type}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
  {orient : SmoothOrientation4D M_mid} {belt : ι → AnnularCInfFramedSphere M_mid ∅}

local notation "State" => Step2UpperBlockState W_hi M₁ κ orient belt

def Step2UpperBlockState.columnData (A : State) (j : κ) :
    Step2AnnularColumnData orient belt (A.H.hiTube j) (fun i => A.alg i j) :=
  ⟨A.att j,A.scale j,A.scale_pos j,A.scale_le j,A.inj j,A.regular j,
    A.tube_eq j,fun i => A.finite i j,fun i => A.transverse i j,fun _ => rfl⟩

theorem exists_step2UpperBlockState_of_columns
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (target : ι → κ → ℤ)
    (h : ∀ j, Nonempty (Step2AnnularColumnData orient belt (H.hiTube j) (fun i => target i j))) :
    ∃ A : State, A.H = H ∧ A.alg = target := by
  classical
  let d (j : κ) := Classical.choice (h j)
  let A : State := {
    H := H
    att := fun j => (d j).att
    scale := fun j => (d j).scale
    scale_pos := fun j => (d j).scale_pos
    scale_le := fun j => (d j).scale_le
    tube_eq := fun j => (d j).tube_eq
    inj := fun j => (d j).framing_inj
    regular := fun j => (d j).regular
    finite := fun i j => (d j).finite i
    transverse := fun i j => (d j).transverse i }
  exact ⟨A,rfl,funext fun i => funext fun j => (d j).algebraic i⟩

/-- Only a finite set of belt cores can meet a compact block, by local
finiteness. Its complement is disjoint from any open zone inside the block. -/
theorem exists_step2_finite_belt_cover
    (hLF : LocallyFinite (fun i => Set.range (belt i).core))
    (K U : Set M_mid) (hK : IsCompact K) (hU : U ⊆ K) :
    ∃ F : Finset ι, ∀ i, i ∉ F → Disjoint (Set.range (belt i).core) U := by
  classical
  have h := hLF.finite_nonempty_inter_compact hK
  refine ⟨h.toFinset,?_⟩
  intro i hi
  apply Set.disjoint_left.mpr
  intro x hx hu
  exact hi (h.mem_toFinset.mpr ⟨x,hx,hU hu⟩)

set_option maxHeartbeats 2000000 in
/-- Actual controlled simultaneous tube shrinking preserves every attaching
framing, and every intersection with the fixed global belt family. -/
theorem exists_step2UpperBlockState_shrink
    (A : State)
    (rad : W_hi → ℝ) (hrad : Continuous rad) (center : κ → ℝ)
    (K : ℝ) (hK : 0 ≤ K)
    (hH3 : ∀ j (q : ModelH3), |rad ((A.H.hi.h3Chart j).symm q).1 - center j| ≤ K)
    (hCol : ∀ (m : M₁) (s : unitInterval),
      |rad (A.H.hi.collarHiHomeo.symm (m,s)).1 - rad (A.H.hi.collarHiHomeo.symm (m,0)).1| ≤ K)
    (ρ : κ → ℝ) (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j ≤ 1 / 2) :
    ∃ B : State,
      B.H.hi.botEmb = A.H.hi.botEmb ∧
      B.H.hi_r₀ = A.H.hi_r₀ ∧
      B.H.hiBelt3 = A.H.hiBelt3 ∧
      B.att = A.att ∧ B.alg = A.alg ∧
      B.scale = (fun j => A.scale j * ρ j) ∧
      (∀ (m : M₁) (s : unitInterval), (1/2 : ℝ) ≤ (s : ℝ) →
        (B.H.hi.collarHiHomeo.symm (m,s)).1 = (A.H.hi.collarHiHomeo.symm (m,s)).1) ∧
      (∀ j, B.H.hiTube j = step2ScaleTube (A.H.hiTube j) (ρ j) (hρ0 j) (hρ1 j)) ∧
      (∀ j (q : ModelH3), |rad ((B.H.hi.h3Chart j).symm q).1 - center j| ≤ 9 * K + 4) ∧
      (∀ (m : M₁) (s : unitInterval),
        |rad (B.H.hi.collarHiHomeo.symm (m,s)).1 - rad (B.H.hi.collarHiHomeo.symm (m,0)).1| ≤ 9 * K + 4) ∧
      (∀ j p, |rad (B.H.hi.botEmb (B.H.hiTube j p)) - center j| ≤ K) := by
  obtain ⟨H',hbot,hr0,hbelt,hhigh,hTube,hH3',hCol',hRad⟩ :=
    exists_controlled_shrinkUpperHalf_5d A.H rad hrad center K hK hH3 hCol ρ hρ0 hρ1
  let c (j : κ) := A.scale j * ρ j
  have hc0 (j : κ) : 0 < c j := mul_pos (A.scale_pos j) (hρ0 j)
  have hc1 (j : κ) : c j ≤ 1 / 2 := by
    dsimp [c]
    calc
      A.scale j * ρ j ≤ A.scale j * (1/2) := mul_le_mul_of_nonneg_left (hρ1 j) (A.scale_pos j).le
      _ ≤ 1 / 2 := by linarith [A.scale_le j]
  have hTube' : ∀ j (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
      H'.hiTube j (θ,w) = (A.att j).framing (θ,step2ScaledTubeDisk (c j) (hc0 j) (hc1 j) w) := by
    intro j θ w
    rw [hTube j]
    let v : Metric.closedBall (0 : Euc 2) 2 := ⟨ρ j • w.1,by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (hρ0 j)]
      calc
        ρ j * ‖w.1‖ ≤ ρ j * 2 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.2) (hρ0 j).le
        _ ≤ 2 := by linarith [hρ1 j]⟩
    change A.H.hiTube j (θ,v) = _
    refine (A.tube_eq j θ v).trans ?_
    congr 1
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change A.scale j • (ρ j • w.1) = (A.scale j * ρ j) • w.1
      exact (mul_smul _ _ _).symm
  let B : State := ⟨H',A.att,c,hc0,hc1,hTube',A.inj,A.regular,A.finite,A.transverse⟩
  exact ⟨B,hbot,hr0,hbelt,rfl,rfl,rfl,hhigh,hTube,hH3',hCol',hRad⟩

end Transfer

#print axioms exists_step2UpperBlockState_of_columns
#print axioms exists_step2_finite_belt_cover
#print axioms exists_step2UpperBlockState_shrink

end Poincare4DModern.Outer
