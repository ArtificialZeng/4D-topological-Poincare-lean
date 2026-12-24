import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckLocality5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_OrientationSign5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_SlabConnectivityAndPasting5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! State and locality relation for geometric elementary generators in one block.
All sphere realizations refer to the same actual updated upper handle structure. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop Poincare4DModern.Algebra
open scoped Manifold
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local instance instZeroClosedD2_BlockState5D : Zero ClosedD2 := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩

section Iteration

variable {W_hi M_mid M₁ ι κ : Type}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

/-- Rescale the radius-two model tube to the unit framing disk. -/
def step2ScaledTubeDisk (c : ℝ) (hp : 0 < c) (hl : c ≤ 1 / 2)
    (w : Metric.closedBall (0 : Euc 2) 2) : ClosedD2 :=
  ⟨c • w.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2
    calc
      c * ‖w.1‖ ≤ c * 2 := mul_le_mul_of_nonneg_left hw hp.le
      _ ≤ 1 := by linarith⟩

/-- The actual upper half together with every attaching sphere and its
global transverse algebraic-intersection data. -/
structure Step2UpperBlockState (W_hi M₁ κ : Type)
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (orient : SmoothOrientation4D M_mid) (belt : ι → AnnularCInfFramedSphere M_mid ∅) where
  H : RegularUpper3Half5D W_hi M_mid M₁ κ
  att : κ → AnnularCInfFramedSphere M_mid ∅
  scale : κ → ℝ
  scale_pos : ∀ j, 0 < scale j
  scale_le : ∀ j, scale j ≤ 1 / 2
  tube_eq : ∀ j (θ : SphereS2) (v : Metric.closedBall (0 : Euc 2) 2),
    H.hiTube j (θ,v) = (att j).framing (θ,step2ScaledTubeDisk (scale j) (scale_pos j) (scale_le j) v)
  inj : ∀ j, Function.Injective (att j).framing
  regular : ∀ j, (att j).IsRegular
  finite : ∀ i j, {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att j).core q.2}.Finite
  transverse : ∀ i j (q : SphereS2 × SphereS2), (belt i).core q.1 = (att j).core q.2 →
    manifoldTransverseSign4D orient (annularLocalCoreMap4D (belt i) q.1)
      (annularLocalCoreMap4D (att j) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0

variable {orient : SmoothOrientation4D M_mid} {belt : ι → AnnularCInfFramedSphere M_mid ∅}
local notation "State" => Step2UpperBlockState W_hi M₁ κ orient belt

def Step2UpperBlockState.alg (A : State) (i : ι) (j : κ) : ℤ :=
  annularSphereAlgInter orient (belt i) (A.att j) (A.finite i j)

theorem Step2UpperBlockState.core_subset_tube (A : State) (j : κ) :
    Set.range (A.att j).core ⊆ Set.range (A.H.hiTube j) := by
  rintro _ ⟨θ,rfl⟩
  let v : Metric.closedBall (0 : Euc 2) 2 := ⟨0,mem_closedBall_self (by norm_num)⟩
  refine ⟨(θ,v), ?_⟩
  rw [A.tube_eq j]
  have h0 : step2ScaledTubeDisk (A.scale j) (A.scale_pos j) (A.scale_le j) v = 0 := by
    apply Subtype.ext
    change A.scale j • (0 : Euc 2) = 0
    exact smul_zero _
  rw [h0]
  rfl

/-- The locality hypotheses are retained against the original state, so after
any finite list the block still fits the original globally pasted zones. -/
structure Step2UpperBlockLocal (S : Finset κ) (U_blk : Set M_mid) (s₀ : ℝ)
    (A B : State) : Prop where
  bot : B.H.hi.botEmb = A.H.hi.botEmb
  r0 : B.H.hi_r₀ = A.H.hi_r₀
  belt_inactive : ∀ j, j ∉ S → B.H.hiBelt3 j = A.H.hiBelt3 j
  inactive : ∀ j, j ∉ S →
    B.H.hiTube j = A.H.hiTube j ∧ B.H.hi.H3 j = A.H.hi.H3 j ∧
      ∀ q : ModelH3, ((B.H.hi.h3Chart j).symm q).1 = ((A.H.hi.h3Chart j).symm q).1
  att_inactive : ∀ j, j ∉ S → B.att j = A.att j ∧ B.scale j = A.scale j
  high : ∀ (m : M₁) (s : unitInterval), s₀ ≤ s.1 →
    (B.H.hi.collarHiHomeo.symm (m,s)).1 = (A.H.hi.collarHiHomeo.symm (m,s)).1
  outside : ∀ (m : M₁),
    (∀ j ∈ S, (A.H.hi.collarHiHomeo.symm (m,0)).1 ∉ A.H.hi.H3 j) →
    (∀ x ∈ U_blk, A.H.hi.botEmb x ≠ (A.H.hi.collarHiHomeo.symm (m,0)).1) →
    (∀ s : unitInterval, (B.H.hi.collarHiHomeo.symm (m,s)).1 = (A.H.hi.collarHiHomeo.symm (m,s)).1) ∧
    (∀ j ∈ S, (B.H.hi.collarHiHomeo.symm (m,0)).1 ∉ B.H.hi.H3 j)
  active : ∀ j ∈ S, Set.range (B.H.hiTube j) ⊆ U_blk

theorem Step2UpperBlockLocal.refl {S : Finset κ} {U_blk : Set M_mid} {s₀ : ℝ}
    (A : State) (hT : ∀ j ∈ S, Set.range (A.H.hiTube j) ⊆ U_blk) :
    Step2UpperBlockLocal S U_blk s₀ A A :=
  ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => ⟨rfl,rfl,fun _ => rfl⟩,
    fun _ _ => ⟨rfl,rfl⟩,fun _ _ _ => rfl,fun _ h _ => ⟨fun _ => rfl,h⟩,hT⟩

theorem Step2UpperBlockLocal.trans {S : Finset κ} {U_blk : Set M_mid} {s₀ : ℝ}
    {A B C : State} (hAB : Step2UpperBlockLocal S U_blk s₀ A B)
    (hBC : Step2UpperBlockLocal S U_blk s₀ B C) :
    Step2UpperBlockLocal S U_blk s₀ A C := by
  refine ⟨hBC.bot.trans hAB.bot,hBC.r0.trans hAB.r0,
    fun j hj => (hBC.belt_inactive j hj).trans (hAB.belt_inactive j hj),?_,?_,
    fun m s hs => (hBC.high m s hs).trans (hAB.high m s hs),?_,hBC.active⟩
  · intro j hj
    exact ⟨(hBC.inactive j hj).1.trans (hAB.inactive j hj).1,
      (hBC.inactive j hj).2.1.trans (hAB.inactive j hj).2.1,
      fun q => ((hBC.inactive j hj).2.2 q).trans ((hAB.inactive j hj).2.2 q)⟩
  · intro j hj
    exact ⟨(hBC.att_inactive j hj).1.trans (hAB.att_inactive j hj).1,
      (hBC.att_inactive j hj).2.trans (hAB.att_inactive j hj).2⟩
  · intro m hnH3 hnBot
    have h := hAB.outside m hnH3 hnBot
    have hnBot' : ∀ x ∈ U_blk, B.H.hi.botEmb x ≠ (B.H.hi.collarHiHomeo.symm (m,0)).1 := by
      intro x hx
      rw [hAB.bot,h.1 0]
      exact hnBot x hx
    have h' := hBC.outside m h.2 hnBot'
    exact ⟨fun s => (h'.1 s).trans (h.1 s),h'.2⟩

variable [DecidableEq κ]

/-- Finite algebraic operation on one global column family. A transvection
with matrix indices (source,target) adds source to target, so the geometric
slide is target over source. -/
def step2BlockElemAction {n : ℕ} (e : Fin n ↪ κ) (g : ElemUnitStep n)
    (M : ι → κ → ℤ) : ι → κ → ℤ :=
  match g with
  | .slide a b _ pos => fun i j =>
      if j = e b then M i j + (if pos then (1 : ℤ) else -1) * M i (e a) else M i j
  | .neg a => fun i j => if j = e a then -M i j else M i j

set_option maxHeartbeats 1200000 in
/-- A sign generator on the actual marked upper half, with the extra exact
inactive chart/belt fields required by block pasting. -/
theorem exists_step2UpperBlock_neg
    (A : State) (S : Finset κ) (a : κ) (ha : a ∈ S)
    (U_blk : Set M_mid) (s₀ : ℝ)
    (hT : ∀ j ∈ S, Set.range (A.H.hiTube j) ⊆ U_blk) :
    ∃ B : State, Step2UpperBlockLocal S U_blk s₀ A B ∧
      ∀ i j, B.alg i j = if j = a then -A.alg i j else A.alg i j := by
  classical
  let φ : κ → (unitSphere 3 ≃ₜ unitSphere 3) :=
    fun j => if j = a then reflectX0SphereS2 else Homeomorph.refl _
  let H' := reparamUpperHalf_5d A.H φ
  let att' : κ → AnnularCInfFramedSphere M_mid ∅ :=
    fun j => if j = a then (A.att j).reverseOrientStep2 else A.att j
  have hAtt (j : κ) : att' j = if j = a then (A.att j).reverseOrientStep2 else A.att j := rfl
  have hInj : ∀ j, Function.Injective (att' j).framing := by
    intro j
    rw [hAtt j]
    split_ifs
    · exact AnnularCInfFramedSphere.reverseOrient_framing_injStep2 (A.inj j)
    · exact A.inj j
  have hReg : ∀ j, (att' j).IsRegular := by
    intro j
    rw [hAtt j]
    split_ifs
    · exact AnnularCInfFramedSphere.reverseOrient_isRegularStep2 (A.regular j)
    · exact A.regular j
  have hRange (j : κ) : Set.range (H'.hiTube j) = Set.range (A.H.hiTube j) := by
    ext m
    constructor
    · rintro ⟨⟨θ, v⟩, rfl⟩
      exact ⟨(φ j θ, v), rfl⟩
    · rintro ⟨⟨θ, v⟩, rfl⟩
      refine ⟨((φ j).symm θ, v), ?_⟩
      change A.H.hiTube j (φ j ((φ j).symm θ), v) = A.H.hiTube j (θ, v)
      rw [(φ j).apply_symm_apply]
  have hInactive (j : κ) (hj : j ≠ a) : H'.hiTube j = A.H.hiTube j := by
    funext p
    change A.H.hiTube j (φ j p.1, p.2) = A.H.hiTube j p
    have hφ : φ j = Homeomorph.refl _ := if_neg hj
    rw [hφ] <;> rfl
  have hTube' : ∀ j (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
      H'.hiTube j (θ,w) = (att' j).framing (θ,step2ScaledTubeDisk (A.scale j) (A.scale_pos j) (A.scale_le j) w) := by
    intro j θ w
    refine (reparamUpperHalf_5d_hiTube A.H φ j (θ,w)).trans ?_
    by_cases hj : j = a
    · have hφ : φ j = reflectX0SphereS2 := if_pos hj
      rw [hφ, hAtt j, if_pos hj]
      exact A.tube_eq j (reflectX0SphereS2 θ) w
    · have hφ : φ j = Homeomorph.refl _ := if_neg hj
      rw [hφ, hAtt j, if_neg hj]
      exact A.tube_eq j θ w
  have hPair (i : ι) (j : κ) :
      ∃ hfin' : {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att' j).core q.2}.Finite,
        (∀ q : SphereS2 × SphereS2, (belt i).core q.1 = (att' j).core q.2 →
          manifoldTransverseSign4D orient (annularLocalCoreMap4D (belt i) q.1)
            (annularLocalCoreMap4D (att' j) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        annularSphereAlgInter orient (belt i) (att' j) hfin' =
          if j = a then -A.alg i j else A.alg i j := by
    by_cases hj : j = a
    · rw [hAtt j, if_pos hj]
      obtain ⟨hf, he⟩ :=
        annularSphereAlgInter_reverseOrient_rightStep2 orient (belt i) (A.att j) (A.finite i j)
      refine ⟨hf, ?_, by simpa only [if_pos hj,Step2UpperBlockState.alg] using he⟩
      intro q hq
      have hq' : (belt i).core q.1 = (A.att j).core (reflectX0SphereS2 q.2) := hq
      have hn := A.transverse i j (q.1, reflectX0SphereS2 q.2) hq'
      rw [manifoldTransverseSign4D_annular_reverseOrient_rightStep2]
      exact neg_ne_zero.mpr hn
    · rw [hAtt j, if_neg hj]
      exact ⟨A.finite i j,A.transverse i j,by simp only [if_neg hj,Step2UpperBlockState.alg]⟩
  choose hf ht hAlg using hPair
  let B : State := ⟨H',att',A.scale,A.scale_pos,A.scale_le,hTube',hInj,hReg,hf,ht⟩
  refine ⟨B,?_,hAlg⟩
  have hchart (j : κ) (hj : j ≠ a) : H'.hi.H3 j = A.H.hi.H3 j ∧
      ∀ q : ModelH3, ((H'.hi.h3Chart j).symm q).1 = ((A.H.hi.h3Chart j).symm q).1 :=
    reparamUpperHalf_5d_H3_eq_local A.H φ j (if_neg hj)
  have hBelt (j : κ) (hj : j ≠ a) : H'.hiBelt3 j = A.H.hiBelt3 j := by
    funext q
    have hEq : (A.H.hi.collarHiHomeo.symm (H'.hiBelt3 j q,0)).1 =
          (A.H.hi.collarHiHomeo.symm (A.H.hiBelt3 j q,0)).1 := by
      change (H'.hi.collarHiHomeo.symm (H'.hiBelt3 j q,0)).1 = _
      rw [H'.hiBelt3_collar,(hchart j hj).2]
      exact (A.H.hiBelt3_collar j q).symm
    exact congrArg Prod.fst (A.H.hi.collarHiHomeo.symm.injective (Subtype.ext hEq))
  have hn (j : κ) (hj : j ∉ S) : j ≠ a := fun he => hj (he.symm ▸ ha)
  refine ⟨rfl,rfl,fun j hj => hBelt j (hn j hj),fun j hj => ⟨hInactive j (hn j hj),hchart j (hn j hj)⟩,
    ?_,fun _ _ _ => rfl,?_,?_⟩
  · intro j hj
    exact ⟨if_neg (hn j hj),rfl⟩
  · intro m hH3 _
    exact ⟨fun _ => rfl,hH3⟩
  · intro j hj
    change Set.range (H'.hiTube j) ⊆ U_blk
    rw [hRange j]
    exact hT j hj

theorem step2BlockElemAction_restrict {n : ℕ} (e : Fin n ↪ κ)
    (g : ElemUnitStep n) (M : ι → κ → ℤ) :
    (Matrix.of fun i j => step2BlockElemAction e g M i (e j)) =
      (Matrix.of fun i j => M i (e j)) * g.toMatrix := by
  ext i j
  rw [ElemUnitStep.mul_toMatrix_apply]
  cases g <;> simp [step2BlockElemAction, e.injective.eq_iff]

theorem step2BlockFoldl_restrict {n : ℕ} (e : Fin n ↪ κ)
    (L : List (ElemUnitStep n)) (M : ι → κ → ℤ) :
    (Matrix.of fun i j => (L.foldl (fun X g => step2BlockElemAction e g X) M) i (e j)) =
      (Matrix.of fun i j => M i (e j)) * (L.map ElemUnitStep.toMatrix).prod := by
  induction L generalizing M with
  | nil => simp
  | cons g L ih =>
      simp only [List.foldl_cons,List.map_cons,List.prod_cons]
      rw [ih,step2BlockElemAction_restrict,Matrix.mul_assoc]

theorem step2BlockFoldl_mulVec {n : ℕ} (e : Fin n ↪ κ)
    (L : List (ElemUnitStep n)) (M : ι → κ → ℤ) (v : Fin n → ℤ) :
    (Matrix.of fun i j => (L.foldl (fun X g => step2BlockElemAction e g X) M) i (e j)).mulVec v =
      (Matrix.of fun i j => M i (e j)).mulVec
        (L.foldr (fun g w => g.toMatrix.mulVec w) v) := by
  rw [step2BlockFoldl_restrict, ElemUnitStep.foldr_mulVec, Matrix.mulVec_mulVec]

end Iteration

#print axioms Step2UpperBlockLocal.trans
#print axioms exists_step2UpperBlock_neg
#print axioms step2BlockFoldl_restrict
#print axioms step2BlockFoldl_mulVec

end Poincare4DModern.Outer
