import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_BlockState5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # W2-A5 Part 2A: Abstract single-slide interface and finite block iteration

Defines `Step2SingleAnnularHandleSlideUpperHalf5D_A5 : Prop` with the EXACT type of S2's
single-slide theorem `exists_single_annular_handle_slide_upperHalf_v2_5d`
(`BKKPR20_Step2_NeckUpperV2_5D.lean:64`), and proves finite block iteration of elementary
unit steps (slides and sign reversals) over this abstract interface, compiling immediately
against already-built modules.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop Poincare4DModern.Algebra
open scoped Manifold
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local instance instZeroClosedD2_A5_SingleSlideBlockIter5D : Zero ClosedD2 := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩

/-- **Abstract single framed neck slide interface (`Step2SingleAnnularHandleSlideUpperHalf5D_A5`)**:
Definitionally identical to the statement of `exists_single_annular_handle_slide_upperHalf_v2_5d`
in `Poincare4DModern/Outer/BKKPR20_Step2_NeckUpperV2_5D.lean:64-138`. -/
def Step2SingleAnnularHandleSlideUpperHalf5D_A5 : Prop :=
  ∀ {W_hi M_mid M₁ κ : Type}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    [DecidableEq κ]
    (orient : SmoothOrientation4D M_mid)
    (a b : κ) (hab : a ≠ b) (pos : Bool)
    (K_other : Finset κ) (ha_other : a ∉ K_other) (hb_other : b ∉ K_other)
    {U_blk : Set M_mid} (hU_open : IsOpen U_blk) (hU_path : IsPathConnected U_blk)
    (hU_contains : ∀ k ∈ insert a (insert b K_other), Set.range (H.hiTube k) ⊆ U_blk)
    (hU_disj : ∀ k : κ, k ∉ insert a (insert b K_other) → Disjoint U_blk (Set.range (H.hiTube k)))
    (att : ∀ k ∈ insert a (insert b K_other), AnnularCInfFramedSphere M_mid ∅)
    (cT : κ → ℝ)
    (hcT_pos : ∀ k ∈ insert a (insert b K_other), 0 < cT k)
    (hcT_le : ∀ k ∈ insert a (insert b K_other), 2 * cT k ≤ 1)
    (hatt_inj : ∀ k (hk : k ∈ insert a (insert b K_other)), Function.Injective (att k hk).framing)
    (hatt_reg : ∀ k (hk : k ∈ insert a (insert b K_other)), (att k hk).IsRegular)
    (hatt_tube : ∀ k (hk : k ∈ insert a (insert b K_other)) (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
      H.hiTube k (θ, w) = (att k hk).framing (θ, ⟨cT k • w.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos k hk)]
        nlinarith [mem_closedBall_zero_iff.mp w.2, hcT_pos k hk, hcT_le k hk, norm_nonneg w.1])⟩))
    {m : ℕ} (T : Fin m → AnnularCInfFramedSphere M_mid ∅)
    (hT_fin_a : ∀ i : Fin m, {p : SphereS2 × SphereS2 |
      (T i).core p.1 = (att a (Finset.mem_insert_self _ _)).core p.2}.Finite)
    (hT_tr_a : ∀ (i : Fin m) (x y : SphereS2),
      (T i).core x = (att a (Finset.mem_insert_self _ _)).core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x)
        (annularLocalCoreMap4D (att a (Finset.mem_insert_self _ _)) y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    (hT_fin_b : ∀ i : Fin m, {p : SphereS2 × SphereS2 | (T i).core p.1 =
      (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).core p.2}.Finite)
    (hT_tr_b : ∀ (i : Fin m) (x y : SphereS2), (T i).core x =
      (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x)
        (annularLocalCoreMap4D (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    {s₀ : ℝ} (hs₀_lo : (1 / 2 : ℝ) ≤ s₀) (hs₀_hi : s₀ < 1),
    ∃ (H' : RegularUpper3Half5D W_hi M_mid M₁ κ)
      (att_a' : AnnularCInfFramedSphere M_mid ∅)
      (cT' : κ → ℝ)
      (hcT' : ∀ k ∈ insert a (insert b K_other), 0 < cT' k ∧ 2 * cT' k ≤ 1),
      H'.hi.botEmb = H.hi.botEmb ∧
      H'.hi_r₀ = H.hi_r₀ ∧
      (∀ k : κ, k ∉ insert a (insert b K_other) →
        H'.hiBelt3 k = H.hiBelt3 k) ∧
      (∀ k : κ, k ∉ insert a (insert b K_other) →
        H'.hiTube k = H.hiTube k ∧ H'.hi.H3 k = H.hi.H3 k ∧
        ∀ q : ModelH3, ((H'.hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1) ∧
      (∀ (m₁ : M₁) (s : unitInterval), s₀ ≤ s.1 →
        (H'.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ (m₁ : M₁),
        (∀ k ∈ insert a (insert b K_other), (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H.hi.H3 k) →
        (∀ m ∈ U_blk, H.hi.botEmb m ≠ (H.hi.collarHiHomeo.symm (m₁, 0)).1) →
        (∀ s : unitInterval, (H'.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
        (∀ k ∈ insert a (insert b K_other), (H'.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H'.hi.H3 k)) ∧
      Function.Injective att_a'.framing ∧ att_a'.IsRegular ∧
      (∀ k ∈ insert a (insert b K_other), Set.range (H'.hiTube k) ⊆ U_blk) ∧
      (∀ (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
        H'.hiTube a (θ, w) = att_a'.framing (θ, ⟨cT' a • w.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcT' a (Finset.mem_insert_self _ _)).1]
          nlinarith [mem_closedBall_zero_iff.mp w.2, (hcT' a (Finset.mem_insert_self _ _)).1,
            (hcT' a (Finset.mem_insert_self _ _)).2, norm_nonneg w.1])⟩)) ∧
      (∀ k (hk : k ∈ insert b K_other) (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
        H'.hiTube k (θ, w) = (att k (Finset.mem_insert_of_mem hk)).framing (θ, ⟨cT' k • w.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcT' k (Finset.mem_insert_of_mem hk)).1]
          nlinarith [mem_closedBall_zero_iff.mp w.2, (hcT' k (Finset.mem_insert_of_mem hk)).1,
            (hcT' k (Finset.mem_insert_of_mem hk)).2, norm_nonneg w.1])⟩)) ∧
      (∀ i : Fin m,
        ∃ hfin' : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'.core p.2}.Finite,
          (∀ x y : SphereS2, (T i).core x = att_a'.core y →
            manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x) (annularLocalCoreMap4D att_a' y)
              (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
          annularSphereAlgInter orient (T i) att_a' hfin' =
            annularSphereAlgInter orient (T i) (att a (Finset.mem_insert_self _ _)) (hT_fin_a i) +
              (if pos then (1 : ℤ) else -1) *
                annularSphereAlgInter orient (T i)
                  (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) (hT_fin_b i))

section BlockIterationA5

variable {W_hi M_mid M₁ ι κ : Type}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

variable {orient : SmoothOrientation4D M_mid} {belt : ι → AnnularCInfFramedSphere M_mid ∅}
local notation "State" => Step2UpperBlockState W_hi M₁ κ orient belt

variable [DecidableEq κ]

set_option maxHeartbeats 3000000 in
/-- A single geometric slide over the abstract single-slide interface, exported with the
entire global belt family (only finitely many belts meeting `U_blk` enter the local slide). -/
theorem exists_step2UpperBlock_slide_A5
    (hSlide : Step2SingleAnnularHandleSlideUpperHalf5D_A5)
    (A : State) (S : Finset κ) (a b : κ) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) (pos : Bool)
    {U_blk : Set M_mid} (hU : IsOpen U_blk) (hPath : IsPathConnected U_blk)
    (hT : ∀ j ∈ S, Set.range (A.H.hiTube j) ⊆ U_blk)
    (hInactive : ∀ j, j ∉ S → Disjoint U_blk (Set.range (A.H.hiTube j)))
    (F : Finset ι) (hF : ∀ i, i ∉ F → Disjoint (Set.range (belt i).core) U_blk)
    {s₀ : ℝ} (hs₀_lo : (1 / 2 : ℝ) ≤ s₀) (hs₀_hi : s₀ < 1) :
    ∃ B : State, Step2UpperBlockLocal S U_blk s₀ A B ∧
      ∀ i j, B.alg i j = if j = a then A.alg i j +
        (if pos then (1 : ℤ) else -1) * A.alg i b else A.alg i j := by
  classical
  let K_other := (S.erase a).erase b
  have ha_other : a ∉ K_other := by simp [K_other]
  have hb_other : b ∉ K_other := by simp [K_other]
  have hS : insert a (insert b K_other) = S := by
    ext j
    by_cases hja : j = a
    · subst j; simp [ha]
    by_cases hjb : j = b
    · subst j; simp [hb]
    simp [K_other, hja, hjb]
  have hmem (j : κ) (hj : j ∈ S) : j ∈ insert a (insert b K_other) := hS.symm ▸ hj
  have hmem' (j : κ) (hj : j ∈ insert a (insert b K_other)) : j ∈ S := hS ▸ hj
  have hnot (j : κ) (hj : j ∉ S) : j ∉ insert a (insert b K_other) := hS.symm ▸ hj
  let eF := Fintype.equivFin {i : ι // i ∈ F}
  let T : Fin (Fintype.card {i : ι // i ∈ F}) → AnnularCInfFramedSphere M_mid ∅ :=
    fun t => belt (eF.symm t).1
  obtain ⟨H', att_a', cT', hcT', hbot, hr0, hBelt, hinact, hhigh, houtside,
    hInjA, hRegA, hActive, hTubeA, hTubeOther, hInter⟩ :=
      hSlide A.H orient a b hab pos K_other
        ha_other hb_other hU hPath
        (fun j hj => hT j (hmem' j hj))
        (fun j hj => hInactive j (fun hk => hj (hmem j hk)))
        (fun j _ => A.att j) A.scale
        (fun j _ => A.scale_pos j) (fun j _ => by linarith [A.scale_le j])
        (fun j _ => A.inj j) (fun j _ => A.regular j)
        (fun j _ θ w => A.tube_eq j θ w)
        T (fun t => A.finite (eF.symm t).1 a)
        (fun t x y => A.transverse (eF.symm t).1 a (x, y))
        (fun t => A.finite (eF.symm t).1 b)
        (fun t x y => A.transverse (eF.symm t).1 b (x, y))
        hs₀_lo hs₀_hi
  let att' : κ → AnnularCInfFramedSphere M_mid ∅ := fun j => if j = a then att_a' else A.att j
  have hAttA : att' a = att_a' := if_pos rfl
  have hAttOther (j : κ) (hj : j ≠ a) : att' j = A.att j := if_neg hj
  let c' : κ → ℝ := fun j => if j ∈ S then cT' j else A.scale j
  have hc'_mem (j : κ) (hj : j ∈ S) : c' j = cT' j := if_pos hj
  have hc'_not (j : κ) (hj : j ∉ S) : c' j = A.scale j := if_neg hj
  have hp' : ∀ j, 0 < c' j := by
    intro j
    by_cases hj : j ∈ S
    · rw [hc'_mem j hj]; exact (hcT' j (hmem j hj)).1
    · rw [hc'_not j hj]; exact A.scale_pos j
  have hl' : ∀ j, c' j ≤ 1 / 2 := by
    intro j
    by_cases hj : j ∈ S
    · rw [hc'_mem j hj]; linarith [(hcT' j (hmem j hj)).2]
    · rw [hc'_not j hj]; exact A.scale_le j
  have hInj : ∀ j, Function.Injective (att' j).framing := by
    intro j
    by_cases hj : j = a
    · subst j; rw [hAttA]; exact hInjA
    · rw [hAttOther j hj]; exact A.inj j
  have hReg : ∀ j, (att' j).IsRegular := by
    intro j
    by_cases hj : j = a
    · subst j; rw [hAttA]; exact hRegA
    · rw [hAttOther j hj]; exact A.regular j
  have hTube' : ∀ j (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
      H'.hiTube j (θ, w) = (att' j).framing (θ, step2ScaledTubeDisk (c' j) (hp' j) (hl' j) w) := by
    intro j θ w
    by_cases hj : j = a
    · subst j
      refine (hTubeA θ w).trans ?_
      rw [hAttA]
      congr 1
      refine Prod.ext rfl (Subtype.ext ?_)
      change cT' a • w.1 = c' a • w.1
      rw [hc'_mem a ha]
    · rw [hAttOther j hj]
      by_cases hk : j ∈ S
      · have hk' : j ∈ insert b K_other := by
          simpa only [Finset.mem_insert, hj, false_or] using hmem j hk
        refine (hTubeOther j hk' θ w).trans ?_
        congr 1
        refine Prod.ext rfl (Subtype.ext ?_)
        change cT' j • w.1 = c' j • w.1
        rw [hc'_mem j hk]
      · rw [(hinact j (hnot j hk)).1]
        refine (A.tube_eq j θ w).trans ?_
        congr 1
        refine Prod.ext rfl (Subtype.ext ?_)
        change A.scale j • w.1 = c' j • w.1
        rw [hc'_not j hk]
  have hCoreOld (j : κ) (hj : j ∈ S) : Set.range (A.att j).core ⊆ U_blk :=
    (A.core_subset_tube j).trans (hT j hj)
  have hCoreNew : Set.range att_a'.core ⊆ U_blk := by
    rintro _ ⟨θ, rfl⟩
    apply hActive a (hmem a ha)
    let v : Metric.closedBall (0 : Euc 2) 2 := ⟨0, mem_closedBall_self (by norm_num)⟩
    refine ⟨(θ, v), ?_⟩
    rw [hTube' a, hAttA]
    have hv : step2ScaledTubeDisk (c' a) (hp' a) (hl' a) v = 0 := by
      apply Subtype.ext
      change c' a • (0 : Euc 2) = 0
      exact smul_zero _
    rw [hv]
    rfl
  have hPair (i : ι) (j : κ) :
      ∃ hfin' : {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att' j).core q.2}.Finite,
        (∀ q : SphereS2 × SphereS2, (belt i).core q.1 = (att' j).core q.2 →
          manifoldTransverseSign4D orient (annularLocalCoreMap4D (belt i) q.1)
            (annularLocalCoreMap4D (att' j) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        annularSphereAlgInter orient (belt i) (att' j) hfin' =
          if j = a then A.alg i j + (if pos then (1 : ℤ) else -1) * A.alg i b else A.alg i j := by
    by_cases hj : j = a
    · subst j
      rw [hAttA, if_pos rfl]
      by_cases hi : i ∈ F
      · let t := eF ⟨i, hi⟩
        have hti : (eF.symm t).1 = i := by simp [t]
        have hs := hInter t
        change ∃ hfin' : {p : SphereS2 × SphereS2 | (belt (eF.symm t).1).core p.1 = att_a'.core p.2}.Finite,
          (∀ x y : SphereS2, (belt (eF.symm t).1).core x = att_a'.core y →
            manifoldTransverseSign4D orient (annularLocalCoreMap4D (belt (eF.symm t).1) x)
              (annularLocalCoreMap4D att_a' y) (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
          annularSphereAlgInter orient (belt (eF.symm t).1) att_a' hfin' =
            A.alg (eF.symm t).1 a + (if pos then (1 : ℤ) else -1) * A.alg (eF.symm t).1 b at hs
        rw [hti] at hs
        obtain ⟨hf, ht, he⟩ := hs
        exact ⟨hf, fun q => ht q.1 q.2, he⟩
      · have hDnew := (hF i hi).mono_right hCoreNew
        have hDoldA := (hF i hi).mono_right (hCoreOld a ha)
        have hDoldB := (hF i hi).mono_right (hCoreOld b hb)
        have hf : {q : SphereS2 × SphereS2 | (belt i).core q.1 = att_a'.core q.2}.Finite := by
          apply Set.finite_empty.subset
          intro q hq
          exact False.elim (Set.disjoint_left.mp hDnew ⟨q.1, rfl⟩ ⟨q.2, hq.symm⟩)
        refine ⟨hf, ?_, ?_⟩
        · intro q hq
          exact False.elim (Set.disjoint_left.mp hDnew ⟨q.1, rfl⟩ ⟨q.2, hq.symm⟩)
        · unfold Step2UpperBlockState.alg
          rw [annularSphereAlgInter_eq_zero_of_disjoint orient _ _ hDnew,
            annularSphereAlgInter_eq_zero_of_disjoint orient _ _ hDoldA,
            annularSphereAlgInter_eq_zero_of_disjoint orient _ _ hDoldB]
          simp
    · rw [hAttOther j hj, if_neg hj]
      exact ⟨A.finite i j, A.transverse i j, rfl⟩
  choose hf ht hAlg using hPair
  let B : State := ⟨H', att', c', hp', hl', hTube', hInj, hReg, hf, ht⟩
  refine ⟨B, ?_, hAlg⟩
  refine ⟨hbot, hr0, fun j hj => hBelt j (hnot j hj), fun j hj => hinact j (hnot j hj),
    ?_, hhigh, ?_, fun j hj => hActive j (hmem j hj)⟩
  · intro j hj
    exact ⟨hAttOther j (fun he => hj (he.symm ▸ ha)), hc'_not j hj⟩
  · intro m hH3 hBot
    obtain ⟨hCol, hH3'⟩ := houtside m (fun j hj => hH3 j (hmem' j hj)) hBot
    exact ⟨hCol, fun j hj => hH3' j (hmem j hj)⟩

/-- Single geometric elementary generator (slide or sign reversal) in one block. -/
theorem exists_step2UpperBlock_generator_A5
    (hSlide : Step2SingleAnnularHandleSlideUpperHalf5D_A5)
    (A : State) (S : Finset κ) {n : ℕ} (e : Fin n ↪ κ)
    (hE : ∀ j, e j ∈ S) (g : ElemUnitStep n)
    {U_blk : Set M_mid} (hU : IsOpen U_blk) (hPath : IsPathConnected U_blk)
    (hT : ∀ j ∈ S, Set.range (A.H.hiTube j) ⊆ U_blk)
    (hInactive : ∀ j, j ∉ S → Disjoint U_blk (Set.range (A.H.hiTube j)))
    (F : Finset ι) (hF : ∀ i, i ∉ F → Disjoint (Set.range (belt i).core) U_blk)
    {s₀ : ℝ} (hs₀_lo : (1 / 2 : ℝ) ≤ s₀) (hs₀_hi : s₀ < 1) :
    ∃ B : State, Step2UpperBlockLocal S U_blk s₀ A B ∧
      B.alg = step2BlockElemAction e g A.alg := by
  cases g with
  | slide a b hab pos =>
      obtain ⟨B, hL, hEq⟩ := exists_step2UpperBlock_slide_A5 hSlide A S (e b) (e a)
        (hE b) (hE a) (fun h => hab (e.injective h.symm)) pos
        hU hPath hT hInactive F hF hs₀_lo hs₀_hi
      exact ⟨B, hL, funext fun i => funext fun j => hEq i j⟩
  | neg a =>
      obtain ⟨B, hL, hEq⟩ := exists_step2UpperBlock_neg A S (e a) (hE a) U_blk s₀ hT
      exact ⟨B, hL, funext fun i => funext fun j => hEq i j⟩

/-- Iteration of a finite list of elementary generators inside one block, preserving
all locality premises required for disjoint-block pasting. -/
theorem exists_step2UpperBlock_foldl_A5
    (hSlide : Step2SingleAnnularHandleSlideUpperHalf5D_A5)
    (A : State) (S : Finset κ) {n : ℕ} (e : Fin n ↪ κ)
    (hE : ∀ j, e j ∈ S) (L : List (ElemUnitStep n))
    {U_blk : Set M_mid} (hU : IsOpen U_blk) (hPath : IsPathConnected U_blk)
    (hT : ∀ j ∈ S, Set.range (A.H.hiTube j) ⊆ U_blk)
    (hInactive : ∀ j, j ∉ S → Disjoint U_blk (Set.range (A.H.hiTube j)))
    (F : Finset ι) (hF : ∀ i, i ∉ F → Disjoint (Set.range (belt i).core) U_blk)
    {s₀ : ℝ} (hs₀_lo : (1 / 2 : ℝ) ≤ s₀) (hs₀_hi : s₀ < 1) :
    ∃ B : State, Step2UpperBlockLocal S U_blk s₀ A B ∧
      B.alg = L.foldl (fun M g => step2BlockElemAction e g M) A.alg := by
  induction L generalizing A with
  | nil => exact ⟨A, Step2UpperBlockLocal.refl A hT, rfl⟩
  | cons g L ih =>
      obtain ⟨B, hAB, hEq⟩ := exists_step2UpperBlock_generator_A5 hSlide A S e hE g
        hU hPath hT hInactive F hF hs₀_lo hs₀_hi
      have hInactive' : ∀ j, j ∉ S → Disjoint U_blk (Set.range (B.H.hiTube j)) := by
        intro j hj
        rw [(hAB.inactive j hj).1]
        exact hInactive j hj
      obtain ⟨C, hBC, hEq'⟩ := ih B hAB.active hInactive'
      refine ⟨C, hAB.trans hBC, ?_⟩
      rw [hEq', hEq]
      rfl

/-- Realization of any finite list of elementary unit steps inside one block as exact right
matrix multiplication on the block's columns, preserving all inactive handles and locality. -/
theorem exists_step2UpperBlock_list_A5
    (hSlide : Step2SingleAnnularHandleSlideUpperHalf5D_A5)
    (A : State) {n : ℕ} (e : Fin n ↪ κ) (L : List (ElemUnitStep n))
    {U_blk : Set M_mid} (hU : IsOpen U_blk) (hPath : IsPathConnected U_blk)
    (hT : ∀ j ∈ Finset.univ.map e, Set.range (A.H.hiTube j) ⊆ U_blk)
    (hInactive : ∀ j, j ∉ Finset.univ.map e → Disjoint U_blk (Set.range (A.H.hiTube j)))
    (F : Finset ι) (hF : ∀ i, i ∉ F → Disjoint (Set.range (belt i).core) U_blk)
    {s₀ : ℝ} (hs₀_lo : (1 / 2 : ℝ) ≤ s₀) (hs₀_hi : s₀ < 1) :
    ∃ B : State, Step2UpperBlockLocal (Finset.univ.map e) U_blk s₀ A B ∧
      (Matrix.of fun i j => B.alg i (e j)) =
        (Matrix.of fun i j => A.alg i (e j)) * (L.map ElemUnitStep.toMatrix).prod := by
  obtain ⟨B, hL, hEq⟩ := exists_step2UpperBlock_foldl_A5 hSlide A (Finset.univ.map e) e
    (fun j => Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩) L
    hU hPath hT hInactive F hF hs₀_lo hs₀_hi
  exact ⟨B, hL, by rw [hEq, step2BlockFoldl_restrict]⟩

theorem exists_step2UpperBlock_list_mulVec_A5
    (hSlide : Step2SingleAnnularHandleSlideUpperHalf5D_A5)
    (A : State) {n : ℕ} (e : Fin n ↪ κ) (L : List (ElemUnitStep n))
    {U_blk : Set M_mid} (hU : IsOpen U_blk) (hPath : IsPathConnected U_blk)
    (hT : ∀ j ∈ Finset.univ.map e, Set.range (A.H.hiTube j) ⊆ U_blk)
    (hInactive : ∀ j, j ∉ Finset.univ.map e → Disjoint U_blk (Set.range (A.H.hiTube j)))
    (F : Finset ι) (hF : ∀ i, i ∉ F → Disjoint (Set.range (belt i).core) U_blk)
    {s₀ : ℝ} (hs₀_lo : (1 / 2 : ℝ) ≤ s₀) (hs₀_hi : s₀ < 1) :
    ∃ B : State, Step2UpperBlockLocal (Finset.univ.map e) U_blk s₀ A B ∧
      ∀ v : Fin n → ℤ, (Matrix.of fun i j => B.alg i (e j)).mulVec v =
        (Matrix.of fun i j => A.alg i (e j)).mulVec
          (L.foldr (fun g w => g.toMatrix.mulVec w) v) := by
  obtain ⟨B, hL, hEq⟩ := exists_step2UpperBlock_list_A5 hSlide A e L
    hU hPath hT hInactive F hF hs₀_lo hs₀_hi
  refine ⟨B, hL, fun v => ?_⟩
  rw [hEq, ElemUnitStep.foldr_mulVec, Matrix.mulVec_mulVec]

end BlockIterationA5

#print axioms exists_step2UpperBlock_slide_A5
#print axioms exists_step2UpperBlock_generator_A5
#print axioms exists_step2UpperBlock_foldl_A5
#print axioms exists_step2UpperBlock_list_A5
#print axioms exists_step2UpperBlock_list_mulVec_A5

end Poincare4DModern.Outer
