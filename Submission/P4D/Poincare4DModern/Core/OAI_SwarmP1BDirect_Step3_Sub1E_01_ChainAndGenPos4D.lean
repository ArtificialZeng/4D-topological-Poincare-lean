import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1Reduction4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_DualPre_01_NormalCompress4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Sub1E Part 1: Hop-Chain Algebra, Parametric Assembly & Compression
(`OAI_SwarmP1BDirect_Step3_Sub1E_01_ChainAndGenPos4D`)

Modular foundation for Step 3A Half-2 (`P1BStep3Sub1E_Half2SeparateMinusCaps`, Corrected Route B):
1. **Symmetric `p1bEps1` chain algebra**: reflexivity, symmetry, monotonicity, transitivity,
   3-way jump (`m_a + m_b + m_y`, covering `10 + 10 + 6 = 26` and `10 + 10 + 10 = 30 ≤ 47`),
   and **openness** of `{x | P1BStep3SymEps1Chain r ε m x a}` for `1 ≤ m` (zero extra hop loss
   when thickening compact sets into open rooms!).
2. **Parametric `m_rad ≤ 47` separated-cores assembly (`p1bStep3_separatedCores_of_hopRad`)**:
   wires `p1bStep3_assemble_separatedSevenLevel` + `attack3_p1bEps1_chain_budget` (`2 * m_rad + 2 ≤ 96 ≤ 99`)
   for any `m_rad ≤ 47` (handling both `m_rad = 26` and `m_rad = 30`).
3. **Automatic countability & local finiteness**: for any `T6' : ∀ k, P1BDirectRerootedSixLevel D H5.U k`
   and any `m`-hop family (`2 * m ≤ 97`), proves `Countable OG.κ`, `Countable (Σ k, (T6' k).tower.Terminal)`,
   `LocallyFinite (fun k => (T6' k).baseCarrier)`, and `LocallyFinite` of the terminal-indexed family.
4. **Full-framing normal compression (`p1bStep3_sub1E_compress_bodyClearMinusCaps`)**:
   using frozen `p1bStep3_outletDisk_compressNormal_into_open`, compresses all `F7_pos` (`≤ m_pos` hops)
   and `G7_neg` (`≤ m_neg` hops) into open `m_pos`/`m_neg`-hop rooms so `F7_pos'` has globally
   pairwise-disjoint **full framings**, disjoint from all `G7_neg'` **full framings**, foreign
   `baseCarrier`s, and `OG.obstacleWExt`, with both full-framing families `LocallyFinite`, while
   preserving every `core`, `discCoreMap4D`, `collar`, `balanced`, `transverse`, `no_triple`, `dp_open`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Symmetric `p1bEps1` Hop-Chain Algebra -/

section ChainAlgebra

variable {M : Type} {r : M → HalfLine} {ε : ControlRadius}

lemma p1bStep3_symEps1Chain_refl (m : ℕ) (x : M) :
    P1BStep3SymEps1Chain r ε m x x :=
  ⟨fun _ => x, rfl, rfl,
    fun _ => by rw [dist_self]; exact (p1bEps1 ε).pos (r x),
    fun _ => by rw [dist_self]; exact (p1bEps1 ε).pos (r x)⟩

lemma p1bStep3_symEps1Chain_single {x y : M}
    (hf : dist (r x) (r y) < p1bEps1 ε (r x))
    (hb : dist (r y) (r x) < p1bEps1 ε (r y)) :
    P1BStep3SymEps1Chain r ε 1 x y := by
  refine ⟨fun i => if i.1 = 0 then x else y, rfl, by simp, fun i => ?_, fun i => ?_⟩
  · have hi : i.1 = 0 := Nat.lt_one_iff.mp i.2
    simpa [Fin.val_castSucc, Fin.val_succ, hi] using hf
  · have hi : i.1 = 0 := Nat.lt_one_iff.mp i.2
    simpa [Fin.val_castSucc, Fin.val_succ, hi] using hb

lemma p1bStep3_symEps1Chain_symm {m : ℕ} {x y : M}
    (h : P1BStep3SymEps1Chain r ε m x y) :
    P1BStep3SymEps1Chain r ε m y x := by
  obtain ⟨p, hp0, hpm, hf, hb⟩ := h
  refine ⟨fun i => p ⟨m - i.1, by omega⟩, ?_, ?_, fun i => ?_, fun i => ?_⟩
  · simpa using hpm
  · simpa using hp0
  · dsimp only
    let j : Fin m := ⟨m - 1 - i.1, by omega⟩
    have h0 : (⟨m - i.castSucc.1, by omega⟩ : Fin (m + 1)) = j.succ :=
      Fin.ext (by simp [j, Fin.val_castSucc]; omega)
    have h1 : (⟨m - i.succ.1, by omega⟩ : Fin (m + 1)) = j.castSucc :=
      Fin.ext (by simp [j, Fin.val_succ]; omega)
    rw [h0, h1]; exact hb j
  · dsimp only
    let j : Fin m := ⟨m - 1 - i.1, by omega⟩
    have h0 : (⟨m - i.castSucc.1, by omega⟩ : Fin (m + 1)) = j.succ :=
      Fin.ext (by simp [j, Fin.val_castSucc]; omega)
    have h1 : (⟨m - i.succ.1, by omega⟩ : Fin (m + 1)) = j.castSucc :=
      Fin.ext (by simp [j, Fin.val_succ]; omega)
    rw [h0, h1]; exact hf j

lemma p1bStep3_symEps1Chain_mono {m n : ℕ} (hmn : m ≤ n) {x y : M}
    (h : P1BStep3SymEps1Chain r ε m x y) :
    P1BStep3SymEps1Chain r ε n x y := by
  obtain ⟨p, hp0, hpm, hf, hb⟩ := h
  let q : Fin (n + 1) → M := fun i => if hi : i.1 ≤ m then p ⟨i.1, by omega⟩ else y
  refine ⟨q, by simp [q, hp0], ?_, fun i => ?_, fun i => ?_⟩
  · dsimp only [q]
    by_cases hnm : n ≤ m
    · have heq : n = m := le_antisymm hnm hmn
      simp only [hnm, dite_true]
      convert hpm using 2; exact Fin.ext heq
    · simp only [hnm, dite_false]
  · by_cases hi : i.1 < m
    · have h0 : q i.castSucc = p (⟨i.1, hi⟩ : Fin m).castSucc := by
        dsimp only [q]; simp only [Fin.val_castSucc, show i.1 ≤ m by omega, dite_true]; rfl
      have h1 : q i.succ = p (⟨i.1, hi⟩ : Fin m).succ := by
        dsimp only [q]; simp only [Fin.val_succ, show i.1 + 1 ≤ m by omega, dite_true]; rfl
      rw [h0, h1]; exact hf ⟨i.1, hi⟩
    · have h0 : q i.castSucc = y := by
        dsimp only [q]
        by_cases hm : i.1 = m
        · simp only [Fin.val_castSucc, show i.1 ≤ m by omega, dite_true]
          convert hpm using 2; exact Fin.ext hm
        · simp only [Fin.val_castSucc, show ¬ i.1 ≤ m by omega, dite_false]
      have h1 : q i.succ = y := by
        dsimp only [q]; simp only [Fin.val_succ, show ¬ i.1 + 1 ≤ m by omega, dite_false]
      rw [h0, h1, dist_self]; exact (p1bEps1 ε).pos (r y)
  · by_cases hi : i.1 < m
    · have h0 : q i.castSucc = p (⟨i.1, hi⟩ : Fin m).castSucc := by
        dsimp only [q]; simp only [Fin.val_castSucc, show i.1 ≤ m by omega, dite_true]; rfl
      have h1 : q i.succ = p (⟨i.1, hi⟩ : Fin m).succ := by
        dsimp only [q]; simp only [Fin.val_succ, show i.1 + 1 ≤ m by omega, dite_true]; rfl
      rw [h0, h1]; exact hb ⟨i.1, hi⟩
    · have h0 : q i.castSucc = y := by
        dsimp only [q]
        by_cases hm : i.1 = m
        · simp only [Fin.val_castSucc, show i.1 ≤ m by omega, dite_true]
          convert hpm using 2; exact Fin.ext hm
        · simp only [Fin.val_castSucc, show ¬ i.1 ≤ m by omega, dite_false]
      have h1 : q i.succ = y := by
        dsimp only [q]; simp only [Fin.val_succ, show ¬ i.1 + 1 ≤ m by omega, dite_false]
      rw [h0, h1, dist_self]; exact (p1bEps1 ε).pos (r y)

lemma p1bStep3_symEps1Chain_trans {m n : ℕ} {x y z : M}
    (h1 : P1BStep3SymEps1Chain r ε m x y)
    (h2 : P1BStep3SymEps1Chain r ε n y z) :
    P1BStep3SymEps1Chain r ε (m + n) x z := by
  obtain ⟨p, hp0, hpm, hpf, hpb⟩ := h1
  obtain ⟨q, hq0, hqn, hqf, hqb⟩ := h2
  let c : Fin (m + n + 1) → M := fun i =>
    if hi : i.1 ≤ m then p ⟨i.1, by omega⟩ else q ⟨i.1 - m, by omega⟩
  have hcm : ∀ (i : Fin (m + n + 1)), i.1 = m → c i = y := fun i hi => by
    dsimp only [c]; simp only [show i.1 ≤ m by omega, dite_true]
    convert hpm using 2; exact Fin.ext hi
  refine ⟨c, by simp [c, hp0], ?_, fun i => ?_, fun i => ?_⟩
  · cases n with
    | zero =>
      have : y = z := hq0.symm.trans hqn
      simpa [this] using hcm ⟨m, by omega⟩ rfl
    | succ n' =>
      dsimp only [c]; simp only [show ¬ m + (n' + 1) ≤ m by omega, dite_false]
      have hidx : (⟨m + (n' + 1) - m, by omega⟩ : Fin (n' + 1 + 1)) = ⟨n' + 1, Nat.lt_succ_self _⟩ :=
        Fin.ext (by show m + (n' + 1) - m = n' + 1; omega)
      rw [hidx]; exact hqn
  · by_cases hi : i.1 < m
    · have h0 : c i.castSucc = p (⟨i.1, hi⟩ : Fin m).castSucc := by
        dsimp only [c]; simp only [Fin.val_castSucc, show i.1 ≤ m by omega, dite_true]; rfl
      have h1' : c i.succ = p (⟨i.1, hi⟩ : Fin m).succ := by
        dsimp only [c]; simp only [Fin.val_succ, show i.1 + 1 ≤ m by omega, dite_true]; rfl
      rw [h0, h1']; exact hpf ⟨i.1, hi⟩
    · let j : Fin n := ⟨i.1 - m, by omega⟩
      have h0 : c i.castSucc = q j.castSucc := by
        by_cases hm : i.1 = m
        · rw [hcm i.castSucc (by simpa [Fin.val_castSucc] using hm)]
          have hj : j.castSucc = 0 := Fin.ext (by show i.1 - m = 0; omega)
          rw [hj, hq0]
        · dsimp only [c]; simp only [Fin.val_castSucc, show ¬ i.1 ≤ m by omega, dite_false]; rfl
      have h1' : c i.succ = q j.succ := by
        dsimp only [c]; simp only [Fin.val_succ, show ¬ i.1 + 1 ≤ m by omega, dite_false]
        congr 1; exact Fin.ext (by show i.1 + 1 - m = i.1 - m + 1; omega)
      rw [h0, h1']; exact hqf j
  · by_cases hi : i.1 < m
    · have h0 : c i.castSucc = p (⟨i.1, hi⟩ : Fin m).castSucc := by
        dsimp only [c]; simp only [Fin.val_castSucc, show i.1 ≤ m by omega, dite_true]; rfl
      have h1' : c i.succ = p (⟨i.1, hi⟩ : Fin m).succ := by
        dsimp only [c]; simp only [Fin.val_succ, show i.1 + 1 ≤ m by omega, dite_true]; rfl
      rw [h0, h1']; exact hpb ⟨i.1, hi⟩
    · let j : Fin n := ⟨i.1 - m, by omega⟩
      have h0 : c i.castSucc = q j.castSucc := by
        by_cases hm : i.1 = m
        · rw [hcm i.castSucc (by simpa [Fin.val_castSucc] using hm)]
          have hj : j.castSucc = 0 := Fin.ext (by show i.1 - m = 0; omega)
          rw [hj, hq0]
        · dsimp only [c]; simp only [Fin.val_castSucc, show ¬ i.1 ≤ m by omega, dite_false]; rfl
      have h1' : c i.succ = q j.succ := by
        dsimp only [c]; simp only [Fin.val_succ, show ¬ i.1 + 1 ≤ m by omega, dite_false]
        congr 1; exact Fin.ext (by show i.1 + 1 - m = i.1 - m + 1; omega)
      rw [h0, h1']; exact hqb j

/-- Three-way hop-chain jump: if `x` is within `m_a` hops of `a` and `m_b` hops of `b`, and `y` is
within `m_y` hops of `b`, then `y` is within `m_y + m_b + m_a` hops of `a`. -/
lemma p1bStep3_symEps1Chain_jump {m_a m_b m_y : ℕ} {a b x y : M}
    (hxa : P1BStep3SymEps1Chain r ε m_a x a)
    (hxb : P1BStep3SymEps1Chain r ε m_b x b)
    (hyb : P1BStep3SymEps1Chain r ε m_y y b) :
    P1BStep3SymEps1Chain r ε (m_y + m_b + m_a) y a :=
  p1bStep3_symEps1Chain_trans
    (p1bStep3_symEps1Chain_trans hyb (p1bStep3_symEps1Chain_symm hxb)) hxa

/-- For `1 ≤ m` and continuous `r`, the symmetric `m`-hop ball around `a` is **open**
(zero extra hop loss when thickening compact caps into open rooms!). -/
theorem p1bStep3_symEps1Chain_isOpen_left [TopologicalSpace M]
    (hr : Continuous r) {m : ℕ} (hm : 1 ≤ m) (a : M) :
    IsOpen {x : M | P1BStep3SymEps1Chain r ε m x a} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨p, hp0, hpm, hf, hb⟩ := hx
  let p₁ : M := p ⟨1, by omega⟩
  let U : Set M :=
    {z : M | dist (r z) (r p₁) < p1bEps1 ε (r z) ∧ dist (r p₁) (r z) < p1bEps1 ε (r p₁)}
  have hUo : IsOpen U :=
    (isOpen_lt (hr.dist continuous_const) ((p1bEps1 ε).continuous_toFun.comp hr)).inter
      (isOpen_lt (continuous_const.dist hr) continuous_const)
  have hxU : x ∈ U := by
    have h0f := hf ⟨0, by omega⟩
    have h0b := hb ⟨0, by omega⟩
    exact ⟨by simpa [p₁, hp0] using h0f, by simpa [p₁, hp0] using h0b⟩
  filter_upwards [hUo.mem_nhds hxU] with z hz
  let q : Fin (m + 1) → M := fun i => if i.1 = 0 then z else p i
  refine ⟨q, rfl, by dsimp only [q]; simp [show m ≠ 0 by omega, hpm], fun i => ?_, fun i => ?_⟩
  · by_cases hi : i.1 = 0
    · have h0 : q i.castSucc = z := by
        dsimp only [q]; simp only [Fin.val_castSucc, hi, ite_true]
      have h1 : q i.succ = p₁ := by
        dsimp only [q, p₁]; rw [ite_eq_right_iff.mpr fun h => by simp [Fin.val_succ] at h]
        congr 1; exact Fin.ext (by show i.1 + 1 = 1; omega)
      rw [h0, h1]; exact hz.1
    · have h0 : q i.castSucc = p i.castSucc := by
        dsimp only [q]; exact ite_eq_right_iff.mpr fun h => absurd (by simpa [Fin.val_castSucc] using h) hi
      have h1 : q i.succ = p i.succ := by
        dsimp only [q]; exact ite_eq_right_iff.mpr fun h => by simp [Fin.val_succ] at h
      rw [h0, h1]; exact hf i
  · by_cases hi : i.1 = 0
    · have h0 : q i.castSucc = z := by
        dsimp only [q]; simp only [Fin.val_castSucc, hi, ite_true]
      have h1 : q i.succ = p₁ := by
        dsimp only [q, p₁]; rw [ite_eq_right_iff.mpr fun h => by simp [Fin.val_succ] at h]
        congr 1; exact Fin.ext (by show i.1 + 1 = 1; omega)
      rw [h0, h1]; exact hz.2
    · have h0 : q i.castSucc = p i.castSucc := by
        dsimp only [q]; exact ite_eq_right_iff.mpr fun h => absurd (by simpa [Fin.val_castSucc] using h) hi
      have h1 : q i.succ = p i.succ := by
        dsimp only [q]; exact ite_eq_right_iff.mpr fun h => by simp [Fin.val_succ] at h
      rw [h0, h1]; exact hb i

/-- Disjoint open Voronoi neighborhoods for any locally finite pairwise-disjoint family of
compact sets in a metric space. -/
lemma p1bStep3_lf_compact_disjoint_open_nbhds [MetricSpace M] {I : Type*}
    (K : I → Set M) (hK_cpt : ∀ i, IsCompact (K i))
    (hK_pw : Pairwise fun i j => Disjoint (K i) (K j))
    (hK_lf : LocallyFinite K) :
    ∃ V : I → Set M, (∀ i, IsOpen (V i)) ∧ (∀ i, K i ⊆ V i) ∧
      Pairwise fun i j => Disjoint (V i) (V j) := by
  classical
  let Z (i : I) : Set M := ⋃ (j : I) (_ : j ≠ i), K j
  have hZ_cl (i : I) : IsClosed (Z i) := by
    have hlf' : LocallyFinite (fun j : {j : I // j ≠ i} => K j.1) :=
      fun x => by
        obtain ⟨U, hUx, hfin⟩ := hK_lf x
        refine ⟨U, hUx, ?_⟩
        exact (hfin.preimage (Subtype.val_injective.injOn)).subset fun j hj => hj
    have heq : Z i = ⋃ j : {j : I // j ≠ i}, K j.1 := by
      ext x; simp [Z]
    rw [heq]
    exact hlf'.isClosed_iUnion fun j => (hK_cpt j.1).isClosed
  let V (i : I) : Set M :=
    if (K i).Nonempty then
      if (Z i).Nonempty then {x : M | Metric.infDist x (K i) < Metric.infDist x (Z i)} else univ
    else ∅
  refine ⟨V, fun i => ?_, fun i x hx => ?_, fun i j hij => ?_⟩
  · dsimp only [V]
    split_ifs
    · exact isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _)
    · exact isOpen_univ
    · exact isOpen_empty
  · dsimp only [V]
    have hKi_ne : (K i).Nonempty := ⟨x, hx⟩
    simp only [hKi_ne, ite_true]
    split_ifs with hZi
    · show Metric.infDist x (K i) < Metric.infDist x (Z i)
      rw [Metric.infDist_zero_of_mem hx]
      exact ((hZ_cl i).notMem_iff_infDist_pos hZi).mp fun hxZ => by
        rcases mem_iUnion₂.mp hxZ with ⟨j, hji, hxj⟩
        exact Set.disjoint_left.mp (hK_pw hji.symm) hx hxj
    · trivial
  · dsimp only; rw [Set.disjoint_left]; intro x hxi hxj
    dsimp only [V] at hxi hxj
    by_cases hKi : (K i).Nonempty
    · by_cases hKj : (K j).Nonempty
      · have hZi : (Z i).Nonempty := hKj.mono fun _ hy => mem_iUnion₂.mpr ⟨j, hij.symm, hy⟩
        have hZj : (Z j).Nonempty := hKi.mono fun _ hy => mem_iUnion₂.mpr ⟨i, hij, hy⟩
        simp only [hKi, hKj, hZi, hZj, ite_true] at hxi hxj
        have h1 : Metric.infDist x (Z i) ≤ Metric.infDist x (K j) :=
          Metric.infDist_le_infDist_of_subset (fun _ hy => mem_iUnion₂.mpr ⟨j, hij.symm, hy⟩) hKj
        have h2 : Metric.infDist x (Z j) ≤ Metric.infDist x (K i) :=
          Metric.infDist_le_infDist_of_subset (fun _ hy => mem_iUnion₂.mpr ⟨i, hij, hy⟩) hKi
        linarith [show Metric.infDist x (K i) < Metric.infDist x (Z i) from hxi,
          show Metric.infDist x (K j) < Metric.infDist x (Z j) from hxj]
      · simp [hKj] at hxj
    · simp [hKi] at hxi

end ChainAlgebra

/-! ## Section 2 — Parametric `m_rad ≤ 47` Assembly, Local Finiteness & Compression -/

section Sub1EPrep

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

lemma p1bStep3_symEps1Chain_of_mem_H5U {k : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D H5.U k) {x : M} (hx : x ∈ H5.U k) :
    P1BStep3SymEps1Chain r ε 1 x (T6.collar.collarMap p1bStep3_t6_anchorCollarPt) := by
  have hU_eps1 : HasControlDiameter r (p1bEps1 ε) (H5.U k) :=
    hasControlDiameter_mono_radius (p1bStep3_deltaOut_le_eps1 ε) (H5.U_small k)
  obtain ⟨_, _, hx₀U, _⟩ := p1bStep3_t6_anchor_mem T6
  exact p1bStep3_symEps1Chain_single (hU_eps1 x hx _ hx₀U) (hU_eps1 _ hx₀U x hx)

lemma p1bStep3_symEps1Chain_of_mem_baseCarrier {k : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D H5.U k) {x : M} (hx : x ∈ T6.baseCarrier) :
    P1BStep3SymEps1Chain r ε 1 x (T6.collar.collarMap p1bStep3_t6_anchorCollarPt) := by
  rcases hx with hxC | hxCol
  · exact p1bStep3_symEps1Chain_of_mem_H5U T6 (p1bStep3_t6_chart_sub_U T6 hxC)
  · have hN_eps1 : HasControlDiameter r (p1bEps1 ε) (D.N₀ k) :=
      hasControlDiameter_mono_radius (p1bStep3_hr_deltaOut_le_eps1 ε) (D.hN₀_small k)
    obtain ⟨_, _, _, hx₀N⟩ := p1bStep3_t6_anchor_mem T6
    exact p1bStep3_symEps1Chain_single
      (hN_eps1 x (p1bStep3_t6_collar_sub_N0 T6 hxCol) _ hx₀N)
      (hN_eps1 _ hx₀N x (p1bStep3_t6_collar_sub_N0 T6 hxCol))

lemma p1bStep3_t6_baseCarrier_isCompact {k : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D H5.U k) :
    IsCompact T6.baseCarrier := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  refine IsCompact.union ?_ ?_
  · exact (T6.tower.compact_support.union T6.compactL).image_of_continuousOn
      (T6.smooth.continuousOn.mono T6.base_sub)
  · exact isCompact_range T6.collar.isEmbedding.continuous

lemma p1bStep3_t6_kappa_countable (T6' : ∀ k, P1BDirectRerootedSixLevel D H5.U k) :
    Countable OG.κ := by
  obtain ⟨B, hBc, -, hBbasis⟩ := TopologicalSpace.exists_countable_basis M
  have hpick : ∀ k : OG.κ, ∃ b : B, b.1.Nonempty ∧ b.1 ⊆ H5.U k := fun k => by
    obtain ⟨_, _, hxU, _⟩ := p1bStep3_t6_anchor_mem (T6' k)
    obtain ⟨b, hbB, hxb, hbU⟩ := hBbasis.mem_nhds_iff.mp ((H5.U_open k).mem_nhds hxU)
    exact ⟨⟨b, hbB⟩, ⟨_, hxb⟩, hbU⟩
  choose f hfne hfsub using hpick
  have hinj : Function.Injective f := fun k l hkl => by
    by_contra hne
    obtain ⟨x, hx⟩ := hfne k
    exact disjoint_left.mp (H5.U_pw hne) (hfsub k hx) (hfsub l (hkl ▸ hx))
  have : Countable B := hBc.to_subtype
  exact hinj.countable

lemma p1bStep3_t6_terminals_countable (T6' : ∀ k, P1BDirectRerootedSixLevel D H5.U k) :
    Countable (Σ k : OG.κ, (T6' k).tower.Terminal) := by
  have : Countable OG.κ := p1bStep3_t6_kappa_countable T6'
  have : ∀ k : OG.κ, Countable (T6' k).tower.Terminal := fun _ => inferInstance
  infer_instance

omit [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma p1bStep3_hopBall_hasControlDiam {m : ℕ} (hm : 2 * m ≤ 99) (a : M) :
    HasControlDiameter r (p1bEpsInt ε) {x : M | P1BStep3SymEps1Chain r ε m x a} := by
  refine attack3_p1bEps1_chain_budget (k := 2 * m) hm fun x hx y hy => ?_
  have hxy : P1BStep3SymEps1Chain r ε (m + m) x y :=
    p1bStep3_symEps1Chain_trans hx (p1bStep3_symEps1Chain_symm hy)
  obtain ⟨p, hp0, hpm, hf, _⟩ := (show m + m = 2 * m by omega) ▸ hxy
  exact ⟨p, hp0, hpm, hf⟩

/-- Automatic `LocallyFinite` for any `κ`-indexed family of sets contained in `m`-hop balls
around `(T6' k).collar.collarMap anchorCollarPt` (`2 * m ≤ 99`). -/
theorem p1bStep3_hopRad_locallyFinite (T6' : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    {m : ℕ} (hm : 2 * m ≤ 99) (A : OG.κ → Set M)
    (hA : ∀ k x, x ∈ A k →
      P1BStep3SymEps1Chain r ε m x ((T6' k).collar.collarMap p1bStep3_t6_anchorCollarPt)) :
    LocallyFinite A := by
  let B (k : OG.κ) : Set M :=
    {x : M | P1BStep3SymEps1Chain r ε m x ((T6' k).collar.collarMap p1bStep3_t6_anchorCollarPt)}
  have hBlf : LocallyFinite B :=
    p1bStep3_locallyFinite_of_epsInt_rooms (H5 := H5) B
      (fun k => p1bStep3_hopBall_hasControlDiam hm _)
      (fun k => ⟨(T6' k).collar.collarMap p1bStep3_t6_anchorCollarPt,
        p1bStep3_symEps1Chain_refl m _, Or.inl (p1bStep3_t6_anchor_mem (T6' k)).2.2.1⟩)
  exact hBlf.subset fun k x hx => hA k x hx

lemma p1bStep3_t6_baseCarrier_locallyFinite (T6' : ∀ k, P1BDirectRerootedSixLevel D H5.U k) :
    LocallyFinite (fun k => (T6' k).baseCarrier) :=
  p1bStep3_hopRad_locallyFinite T6' (m := 1) (by omega) (fun k => (T6' k).baseCarrier)
    (fun k _ hx => p1bStep3_symEps1Chain_of_mem_baseCarrier (T6' k) hx)

/-- Automatic `LocallyFinite` for any sigma-indexed terminal subset family inside `m`-hop balls
(`2 * m ≤ 99`). -/
theorem p1bStep3_hopRad_terminal_locallyFinite (T6' : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    {P_term : ∀ k, (T6' k).tower.Terminal → Prop}
    {m : ℕ} (hm : 2 * m ≤ 99)
    (S : ∀ k, {t : (T6' k).tower.Terminal // P_term k t} → Set M)
    (hS : ∀ k t x, x ∈ S k t →
      P1BStep3SymEps1Chain r ε m x ((T6' k).collar.collarMap p1bStep3_t6_anchorCollarPt)) :
    LocallyFinite (fun a : Σ k, {t : (T6' k).tower.Terminal // P_term k t} => S a.1 a.2) := by
  have hUlf : LocallyFinite (fun k => ⋃ t, S k t) :=
    p1bStep3_hopRad_locallyFinite T6' hm (fun k => ⋃ t, S k t) fun k x hx => by
      rcases mem_iUnion.mp hx with ⟨t, hxt⟩; exact hS k t x hxt
  intro x
  obtain ⟨V, hVx, hfinK⟩ := hUlf x
  refine ⟨V, hVx, ?_⟩
  have hsub : {a : Σ k, {t : (T6' k).tower.Terminal // P_term k t} | (S a.1 a.2 ∩ V).Nonempty} ⊆
      ⋃ k ∈ {k : OG.κ | ((⋃ t, S k t) ∩ V).Nonempty},
        (fun t : {t : (T6' k).tower.Terminal // P_term k t} =>
          (⟨k, t⟩ : Σ k, {t : (T6' k).tower.Terminal // P_term k t})) '' univ := by
    rintro ⟨k, t⟩ ⟨y, hyS, hyV⟩
    exact mem_biUnion ⟨y, mem_iUnion.mpr ⟨t, hyS⟩, hyV⟩ (mem_image_of_mem _ (mem_univ t))
  exact (hfinK.biUnion fun k _ => Set.toFinite _).subset hsub

/-- **Parametric `m_rad ≤ 47` Assembly into `P1BDirectSeparatedSevenLevelPreData` &
`P1BDirectStep3SeparatedCores`** (generalizing `p1bStep3_separatedCores_of_hop26` to cover
both `m_rad = 26` and `m_rad = 30 = 3 * 10` with `17` hops to spare!). -/
theorem p1bStep3_separatedCores_of_hopRad
    (T6' : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    (F7 : ∀ k (t : (T6' k).tower.Terminal),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((T6' k).tower.terminalBoundary t) (T6' k).Φ ((T6' k).D_o t) ((T6' k).U_mod t))
    (open_own : ∀ k t (u : Euc2), ‖u‖ < 1 →
      (F7 k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (T6' k).baseCarrier)
    (foreign_base : ∀ k t l, k ≠ l →
      Disjoint (range (F7 k t).disc.disc.core) (T6' l).baseCarrier)
    (obs_clear : ∀ k t, Disjoint (range (F7 k t).disc.disc.core) OG.obstacleWExt)
    (pair_same : ∀ k, Pairwise fun t s : (T6' k).tower.Terminal =>
      Disjoint (range (F7 k t).disc.disc.core) (range (F7 k s).disc.disc.core))
    (pair_cross : ∀ k l, k ≠ l → ∀ (t : (T6' k).tower.Terminal) (s : (T6' l).tower.Terminal),
      Disjoint (range (F7 k t).disc.disc.core) (range (F7 l s).disc.disc.core))
    {m_rad : ℕ} (hm_rad : m_rad ≤ 47)
    (hop : ∀ k t, ∀ x ∈ range (F7 k t).disc.disc.core,
      P1BStep3SymEps1Chain r ε m_rad x ((T6' k).collar.collarMap p1bStep3_t6_anchorCollarPt)) :
    Nonempty (P1BDirectSeparatedSevenLevelPreData D H5) ∧
    Nonempty (P1BDirectStep3SeparatedCores D H5) := by
  have hS7 := p1bStep3_assemble_separatedSevenLevel T6' F7 open_own foreign_base
    obs_clear pair_same pair_cross hm_rad hop
  let preC (k : OG.κ) : Set M :=
    (T6' k).baseCarrier ∪ ⋃ t : (T6' k).tower.Terminal, range (F7 k t).disc.disc.core
  have hto (k : OG.κ) (x : M) (hx : x ∈ preC k) :
      P1BStep3SymEps1Chain r ε (max m_rad 1) x
        ((T6' k).collar.collarMap p1bStep3_t6_anchorCollarPt) := by
    rcases hx with hxB | hxF
    · exact p1bStep3_symEps1Chain_mono (le_max_right _ _)
        (p1bStep3_symEps1Chain_of_mem_baseCarrier (T6' k) hxB)
    · rcases mem_iUnion.mp hxF with ⟨t, hxt⟩
      exact p1bStep3_symEps1Chain_mono (le_max_left _ _) (hop k t x hxt)
  have hsmall (k : OG.κ) : HasControlDiameter r (p1bEpsInt ε) (preC k) :=
    (p1bStep3_hopBall_hasControlDiam (m := max m_rad 1) (by omega)
      ((T6' k).collar.collarMap p1bStep3_t6_anchorCollarPt)).mono (by exact fun x hx => hto k x hx)
  have hlf : LocallyFinite preC := p1bStep3_locallyFinite_of_epsInt_rooms (H5 := H5) preC hsmall
    fun k => ⟨(T6' k).collar.collarMap p1bStep3_t6_anchorCollarPt,
      Or.inl (Or.inr (mem_range_self _)), Or.inl (p1bStep3_t6_anchor_mem (T6' k)).2.2.1⟩
  have hpw : Pairwise fun k l => Disjoint (preC k) (preC l) := fun k l hne =>
    Disjoint.union_left
      (Disjoint.union_right (p1bStep3_t6_baseCarrier_pairwise_disjoint T6' hne)
        (disjoint_iUnion_right.mpr fun s => (foreign_base l s k hne.symm).symm))
      (disjoint_iUnion_left.mpr fun t =>
        Disjoint.union_right (foreign_base k t l hne)
          (disjoint_iUnion_right.mpr fun s => pair_cross k l hne t s))
  have hcore_pt (k) (t : (T6' k).tower.Terminal) (u : Euc2) (hu : ‖u‖ < 1) :
      (F7 k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ range (F7 k t).disc.disc.core :=
    ⟨⟨u, mem_closedBall_zero_iff.mpr hu.le⟩,
      ((F7 k t).disc.disc.extMap_eq
        (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩
  exact ⟨hS7, ⟨{
    T6' := T6', F7 := F7,
    preCarrier_allowed := fun k => by
      rintro x ((hc | hcol) | hf)
      · exact Or.inr (H5.U_sub_ext k (p1bStep3_t6_chart_sub_U (T6' k) hc))
      · exact Or.inl (p1bStep3_t6_collar_sub_N0 (T6' k) hcol)
      · rcases mem_iUnion.mp hf with ⟨t, hxt⟩
        exact Or.inr ((obs_clear k t).subset_compl_right hxt),
    preCarrier_small := hsmall, preCarrier_lf := hlf, preCarrier_pw := hpw,
    F7_int_avoid_base := fun k t u hu hm => open_own k t u hu (Or.inl hm),
    F7_int_avoid_collar := fun k t u hu hm =>
      open_own k t u hu (Or.inr (image_subset_range _ _ hm)),
    F7_int_avoid_obs := fun k t u hu hm =>
      Set.disjoint_left.mp (obs_clear k t) (hcore_pt k t u hu) hm,
    F7_int_pw := fun k t s hne => (pair_same k hne).mono
      (by rintro _ ⟨u, hu, rfl⟩; exact hcore_pt k t u (mem_ball_zero_iff.mp hu))
      (by rintro _ ⟨u, hu, rfl⟩; exact hcore_pt k s u (mem_ball_zero_iff.mp hu)) }⟩⟩

/-- **Full-Framing Normal Compression for `P1BStep3BodyClearMinusCaps`**:
Compresses every `F7_pos` (`≤ 6` hops) and every `G7_neg` (`≤ 10` hops) via frozen
`p1bStep3_outletDisk_compressNormal_into_open` into exact open `6`/`10`-hop rooms so that:
- `F7_pos'` has globally pairwise-disjoint **full framings** (`LocallyFinite`),
- `G7_neg'` has **full framings** (`LocallyFinite`) disjoint from all `F7_pos'` **full framings**,
  all foreign `(BM.T6' l).baseCarrier`, and `OG.obstacleWExt`,
- every `core`, `discCoreMap4D`, `collar`, `balanced`, `transverse`, `no_triple`, and `dp_open`
  is preserved identically! -/
theorem p1bStep3_sub1E_compress_bodyClearMinusCaps
    (BM : P1BStep3BodyClearMinusCaps D H5) :
    ∃ (F7_pos' : ∀ k (t' : {t' : (BM.T6' k).tower.Terminal // BM.isPlus' k t' = true}),
        SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          ((BM.T6' k).tower.terminalBoundary t'.1) (BM.T6' k).Φ ((BM.T6' k).D_o t'.1) ((BM.T6' k).U_mod t'.1))
      (G7_neg' : ∀ k (t' : {t' : (BM.T6' k).tower.Terminal // BM.isPlus' k t' = false}),
        SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          ((BM.T6' k).tower.terminalBoundary t'.1) (BM.T6' k).Φ ((BM.T6' k).D_o t'.1) ((BM.T6' k).U_mod t'.1)),
      (∀ k t' u, (F7_pos' k t').disc.disc.core u = (BM.F7_pos k t').disc.disc.core u) ∧
      (∀ k t' u, (G7_neg' k t').disc.disc.core u = (BM.G7_neg k t').disc.disc.core u) ∧
      Pairwise (fun a b : Σ k, {t' : (BM.T6' k).tower.Terminal // BM.isPlus' k t' = true} =>
        Disjoint (range (F7_pos' a.1 a.2).disc.disc.framing)
          (range (F7_pos' b.1 b.2).disc.disc.framing)) ∧
      (∀ k t' l s', Disjoint (range (G7_neg' k t').disc.disc.framing)
        (range (F7_pos' l s').disc.disc.framing)) ∧
      (∀ k t' l, k ≠ l → Disjoint (range (F7_pos' k t').disc.disc.framing) (BM.T6' l).baseCarrier) ∧
      (∀ k t' l, k ≠ l → Disjoint (range (G7_neg' k t').disc.disc.framing) (BM.T6' l).baseCarrier) ∧
      (∀ k t', Disjoint (range (F7_pos' k t').disc.disc.framing) OG.obstacleWExt) ∧
      (∀ k t', Disjoint (range (G7_neg' k t').disc.disc.framing) OG.obstacleWExt) ∧
      (∀ k t' x, x ∈ range (F7_pos' k t').disc.disc.framing →
        P1BStep3SymEps1Chain r ε 6 x ((BM.T6' k).collar.collarMap p1bStep3_t6_anchorCollarPt)) ∧
      (∀ k t' x, x ∈ range (G7_neg' k t').disc.disc.framing →
        P1BStep3SymEps1Chain r ε 10 x ((BM.T6' k).collar.collarMap p1bStep3_t6_anchorCollarPt)) ∧
      LocallyFinite (fun a : Σ k, {t' : (BM.T6' k).tower.Terminal // BM.isPlus' k t' = true} =>
        range (F7_pos' a.1 a.2).disc.disc.framing) ∧
      LocallyFinite (fun a : Σ k, {t' : (BM.T6' k).tower.Terminal // BM.isPlus' k t' = false} =>
        range (G7_neg' a.1 a.2).disc.disc.framing) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace StandardHandle := inferInstance
  let PosI := Σ k, {t' : (BM.T6' k).tower.Terminal // BM.isPlus' k t' = true}
  let NegI := Σ k, {t' : (BM.T6' k).tower.Terminal // BM.isPlus' k t' = false}
  have hPos_lf : LocallyFinite (fun a : PosI => range (BM.F7_pos a.1 a.2).disc.disc.core) :=
    p1bStep3_hopRad_terminal_locallyFinite BM.T6' (m := 6) (by omega)
      (fun k t' => range (BM.F7_pos k t').disc.disc.core) BM.pos_hop6
  have hNeg_lf : LocallyFinite (fun a : NegI => range (BM.G7_neg a.1 a.2).disc.disc.core) :=
    p1bStep3_hopRad_terminal_locallyFinite BM.T6' (m := 10) (by omega)
      (fun k t' => range (BM.G7_neg k t').disc.disc.core) BM.neg_hop10
  have hBase_lf : LocallyFinite (fun k => (BM.T6' k).baseCarrier) :=
    p1bStep3_t6_baseCarrier_locallyFinite BM.T6'
  have hForBase_cl (k : OG.κ) : IsClosed (⋃ l : {l : OG.κ // l ≠ k}, (BM.T6' l.1).baseCarrier) := by
    have hlf : LocallyFinite (fun l : {l : OG.κ // l ≠ k} => (BM.T6' l.1).baseCarrier) := fun x => by
      obtain ⟨U, hUx, hfin⟩ := hBase_lf x
      exact ⟨U, hUx, (hfin.preimage Subtype.val_injective.injOn).subset fun _ h => h⟩
    exact hlf.isClosed_iUnion fun l => (p1bStep3_t6_baseCarrier_isCompact (BM.T6' l.1)).isClosed
  have hNegU_cl : IsClosed (⋃ a : NegI, range (BM.G7_neg a.1 a.2).disc.disc.core) :=
    hNeg_lf.isClosed_iUnion fun a => (isCompact_range (BM.G7_neg a.1 a.2).disc.disc.core.continuous).isClosed
  have hPos_pw : Pairwise fun a b : PosI =>
      Disjoint (range (BM.F7_pos a.1 a.2).disc.disc.core) (range (BM.F7_pos b.1 b.2).disc.disc.core) := by
    rintro ⟨k, t⟩ ⟨l, s⟩ hne
    by_cases hkl : k = l
    · subst hkl; exact BM.pos_pair_same k (fun h => hne (by dsimp only at h; subst h; rfl))
    · exact BM.pos_pair_cross k l hkl t s
  obtain ⟨V0, hV0_o, hV0_sub, hV0_pw⟩ := p1bStep3_lf_compact_disjoint_open_nbhds
    (fun a : PosI => range (BM.F7_pos a.1 a.2).disc.disc.core)
    (fun a => isCompact_range (BM.F7_pos a.1 a.2).disc.disc.core.continuous)
    hPos_pw hPos_lf
  let Vpos (a : PosI) : Set M :=
    V0 a ∩ OG.obstacleWExtᶜ ∩
      (⋃ l : {l : OG.κ // l ≠ a.1}, (BM.T6' l.1).baseCarrier)ᶜ ∩
      (⋃ b : NegI, range (BM.G7_neg b.1 b.2).disc.disc.core)ᶜ ∩
      {x : M | P1BStep3SymEps1Chain r ε 6 x ((BM.T6' a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)}
  have hVpos_o (a : PosI) : IsOpen (Vpos a) :=
    ((((hV0_o a).inter OG.isClosed_obstacleWExt.isOpen_compl).inter
      (hForBase_cl a.1).isOpen_compl).inter hNegU_cl.isOpen_compl).inter
      (p1bStep3_symEps1Chain_isOpen_left P.continuous_r (by omega) _)
  have hVpos_sub (a : PosI) : range (BM.F7_pos a.1 a.2).disc.disc.core ⊆ Vpos a := fun x hx =>
    ⟨⟨⟨⟨hV0_sub a hx, Set.disjoint_left.mp (BM.pos_obs a.1 a.2) hx⟩,
      fun hfb => by
        rcases mem_iUnion.mp hfb with ⟨⟨l, hlk⟩, hxl⟩
        exact Set.disjoint_left.mp (BM.pos_foreign a.1 a.2 l hlk.symm) hx hxl⟩,
      fun hng => by
        rcases mem_iUnion.mp hng with ⟨⟨l, s⟩, hxl⟩
        exact Set.disjoint_left.mp (BM.neg_disj_pos l s a.1 a.2) hxl hx⟩,
      BM.pos_hop6 a.1 a.2 x hx⟩
  have hPos_ex (k : OG.κ) (t' : {t' : (BM.T6' k).tower.Terminal // BM.isPlus' k t' = true}) :=
    p1bStep3_outletDisk_compressNormal_into_open (BM.F7_pos k t') (hVpos_o ⟨k, t'⟩) (hVpos_sub ⟨k, t'⟩)
  choose F7_pos' hFp_V _ _ _ hFp_core using hPos_ex
  have hFp_hop : ∀ k t' x, x ∈ range (F7_pos' k t').disc.disc.framing →
      P1BStep3SymEps1Chain r ε 6 x ((BM.T6' k).collar.collarMap p1bStep3_t6_anchorCollarPt) :=
    fun k t' _ hx => (hFp_V k t' hx).2
  have hFp_lf : LocallyFinite (fun a : PosI => range (F7_pos' a.1 a.2).disc.disc.framing) :=
    p1bStep3_hopRad_terminal_locallyFinite BM.T6' (m := 6) (by omega)
      (fun k t' => range (F7_pos' k t').disc.disc.framing) hFp_hop
  have hFpU_cl : IsClosed (⋃ a : PosI, range (F7_pos' a.1 a.2).disc.disc.framing) :=
    hFp_lf.isClosed_iUnion fun a => (isCompact_range (F7_pos' a.1 a.2).disc.disc.framing.continuous).isClosed
  let Vneg (b : NegI) : Set M :=
    OG.obstacleWExtᶜ ∩
      (⋃ l : {l : OG.κ // l ≠ b.1}, (BM.T6' l.1).baseCarrier)ᶜ ∩
      (⋃ a : PosI, range (F7_pos' a.1 a.2).disc.disc.framing)ᶜ ∩
      {x : M | P1BStep3SymEps1Chain r ε 10 x ((BM.T6' b.1).collar.collarMap p1bStep3_t6_anchorCollarPt)}
  have hVneg_o (b : NegI) : IsOpen (Vneg b) :=
    (((OG.isClosed_obstacleWExt.isOpen_compl.inter (hForBase_cl b.1).isOpen_compl).inter
      hFpU_cl.isOpen_compl).inter
      (p1bStep3_symEps1Chain_isOpen_left P.continuous_r (by omega) _))
  have hVneg_sub (b : NegI) : range (BM.G7_neg b.1 b.2).disc.disc.core ⊆ Vneg b := fun x hx =>
    ⟨⟨⟨Set.disjoint_left.mp (BM.neg_obs b.1 b.2) hx,
      fun hfb => by
        rcases mem_iUnion.mp hfb with ⟨⟨l, hlk⟩, hxl⟩
        exact Set.disjoint_left.mp (BM.neg_foreign b.1 b.2 l hlk.symm) hx hxl⟩,
      fun hfp => by
        rcases mem_iUnion.mp hfp with ⟨a, hxa⟩
        exact (hFp_V a.1 a.2 hxa).1.2 (mem_iUnion.mpr ⟨b, hx⟩)⟩,
      BM.neg_hop10 b.1 b.2 x hx⟩
  have hNeg_ex (k : OG.κ) (t' : {t' : (BM.T6' k).tower.Terminal // BM.isPlus' k t' = false}) :=
    p1bStep3_outletDisk_compressNormal_into_open (BM.G7_neg k t') (hVneg_o ⟨k, t'⟩) (hVneg_sub ⟨k, t'⟩)
  choose G7_neg' hGn_V _ _ _ hGn_core using hNeg_ex
  have hGn_hop : ∀ k t' x, x ∈ range (G7_neg' k t').disc.disc.framing →
      P1BStep3SymEps1Chain r ε 10 x ((BM.T6' k).collar.collarMap p1bStep3_t6_anchorCollarPt) :=
    fun k t' _ hx => (hGn_V k t' hx).2
  have hGn_lf : LocallyFinite (fun a : NegI => range (G7_neg' a.1 a.2).disc.disc.framing) :=
    p1bStep3_hopRad_terminal_locallyFinite BM.T6' (m := 10) (by omega)
      (fun k t' => range (G7_neg' k t').disc.disc.framing) hGn_hop
  exact ⟨F7_pos', G7_neg', hFp_core, hGn_core,
    fun a b hab => (hV0_pw hab).mono
      (fun _ hx => (hFp_V a.1 a.2 hx).1.1.1.1) (fun _ hx => (hFp_V b.1 b.2 hx).1.1.1.1),
    fun k t' l s' => Set.disjoint_left.mpr fun _ hxn hxp =>
      (hGn_V k t' hxn).1.2 (mem_iUnion.mpr ⟨⟨l, s'⟩, hxp⟩),
    fun k t' l hkl => Set.disjoint_left.mpr fun _ hx hxl =>
      (hFp_V k t' hx).1.1.2 (mem_iUnion.mpr ⟨⟨l, hkl.symm⟩, hxl⟩),
    fun k t' l hkl => Set.disjoint_left.mpr fun _ hx hxl =>
      (hGn_V k t' hx).1.1.2 (mem_iUnion.mpr ⟨⟨l, hkl.symm⟩, hxl⟩),
    fun k t' => Set.disjoint_left.mpr fun _ hx hxo => (hFp_V k t' hx).1.1.1.2 hxo,
    fun k t' => Set.disjoint_left.mpr fun _ hx hxo => (hGn_V k t' hx).1.1.1 hxo,
    hFp_hop, hGn_hop, hFp_lf, hGn_lf⟩

end Sub1EPrep

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_symEps1Chain_isOpen_left
#print axioms Poincare4DModern.Core.p1bStep3_separatedCores_of_hopRad
#print axioms Poincare4DModern.Core.p1bStep3_sub1E_compress_bodyClearMinusCaps
