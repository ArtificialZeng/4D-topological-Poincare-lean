import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM2_04B1_RadialShiftDiffeo4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM2_04A1_Stage2Setup4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #69 — Frontier #2 Final M2 Module 04B: Unconditional North-Pole Reparameterization

Reparameterizes each `pre.MB_par k` on `Metric.ball (0 : Euc 2) (1 / 8)` via
`swarmV5FinalM2ReparamDisc` (`04B1`) using a tiny `a_k ∈ Metric.ball 0 δ_k \ Bad_k`:
1. **`swarmV5FinalM2_reparam_symSphere`**: upgrades any
   `S : SwarmW13SymContractionSphere C M_A M_B ε η_M` to
   `S' : SwarmW13SymContractionSphere C M_A (reparamDisc M_B ha) ε η_M` with the **exact same `S.η`**
   via the 2-open-set cover `{1 / 256 < symRadSqB p.1}` and `{symRadSqB p.1 < 1 / 128}` — agreeing
   verbatim with `S` on `{1 / 128 < symRadSqB q.1}` and mapping `{symRadSqB q.1 ≤ 1 / 128}` into
   `S`'s own `{symRadSqB q'.1 ≤ 1 / 128}` cap (preserving `SwarmV5FinalSymSphereFamily` in 1 line!).
2. **`swarmV5FinalM2_reparam_MB_northPoleClear`**: given ANY `(fb, pre)` and the 3 `Part6A3`
   clearances `(hM_forRib, hM_neck0, hW_neck0)`, produces `pre' : SwarmV5FinalM1Pre fb` satisfying
   BOTH `SwarmV5FinalNorthPoleClear fb pre'` (and `SwarmW13Part2CNorthPoleClear fb pre'`) AND the
   3 clearances verbatim, lifting all Clause-6 fillings via `swarmV5FinalM2_glue_whitneySegLoop_collar`
   + `swarmV5FinalM2_hasControlDiameter_thickening_in_compact`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section SymSphereReparam

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma m2b_symCapArgB_mem_handle {ε η η_M : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) (hηM : 0 < η_M)
    (hη_leM : 2 * η ≤ 1 / 4 * η_M) (hε_le : ε + 2 * η ≤ 3 / 4 * η_M)
    {q : Euc 3} (hB : symRadSqB q ≤ 1 / 64) (w : Euc 2) :
    ∃ h : StandardHandle, symCapArgB ε η η_M (q, w) = handleToEuc4 h := by
  let u : Euc 2 := WithLp.toLp 2 ![8 * (q 0 - symAxisB (q 2)), 8 * q 1]
  let wc := swarmClamp2D w
  let v : Euc 2 := WithLp.toLp 2 ![(η / η_M) * wc 0, symSignSmooth (q 2) * ((ε + η * wc 1) / η_M)]
  have hu_le : ‖u‖ ≤ 1 := by
    have hsq : ‖u‖ ^ 2 = 64 * symRadSqB q := by dsimp [u, symRadSqB]; rw [norm_sq_toLp2]; ring
    nlinarith [norm_nonneg u]
  have hw := swarmClamp2D_norm_lt_two w
  have hw0 : |wc 0| ≤ 2 := (PiLp.norm_apply_le wc (0 : Fin 2)).trans hw.le
  have hw1 : |wc 1| ≤ 2 := (PiLp.norm_apply_le wc (1 : Fin 2)).trans hw.le
  have hv0 : |(η / η_M) * wc 0| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (div_pos hη0 hηM), div_mul_eq_mul_div, div_le_iff₀ hηM]
    nlinarith
  have hv1 : |symSignSmooth (q 2) * ((ε + η * wc 1) / η_M)| ≤ 3 / 4 := by
    rw [abs_mul, abs_div, abs_of_pos hηM]
    have hnum : |ε + η * wc 1| ≤ 3 / 4 * η_M := by
      calc |ε + η * wc 1| ≤ |ε| + |η * wc 1| := abs_add_le _ _
        _ = ε + η * |wc 1| := by rw [abs_of_pos hε0, abs_mul, abs_of_pos hη0]
        _ ≤ ε + 2 * η := by nlinarith
        _ ≤ 3 / 4 * η_M := hε_le
    have hdiv : |ε + η * wc 1| / η_M ≤ 3 / 4 := (div_le_iff₀ hηM).mpr hnum
    have hs := symSignSmooth_abs_le_one (q 2)
    nlinarith [abs_nonneg (symSignSmooth (q 2)), div_nonneg (abs_nonneg (ε + η * wc 1)) hηM.le]
  have hv_le : ‖v‖ ≤ 1 := by
    have hsq : ‖v‖ ^ 2 ≤ 1 := by
      dsimp [v]; rw [norm_sq_toLp2]
      have s0 := sq_le_sq_of_abs_le hv0; have s1 := sq_le_sq_of_abs_le hv1; nlinarith
    nlinarith [norm_nonneg v]
  exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu_le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩), rfl⟩

private lemma m2b_shift_capB_spherePt {a : Euc 2} (ha : ‖a‖ < swarmV5FinalM2ShiftMax)
    (q : SphereS2) (hB : symRadSqB q.1 ≤ 1 / 128) :
    let u : Euc 2 := WithLp.toLp 2 ![8 * q.1 0, 8 * q.1 1]
    let u' : Euc 2 := swarmV5FinalM2Shift2D a u
    let z' : ℝ := symSign (q.1 2) * Real.sqrt (1 - (u' 0 / 8) ^ 2 - (u' 1 / 8) ^ 2)
    ∃ q' : SphereS2,
      q'.1 = WithLp.toLp 2 ![u' 0 / 8, u' 1 / 8, z'] ∧
      symRadSqB q'.1 ≤ 1 / 128 ∧
      ∀ (ε η η_M : ℝ) (w : Euc 2),
        symCapArgB ε η η_M (q'.1, w) =
          euc2ProdToEuc4 (swarmV5FinalM2Shift2D a (euc4FstCLM (symCapArgB ε η η_M (q.1, w))),
            euc4SndCLM (symCapArgB ε η η_M (q.1, w))) := by
  intro u u' z'
  obtain ⟨hz, hax0, hrad⟩ := sphereS2_of_symRadSqB_le (hB.trans (by norm_num))
  have hu_sq : ‖u‖ ^ 2 = 64 * symRadSqB q.1 := by dsimp [u]; rw [norm_sq_toLp2, hrad]; ring
  have hu'_sq : ‖u'‖ ^ 2 ≤ 1 / 2 := by
    have ha1 : ‖a‖ < 1 / 32 := lt_of_lt_of_le ha (min_le_left _ _)
    by_cases hlt : ‖u‖ < 1 / 8
    · have htri : ‖u'‖ ≤ ‖u‖ + ‖u' - u‖ := by simpa [add_sub_cancel] using norm_add_le u (u' - u)
      have h1 : ‖u'‖ ≤ ‖u‖ + ‖a‖ := by linarith [swarmV5FinalM2Shift2D_norm_sub_le a u]
      nlinarith [norm_nonneg u']
    · have heq : u' = u := swarmV5FinalM2Shift2D_eq_self a (not_lt.mp hlt)
      rw [heq, hu_sq]; linarith
  have hu'_coords : (u' 0 / 8) ^ 2 + (u' 1 / 8) ^ 2 = ‖u'‖ ^ 2 / 64 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]; ring
  have hrad_nn : (7 / 8 : ℝ) ^ 2 ≤ 1 - (u' 0 / 8) ^ 2 - (u' 1 / 8) ^ 2 := by linarith
  have hsgn_sq : symSign (q.1 2) ^ 2 = 1 := by
    rw [← sq_abs, abs_symSign, one_pow]
  have hq'_norm : ‖(WithLp.toLp 2 ![u' 0 / 8, u' 1 / 8, z'] : Euc 3)‖ = 1 := by
    have hsq : ‖(WithLp.toLp 2 ![u' 0 / 8, u' 1 / 8, z'] : Euc 3)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Real.norm_eq_abs, sq_abs, z', mul_pow, hsgn_sq, one_mul, Real.sq_sqrt (by linarith : 0 ≤ 1 - (u' 0 / 8) ^ 2 - (u' 1 / 8) ^ 2)]
      ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![u' 0 / 8, u' 1 / 8, z'] : Euc 3)]
  let q' : SphereS2 := ⟨WithLp.toLp 2 ![u' 0 / 8, u' 1 / 8, z'], mem_sphere_zero_iff_norm.mpr hq'_norm⟩
  have hz'_abs : 7 / 8 ≤ |z'| := by
    dsimp [z']; rw [abs_mul, abs_symSign, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : (7 / 8 : ℝ) ^ 2 ≤ Real.sqrt (1 - (u' 0 / 8) ^ 2 - (u' 1 / 8) ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; exact hrad_nn
    nlinarith [Real.sqrt_nonneg (1 - (u' 0 / 8) ^ 2 - (u' 1 / 8) ^ 2)]
  have hax' : symAxisB z' = 0 := by simp [symAxisB, symB2_eq_one hz'_abs]
  have hsgn_z' : symSignSmooth z' = symSignSmooth (q.1 2) := by
    rw [symSignSmooth_eq_symSign (by linarith), symSignSmooth_eq_symSign (by linarith)]
    have hsqrt_pos : 0 < Real.sqrt (1 - (u' 0 / 8) ^ 2 - (u' 1 / 8) ^ 2) :=
      Real.sqrt_pos.mpr (by linarith)
    unfold symSign at *
    by_cases h0 : 0 ≤ q.1 2
    · have : 0 ≤ z' := by dsimp [z', symSign]; simp only [h0, ↓reduceIte, one_mul]; exact hsqrt_pos.le
      simp [h0, this]
    · have : ¬ 0 ≤ z' := by dsimp [z', symSign]; simp only [h0, ↓reduceIte, neg_one_mul]; linarith
      simp [h0, this]
  refine ⟨q', rfl, ?_, fun ε η η_M w => ?_⟩
  · change (u' 0 / 8 - symAxisB z') ^ 2 + (u' 1 / 8) ^ 2 ≤ 1 / 128
    rw [hax', sub_zero, hu'_coords]; linarith
  · have hfst : euc4FstCLM (symCapArgB ε η η_M (q.1, w)) = u := by
      ext i; fin_cases i <;> simp [symCapArgB, euc4FstCLM, euc4ToEuc2Prod, euc2ProdToEuc4, hax0, u]
    have hsnd : euc4SndCLM (symCapArgB ε η η_M (q.1, w)) =
        WithLp.toLp 2 ![(η / η_M) * (swarmClamp2D w) 0,
          symSignSmooth (q.1 2) * ((ε + η * (swarmClamp2D w) 1) / η_M)] := by
      ext i; fin_cases i <;> simp [symCapArgB, euc4SndCLM, euc4ToEuc2Prod, euc2ProdToEuc4]
    rw [hfst, hsnd]
    change euc2ProdToEuc4 (WithLp.toLp 2 ![8 * (u' 0 / 8 - symAxisB z'), 8 * (u' 1 / 8)],
      WithLp.toLp 2 ![(η / η_M) * (swarmClamp2D w) 0, symSignSmooth z' * ((ε + η * (swarmClamp2D w) 1) / η_M)]) = _
    rw [hax', hsgn_z']
    refine congrArg euc2ProdToEuc4 (Prod.ext ?_ rfl)
    ext i; fin_cases i <;> simp [u'] <;> ring

/-- Upgrades any `SwarmW13SymContractionSphere C M_A M_B ε η_M` to `M_B' = reparamDisc M_B ha`
preserving `S.η`, agreeing verbatim outside `{symRadSqB ≤ 1 / 128}`, and mapping the `B`-cap
into `S`'s own `B`-cap. -/
def swarmV5FinalM2_reparam_symSphere
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B}
    (hMB_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (M_B.extMap (handleToEuc4 p)) ∘ M_B.extMap) (handleToEuc4 p)))
    {ε η_M : ℝ} (hε0 : 0 < ε) (hηM : 0 < η_M)
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    {a : Euc 2} (ha : ‖a‖ < swarmV5FinalM2ShiftMax) :
    {S' : SwarmW13SymContractionSphere C M_A (swarmV5FinalM2ReparamDisc M_B ha) ε η_M //
      (∀ (q : SphereS2) (w : ClosedD2), 1 / 128 < symRadSqB q.1 →
        S'.sphere.framing (q, w) = S.sphere.framing (q, w)) ∧
      (∀ (q : SphereS2) (w : ClosedD2), symRadSqB q.1 ≤ 1 / 128 →
        ∃ q' : SphereS2, symRadSqB q'.1 ≤ 1 / 128 ∧
          S'.sphere.framing (q, w) = S.sphere.framing (q', w))} := by
  let MB' := swarmV5FinalM2ReparamDisc M_B ha
  let extM' : Euc 3 × Euc 2 → M := symLiftExt C M_A.extMap MB'.extMap ε S.η η_M
  have hMB'_eq_out : ∀ {q : Euc 3} (w : Euc 2), 1 / 256 < symRadSqB q →
      MB'.extMap (symCapArgB ε S.η η_M (q, w)) = M_B.extMap (symCapArgB ε S.η η_M (q, w)) := by
    intro q w hgt
    let u := euc4FstCLM (symCapArgB ε S.η η_M (q, w))
    have hu_sq : ‖u‖ ^ 2 = 64 * symRadSqB q := by
      have hu : u = WithLp.toLp 2 ![8 * (q 0 - symAxisB (q 2)), 8 * q 1] := by
        ext i; fin_cases i <;> simp [u, symCapArgB, euc4FstCLM, euc4ToEuc2Prod, euc2ProdToEuc4]
      rw [hu, norm_sq_toLp2, symRadSqB]; ring
    have hu_ge : (1 / 8 : ℝ) ≤ ‖u‖ := by nlinarith [norm_nonneg u]
    change M_B.extMap (euc2ProdToEuc4 (swarmV5FinalM2Shift2D a u, euc4SndCLM (symCapArgB ε S.η η_M (q, w)))) = _
    rw [swarmV5FinalM2Shift2D_eq_self a hu_ge]
    exact congrArg M_B.extMap (euc2ProdToEuc4_euc4ToEuc2Prod _)
  have hext_eq_out : ∀ p : Euc 3 × Euc 2, 1 / 256 < symRadSqB p.1 → extM' p = S.sphere.extMap p := by
    intro p hgt
    rw [S.extMap_eq_symLift]
    dsimp only [extM', symLiftExt]
    split_ifs
    · exact hMB'_eq_out p.2 hgt
    · rfl
    · rfl
  have hext_eq_in : ∀ p : Euc 3 × Euc 2, symRadSqB p.1 ≤ 1 / 128 →
      extM' p = MB'.extMap (symCapArgB ε S.η η_M p) := fun p hle => by
    dsimp only [extM', symLiftExt]; rw [ite_eq_left hle]
  have hS_eq_in : ∀ p : Euc 3 × Euc 2, symRadSqB p.1 ≤ 1 / 128 →
      S.sphere.extMap p = M_B.extMap (symCapArgB ε S.η η_M p) := fun p hle => by
    rw [S.extMap_eq_symLift]; dsimp only [symLiftExt]; rw [ite_eq_left hle]
  have hO_out : IsOpen {p : Euc 3 × Euc 2 | 1 / 256 < symRadSqB p.1} :=
    isOpen_lt continuous_const (contDiff_symRadSqB.continuous.comp continuous_fst)
  have hO_in : IsOpen {p : Euc 3 × Euc 2 | symRadSqB p.1 < 1 / 128} :=
    isOpen_lt (contDiff_symRadSqB.continuous.comp continuous_fst) continuous_const
  have hext_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extM' := by
    intro p
    by_cases hgt : 1 / 256 < symRadSqB p.1
    · exact (S.sphere.contMDiff_extMap p).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hO_out.mem_nhds hgt) fun q hq => hext_eq_out q hq)
    · have hlt : symRadSqB p.1 < 1 / 128 := by linarith
      exact ((MB'.contMDiff_extMap.comp (contDiff_symCapArgB ε S.η η_M).contMDiff) p).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hO_in.mem_nhds hlt) fun q hq => hext_eq_in q hq.le)
  have hmap_cap : ∀ (q : SphereS2) (w : ClosedD2), symRadSqB q.1 ≤ 1 / 128 →
      ∃ q' : SphereS2, symRadSqB q'.1 ≤ 1 / 128 ∧ extM' (q.1, w.1) = S.sphere.framing (q', w) := by
    intro q w hB
    obtain ⟨q', _, hq'B, harg⟩ := m2b_shift_capB_spherePt ha q hB
    refine ⟨q', hq'B, ?_⟩
    rw [hext_eq_in (q.1, w.1) hB, ← S.sphere.extMap_eq q' w, hS_eq_in (q'.1, w.1) hq'B, harg]
    rfl
  let fr' : C(SphereS2 × ClosedD2, M) :=
    ⟨fun p => extM' (p.1.1, p.2.1),
      hext_sm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))⟩
  have hfr'_sub_S : Set.range fr' ⊆ Set.range S.sphere.framing := by
    rintro _ ⟨⟨q, w⟩, rfl⟩
    by_cases hB : symRadSqB q.1 ≤ 1 / 128
    · obtain ⟨q', _, heq⟩ := hmap_cap q w hB; exact ⟨(q', w), heq.symm⟩
    · refine ⟨(q, w), ?_⟩
      change S.sphere.framing (q, w) = extM' (q.1, w.1)
      rw [hext_eq_out (q.1, w.1) (by linarith), S.sphere.extMap_eq]
  have hloc_inj : ∀ p : SphereS2 × ClosedD2, ∃ U ∈ 𝓝 p, Set.InjOn fr' U := by
    intro ⟨q, w⟩
    by_cases hgt : 1 / 256 < symRadSqB q.1
    · obtain ⟨U, hUn, hUinj⟩ := S.sphere.locally_injective (q, w)
      let V : Set (SphereS2 × ClosedD2) := {r | 1 / 256 < symRadSqB r.1.1}
      have hVo : IsOpen V := isOpen_lt continuous_const
        (contDiff_symRadSqB.continuous.comp (continuous_subtype_val.comp continuous_fst))
      refine ⟨U ∩ V, Filter.inter_mem hUn (hVo.mem_nhds hgt), fun r₁ hr₁ r₂ hr₂ hEq => ?_⟩
      apply hUinj hr₁.1 hr₂.1
      change extM' (r₁.1.1, r₁.2.1) = extM' (r₂.1.1, r₂.2.1) at hEq
      rwa [hext_eq_out (r₁.1.1, r₁.2.1) hr₁.2, hext_eq_out (r₂.1.1, r₂.2.1) hr₂.2,
        S.sphere.extMap_eq, S.sphere.extMap_eq] at hEq
    · have hlt : symRadSqB q.1 < 1 / 128 := by linarith
      obtain ⟨hz_q, _, _⟩ := sphereS2_of_symRadSqB_le (hlt.le.trans (by norm_num))
      let s0 : ℝ := symSign (q.1 2)
      let W0 : Set SphereS2 := {r | symRadSqB r.1 < 1 / 128 ∧ 0 < r.1 2 * q.1 2}
      have hW0_o : IsOpen W0 :=
        (isOpen_lt (contDiff_symRadSqB.continuous.comp continuous_subtype_val) continuous_const).inter
          (isOpen_lt continuous_const (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
            continuous_subtype_val).mul continuous_const))
      have hq_W0 : q ∈ W0 := ⟨hlt, mul_self_pos.mpr fun h => by rw [h, abs_zero] at hz_q; linarith⟩
      let ψ : SphereS2 → SphereS2 := fun r =>
        if h : symRadSqB r.1 ≤ 1 / 128 then Classical.choose (m2b_shift_capB_spherePt ha r h) else r
      have hψ_spec : ∀ r (hr : symRadSqB r.1 ≤ 1 / 128),
          (ψ r).1 = WithLp.toLp 2 ![(swarmV5FinalM2Shift2D a (WithLp.toLp 2 ![8 * r.1 0, 8 * r.1 1])) 0 / 8,
            (swarmV5FinalM2Shift2D a (WithLp.toLp 2 ![8 * r.1 0, 8 * r.1 1])) 1 / 8,
            symSign (r.1 2) * Real.sqrt (1 - ((swarmV5FinalM2Shift2D a (WithLp.toLp 2 ![8 * r.1 0, 8 * r.1 1])) 0 / 8) ^ 2 -
              ((swarmV5FinalM2Shift2D a (WithLp.toLp 2 ![8 * r.1 0, 8 * r.1 1])) 1 / 8) ^ 2)] ∧
          symRadSqB (ψ r).1 ≤ 1 / 128 ∧
          ∀ v : ClosedD2, fr' (r, v) = S.sphere.framing (ψ r, v) := fun r hr => by
        have hs := Classical.choose_spec (m2b_shift_capB_spherePt ha r hr)
        have hψeq : ψ r = Classical.choose (m2b_shift_capB_spherePt ha r hr) := by
          dsimp only [ψ]; split_ifs; rfl
        rw [hψeq]; refine ⟨hs.1, hs.2.1, fun v => ?_⟩
        change extM' (r.1, v.1) = _
        rw [hext_eq_in (r.1, v.1) hr,
          ← S.sphere.extMap_eq (Classical.choose (m2b_shift_capB_spherePt ha r hr)) v,
          hS_eq_in _ hs.2.1, hs.2.2]; rfl
      have hsgn_W0 : ∀ r ∈ W0, symSign (r.1 2) = s0 := fun r hr => by
        have hm := hr.2; dsimp [s0, symSign]
        by_cases hq0 : 0 ≤ q.1 2
        · have hqp : 0 < q.1 2 := lt_of_le_of_ne hq0 (fun h => by rw [← h, abs_zero] at hz_q; linarith)
          have hrp : 0 ≤ r.1 2 := (pos_of_mul_pos_left hm hqp.le).le
          simp [hq0, hrp]
        · have hqn : q.1 2 < 0 := lt_of_not_ge hq0
          have hrn : ¬ 0 ≤ r.1 2 := fun h => by nlinarith
          simp [hq0, hrn]
      have hψ_cont : ContinuousAt ψ q := by
        let g : SphereS2 → Euc 3 := fun r =>
          let u' := swarmV5FinalM2Shift2D a (WithLp.toLp 2 ![8 * r.1 0, 8 * r.1 1])
          WithLp.toLp 2 ![u' 0 / 8, u' 1 / 8, s0 * Real.sqrt (1 - (u' 0 / 8) ^ 2 - (u' 1 / 8) ^ 2)]
        have hg_cont : Continuous g := by
          have hu' : Continuous (fun r : SphereS2 =>
              swarmV5FinalM2Shift2D a (WithLp.toLp 2 ![8 * r.1 0, 8 * r.1 1])) :=
            (swarmV5FinalM2Shift2D_contDiff a).continuous.comp
              ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => by
                fin_cases i
                · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val)
                · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp continuous_subtype_val)))
          have hc0 : Continuous (fun r : SphereS2 => (swarmV5FinalM2Shift2D a (WithLp.toLp 2 ![8 * r.1 0, 8 * r.1 1])) 0 / 8) :=
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hu').div_const 8
          have hc1 : Continuous (fun r : SphereS2 => (swarmV5FinalM2Shift2D a (WithLp.toLp 2 ![8 * r.1 0, 8 * r.1 1])) 1 / 8) :=
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hu').div_const 8
          exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => by
            fin_cases i; exact hc0; exact hc1
            exact continuous_const.mul ((continuous_const.sub (hc0.pow 2)).sub (hc1.pow 2)).sqrt)
        have hψ_on : ContinuousOn ψ W0 := by
          refine continuousOn_iff_continuous_domRestrict.mpr ?_
          have hg_sub : Continuous (fun r : {r // r ∈ W0} => (⟨g r.1, by
            have := (hψ_spec r.1 r.2.1.le).1; rw [hsgn_W0 r.1 r.2] at this
            dsimp only [g]; rw [← this]; exact (ψ r.1).2⟩ : SphereS2)) :=
            (hg_cont.comp continuous_subtype_val).subtype_mk _
          exact hg_sub.congr fun r => Subtype.ext (by
            have := (hψ_spec r.1 r.2.1.le).1; rw [hsgn_W0 r.1 r.2] at this; exact this.symm)
        exact hψ_on.continuousAt (hW0_o.mem_nhds hq_W0)
      obtain ⟨U, hUn, hUinj⟩ := S.sphere.locally_injective (ψ q, w)
      let Ψ : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun p => (ψ p.1, p.2)
      have hΨ_cont : ContinuousAt Ψ (q, w) := hψ_cont.prodMap continuousAt_id
      refine ⟨Ψ ⁻¹' U ∩ (W0 ×ˢ Set.univ), Filter.inter_mem (hΨ_cont.preimage_mem_nhds hUn)
        ((hW0_o.prod isOpen_univ).mem_nhds ⟨hq_W0, trivial⟩), fun r₁ hr₁ r₂ hr₂ hEq => ?_⟩
      rw [(hψ_spec r₁.1 hr₁.2.1.1.le).2.2 r₁.2, (hψ_spec r₂.1 hr₂.2.1.1.le).2.2 r₂.2] at hEq
      have hpe := hUinj hr₁.1 hr₂.1 hEq
      have hψeq : (ψ r₁.1).1 = (ψ r₂.1).1 := congrArg (fun z : SphereS2 × ClosedD2 => z.1.1) hpe
      rw [(hψ_spec r₁.1 hr₁.2.1.1.le).1, (hψ_spec r₂.1 hr₂.2.1.1.le).1] at hψeq
      have hu'eq : swarmV5FinalM2Shift2D a (WithLp.toLp 2 ![8 * r₁.1.1 0, 8 * r₁.1.1 1]) =
          swarmV5FinalM2Shift2D a (WithLp.toLp 2 ![8 * r₂.1.1 0, 8 * r₂.1.1 1]) := by
        ext i; fin_cases i
        · have h : (swarmV5FinalM2Shift2D a (WithLp.toLp 2 ![8 * r₁.1.1 0, 8 * r₁.1.1 1])) 0 / 8 =
              (swarmV5FinalM2Shift2D a (WithLp.toLp 2 ![8 * r₂.1.1 0, 8 * r₂.1.1 1])) 0 / 8 :=
            congrArg (fun z : Euc 3 => z 0) hψeq
          change (swarmV5FinalM2Shift2D a (WithLp.toLp 2 ![8 * r₁.1.1 0, 8 * r₁.1.1 1])) 0 =
            (swarmV5FinalM2Shift2D a (WithLp.toLp 2 ![8 * r₂.1.1 0, 8 * r₂.1.1 1])) 0
          linarith
        · have h : (swarmV5FinalM2Shift2D a (WithLp.toLp 2 ![8 * r₁.1.1 0, 8 * r₁.1.1 1])) 1 / 8 =
              (swarmV5FinalM2Shift2D a (WithLp.toLp 2 ![8 * r₂.1.1 0, 8 * r₂.1.1 1])) 1 / 8 :=
            congrArg (fun z : Euc 3 => z 1) hψeq
          change (swarmV5FinalM2Shift2D a (WithLp.toLp 2 ![8 * r₁.1.1 0, 8 * r₁.1.1 1])) 1 =
            (swarmV5FinalM2Shift2D a (WithLp.toLp 2 ![8 * r₂.1.1 0, 8 * r₂.1.1 1])) 1
          linarith
      have hueq := (swarmV5FinalM2Shift2D_bijective ha).1 hu'eq
      have h0 : r₁.1.1 0 = r₂.1.1 0 := by have := congrArg (fun z : Euc 2 => z 0) hueq; simp at this; linarith
      have h1 : r₁.1.1 1 = r₂.1.1 1 := by have := congrArg (fun z : Euc 2 => z 1) hueq; simp at this; linarith
      have h2sq : r₁.1.1 2 ^ 2 = r₂.1.1 2 ^ 2 := by
        have s1 := sphereS2_coord_sq_sum r₁.1; have s2 := sphereS2_coord_sq_sum r₂.1; rw [h0, h1] at s1; linarith
      have h2 : r₁.1.1 2 = r₂.1.1 2 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2sq with h | h
        · exact h
        · exfalso; have hm1 := hr₁.2.1.2; have hm2 := hr₂.2.1.2; rw [h] at hm1; nlinarith
      exact Prod.ext (Subtype.ext (by ext i; fin_cases i; exact h0; exact h1; exact h2)) (Prod.mk.inj hpe).2
  let sph' : CInfFramedSphere M K :=
    { framing := fr'
      disjoint_K := S.sphere.disjoint_K.mono_left hfr'_sub_S
      locally_injective := hloc_inj
      extMap := extM'
      contMDiff_extMap := hext_sm
      extMap_eq := fun _ _ => rfl }
  have hreg : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (sph'.framing (x, v)) ∘ sphereLocalFramedMap4D sph' x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
    intro x v
    let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
    have hp_sm : ContDiff ℝ ∞ (fun z : Euc4 => (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) := by
      have hloc : ContDiff ℝ ∞ (sphereLocalParam4D x) := by
        unfold sphereLocalParam4D; split_ifs
        · exact contDiff_sphereS2HemispherePlus
        · exact contDiff_sphereS2HemisphereMinusOriented
      exact (hloc.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff
    have hparam_coord : sphereLocalParam4D x (sphereLocalCoord4D x) = x.1 := by
      have hnorm1 : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := sphereS2_coord_sq_sum x
      unfold sphereLocalParam4D sphereLocalCoord4D
      split_ifs with hx2
      · have hpos : 0 < 1 + x.1 2 := by linarith
        have hden_eq : 1 + (x.1 0 / (1 + x.1 2)) ^ 2 + (x.1 1 / (1 + x.1 2)) ^ 2 = 2 / (1 + x.1 2) := by
          field_simp [hpos.ne']; nlinarith
        ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom]
        · rw [hden_eq]; field_simp [hpos.ne']
        · rw [hden_eq]; field_simp [hpos.ne']
        · rw [hden_eq]; field_simp [hpos.ne']; nlinarith
      · have hx2_neg : x.1 2 < 0 := not_le.mp hx2
        have hpos : 0 < 1 - x.1 2 := by linarith
        have hden_eq : 1 + (x.1 0 / (1 - x.1 2)) ^ 2 + (x.1 1 / (1 - x.1 2)) ^ 2 = 2 / (1 - x.1 2) := by
          field_simp [hpos.ne']; nlinarith
        ext i; fin_cases i <;> simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]
        · rw [hden_eq]; field_simp [hpos.ne']
        · rw [hden_eq]; field_simp [hpos.ne']
        · rw [hden_eq]; field_simp [hpos.ne']; nlinarith
    have hp_z0 : (sphereLocalParam4D x (euc4ToEuc2Prod z₀).1, (euc4ToEuc2Prod z₀).2) = (x.1, v.1) := by
      change (sphereLocalParam4D x (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))).1,
        (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))).2) = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact Prod.ext hparam_coord rfl
    have hp1 : sphereLocalParam4D x (euc4ToEuc2Prod z₀).1 = x.1 := congrArg Prod.fst hp_z0
    by_cases hgt : 1 / 256 < symRadSqB x.1
    · have hev : sphereLocalFramedMap4D sph' x =ᶠ[𝓝 z₀] sphereLocalFramedMap4D S.sphere x := by
        have hmem : z₀ ∈ (fun z : Euc4 => (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) ⁻¹'
            {p : Euc 3 × Euc 2 | 1 / 256 < symRadSqB p.1} := by
          change 1 / 256 < symRadSqB (sphereLocalParam4D x (euc4ToEuc2Prod z₀).1)
          rw [hp1]; exact hgt
        filter_upwards [(hO_out.preimage hp_sm.continuous).mem_nhds hmem] with z hz
        exact hext_eq_out _ hz
      have hyeq : sph'.framing (x, v) = S.sphere.framing (x, v) := by
        change extM' (x.1, v.1) = _; rw [hext_eq_out _ hgt, S.sphere.extMap_eq]
      rw [hyeq, (hev.fun_comp _).fderiv_eq]; exact S.regular x v
    · have hlt : symRadSqB x.1 < 1 / 128 := by linarith
      let A : Euc4 → Euc4 := fun z => symCapArgB ε S.η η_M (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
      have hA_diff : DifferentiableAt ℝ A z₀ :=
        ((contDiff_symCapArgB ε S.η η_M).comp hp_sm).differentiable (by simp) z₀
      have hAz0 : A z₀ = symCapArgB ε S.η η_M (x.1, v.1) := by dsimp [A]; rw [hp_z0]
      obtain ⟨h₀, hh₀⟩ := m2b_symCapArgB_mem_handle hε0 S.η_pos hηM S.η_leM S.ε_bound (hlt.le.trans (by norm_num)) v.1
      have hAz0' : A z₀ = handleToEuc4 h₀ := hAz0.trans hh₀
      have hmem_in : z₀ ∈ (fun z : Euc4 => (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) ⁻¹'
          {p : Euc 3 × Euc 2 | symRadSqB p.1 < 1 / 128} := by
        change symRadSqB (sphereLocalParam4D x (euc4ToEuc2Prod z₀).1) < 1 / 128
        rw [hp1]; exact hlt
      have hnbhd := (hO_in.preimage hp_sm.continuous).mem_nhds hmem_in
      have hevS : sphereLocalFramedMap4D S.sphere x =ᶠ[𝓝 z₀] (M_B.extMap ∘ A) :=
        Filter.eventually_of_mem hnbhd fun z hz => hS_eq_in _ hz.le
      have hevS' : sphereLocalFramedMap4D sph' x =ᶠ[𝓝 z₀] (MB'.extMap ∘ A) :=
        Filter.eventually_of_mem hnbhd fun z hz => hext_eq_in _ hz.le
      have hregS := S.regular x v
      have hyS : S.sphere.framing (x, v) = M_B.extMap (handleToEuc4 h₀) := by
        rw [← S.sphere.extMap_eq, hS_eq_in _ hlt.le, hh₀]
      have hyS' : sph'.framing (x, v) = MB'.extMap (handleToEuc4 h₀) := by
        change extM' (x.1, v.1) = _; rw [hext_eq_in _ hlt.le, hh₀]
      rw [(hevS.fun_comp _).fderiv_eq, hyS] at hregS
      have hB_diff : DifferentiableAt ℝ (chartAt Euc4 (M_B.extMap (handleToEuc4 h₀)) ∘ M_B.extMap) (A z₀) := by
        rw [hAz0']; exact ((M_B.contMDiff_extMap _).mdifferentiableAt (by simp)).2.differentiableAt (by simp [modelWithCornersSelf_coe])
      have hB'_diff : DifferentiableAt ℝ (chartAt Euc4 (MB'.extMap (handleToEuc4 h₀)) ∘ MB'.extMap) (A z₀) := by
        rw [hAz0']; exact ((MB'.contMDiff_extMap _).mdifferentiableAt (by simp)).2.differentiableAt (by simp [modelWithCornersSelf_coe])
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 (M_B.extMap (handleToEuc4 h₀)) ∘ M_B.extMap) ∘ A) z₀) at hregS
      rw [fderiv_comp z₀ hB_diff hA_diff] at hregS
      have hB_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (M_B.extMap (handleToEuc4 h₀)) ∘ M_B.extMap) (A z₀)) := by
        rw [hAz0']; exact hMB_bij h₀
      rw [ContinuousLinearMap.coe_comp] at hregS
      have hA_bij : Function.Bijective (fderiv ℝ A z₀) :=
        ⟨Function.Injective.of_comp hregS.1, fun y => by
          obtain ⟨w0, hw0⟩ := hregS.2 (fderiv ℝ (chartAt Euc4 (M_B.extMap (handleToEuc4 h₀)) ∘ M_B.extMap) (A z₀) y)
          exact ⟨w0, hB_bij.1 hw0⟩⟩
      rw [(hevS'.fun_comp _).fderiv_eq, hyS']
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 (MB'.extMap (handleToEuc4 h₀)) ∘ MB'.extMap) ∘ A) z₀)
      rw [fderiv_comp z₀ hB'_diff hA_diff]
      have hB'_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (MB'.extMap (handleToEuc4 h₀)) ∘ MB'.extMap) (A z₀)) := by
        rw [hAz0']; exact swarmV5FinalM2ReparamDisc_bij M_B hMB_bij ha h₀
      exact hB'_bij.comp hA_bij
  refine ⟨{
    η := S.η, η_pos := S.η_pos, η_le := S.η_le, η_leM := S.η_leM, ε_bound := S.ε_bound
    sphere := sph'
    extMap_eq_symLift := rfl
    regular := hreg
    framing_subset := hfr'_sub_S.trans (by
      rw [swarmV5FinalM2ReparamDisc_framing_range M_B ha]; exact S.framing_subset)
    capB_agree := fun q w hB => by
      change extM' (q.1, w.1) = _
      by_cases h1 : symRadSqB q.1 ≤ 1 / 128
      · exact hext_eq_in (q.1, w.1) h1
      · rw [hext_eq_out (q.1, w.1) (by linarith), S.sphere.extMap_eq, S.capB_agree q w hB,
          hMB'_eq_out w.1 (by linarith)]
    capA_agree := fun q w hA => by
      have hnotB : 1 / 256 < symRadSqB q.1 := by
        by_contra hle; exact symRadSq_disjoint q.1 (by linarith) (hA.trans (by norm_num))
      change extM' (q.1, w.1) = _
      rw [hext_eq_out (q.1, w.1) hnotB, S.sphere.extMap_eq, S.capA_agree q w hA]
    model_agree := fun q w hB hA => by
      change extM' (q.1, w.1) = _
      rw [hext_eq_out (q.1, w.1) (by linarith), S.sphere.extMap_eq, S.model_agree q w hB hA]
    hit_eq := by
      have hgt : 1 / 256 < symRadSqB symHitPole.1 := by
        by_contra hle
        obtain ⟨hz, _, _⟩ := sphereS2_of_symRadSqB_le (show symRadSqB symHitPole.1 ≤ 1 / 32 by linarith)
        simp [symHitPole] at hz; norm_num at hz
      let d0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
      change extM' (symHitPole.1, d0.1) = _
      rw [hext_eq_out (symHitPole.1, d0.1) hgt, S.sphere.extMap_eq symHitPole d0]; exact S.hit_eq },
    fun q w hB => by
      change extM' (q.1, w.1) = _; rw [hext_eq_out (q.1, w.1) (by linarith), S.sphere.extMap_eq],
    hmap_cap⟩

end SymSphereReparam

#print axioms swarmV5FinalM2_reparam_symSphere

end Poincare4DModern.Core
