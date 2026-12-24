import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5BaseR3_02A_UnifiedSpec4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5M2Push_04_FinalM2Closure

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #69 — Frontier #2 Final M2 Module 01: Adapter Audit (`SwarmV5FinalM2Sublemmas`)

Maps **every single field** of `#66`'s frozen `Poincare4DModern.Core.SwarmV5FinalM2 fb pre`
(all 22 `Part2A` fields + 4 `pre.build_sym` framing clearances + `#65`'s exact 11 linear M2 fields
= 37 fields total) onto:
1. Immediately reusable compiled lemmas from `Part2A`/`SwarmV5M2Push` and `pre.build_sym`
   (automatically discharging 10 derived/mechanical fields inside `swarmV5FinalM2_of_sublemmas`),
2. Exact named geometric sub-parts in `SwarmV5FinalM2Sublemmas fb pre`.

Also defines the exact minimal seam predicates `SwarmV5FinalNorthPoleClear fb pre` (proved
mathematically necessary for `SwarmV5FinalM2.sym_pair_fill_U` by the formal `IsEmpty` obstruction
in `SwarmV5FinalM2_01B_NorthPoleObstruction4D`) and `SwarmV5FinalM1ExtraClear fb pre` (discharged
unconditionally in Module 04 without editing any frozen file).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ThinningAndAdapter

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
/-- Fiber-preserving full-framing thinning wrapper around `Part2A.swarmW13_thin_symContractionSphere`,
exposing `∀ q w, ∃ w', S'.sphere.framing (q, w) = S.sphere.framing (q, w')` so both range
clearances AND `sym_model_disj_own_caps` transfer in 1 line. -/
theorem swarmV5FinalM2_thin_sym_avoid_closed
    {K' : Set M} {C : SmoothChart4D M K'} (hR : 4 * C.scale < C.radius)
    {b_A b_B : FramedDiskBoundary M K'}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B}
    {ε η_M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hηM : 0 < η_M)
    (hMA_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_A.framing p = C.scaledEmbed (symFlatMeridianA η_M p))
    (hMB_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.framing p = C.scaledEmbed (symFlatMeridianB η_M p))
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    {Z : Set M} (hZ_cl : IsClosed Z) (hZ_disj : Disjoint (Set.range S.sphere.core) Z) :
    ∃ S' : SwarmW13SymContractionSphere C M_A M_B ε η_M,
      S'.sphere.core = S.sphere.core ∧
      (∀ (q : SphereS2) (w : ClosedD2), ∃ w' : ClosedD2,
        S'.sphere.framing (q, w) = S.sphere.framing (q, w')) ∧
      Set.range S'.sphere.framing ⊆ Set.range S.sphere.framing ∧
      Disjoint (Set.range S'.sphere.framing) Z := by
  have hS_cpt : IsCompact (Set.univ : Set SphereS2) :=
    isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : Euc 3) 1)
  have hopen : IsOpen (S.sphere.framing ⁻¹' Zᶜ) :=
    hZ_cl.isOpen_compl.preimage S.sphere.framing.continuous
  have htube : ∀ q : SphereS2, ∃ (U : Set SphereS2) (δ : ℝ),
      IsOpen U ∧ q ∈ U ∧ 0 < δ ∧
      ∀ q' ∈ U, ∀ w : ClosedD2, ‖(w : Euc 2)‖ < δ → S.sphere.framing (q', w) ∉ Z := fun q => by
    obtain ⟨U, V, hUo, hVo, hqU, h0V, hUV⟩ :=
      isOpen_prod_iff.mp hopen q ⟨0, mem_closedBall_self zero_le_one⟩
        (fun hZ => Set.disjoint_left.mp hZ_disj ⟨q, rfl⟩ hZ)
    obtain ⟨δ, hδ0, hδV⟩ := Metric.isOpen_iff.mp hVo _ h0V
    refine ⟨U, δ, hUo, hqU, hδ0, fun q' hq' w hw => hUV ⟨hq', hδV ?_⟩⟩
    simpa [Metric.mem_ball, Subtype.dist_eq, dist_zero_right] using hw
  choose U δ hUo hqU hδ0 hU_clear using htube
  obtain ⟨t, ht⟩ := hS_cpt.elim_finite_subcover U hUo fun q _ => Set.mem_iUnion.mpr ⟨q, hqU q⟩
  let s : ℝ := min 1 (if hne : t.Nonempty then (t.inf' hne δ) / 2 else 1 / 2)
  have hs0 : 0 < s := by
    refine lt_min zero_lt_one ?_
    split_ifs with hne
    · exact half_pos ((Finset.lt_inf'_iff hne).mpr fun q _ => hδ0 q)
    · norm_num
  have hs1 : s ≤ 1 := min_le_left _ _
  obtain ⟨S', -, hS'_core, hS'_fram⟩ :=
    swarmW13_thin_symContractionSphere hR hε0 hε1 hηM hMA_col hMB_col S hs0 hs1
  refine ⟨S', hS'_core, fun q w => ⟨_, hS'_fram q w⟩, ?_, ?_⟩
  · rintro _ ⟨⟨q, w⟩, rfl⟩; rw [hS'_fram q w]; exact ⟨_, rfl⟩
  · rw [Set.disjoint_left]; rintro _ ⟨⟨q, w⟩, rfl⟩ hZ
    rw [hS'_fram q w] at hZ
    obtain ⟨q₀, hq₀t, hqq₀⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ q))
    have hne : t.Nonempty := ⟨q₀, hq₀t⟩
    have hs_lt : s < δ q₀ := by
      have h1 : s ≤ (t.inf' hne δ) / 2 := (min_le_right _ _).trans (by simp [hne])
      have h2 : t.inf' hne δ ≤ δ q₀ := Finset.inf'_le δ hq₀t
      linarith [hδ0 q₀]
    have hnorm_lt : ‖s • w.1‖ < δ q₀ := by
      rw [norm_smul, Real.norm_of_nonneg hs0.le]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hs0.le (norm_le_one_of_closedD2 w)) hs_lt
    exact hU_clear q₀ q hqq₀ ⟨s • w.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hs0.le]
      exact (mul_le_of_le_one_left (norm_nonneg w.1) hs1).trans (norm_le_one_of_closedD2 w))⟩ hnorm_lt hZ

omit [SecondCountableTopology M] in
private lemma m2Audit_transport_pair_fill_U
    (orient : SmoothOrientation4D M) (η_fill : ControlRadius) (bodyObs : Set M)
    {f₁ f₂ : C(SphereS2, M)} {g : C(ClosedD2, M)}
    {c₁ c₂ : SphereS2 → Euc 2 → M} {gMap : Euc 2 → M}
    (hf : f₁ = f₂) (hc : ∀ u, c₁ u = c₂ u)
    (h : ∃ inv : {p : SphereS2 × ClosedD2 | f₁ p.1 = g p.2} → {p : SphereS2 × ClosedD2 | f₁ p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D orient (c₁ (inv p).1.1) gMap 0 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D orient (c₁ p.1.1) gMap 0 p.1.2.1))) ∧
      (∀ p : {p : SphereS2 × ClosedD2 | f₁ p.1 = g p.2}, ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧ γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        (∀ t, γS t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f₁ (γS (swarmV5FinalBdyParam z)) else g (closedD2SegPath p.1.2 (inv p).1.2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) bodyObs ∧ HasControlDiameter r η_fill (Set.range D))) :
    ∃ inv : {p : SphereS2 × ClosedD2 | f₂ p.1 = g p.2} → {p : SphereS2 × ClosedD2 | f₂ p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D orient (c₂ (inv p).1.1) gMap 0 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D orient (c₂ p.1.1) gMap 0 p.1.2.1))) ∧
      (∀ p : {p : SphereS2 × ClosedD2 | f₂ p.1 = g p.2}, ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧ γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        (∀ t, γS t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f₂ (γS (swarmV5FinalBdyParam z)) else g (closedD2SegPath p.1.2 (inv p).1.2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) bodyObs ∧ HasControlDiameter r η_fill (Set.range D)) := by
  subst hf
  have hceq : c₁ = c₂ := funext hc
  subst hceq
  exact h

omit [SecondCountableTopology M] in
private lemma m2Audit_transport_pair_fill_sym
    {κ : Type*} (orient : SmoothOrientation4D M) (η_fill : ControlRadius) (bodyObs : Set M)
    (k l : κ)
    {f₁ f₂ g₁ g₂ : C(SphereS2, M)}
    {cf₁ cf₂ cg₁ cg₂ : SphereS2 → Euc 2 → M}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hcf : ∀ u, cf₁ u = cf₂ u) (hcg : ∀ u, cg₁ u = cg₂ u)
    (h : ∃ inv : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f₁ p.1 = g₁ p.2} →
        {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f₁ p.1 = g₁ p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D orient (cf₁ (inv p).1.1) (cg₁ (inv p).1.2) 0 0) =
        !(decide (0 < manifoldTransverseSign4D orient (cf₁ p.1.1) (cg₁ p.1.2) 0 0))) ∧
      (∀ p : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f₁ p.1 = g₁ p.2},
        ∃ (γ1 γ2 : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γ1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧ γ1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        γ2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.2 ∧ γ2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.2 ∧
        (∀ t, γ1 t ≠ symHitPole) ∧ (∀ t, γ2 t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f₁ (γ1 (swarmV5FinalBdyParam z)) else g₁ (γ2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) bodyObs ∧ HasControlDiameter r η_fill (Set.range D))) :
    ∃ inv : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f₂ p.1 = g₂ p.2} →
        {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f₂ p.1 = g₂ p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D orient (cf₂ (inv p).1.1) (cg₂ (inv p).1.2) 0 0) =
        !(decide (0 < manifoldTransverseSign4D orient (cf₂ p.1.1) (cg₂ p.1.2) 0 0))) ∧
      (∀ p : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f₂ p.1 = g₂ p.2},
        ∃ (γ1 γ2 : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γ1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧ γ1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        γ2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.2 ∧ γ2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.2 ∧
        (∀ t, γ1 t ≠ symHitPole) ∧ (∀ t, γ2 t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f₂ (γ1 (swarmV5FinalBdyParam z)) else g₂ (γ2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) bodyObs ∧ HasControlDiameter r η_fill (Set.range D)) := by
  subst hf; subst hg
  have h1 : cf₁ = cf₂ := funext hcf
  have h2 : cg₁ = cg₂ := funext hcg
  subst h1; subst h2
  exact h

/-- Minimal audited geometric sub-lemmas feeding `SwarmV5FinalM2 fb pre`.
All 10 derived/mechanical fields (`sym_framing_sub_env`, `sym_avoid_bodyObs`, `sym_avoid_collar`,
`sym_avoid_outer_meridian`, `sym_model_disj_own_caps`, `sym_off_diag`, `hW'_small`,
`hW'_band_core_clear`, `hW'_dp_open`, `hW'_finite_dp`) are discharged automatically inside
`swarmV5FinalM2_of_sublemmas` from `pre.build_sym`, `swarmV5FinalM2_thin_sym_avoid_closed`,
`chainControlRadius_le_self`, and `swarmV5M2_collar_stability_self`. -/
structure SwarmV5FinalM2Sublemmas
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb) where
  -- (A) `ε_sym` choice + un-thinned symmetric sphere family directly from `pre.build_sym`
  ε_sym : fb.B.S3.S.κ → ℝ
  hε_pos : ∀ k, 0 < ε_sym k
  hε_le : ∀ k, ε_sym k ≤ 1 / 64
  hε_le_ηM : ∀ k, ε_sym k ≤ pre.ηM_sym k / 2
  symFam : SwarmV5FinalSymSphereFamily fb pre.C_par pre.MA_par pre.MB_par pre.ηM_sym pre.x_sym ε_sym
  -- (B) Pushed + cross-generic Whitney discs `W'` (Step 0 + Stage 1 + Stage 2)
  W' : ∀ k, CInfFramedDisc (fb.B.S3.S.b_W k)
  hW'_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((W' k).extMap (handleToEuc4 p)) ∘ (W' k).extMap) (handleToEuc4 p))
  hW'_band_eq : ∀ k (p : StandardHandle), fb.B.S3.bandStart k ≤ ‖(p.1 : Euc 2)‖ →
    (W' k).framing p = (fb.B.S3.S.whitney k).framing p
  hW'_band_self_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < fb.B.S3.bandStart l →
    (W' l).core x ∉
      (fb.B.S3.S.whitney l).framing '' {p : StandardHandle | fb.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖}
  hW'_self_central : ∀ k (x y : ClosedD2), x ≠ y → (W' k).core x = (W' k).core y →
    ‖(x : Euc 2)‖ < fb.B.S3.bandStart k ∧ ‖(y : Euc 2)‖ < fb.B.S3.bandStart k
  hW'_env_small_fine : ∀ l, HasControlDiameter r
    (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
    (Set.range (W' l).framing ∪ pre.closedEnvelope l)
  hW'_lf : LocallyFinite fun k => Set.range (W' k).framing
  hW'_central_collar : ∀ k (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
    (W' k).core x ∉ (fb.B.S3.S.outerCollar k).collarMap '' outerCollarClosedHalf
  hW'_foreign_collar : ∀ k l, k ≠ l →
    Disjoint (Set.range (W' k).core) (Set.range (fb.B.S3.S.outerCollar l).collarMap)
  hW'_q_ev : ∀ k (x : ClosedD2), (fb.B.S3.S.whitney k).core x = fb.B.S3.pkg.q k →
    discCoreMap4D (W' k) =ᶠ[𝓝 x.1] discCoreMap4D (fb.B.S3.S.whitney k)
  hW'_own_bodyPunc : ∀ k (x : ClosedD2),
    (W' k).core x ∈ (fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (fb.B.S3.pkg.lift k).punctureCap.disc.framing →
    (W' k).core x = (fb.B.S3.S.whitney k).core x
  hW'_foreign_bodyPunc : ∀ k l, k ≠ l →
    Disjoint (Set.range (W' l).core)
      ((fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (fb.B.S3.pkg.lift k).punctureCap.disc.framing)
  hW'_bodyDisc_eq : ∀ l (x : ClosedD2),
    (fb.B.S3.S.whitney l).core x ∈ (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' swarmV5SealBodyModelDisc →
    (W' l).core x = (fb.B.S3.S.whitney l).core x
  hW'_transverse : ∀ (k l : fb.B.S3.S.κ) (x y : ClosedD2), (k, x) ≠ (l, y) →
    IsManifoldTransverseAt 4 (discCoreMap4D (W' k)) (discCoreMap4D (W' l)) x.1 y.1
  hW'_no_triple : ∀ (k l m : fb.B.S3.S.κ) (x y z : ClosedD2),
    (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
    (W' k).core x = (W' l).core y → (W' k).core x ≠ (W' m).core z
  hW'_outer_meridian_disj : ∀ k l (b : Bool),
    Disjoint (Set.range (W' l).core)
      (fb.B.S3.pkg.rawMeridianFraming k b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  hW'_sym_hit : ∀ k, (W' k).core (pre.x_sym k) = pre.sym_q k
  hW'_sym_tr : ∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (W' k))
    (swarmV5SphereCoreAt (symFam.sph k).sphere symHitPole) (pre.x_sym k).1 0
  hW'_sym_clear : ∀ l k (x : ClosedD2) (u : SphereS2),
    (symFam.sph k).sphere.core u = (W' l).core x → l = k ∧ x = pre.x_sym k ∧ u = symHitPole
  cap_whitney_transverse : ∀ k l (b : Bool) (x y : ClosedD2),
    IsManifoldTransverseAt 4
      (if b then discCoreMap4D (fb.U.meridianB_tubed k) else discCoreMap4D (fb.U.meridianA_tubed k))
      (discCoreMap4D (W' l)) x.1 y.1
  cap_avoid_W'_dp : ∀ k b (x : ClosedD2) (l₁ l₂ : fb.B.S3.S.κ) (y₁ y₂ : ClosedD2),
    (l₁, y₁) ≠ (l₂, y₂) → (W' l₁).core y₁ = (W' l₂).core y₂ →
    swarmV5FinalUCore fb k b x ≠ (W' l₁).core y₁
  W'_avoid_U_segs : ∀ k l (b : Bool) (x : ClosedD2),
    x ∈ swarmV5FinalUSegSet fb k b → swarmV5FinalUCore fb k b x ∉ Set.range (W' l).core
  W'_avoid_U_M_par_hits : ∀ k l m (b s : Bool) (x u : ClosedD2),
    swarmV5FinalUCore fb k b x = (if s then (pre.MB_par m).core else (pre.MA_par m).core) u →
    swarmV5FinalUCore fb k b x ∉ Set.range (W' l).core
  -- (C) Small-`ε_sym` symmetric-sphere transversality & Clause-6 ribbon fills
  sym_transverse_U_caps : ∀ k l (b : Bool) (u : SphereS2) (x : ClosedD2),
    IsManifoldTransverseAt 4 (swarmV5SphereCoreAt (symFam.sph k).sphere u)
      (if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l)) 0 x.1
  sym_transverse_sym : ∀ k l (u v : SphereS2), (k, u) ≠ (l, v) →
    IsManifoldTransverseAt 4 (swarmV5SphereCoreAt (symFam.sph k).sphere u)
      (swarmV5SphereCoreAt (symFam.sph l).sphere v) 0 0
  sym_pair_fill_U : ∀ k l (b : Bool),
    let f : C(SphereS2, M) := (symFam.sph k).sphere.core
    let g : C(ClosedD2, M) := swarmV5FinalUCore fb l b
    let gMap : Euc 2 → M := if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l)
    ∃ inv : {p : SphereS2 × ClosedD2 | f p.1 = g p.2} → {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient (swarmV5SphereCoreAt (symFam.sph k).sphere (inv p).1.1) gMap 0 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient (swarmV5SphereCoreAt (symFam.sph k).sphere p.1.1) gMap 0 p.1.2.1))) ∧
      (∀ p : {p : SphereS2 × ClosedD2 | f p.1 = g p.2}, ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧ γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        (∀ t, γS t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f (γS (swarmV5FinalBdyParam z)) else g (closedD2SegPath p.1.2 (inv p).1.2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D))
  sym_pair_fill_sym : ∀ k l,
    let f : C(SphereS2, M) := (symFam.sph k).sphere.core
    let g : C(SphereS2, M) := (symFam.sph l).sphere.core
    ∃ inv : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2} →
        {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient
          (swarmV5SphereCoreAt (symFam.sph k).sphere (inv p).1.1) (swarmV5SphereCoreAt (symFam.sph l).sphere (inv p).1.2) 0 0) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (swarmV5SphereCoreAt (symFam.sph k).sphere p.1.1) (swarmV5SphereCoreAt (symFam.sph l).sphere p.1.2) 0 0))) ∧
      (∀ p : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
        ∃ (γ1 γ2 : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γ1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧ γ1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        γ2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.2 ∧ γ2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.2 ∧
        (∀ t, γ1 t ≠ symHitPole) ∧ (∀ t, γ2 t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f (γ1 (swarmV5FinalBdyParam z)) else g (γ2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D))

/-- **Flagship Milestone 1 Theorem (`swarmV5FinalM2_of_sublemmas`)**:
Assembles literal `Poincare4DModern.Core.SwarmV5FinalM2 fb pre` from `SwarmV5FinalM2Sublemmas`,
automatically discharging full-framing `sym_off_diag`, all 4 `sym` framing clearances,
`sym_model_disj_own_caps`, `hW'_small`, `hW'_band_core_clear`, `hW'_dp_open`, and `hW'_finite_dp`. -/
theorem swarmV5FinalM2_of_sublemmas
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A}
    {pre : SwarmV5FinalM1Pre fb}
    (sub : SwarmV5FinalM2Sublemmas fb pre) :
    Nonempty (SwarmV5FinalM2 fb pre) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hThin_ex : ∀ k : fb.B.S3.S.κ,
      ∃ S' : SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k)
          (sub.ε_sym k) (pre.ηM_sym k),
        S'.sphere.core = (sub.symFam.sph k).sphere.core ∧
        (∀ q w, ∃ w', S'.sphere.framing (q, w) = (sub.symFam.sph k).sphere.framing (q, w')) ∧
        Set.range S'.sphere.framing ⊆ Set.range (sub.symFam.sph k).sphere.framing ∧
        Disjoint (Set.range S'.sphere.framing)
          (⋃ l : fb.B.S3.S.κ, if l = k then (∅ : Set M) else Set.range (sub.W' l).core) := fun k => by
    let F : fb.B.S3.S.κ → Set M := fun l => if l = k then ∅ else Set.range (sub.W' l).core
    have hF_lf : LocallyFinite F := sub.hW'_lf.subset fun l => by
      dsimp only [F]; split_ifs
      · exact empty_subset _
      · exact (sub.W' l).range_core_subset
    have hZ_cl : IsClosed (⋃ l, F l) := hF_lf.isClosed_iUnion fun l => by
      dsimp only [F]; split_ifs
      · exact isClosed_empty
      · exact (isCompact_range (sub.W' l).core.continuous).isClosed
    have hZ_disj : Disjoint (Set.range (sub.symFam.sph k).sphere.core) (⋃ l, F l) := by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hmem
      obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hmem
      dsimp only [F] at hl; split_ifs at hl with hlk
      · exact hl
      · obtain ⟨x, hx⟩ := hl
        exact hlk (sub.hW'_sym_clear l k x u hx.symm).1
    exact swarmV5FinalM2_thin_sym_avoid_closed (pre.hR_par k) (sub.hε_pos k)
      ((sub.hε_le k).trans (by norm_num)) (pre.hηM_pos k)
      (fun p hp => pre.hMA_col k p (by linarith))
      (fun p hp => pre.hMB_col k p (by linarith))
      (sub.symFam.sph k) hZ_cl hZ_disj
  choose sym' hsym_core hsym_fib hsym_sub hsym_disj using hThin_ex
  have hcoreAt_eq : ∀ k u, swarmV5SphereCoreAt (sym' k).sphere u =
      swarmV5SphereCoreAt (sub.symFam.sph k).sphere u :=
    fun k u => swarmW13_sphereCoreAt_eq_of_core_eq (hsym_core k) u
  have hdp_open : ∀ k (x y : ClosedD2), x ≠ y → (sub.W' k).core x = (sub.W' k).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2 := fun k x y hne hEq => by
    have hc := sub.hW'_self_central k x y hne hEq
    have hlt : fb.B.S3.bandStart k < 1 := (fb.B.S3.bandStart_lt_half k).trans (by norm_num)
    exact ⟨mem_ball_zero_iff.mpr (hc.1.trans hlt), mem_ball_zero_iff.mpr (hc.2.trans hlt)⟩
  refine ⟨{
    ε_sym := sub.ε_sym
    hε_pos := sub.hε_pos
    hε_le := sub.hε_le
    hε_le_ηM := sub.hε_le_ηM
    sym := sym'
    sym_framing_sub_env := fun k => (hsym_sub k).trans (sub.symFam.framing_sub_env k)
    sym_avoid_bodyObs := fun k => (sub.symFam.framing_disj_bodyObs k).mono_left (hsym_sub k)
    sym_avoid_collar := fun k l => (sub.symFam.framing_disj_outerCollar k l).mono_left (hsym_sub k)
    sym_avoid_outer_meridian := fun k l b =>
      (sub.symFam.framing_disj_outer_rawMer k l b).mono_left (hsym_sub k)
    W' := sub.W'
    hW'_bij := sub.hW'_bij
    hW'_band_eq := sub.hW'_band_eq
    hW'_band_core_clear := fun k x q hx hq _ hEq =>
      sub.hW'_band_self_avoid k x hx ⟨q, hq, hEq.symm⟩
    hW'_dp_open := hdp_open
    hW'_finite_dp := fun k =>
      (swarmV5M2_collar_stability_self P.orient (sub.W' k) (sub.hW'_bij k)
        (fun x y hne hEq => let h := hdp_open k x y hne hEq; ⟨mem_ball_zero_iff.mp h.1, mem_ball_zero_iff.mp h.2⟩)
        (fun x y hne hEq => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr
          (sub.hW'_transverse k k x y (fun h => hne (by cases h; rfl))))).1
    hW'_small := fun k =>
      (hasControlDiameter_mono_radius
        (chainControlRadius_le_self (stage4PieceRadius_A3 η_fill) (by omega))
        (sub.hW'_env_small_fine k)).mono Set.subset_union_left
    hW'_lf := sub.hW'_lf
    hW'_central_collar := sub.hW'_central_collar
    hW'_foreign_collar := sub.hW'_foreign_collar
    hW'_q_ev := sub.hW'_q_ev
    hW'_own_bodyPunc := sub.hW'_own_bodyPunc
    hW'_foreign_bodyPunc := sub.hW'_foreign_bodyPunc
    hW'_transverse := sub.hW'_transverse
    hW'_no_triple := sub.hW'_no_triple
    hW'_outer_meridian_disj := sub.hW'_outer_meridian_disj
    sym_hit_unique := fun k => ⟨pre.x_sym k, sub.hW'_sym_hit k,
      by rw [hcoreAt_eq]; exact sub.hW'_sym_tr k,
      fun u y hEq => by
        rw [hsym_core k] at hEq
        obtain ⟨_, hy, hu⟩ := sub.hW'_sym_clear k k y u hEq
        exact ⟨hu, hy⟩⟩
    sym_off_diag := fun k l hkl => (hsym_disj k).mono_right fun y hy =>
      Set.mem_iUnion.mpr ⟨l, by simp [Ne.symm hkl, hy]⟩
    cap_whitney_transverse := sub.cap_whitney_transverse
    hW'_env_small_fine := sub.hW'_env_small_fine
    hW'_band_self_avoid := sub.hW'_band_self_avoid
    hW'_bodyDisc_eq := sub.hW'_bodyDisc_eq
    cap_avoid_W'_dp := sub.cap_avoid_W'_dp
    W'_avoid_U_segs := sub.W'_avoid_U_segs
    W'_avoid_U_M_par_hits := sub.W'_avoid_U_M_par_hits
    sym_model_disj_own_caps := fun l q q' w w' hB hA hcap hEq => by
      obtain ⟨w₁, hw₁⟩ := hsym_fib l q w
      obtain ⟨w₂, hw₂⟩ := hsym_fib l q' w'
      rw [hw₁, hw₂] at hEq
      exact sub.symFam.model_disj_own_caps l q q' w₁ w₂ hB hA hcap hEq
    sym_transverse_U_caps := fun k l b u x => by
      rw [hcoreAt_eq]; exact sub.sym_transverse_U_caps k l b u x
    sym_transverse_sym := fun k l u v hne => by
      rw [hcoreAt_eq, hcoreAt_eq]; exact sub.sym_transverse_sym k l u v hne
    sym_pair_fill_U := fun k l b =>
      m2Audit_transport_pair_fill_U (r := r) P.orient η_fill fb.B.S3.pkg.bodyObstacle_v4
        (hsym_core k).symm (fun u => (hcoreAt_eq k u).symm) (sub.sym_pair_fill_U k l b)
    sym_pair_fill_sym := fun k l =>
      m2Audit_transport_pair_fill_sym (r := r) P.orient η_fill fb.B.S3.pkg.bodyObstacle_v4 k l
        (hsym_core k).symm (hsym_core l).symm
        (fun u => (hcoreAt_eq k u).symm) (fun u => (hcoreAt_eq l u).symm)
        (sub.sym_pair_fill_sym k l)
  }⟩

/-- Exact 1-line M1 condition resolving the `northPoleS2` Householder sign-flip obstruction in
`SwarmV5FinalM2.sym_pair_fill_U` and `sym_pair_fill_sym`: `(pre.MB_par k).core 0` avoids all
tubed meridian caps `U l b`, all foreign parallel meridians `M_par l s`, and all self-double
points of `MB_par k`. Discharged unconditionally via `ball 0 (3 / 16)` reparameterization in
Module 04B/04. -/
def SwarmV5FinalNorthPoleClear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb) : Prop :=
  let u0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  (∀ k l (b : Bool), (pre.MB_par k).core u0 ∉ Set.range (swarmV5FinalUCore fb l b)) ∧
  (∀ k l (s : Bool) (u : ClosedD2), (k, true, u0) ≠ (l, s, u) →
    (pre.MB_par k).core u0 ≠ (if s then (pre.MB_par l).core else (pre.MA_par l).core) u)

/-- Bundled extra clearances already satisfied by `#66` + `Part6A3` (+ `ball 0 (3/16)` reparam for
`northPoleClear`):
- `northPoleClear`: **mathematically necessary** for `SwarmV5FinalM2.sym_pair_fill_{U,sym}`
  (`SwarmV5FinalM2_01B_NorthPoleObstruction4D.swarmV5FinalM2_northPole_sign_obstruction`);
- `M_int_avoid_neck0`, `W_avoid_neck0`, `M_par_avoid_foreign_ribBox`, `ribBox_closed_avoid_*`:
  already satisfied verbatim by `Part6A3`'s `SwarmW09CUnifiedFourTubing` (`symCoreUnivBox` /
  `symRibUnivBox`), enabling direct reuse of compiled `Part1F.swarmW13_singleHit_finish{A,B}`. -/
structure SwarmV5FinalM1ExtraClear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb) : Prop where
  northPoleClear : SwarmV5FinalNorthPoleClear fb pre
  M_int_avoid_neck0 : ∀ k (side : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 →
    (if side then (pre.MB_par k).core else (pre.MA_par k).core) u ∉
      (pre.C_par k).scaledEmbed '' symNeckSet 0
  W_avoid_neck0 : ∀ k l (x : ClosedD2) (q : SphereS2),
    1 / 64 ≤ symRadSqB q.1 → 1 / 64 ≤ symRadSqA q.1 →
    (fb.B.S3.S.whitney l).core x = (pre.C_par k).scaledEmbed (symCore 0 q.1) →
    l = k ∧ x = pre.x_sym k ∧ q = symHitPole
  M_par_avoid_foreign_ribBox : ∀ k l, k ≠ l →
    Disjoint (Set.range (pre.MA_par k).framing ∪ Set.range (pre.MB_par k).framing)
      ((pre.C_par l).scaledEmbed '' (symRibBoxB ∪ symRibBoxA))
  ribBox_closed_avoid_bodyObs : ∀ k,
    Disjoint ((pre.C_par k).scaledEmbed '' (symRibBoxB ∪ symRibBoxA))
      fb.B.S3.pkg.bodyObstacle_v4
  ribBox_closed_avoid_collar : ∀ k l,
    Disjoint ((pre.C_par k).scaledEmbed '' (symRibBoxB ∪ symRibBoxA))
      (Set.range (fb.B.S3.S.outerCollar l).collarMap)
  ribBox_closed_avoid_whitney_band : ∀ k l,
    Disjoint ((pre.C_par k).scaledEmbed '' (symRibBoxB ∪ symRibBoxA))
      ((fb.B.S3.S.whitney l).framing '' {p : StandardHandle | fb.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖})
  ribBox_closed_avoid_outer_meridian : ∀ k l (b : Bool),
    Disjoint ((pre.C_par k).scaledEmbed '' (symRibBoxB ∪ symRibBoxA))
      (fb.B.S3.pkg.rawMeridianFraming l b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})

end ThinningAndAdapter

#print axioms swarmV5FinalM2_thin_sym_avoid_closed
#print axioms swarmV5FinalM2_of_sublemmas

end Poincare4DModern.Core
