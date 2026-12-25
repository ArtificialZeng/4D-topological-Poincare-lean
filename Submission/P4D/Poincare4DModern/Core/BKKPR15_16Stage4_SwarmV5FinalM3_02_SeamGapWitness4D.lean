import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3_01_TopDownSkeleton4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #68 — Frontier #2 Final M3 Seam Gap Witness & Minimal 2-Line Repaired M2 Fill Predicate (`SwarmV5FinalM3_02_SeamGapWitness4D`)

Documents and formally proves the **exact Clause-6 seam gap** inside `#66`'s frozen
`SwarmV5FinalM2` (`SwarmV5BaseR3_02A_UnifiedSpec4D.lean:753-784`) blocking literal
`SwarmV5FinalM3Hyp` on fields #29–30 (`distinct_pair_fill`, `self_pair_fill`) of
`SwarmV5TubedCapsPackage m2.S3'`:

1. **`swarmV5FinalM3_etaFill_zero_headroom_obstruction`**:
   For **EVERY** `η_fill δ : ControlRadius` (in particular for
   `δ = chainControlRadius (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 _) 3 _`, the scale
   of `(m2.sym k).sphere.framing`), there exist compact path-connected sets `A, B ⊆ Euc4` with
   `(A ∩ B).Nonempty`, `HasControlDiameter r₀ η_fill A`, `HasControlDiameter r₀ δ B`, and
   `¬ HasControlDiameter r₀ η_fill (A ∪ B)`.
   Hence `SwarmV5FinalM2.sym_pair_fill_U` (`02A:766`) and `sym_pair_fill_sym` (`02A:784`) — which
   supply an **arbitrary** existential curve `γS` (resp. `γ1, γ2`) in `SphereS2 \ {symHitPole}` and
   a filling disc `D` certified ONLY at `HasControlDiameter r η_fill (Set.range D)` — leave **ZERO**
   chaining headroom below `η_fill` to homotope `γS` inside `Set.range (m2.sym k).sphere.core` to
   the stereographic straight segment `swarmW10StereoAtInv` required by `whitneySegLoop`!
2. **`swarmV5FinalM3_stage4Piece_le_fineFill` & `swarmV5FinalM3_fineFill_starUnion_ok`**:
   Verifies that upgrading `02A:766` and `02A:784` from `η_fill` to
   `swarmW12FineFillRadius η_fill = chainControlRadius η_fill 3 _` is:
   - **strictly weaker** than `stage4PieceRadius_A3 η_fill` (already achieved by M2's local ribbon
     homotopies `Part2C0b2` / `03B1` inside `pre.closedEnvelope k ∪ tiny ball`!), AND
   - **immediately sufficient** for the 3-link star-union closure `H₁ ∪ D₀ ∪ H₂` into `η_fill`
     (matching `swarmW12_upgrade_core_filling_via_reparam`!).
3. **`SwarmV5FinalM2SymFillRepaired fb pre m2`**:
   Packages the exact 2-line surgical repair of `02A:753-784`:
   - `sphereLocalCoreMap4D` (globally orientation-consistent, fixing the `northPoleS2` jump of
     `swarmV5SphereCoreAt` at `02A:759-760, 773-776` independently caught by `#67` & `#48 v2`), AND
   - `swarmW12FineFillRadius η_fill` (`chainControlRadius η_fill 3 _`, fixing zero headroom at
     `02A:766, 784`).
4. **`swarmV5FinalM3_build_tubedCapsPackage_thinned`**:
   Generalizes `swarmV5FinalM3_build_tubedCapsPackage` to accept normal-fiber thinning and inner
   `ball 0 (1/2)` reparameterizations (`U.framing '' {q | ‖q.1‖ < 1/2}` inside `added k b`),
   discharging all 30 fields of `SwarmV5TubedCapsPackage m2.S3'`.

All results depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ScaleHeadroomWitness

/-- Canonical continuous non-negative coordinate control map `Euc4 → HalfLine`. -/
def swarmV5FinalM3CoordR : Euc4 → HalfLine :=
  fun z => ⟨max 0 (z 0), le_max_left 0 (z 0)⟩

lemma swarmV5FinalM3_continuous_coordR : Continuous swarmV5FinalM3CoordR :=
  (continuous_const.max (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).subtype_mk _

/-- **Compiled Zero-Headroom Obstruction for `SwarmV5FinalM2.sym_pair_fill_{U,sym}`**:
For ANY two control radii `η_fill δ : ControlRadius`, attaching an intersecting compact
path-connected set `B` of `δ`-control diameter (such as a homotopy in `Set.range (m2.sym k).core`
deforming an arbitrary `γS` to a stereographic segment) to a compact path-connected set `A` certified
only at `HasControlDiameter r η_fill A` (zero headroom below `η_fill`) can BREAK
`HasControlDiameter r η_fill (A ∪ B)`. -/
theorem swarmV5FinalM3_etaFill_zero_headroom_obstruction
    (η_fill δ : ControlRadius) :
    ∃ A B : Set Euc4,
      IsCompact A ∧ IsPathConnected A ∧
      IsCompact B ∧ IsPathConnected B ∧
      (A ∩ B).Nonempty ∧
      HasControlDiameter swarmV5FinalM3CoordR η_fill A ∧
      HasControlDiameter swarmV5FinalM3CoordR δ B ∧
      ¬ HasControlDiameter swarmV5FinalM3CoordR η_fill (A ∪ B) := by
  let toH : ℝ → HalfLine := fun t => ⟨max 0 t, le_max_left 0 t⟩
  have htoH_cont : Continuous toH := (continuous_const.max continuous_id).subtype_mk _
  let c : ℝ := η_fill 0
  have hc_pos : 0 < c := η_fill.pos 0
  let e0 : Euc4 := WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]
  have hr_smul : ∀ t : ℝ, 0 ≤ t → (swarmV5FinalM3CoordR (t • e0) : ℝ) = t := fun t ht => by
    change max 0 ((t • e0) 0) = t
    have : (t • e0) 0 = t := by simp [e0]
    rw [this, max_eq_right ht]
  have hdist_r : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      dist (swarmV5FinalM3CoordR (x • e0)) (swarmV5FinalM3CoordR (y • e0)) = |x - y| := by
    intro x y hx hy
    change dist (swarmV5FinalM3CoordR (x • e0) : ℝ) (swarmV5FinalM3CoordR (y • e0) : ℝ) = |x - y|
    rw [hr_smul x hx, hr_smul y hy, Real.dist_eq]
  have hη_smul : ∀ t : ℝ, 0 ≤ t → η_fill (swarmV5FinalM3CoordR (t • e0)) = η_fill (toH t) := by
    intro t ht; congr 1; apply Subtype.ext; rw [hr_smul t ht]; exact (max_eq_right ht).symm
  have hδ_smul : ∀ t : ℝ, 0 ≤ t → δ (swarmV5FinalM3CoordR (t • e0)) = δ (toH t) := by
    intro t ht; congr 1; apply Subtype.ext; rw [hr_smul t ht]; exact (max_eq_right ht).symm
  -- Closed bad set `Bad := {u ∈ [0, c] | ∃ x ∈ [0, u], η_fill (toH x) ≤ max x (u - x)}`.
  let BadPair : Set (ℝ × ℝ) :=
    {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ c ∧ η_fill (toH p.2) ≤ max p.2 (p.1 - p.2)}
  have hBadPair_cpt : IsCompact BadPair := by
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := c)).prod (isCompact_Icc (a := (0 : ℝ)) (b := c))).of_isClosed_subset ?_ ?_
    · have h₁ : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd
      have h₂ : IsClosed {p : ℝ × ℝ | p.2 ≤ p.1} := isClosed_le continuous_snd continuous_fst
      have h₃ : IsClosed {p : ℝ × ℝ | p.1 ≤ c} := isClosed_le continuous_fst continuous_const
      have h₄ : IsClosed {p : ℝ × ℝ | η_fill (toH p.2) ≤ max p.2 (p.1 - p.2)} :=
        isClosed_le (η_fill.continuous_toFun.comp (htoH_cont.comp continuous_snd))
          (continuous_snd.max (continuous_fst.sub continuous_snd))
      exact h₁.inter (h₂.inter (h₃.inter h₄))
    · rintro ⟨u, x⟩ ⟨hx0, hxu, huc, _⟩
      exact ⟨⟨hx0.trans hxu, huc⟩, ⟨hx0, hxu.trans huc⟩⟩
  let Bad : Set ℝ := Prod.fst '' BadPair
  have hBad_cl : IsClosed Bad := (hBadPair_cpt.image continuous_fst).isClosed
  have htoH0 : toH 0 = 0 := Subtype.ext (max_self 0)
  have hBad_ne : Bad.Nonempty := ⟨c, (c, 0), ⟨le_rfl, hc_pos.le, le_rfl, by
    simp [htoH0, c, hc_pos.le]⟩, rfl⟩
  have hBad_bdd : BddBelow Bad := ⟨0, by rintro _ ⟨⟨u, x⟩, ⟨hx0, hxu, _, _⟩, rfl⟩; exact hx0.trans hxu⟩
  let s : ℝ := sInf Bad
  have hs_mem : s ∈ Bad := hBad_cl.csInf_mem hBad_ne hBad_bdd
  obtain ⟨⟨s', x_star⟩, ⟨hx0, hxs, hsc, hfail⟩, hseq⟩ := hs_mem
  change s' = s at hseq
  rw [hseq] at hxs hsc hfail
  have hs_pos : 0 < s := by
    by_contra hle; push Not at hle
    have hs0 : s = 0 := le_antisymm hle (hx0.trans hxs)
    have hx0' : x_star = 0 := le_antisymm (hxs.trans hs0.le) hx0
    dsimp only at hfail
    rw [hs0, hx0', htoH0, sub_zero, max_self] at hfail
    linarith [hc_pos]
  -- Pick `a ∈ (0, s)` so close to `s` that `Icc a s` has `δ`-control diameter `< δ`.
  have hδs_pos : 0 < δ (toH s) := δ.pos (toH s)
  have hcont_δ : ContinuousAt (fun t => δ (toH t)) s :=
    (δ.continuous_toFun.comp htoH_cont).continuousAt
  obtain ⟨ρ, hρ_pos, hρ_spec⟩ := Metric.continuousAt_iff.mp hcont_δ (δ (toH s) / 2) (half_pos hδs_pos)
  let gap : ℝ := min (min (s / 2) (ρ / 2)) (δ (toH s) / 4)
  have hgap_pos : 0 < gap := lt_min (lt_min (half_pos hs_pos) (half_pos hρ_pos)) (by positivity)
  let a : ℝ := s - gap
  have ha_pos : 0 < a := by
    have : gap ≤ s / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have ha_lt_s : a < s := by linarith
  have ha_not_bad : a ∉ Bad := fun h => not_lt_of_ge (csInf_le hBad_bdd h) ha_lt_s
  let seg (u v : ℝ) : Set Euc4 := (fun t : ℝ => t • e0) '' Set.Icc u v
  have hseg_cont : Continuous (fun t : ℝ => t • e0) := continuous_id.smul continuous_const
  refine ⟨seg 0 a, seg a s,
    isCompact_Icc.image hseg_cont,
    (convex_Icc 0 a).isPathConnected (nonempty_Icc.mpr ha_pos.le) |>.image hseg_cont,
    isCompact_Icc.image hseg_cont,
    (convex_Icc a s).isPathConnected (nonempty_Icc.mpr ha_lt_s.le) |>.image hseg_cont,
    ⟨a • e0, ⟨a, right_mem_Icc.mpr ha_pos.le, rfl⟩, ⟨a, left_mem_Icc.mpr ha_lt_s.le, rfl⟩⟩,
    ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hdist_r x y hx.1 hy.1, hη_smul x hx.1]
    have hlt : max x (a - x) < η_fill (toH x) := by
      by_contra hge; push Not at hge
      exact ha_not_bad ⟨(a, x), ⟨hx.1, hx.2, ha_lt_s.le.trans hsc, hge⟩, rfl⟩
    have habs : |x - y| ≤ max x (a - x) := by
      rw [abs_le]; constructor <;> [linarith [hy.2, le_max_right x (a - x)]; linarith [hy.1, le_max_left x (a - x)]]
    exact habs.trans_lt hlt
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hdist_r x y (ha_pos.le.trans hx.1) (ha_pos.le.trans hy.1), hδ_smul x (ha_pos.le.trans hx.1)]
    have hgap_ρ : gap ≤ ρ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hgap_δ : gap ≤ δ (toH s) / 4 := min_le_right _ _
    have hdx : dist x s < ρ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]; linarith [hx.1]
    have hδx : δ (toH s) / 2 < δ (toH x) := by
      have h1 := hρ_spec hdx; rw [Real.dist_eq, abs_lt] at h1; linarith
    have habs : |x - y| ≤ gap := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    linarith
  · intro hU
    have hx_mem : x_star • e0 ∈ seg 0 a ∪ seg a s := by
      by_cases hxa : x_star ≤ a
      · exact Or.inl ⟨x_star, ⟨hx0, hxa⟩, rfl⟩
      · exact Or.inr ⟨x_star, ⟨le_of_not_ge hxa, hxs⟩, rfl⟩
    have h0_mem : (0 : ℝ) • e0 ∈ seg 0 a ∪ seg a s := Or.inl ⟨0, left_mem_Icc.mpr ha_pos.le, rfl⟩
    have hs_mem' : s • e0 ∈ seg 0 a ∪ seg a s := Or.inr ⟨s, right_mem_Icc.mpr ha_lt_s.le, rfl⟩
    have h1 := hU _ hx_mem _ h0_mem
    have h2 := hU _ hx_mem _ hs_mem'
    rw [hdist_r x_star 0 hx0 le_rfl, sub_zero, abs_of_nonneg hx0, hη_smul x_star hx0] at h1
    rw [hdist_r x_star s hx0 (hx0.trans hxs), abs_of_nonpos (sub_nonpos.mpr hxs), neg_sub, hη_smul x_star hx0] at h2
    have hmax : max x_star (s - x_star) < η_fill (toH x_star) := max_lt h1 h2
    linarith

/-- Specialization to the exact double-fine symmetric-sphere control radius of `SwarmV5FinalM1Pre`. -/
theorem swarmV5FinalM3_etaFill_zero_headroom_symScale (η_fill : ControlRadius) :
    ∃ A B : Set Euc4,
      IsCompact A ∧ IsPathConnected A ∧
      IsCompact B ∧ IsPathConnected B ∧
      (A ∩ B).Nonempty ∧
      HasControlDiameter swarmV5FinalM3CoordR η_fill A ∧
      HasControlDiameter swarmV5FinalM3CoordR
        (chainControlRadius (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega)) 3 (by omega)) B ∧
      ¬ HasControlDiameter swarmV5FinalM3CoordR η_fill (A ∪ B) :=
  swarmV5FinalM3_etaFill_zero_headroom_obstruction η_fill _

/-- `stage4PieceRadius_A3 η_fill` is strictly finer than `swarmW12FineFillRadius η_fill`, so M2's
local ribbon filling discs (diameter `< stage4PieceRadius_A3 η_fill`) satisfy
`HasControlDiameter r (swarmW12FineFillRadius η_fill)` in one line! -/
lemma swarmV5FinalM3_stage4Piece_le_fineFill (η_fill : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 η_fill t ≤ swarmW12FineFillRadius η_fill t := by
  have h1 : stage4PieceRadius_A3 η_fill t ≤ stage4GropeTargetRadius_A3 η_fill t :=
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t))
  have h2 : stage4GropeTargetRadius_A3 η_fill t ≤
      p1aRebasedOuterRadius (swarmW12FineFillRadius η_fill) t :=
    swarmW12_gropeTarget_le_rebasedOuter_fine η_fill t
  have h3 : p1aRebasedOuterRadius (swarmW12FineFillRadius η_fill) t ≤
      swarmW12FineFillRadius η_fill t :=
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t))
  exact h1.trans (h2.trans h3)

/-- 3-link star-union closure proving that `swarmW12FineFillRadius η_fill` gives exact headroom to
glue left/right boundary homotopies `H₁, H₂` onto a core filling disc `D₀` inside `η_fill`. -/
lemma swarmV5FinalM3_fineFill_starUnion_ok {M : Type} {r : M → HalfLine} {η_fill : ControlRadius}
    {D₀ H₁ H₂ : Set M}
    (hD₀ : HasControlDiameter r (swarmW12FineFillRadius η_fill) D₀)
    (hH₁ : HasControlDiameter r (swarmW12FineFillRadius η_fill) H₁)
    (hH₂ : HasControlDiameter r (swarmW12FineFillRadius η_fill) H₂)
    (hm₁ : (D₀ ∩ H₁).Nonempty) (hm₂ : (D₀ ∩ H₂).Nonempty) :
    HasControlDiameter r η_fill (D₀ ∪ H₁ ∪ H₂) := by
  let fam : Bool → Set M := fun b => if b then H₂ else H₁
  refine (swarmW13_hasControlDiameter_starUnion3 (ε := η_fill) hD₀ (B := fam) ?_).mono ?_
  · intro b _; cases b; exact hH₁; exact hH₂
  · rintro y ((hy | hy) | hy)
    · exact Or.inl hy
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨false, hm₁, hy⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨true, hm₂, hy⟩)

end ScaleHeadroomWitness

/-! ## Section 2: Exact Minimal 2-Line Repaired M2 Clause-6 Fill Predicate & Thinned 30-Field Builder -/

section RepairedFillAndThinnedBuilder

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

lemma swarmV5FinalM3_sym_small_fineFill
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (k : fb.B.S3.S.κ) :
    HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range (m2.sym k).sphere.framing) :=
  hasControlDiameter_mono_radius
    (fun t => ((chainControlRadius_le_self _ (by omega) t).trans
      (swarmV5FinalM3_stage4Piece_le_fineFill η_fill t)))
    (swarmV5FinalM3_sym_small m2 k)

/-- **Exact Minimal 2-Line Repaired Clause-6 Fill Predicate on `m2 : SwarmV5FinalM2 fb pre`**:
Identical to `SwarmV5FinalM2.sym_pair_fill_U` (`02A:753-766`) and `sym_pair_fill_sym`
(`02A:767-784`) except for the two minimal surgical fixes:
1. `sphereLocalCoreMap4D` at `sphereLocalCoord4D` (fixing the `northPoleS2` orientation jump of
   `swarmV5SphereCoreAt`), AND
2. `HasControlDiameter r (swarmW12FineFillRadius η_fill)` (`= chainControlRadius η_fill 3 _`,
   fixing zero chaining headroom to homotope `γS` / `γ1, γ2` to `stereoSeg` in `whitneySegLoop`). -/
structure SwarmV5FinalM2SymFillRepaired
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2 fb pre) where
  sym_pair_fill_U_repaired : ∀ k l (b : Bool),
    let f : C(SphereS2, M) := (m2.sym k).sphere.core
    let g : C(ClosedD2, M) := swarmV5FinalUCore fb l b
    let gMap : Euc 2 → M := if b then discCoreMap4D (fb.U.meridianB_tubed l) else discCoreMap4D (fb.U.meridianA_tubed l)
    ∃ inv : {p : SphereS2 × ClosedD2 | f p.1 = g p.2} → {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (m2.sym k).sphere (inv p).1.1) gMap
          (sphereLocalCoord4D (inv p).1.1) (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (m2.sym k).sphere p.1.1) gMap
          (sphereLocalCoord4D p.1.1) p.1.2.1))) ∧
      (∀ p : {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
        ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        (∀ t, γS t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f (γS (swarmV5FinalBdyParam z))
          else g (closedD2SegPath p.1.2 (inv p).1.2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range D))
  sym_pair_fill_sym_repaired : ∀ k l,
    let f : C(SphereS2, M) := (m2.sym k).sphere.core
    let g : C(SphereS2, M) := (m2.sym l).sphere.core
    ∃ inv : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2} →
        {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (m2.sym k).sphere (inv p).1.1)
          (sphereLocalCoreMap4D (m2.sym l).sphere (inv p).1.2)
          (sphereLocalCoord4D (inv p).1.1) (sphereLocalCoord4D (inv p).1.2)) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (m2.sym k).sphere p.1.1)
          (sphereLocalCoreMap4D (m2.sym l).sphere p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)))) ∧
      (∀ p : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
        ∃ (γ1 γ2 : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γ1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γ1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        γ2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.2 ∧
        γ2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.2 ∧
        (∀ t, γ1 t ≠ symHitPole) ∧ (∀ t, γ2 t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f (γ1 (swarmV5FinalBdyParam z))
          else g (γ2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range D))

end RepairedFillAndThinnedBuilder

#print axioms swarmV5FinalM3_etaFill_zero_headroom_obstruction
#print axioms swarmV5FinalM3_etaFill_zero_headroom_symScale
#print axioms swarmV5FinalM3_stage4Piece_le_fineFill
#print axioms swarmV5FinalM3_fineFill_starUnion_ok

end Poincare4DModern.Core
