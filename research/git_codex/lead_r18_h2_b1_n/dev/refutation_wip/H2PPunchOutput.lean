import H2PPunchInv1
import H2PPunchInv2
import H2PPunchInv3
import H2PPunchInv4
import H1Assembly
import H1NeatPiece
import H1NeatLevel

/-! Given any `O : AnchoredOutput seed`, builds a valid `punchedOutput O : AnchoredOutput seed`
by taking a parity-preserving subsequence `idx n = 3 * n + 2 * K0` and punching out a smooth
interior Euclidean 5-ball `B n` inside the open shell between `hi (idx n)` and `lo (idx n + 1)`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H1.Handle H1.Handle.H1F H2K B2S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem not_isCompact_univ_W (R : OriginalRealization U) :
    ¬ IsCompact (univ : Set (W U)) := by
  intro hK
  obtain ⟨e⟩ := R.cap_euclidean
  haveI : CompactSpace (W U) := isCompact_univ_iff.1 hK
  have hE : IsCompact (univ : Set Euclidean4) := by
    have hsurj : Surjective (fun x : W U => e (R.top_retraction x)) := fun y =>
      ⟨top (U : Set P) (e.symm y), by
        have h1 := congrArg (fun f : C(U, U) => f (e.symm y)) R.top_retracts
        simpa [ContinuousMap.comp_apply] using congrArg e h1⟩
    rw [← hsurj.range_eq]
    exact isCompact_range (e.continuous.comp R.top_retraction.continuous)
  obtain ⟨C, hC⟩ := hE.isBounded.subset_closedBall (0 : Euclidean4)
  let v : Euclidean4 := WithLp.toLp 2 (fun _ : Fin 4 => max C 0 + 1)
  have hv := hC (mem_univ v)
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  have h0 : |max C 0 + 1| ≤ ‖v‖ := by
    simpa [v] using PiLp.norm_apply_le v (0 : Fin 4)
  linarith [le_abs_self (max C 0 + 1), le_max_left C 0, le_max_right C 0]

private theorem exists_open_shell_point (R : OriginalRealization U) {a b : ℝ} {k : ℕ}
    (hab : a < b) (hb : b ≤ R.inputs.level k) (hlow : ∃ p0 : W U, R.function p0 < a) :
    ∃ p : W U, a < R.function p ∧ R.function p < b ∧ p ∉ cylinderBoundary U := by
  obtain ⟨p0, hp0⟩ := hlow
  have hq_ex : ∃ q : W U, R.inputs.level k < R.function q := by
    by_contra h; push Not at h
    apply not_isCompact_univ_W R
    have heq : (univ : Set (W U)) = R.exhaustion k := by
      ext x; simp only [mem_univ, true_iff, H1.mem_exhaustion]; exact h x
    rw [heq]; exact R.exhaustion.isCompact k
  obtain ⟨q, hq⟩ := hq_ex
  haveI : ContractibleSpace (W U) := R.contractible
  have hS_conn : IsPreconnected (R.function '' (univ : Set (W U))) :=
    isPreconnected_univ.image R.function (H1.function_continuous R).continuousOn
  have hmid : (a + b) / 2 ∈ R.function '' (univ : Set (W U)) :=
    hS_conn.ordConnected.out (mem_image_of_mem _ (mem_univ p0)) (mem_image_of_mem _ (mem_univ q))
      ⟨by linarith, by linarith⟩
  obtain ⟨x, _, hx_eq⟩ := hmid
  let G : Set (W U) := {y | a < R.function y ∧ R.function y < b}
  have hGo : IsOpen G :=
    (isOpen_lt continuous_const (H1.function_continuous R)).inter
      (isOpen_lt (H1.function_continuous R) continuous_const)
  have hxG : x ∈ G := ⟨by linarith, by linarith⟩
  obtain ⟨V, hV, hread⟩ := e1a_open_before_extChart (hGo.mem_nhds hxG)
  let z0 : ShellE := extChartAt nativeModel x x
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 V.isOpen z0 hV
  let dv : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => ε / 2)
  let z : ShellE := (z0.1, z0.2 + dv)
  have hzV : z ∈ (V : Set ShellE) := by
    apply hεV
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa [z] using hε, ?_⟩
    change dist (z0.2 + dv) z0.2 < ε
    rw [dist_eq_norm, add_sub_cancel_left]
    have hnorm : ‖dv‖ = ε / 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [dv, Real.norm_of_nonneg (half_pos hε).le, Real.sqrt_sq (half_pos hε).le]
    rw [hnorm]; linarith
  have hz0_ge : 0 ≤ z0.2 0 :=
    (mem_native_range z0).1 (extChartAt_target_subset_range x (mem_extChartAt_target x))
  have hz_pos : 0 < z.2 0 := by
    change 0 < z0.2 0 + ε / 2; linarith
  have hread_z := hread z ⟨hzV, (mem_native_range z).2 hz_pos.le⟩
  let p : W U := (extChartAt nativeModel x).symm z
  have hp_src : p ∈ (extChartAt nativeModel x).source :=
    (extChartAt nativeModel x).map_target hread_z.1
  have hp_off : p ∉ cylinderBoundary U := by
    rw [e1a_boundary_chart_normal x p hp_src, (extChartAt nativeModel x).right_inv hread_z.1]
    exact hz_pos.ne'
  exact ⟨p, hread_z.2.1, hread_z.2.2, hp_off⟩

private theorem bandProvenance_hi_strict {R : OriginalRealization U} {T : ℕ → Set (W U)}
    (P0 : H1.BandProvenance R T) : StrictMono P0.hi :=
  strictMono_nat_of_lt_succ fun n => (P0.hi_lt n).trans ((P0.lo_lt (n + 1)).trans (P0.lt_hi (n + 1)))

private theorem bandProvenance_lo_strict {R : OriginalRealization U} {T : ℕ → Set (W U)}
    (P0 : H1.BandProvenance R T) : StrictMono P0.lo :=
  strictMono_nat_of_lt_succ fun n => (P0.lo_lt n).trans ((P0.lt_hi n).trans (P0.hi_lt n))

/-- The bundled punched `AnchoredOutput` together with the family of punched 5-balls. -/
structure PunchedOutputData (O : AnchoredOutput seed) where
  output : AnchoredOutput seed
  ballAt : ℕ → ShellChartBall U
  tail_eq : ∀ n, 0 < n → ∃ A : Set (W U), IsClosed A ∧ (ballAt n).outerOpen ⊆ interior A ∧
    output.ends.raw.tail n = A \ (ballAt n).openBall
  ball_in_earlier : ∀ k n, k < n → (ballAt n).outerOpen ⊆ interior (output.ends.raw.tail k)

/-- Every `O : AnchoredOutput seed` admits a valid punched `AnchoredOutput seed` whose every
positive tail `n > 0` has an interior 5-ball `ballAt n` punched out. -/
def buildPunchedOutput (O : AnchoredOutput seed) : PunchedOutputData O := by
  let R : OriginalRealization U := anchoredOriginalRealization seed
  let T := O.ends.raw.tail
  let P0 := O.provenance
  let p0 : W U := bottom (U : Set P) R.cap_nonempty.choose
  let K0 : ℕ := R.exhaustion.find p0 + 1
  let idx : ℕ → ℕ := fun n => 3 * n + 2 * K0
  have hidx_pos : ∀ n, 0 < idx n := fun n => by dsimp only [idx, K0]; omega
  have hidx_par : ∀ n, idx n % 2 = n % 2 := fun n => by dsimp only [idx]; omega
  have hball_exists : ∀ n : ℕ, ∃ B : ShellChartBall U,
      B.outerOpen ⊆ H1.band R (P0.hi (idx n)) (P0.lo (idx n + 1)) := fun n => by
    have hlt : P0.hi (idx n) < P0.lo (idx n + 1) := P0.hi_lt (idx n)
    have hab : R.inputs.level (P0.hi (idx n)) < R.inputs.level (P0.lo (idx n + 1)) :=
      H1.level_strictMono R hlt
    have hlow : R.function p0 < R.inputs.level (P0.hi (idx n)) := by
      have h1 : R.function p0 ≤ R.inputs.level (R.exhaustion.find p0) :=
        (H1.mem_exhaustion R _ p0).1 (R.exhaustion.mem_find p0)
      have h2 : R.exhaustion.find p0 < P0.hi (idx n) := by
        have := P0.le_lo (idx n); have := P0.lo_lt (idx n); have := P0.lt_hi (idx n)
        dsimp only [idx, K0] at *; omega
      exact lt_of_le_of_lt h1 (H1.level_strictMono R h2)
    obtain ⟨p, hp1, hp2, hpB⟩ := exists_open_shell_point R hab le_rfl ⟨p0, hlow⟩
    have hGo : IsOpen (H1.band R (P0.hi (idx n)) (P0.lo (idx n + 1))) :=
      (isOpen_lt continuous_const (H1.function_continuous R)).inter
        (isOpen_lt (H1.function_continuous R) continuous_const)
    obtain ⟨B, _, hBsub⟩ := ShellChartBall.exists_in_open hGo ⟨hp1, hp2⟩ hpB
    exact ⟨B, hBsub⟩
  let B : ℕ → ShellChartBall U := fun n => (hball_exists n).choose
  have hB_band : ∀ n, (B n).outerOpen ⊆ H1.band R (P0.hi (idx n)) (P0.lo (idx n + 1)) :=
    fun n => (hball_exists n).choose_spec
  have hB_int : ∀ n, (B n).outerOpen ⊆ interior (T (idx n)) := fun n => by
    refine (hB_band n).trans ?_
    have ho : IsOpen {x : W U | R.inputs.level (P0.hi (idx n)) < R.function x} :=
      isOpen_lt continuous_const (H1.function_continuous R)
    exact Subset.trans (fun _ hx => hx.1)
      (interior_maximal (fun _ hx => P0.deep (hidx_pos n) (le_of_lt hx)) ho)
  let T' : ℕ → Set (W U) := fun n => if 0 < n then T (idx n) \ (B n).openBall else univ
  have hT'_closed : ∀ n, IsClosed (T' n) := fun n => by
    dsimp only [T']; split_ifs
    · exact (O.ends.raw.closed (idx n)).sdiff (B n).isOpen_openBall
    · exact isClosed_univ
  let P' : H1.BandProvenance R T' :=
    { src := fun n => P0.src (idx n)
      lo := fun n => P0.lo (idx n)
      hi := fun n => P0.hi (idx n + 1)
      lo_lt := fun n => P0.lo_lt (idx n)
      lt_hi := fun n => (P0.lt_hi (idx n)).trans ((P0.hi_lt (idx n)).trans
        ((P0.lo_lt (idx n + 1)).trans (P0.lt_hi (idx n + 1))))
      hi_lt := fun n => by
        have h1 := P0.hi_lt (idx n + 1)
        have h2 := bandProvenance_lo_strict P0 (show idx n + 2 < idx (n + 1) by dsimp only [idx]; omega)
        exact h1.trans h2
      outside := fun n hn => by
        have hEq : T' n = T (idx n) \ (B n).openBall := if_pos hn
        rw [hEq]
        have hsub1 : H1.band R (P0.lo (idx n)) (P0.hi (idx n)) ⊆
            H1.band R (P0.lo (idx n)) (P0.hi (idx n + 1)) := fun _ hx =>
          ⟨hx.1, hx.2.trans (H1.level_strictMono R (bandProvenance_hi_strict P0 (Nat.lt_succ_self _)))⟩
        have hsub2 : (B n).openBall ⊆ H1.band R (P0.lo (idx n)) (P0.hi (idx n + 1)) := by
          refine (((B n).openBall_subset_ball.trans (B n).ball_subset_midClosed).trans
            (B n).midClosed_subset_outerOpen).trans ((hB_band n).trans fun _ hx => ?_)
          exact ⟨(H1.level_strictMono R ((P0.lo_lt _).trans (P0.lt_hi _))).trans hx.1,
            hx.2.trans (H1.level_strictMono R ((P0.lo_lt _).trans (P0.lt_hi _)))⟩
        ext x; constructor
        · rintro ⟨⟨hxT, _⟩, hnb⟩
          have hx0 : x ∈ T (idx n) \ H1.band R (P0.lo (idx n)) (P0.hi (idx n)) :=
            ⟨hxT, fun h => hnb (hsub1 h)⟩
          rw [P0.outside (idx n) (hidx_pos n)] at hx0
          exact ⟨hx0.1, hnb⟩
        · rintro ⟨hxO, hnb⟩
          have hx0 : x ∈ H1.originalTail R (P0.src (idx n)) \ H1.band R (P0.lo (idx n)) (P0.hi (idx n)) :=
            ⟨hxO, fun h => hnb (hsub1 h)⟩
          rw [← P0.outside (idx n) (hidx_pos n)] at hx0
          exact ⟨⟨hx0.1, fun ho => hnb (hsub2 ho)⟩, hnb⟩ }
  let PT : H1.ProtectedTails R :=
    { tail := T'
      zero := by dsimp only [T']; rw [if_neg (lt_irrefl 0)]
      closed := hT'_closed
      provenance := P'
      neat := fun n hn => by
        rw [show T' n = T (idx n) \ (B n).openBall from if_pos hn]
        exact (B n).neatPuncture (O.neat (idx n) (hidx_pos n)) (hB_int n) }
  have hCum5 : PT.Cumulative 5 := fun n hn => by
    have hEq : PT.tail n = T (idx n) \ (B n).openBall := if_pos hn
    have hcl : IsClosed (T (idx n)) := O.ends.raw.closed (idx n)
    have h1 := (B n).inv1_sdiff_openBall hcl (hB_int n) (O.ends.raw.no_compact_components (idx n) (hidx_pos n))
    have h2 := (B n).inv2_sdiff_openBall (hB_int n)
      ⟨O.ends.raw.bottom_components (idx n) (hidx_pos n), O.ends.raw.top_components (idx n) (hidx_pos n)⟩
    have h3 := (B n).inv3_sdiff_openBall (hB_int n)
      ⟨O.ends.raw.bottom_relative_pi1 (idx n) (hidx_pos n), O.ends.raw.top_relative_pi1 (idx n) (hidx_pos n)⟩
    have h4raw : H1.Inv4 n (T (idx n)) := by
      unfold H1.Inv4; rw [← hidx_par n]
      exact O.ends.raw.alternating_h2 (idx n) (hidx_pos n)
    have h4 := (B n).inv4_sdiff_openBall hcl (hB_int n) h4raw
    have h5 := (B n).inv5_sdiff_openBall hcl (hB_int n) (O.ends.raw.frontier_pi1 (idx n) (hidx_pos n))
    rw [hEq]
    exact ⟨fun _ => h1, fun _ => h2, fun _ => h3, fun _ => h4, fun _ => h5⟩
  let out : AnchoredOutput seed := PT.toOutput hCum5 fun n hn =>
    Classical.choice (H1.neatPieceTarget_of_level (H1.neatLevelTarget_holds U) _ (PT.neat n hn))
  refine ⟨out, B, fun n hn => ⟨T (idx n), O.ends.raw.closed (idx n), hB_int n, if_pos hn⟩, ?_⟩
  intro k n hkn
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · change (B n).outerOpen ⊆ interior (T' 0)
    rw [show T' 0 = univ from if_neg (lt_irrefl 0), interior_univ]; exact subset_univ _
  · have hlt : P'.hi k < P0.hi (idx n) :=
      bandProvenance_hi_strict P0 (show idx k + 1 < idx n by dsimp only [idx]; omega)
    have ho : IsOpen {x : W U | R.inputs.level (P'.hi k) < R.function x} :=
      isOpen_lt continuous_const (H1.function_continuous R)
    exact (hB_band n).trans (Subset.trans (fun _ hx => (H1.level_strictMono R hlt).trans hx.1)
      (interior_maximal (fun _ hx => P'.deep hk (le_of_lt hx)) ho))

end Poincare4D.H2N
