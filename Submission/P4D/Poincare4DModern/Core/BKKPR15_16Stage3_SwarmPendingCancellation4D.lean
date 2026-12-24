import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3_SwarmStationaryStep4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3PendingObstacles4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3PendingGeometry4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3PendingProtectedStripAgreement4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3NonincidentDiscObstacle4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ActiveCurrentGenericity4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3PreFTripleClearance4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ActualMasterPaste4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3PendingGeometryModelFinish4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Full closure of Frontier #1 (`P1ACassonSequentialPendingHyp`):
wires fixed guide protection, pending rebase, active reciprocal clearance,
pre-F triple clearance, finite stationary F clearing, actual post-F local
Whitney move and sphere paste, and pending-geometry preservation into
`Stage3SelectedMixedWhitneyFamily.PendingLabelCancellationRule`.

All heavy geometric lemmas are parameterized over abstract `ControlRadius`
variables so the kernel never unfolds concrete `chainControlRadius` infima. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section MasterGeometryUpdate
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ δ' δW : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ} {D : Stage3MixedWhitneyArcs S}
  (T : Stage3SelectedMixedWhitneyFamily D δW)
  {N : D.κ → Set M} {V V_F V' : Stage2BalancedDETData P δ'} {L L' : Set D.κ}
  (R : Stage3PendingGeometry T N V L) (hLL : L' ⊆ L)
  {Dcur : Stage3MixedWhitneyArcs V_F} {kcur : Dcur.κ} {O C₀ : Set M}
  (A : Stage3ActualMasterLocalOutput Dcur kcur
    (fun l : L' => (T.framed l.1).wCore) O C₀)

include R hLL

/-- Feed the exact existing local-master record and paste output into
all three pending geometry clauses needed by `Stage3PendingGeometry.of_supported_edits`. -/
theorem swarm_pending_geometry_local_of_actual_master
    (Gm : CInfFramedSphere M K)
    (hPaste : ∀ p ∈ stage3MoveRect A.t A.s,
      Gm.core (Dcur.sphereStripParam kcur p) = stage3MovedCore A.moved p)
    (hOut : ∀ u ∉ Dcur.sphereStripParam kcur '' stage3MoveRect A.t A.s,
      Gm.core u = (V_F.G₁ (Dcur.pair kcur).sphere).core u)
    (hGerm : ∀ u ∉ Dcur.sphereStripParam kcur '' stage3MoveRect A.t A.s,
      sphereLocalCoreMap4D Gm u =ᶠ[𝓝 (sphereLocalCoord4D u)]
        sphereLocalCoreMap4D (V_F.G₁ (Dcur.pair kcur).sphere) u)
    (hAfterF : ∀ i, V'.F₁ i = V_F.F₁ i)
    (hAfterG : V'.G₁ = V_F.replaceSphereFamily (Dcur.pair kcur).sphere Gm)
    (hClearG : ∀ i, V_F.G₁ i = V.G₁ i)
    {UF : Set M} (hF : ∀ i, CoreEditSupported (V.F₁ i).core (V'.F₁ i).core UF)
    (hFforeign : ∀ k ∈ L', Disjoint UF ((T.framed k).wCore '' parabLens2D)) :
    (∀ k ∈ L', ∀ p ∈ parabLensInt2D, ∀ i (u : SphereS2),
      IsManifoldTransverseAt 4 (T.framed k).wCore
        (sphereLocalCoreMap4D (V'.G₁ i) u) p (sphereLocalCoord4D u)) ∧
    (∀ k ∈ L', ∀ p ∈ parabLensInt2D, ∀ a b : SheetDom ι, a ≠ b →
      sheetCore V'.F₁ V'.G₁ a = sheetCore V'.F₁ V'.G₁ b →
      (T.framed k).wCore p ≠ sheetCore V'.F₁ V'.G₁ a) ∧
    (∀ k ∈ L', ∀ l ∈ L', k ≠ l →
      ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      (T.framed k).wCore p = (T.framed l).wCore q →
      ∀ a : SheetDom ι, (T.framed k).wCore p ≠ sheetCore V'.F₁ V'.G₁ a) := by
  let j₀ := (Dcur.pair kcur).sphere
  let ψ := Dcur.sphereStripParam kcur
  let PG := stage3MoveRect A.t A.s
  let f := stage3MovedCore A.moved
  have hself : V'.G₁ j₀ = Gm := by rw [hAfterG]; exact V_F.replaceSphereFamily_self j₀ Gm
  have hψ : Function.Injective ψ :=
    p1aSphereStripSource_injective (Dcur.sphereNorth kcur) (Dcur.sphereStripHomeomorph kcur).injective
  have hEq (p : Euc 2) (hp : p ∈ PG) : f p = (V'.G₁ j₀).core (ψ p) := by
    rw [hself]; exact (hPaste p hp).symm
  have hStatEq (i : ι) (u : SphereS2) (ho : ¬(i = j₀ ∧ u ∈ ψ '' PG)) :
      (V'.G₁ i).core u = (V.G₁ i).core u := by
    by_cases hi : i = j₀
    · subst i; rw [hself, ← hClearG]; exact hOut u (fun h => ho ⟨rfl, h⟩)
    · rw [hAfterG, V_F.replaceSphereFamily_ne j₀ Gm i hi, hClearG]
  have hStatGerm (i : ι) (u : SphereS2) (ho : ¬(i = j₀ ∧ u ∈ ψ '' PG)) :
      sphereLocalCoreMap4D (V'.G₁ i) u =ᶠ[𝓝 (sphereLocalCoord4D u)]
        sphereLocalCoreMap4D (V.G₁ i) u := by
    by_cases hi : i = j₀
    · subst i; rw [hself, ← hClearG]; exact hGerm u (fun h => ho ⟨rfl, h⟩)
    · rw [hAfterG, V_F.replaceSphereFamily_ne j₀ Gm i hi, hClearG]
  refine stage3_pending_geometry_local_of_model T R hLL j₀ ψ PG f hψ hEq hStatEq hStatGerm hF hFforeign
    ?_ ?_ ?_ ?_ ?_
  · intro p hp k hk q hq
    rw [hself]
    intro he
    have hLocal : sphereLocalCoreMap4D Gm (ψ p) (sphereLocalCoord4D (ψ p)) = Gm.core (ψ p) := by
      unfold sphereLocalCoreMap4D
      rw [sphereLocalParam4D_sphereLocalCoord4D]
      exact Gm.extMap_eq _ ⟨0, mem_closedBall_self zero_le_one⟩
    have hHit : f p = (T.framed k).wCore q := (hPaste p hp).symm.trans (hLocal.symm.trans he.symm)
    exact A.foreign_hit_transverse_after_paste Gm (fun p hp => (hPaste p hp).symm)
      (i := ⟨k, hk⟩) hp hq hHit he
  · intro p hp i x
    rw [hAfterF]
    exact A.noF p hp i x
  · intro p hp k hk q hq he i u hstat
    rw [← hClearG]
    exact (A.foreign_hit_no_triples (i := ⟨k, hk⟩) hp hq he).2.1 i u hstat
  · intro p p' hp hp' hne he k hk q hq h
    exact (A.foreign_hit_no_triples (i := ⟨k, hk⟩) hp hq h).1 p' hp' hne.symm he
  · intro p hp k hk l hl q hq v hv he he'
    by_contra hnot
    have hpq : ((⟨k, hk⟩ : L'), q) ≠ ((⟨l, hl⟩ : L'), v) := by
      intro h
      exact hnot ⟨congrArg Subtype.val (congrArg Prod.fst h), congrArg Prod.snd h⟩
    exact (A.foreign_hit_no_triples (i := ⟨k, hk⟩) hp hq he).2.2 ⟨l, hl⟩ v hv hpq he'

end MasterGeometryUpdate

section AbstractPendingMove
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ δW δ' : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  {D : Stage3MixedWhitneyArcs S}
  (T : Stage3SelectedMixedWhitneyFamily D δW)

/-- Steps A–C packaged cleanly over abstract radii: protected rebase, active
reciprocal clearance, pre-F triple clearance, foreign-hit finiteness, and
initial `SwarmClearingReady`. -/
theorem swarm_pending_preF_prepare
    (hWhole : T.actualWholeGenericity)
    (hFinite : ∀ k, {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
      (T.framed k).wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}.Finite)
    (hWW : ∀ k l, k ≠ l → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      IsManifoldTransverseAt 4 (T.framed k).wCore (T.framed l).wCore p q)
    (hTriple : ∀ k l j, k ≠ l → k ≠ j → l ≠ j →
      ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, ∀ u ∈ parabLens2D,
      (T.framed k).wCore p = (T.framed l).wCore q →
      (T.framed k).wCore p ≠ (T.framed j).wCore u)
    (N : D.κ → Set M)
    (hNc : ∀ k, IsCompact (N k))
    (hNint : ∀ k, D.image k ⊆ interior (N k))
    (hNlf : LocallyFinite N)
    (hNdisj : ∀ k l, k ≠ l → Disjoint ((T.framed k).wCore '' parabLens2D) (N l))
    (dm gm : D.κ → ℝ)
    (hdm : ∀ k, 0 < dm k ∧ dm k ≤ D.discMargin k)
    (hgm : ∀ k, 0 < gm k ∧ gm k ≤ D.sphereMargin k)
    (hFmargin : ∀ k (u : Euc 2), |u 0| ≤ 1/4 + dm k → |u 1 - D.discY k| ≤ dm k →
      discCoreMap4D (S.F₁ (D.pair k).disc) (D.discMap k u) ∈ interior (N k))
    (hGmargin : ∀ k (u : Euc 2), |u 0| ≤ 1/4 + gm k → |u 1 - D.sphereY k| ≤ gm k →
      (S.G₁ (D.pair k).sphere).core (D.rawSphereParam k u) ∈ interior (N k))
    (V : Stage2BalancedDETData P δ') (L : Set D.κ) (k : D.κ)
    (R : Stage3PendingGeometry T N V L) (hk : k ∈ L)
    (hExact : ∀ i j, V.excessMixed i j = D.pendingMixed L i j) :
    let E := stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier
    let L' : Set D.κ := L \ {k}
    let I_inc : Set ι := {i : ι | T.carrier k ⊆ E i}
    let β : L' → Euc 2 → M := fun l => (T.framed l.1).wCore
    let O_guide : Set M := stage3PendingForeignGuideObstacle N L k
    let B_ext : Set M := (O_guide ∪ stage3NonincidentDiscObstacle V I_inc) ∪
      ⋃ l : L', β l '' parabLens2D
    ∃ (ρ₂ d_W : ℝ) (Φ₂ : Euc4 → M)
      (W₂ : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ₂ Φ₂)
      (Z_for : Set (Euc 2)),
      0 < ρ₂ ∧ ρ₂ < 1 / 4 ∧ 0 < d_W ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Φ₂ (Metric.thickening ρ₂ parabLensBdry4D) ∧
      Set.InjOn Φ₂ (Metric.thickening ρ₂ parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ₂ parabLensBdry4D, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (Φ₂ z) ∘ Φ₂) z)) ∧
      W₂.compactCarrier ⊆ T.carrier k ∧
      Disjoint (W₂.wCore '' parabLens2D) O_guide ∧
      (∀ q : Euc 2, |q 0| ≤ 1 + d_W / 8 → |q 1| ≤ d_W / 8 →
        Φ₂ (parabSheetF q) = D.clearDiscCore k (T.flip k) q) ∧
      (∀ q : Euc 2, |q 1| ≤ 1 + d_W / 8 → |q 0| ≤ d_W / 8 →
        Φ₂ (parabSheetG q) = D.sphereStripCore k q) ∧
      IsClosed B_ext ∧ Z_for.Finite ∧
      (∀ q ∈ parabLens2D, q 1 < 1 - q 0 ^ 2 → W₂.wCore q ∈ B_ext → q ∈ Z_for) ∧
      SwarmClearingReady D L W₂ E I_inc Z_for V V ∧
      LocallyFinite (fun l : L' => β l '' parabLens2D) ∧
      (∀ p ∈ parabLens2D, ∀ l : L', ∀ q ∈ parabLens2D,
        IsManifoldTransverseAt 4 W₂.wCore (β l) p q) ∧
      (∀ p ∈ parabLens2D, ∀ l : L', ∀ q ∈ parabLens2D,
        W₂.wCore p = β l q → p ∈ parabLensInt2D ∧ q ∈ parabLensInt2D) ∧
      (∀ p ∈ parabLens2D, ∀ l : L', ∀ q, ∀ j : L', ∀ v,
        q ∈ parabLens2D → v ∈ parabLens2D →
        W₂.wCore p = β l q → W₂.wCore p = β j v → l = j ∧ q = v) ∧
      (∀ p ∈ parabLens2D, ∀ l : L', ∀ q ∈ parabLens2D,
        W₂.wCore p = β l q → W₂.wCore p ∉ stage3CoreUnion V) := by
  classical
  let E := stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier
  let L' : Set D.κ := L \ {k}
  let I_inc : Set ι := {i : ι | T.carrier k ⊆ E i}
  let β : L' → Euc 2 → M := fun l => (T.framed l.1).wCore
  let D_V : Stage3MixedWhitneyArcs V :=
    D.rebasePendingOfProtected V L N dm gm hdm hgm hNint hFmargin hGmargin R.guide R.diag hExact
  have hDV_arcs :=
    D.rebasePendingOfProtected_arcs_eq V L N dm gm hdm hgm hNint hFmargin hGmargin R.guide R.diag hExact
  have hDV_strips :=
    D.rebasePendingOfProtected_stripCore_eq V L N dm gm hdm hgm hNint hFmargin hGmargin R.guide R.diag hExact
  let k_V : D_V.κ := ⟨k, hk⟩
  let O_guide : Set M := stage3PendingForeignGuideObstacle N L k
  have hOguide_cl : IsClosed O_guide := stage3PendingForeignGuideObstacle_closed hNc hNlf L k
  have hOguide_disj : Disjoint (T.coreCarrier k) O_guide :=
    T.active_core_avoids_pending_obstacle hNdisj L k
  let O_noninc : Set M := stage3NonincidentDiscObstacle V I_inc
  have hOnoninc_cl : IsClosed O_noninc := stage3NonincidentDiscObstacle_closed V I_inc
  have hOnoninc_disj : Disjoint (T.coreCarrier k) O_noninc := by
    have hEqC : T.coreCarrier k = (T.framed k).wCore '' parabLens2D := by
      ext z; exact T.mem_coreCarrier_iff k z
    rw [hEqC]
    exact stage3NonincidentDiscObstacle_disjoint V
      (fun p hp i x he => R.F_hit_has_original_incidence T hk hp i x he.symm)
  let Q_clear : Set M := O_guide ∪ O_noninc
  have hQclear_cl : IsClosed Q_clear := hOguide_cl.union hOnoninc_cl
  have hQclear_disj : Disjoint (T.coreCarrier k) Q_clear :=
    Disjoint.union_right hOguide_disj hOnoninc_disj
  obtain ⟨_, φ, W₁, _, _, _, _, hW1core, hW1sub, hW1avoid, hW1inj, hW1F, hW1G,
    hW1agree, hW1germ, hW1trF, hW1noSelfL, hW1noSelfK, hW1noTripleW, hW1noTripleS⟩ :=
    T.exists_pending_active_whitney_clearance V L k hk hWW
      (fun l hl hkl => R.no_foreign_sheet_hit k hk l hl hkl)
      hTriple hQclear_cl hQclear_disj (R.collar_boundary_in_current_union T hk hNint)
  have hW1_cpt_sub_carrier : W₁.compactCarrier ⊆ T.carrier k :=
    W₁.compactCarrier_sub.trans hW1sub
  obtain ⟨hW1_trD, hW1_trG, hW1_noDp, hW1_arc, hW1_fin, _⟩ :=
    R.active_current_genericity_of_hit_agreement T hk W₁.wCore hW1agree hW1germ hNint hFinite
      (hWhole.2.2.2 k)
  have hβ_cont : ∀ l : L', ContinuousOn (β l) parabLens2D := fun l => by
    obtain ⟨U, _, hLU, hsm⟩ := (T.framed l.1).exists_open_smooth_core
    exact hsm.continuousOn.mono hLU
  have hβ_LF : LocallyFinite (fun l : L' => β l '' parabLens2D) := by
    have hEq : (fun l : L' => β l '' parabLens2D) = fun l : L' => T.coreCarrier l.1 := by
      funext l; ext z; exact (T.mem_coreCarrier_iff l.1 z).symm
    rw [hEq]
    exact T.coreCarrier_locallyFinite.comp_injective Subtype.val_injective
  have hW1_Φsm : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (φ ∘ T.collar k)
      (Metric.thickening (T.radius k) parabLensBdry4D) :=
    φ.contMDiff_fwd.comp_contMDiffOn (T.collar_smooth k)
  let d₁ : ℝ := min (min (T.radius k) W₁.r_top) (D_V.stripRadius k_V)
  have hd₁ : 0 < d₁ := lt_min (lt_min (T.radius_pos k) W₁.hrtop_pos) (D_V.stripRadius_pos k_V)
  have hW1_hF : ∀ q : Euc 2, |q 0| ≤ 1 + d₁ / 8 → |q 1| ≤ d₁ / 8 →
      (φ ∘ T.collar k) (parabSheetF q) = D_V.clearDiscCore k_V (T.flip k) q := by
    intro q h0 h1
    have hd1_r : d₁ ≤ T.radius k := (min_le_left _ _).trans (min_le_left _ _)
    have hd1_t : d₁ ≤ W₁.r_top := (min_le_left _ _).trans (min_le_right _ _)
    have hd1_s : d₁ ≤ D_V.stripRadius k_V := min_le_right _ _
    have hq_eq : (WithLp.toLp 2 ![q 0, q 1] : Euc 2) = q := by ext j; fin_cases j <;> rfl
    have h1' := hW1F (q 0) (q 1) (by linarith) (by linarith)
    rw [hq_eq] at h1'
    have h2' := T.disc_eq k (q 0) (q 1) (by linarith [T.radius_pos k]) (by linarith [T.radius_pos k])
    rw [hq_eq] at h2'
    have hz : (WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0] : Euc4) = euc2ProdToEuc4 (q, 0) := by
      ext j; fin_cases j <;> rfl
    have h3' := hDV_strips.1 k_V (T.flip k) q (by linarith [D_V.stripRadius_pos k_V])
      (by linarith [D_V.stripRadius_pos k_V])
    unfold Stage3MixedWhitneyArcs.clearDiscCore
    rw [h1', h2', hz]
    exact h3'.symm
  have hW1_hG : ∀ q : Euc 2, |q 1| ≤ 1 + d₁ / 8 → |q 0| ≤ d₁ / 8 →
      (φ ∘ T.collar k) (parabSheetG q) = D_V.sphereStripCore k_V q := by
    intro q h1 h0
    have hd1_r : d₁ ≤ T.radius k := (min_le_left _ _).trans (min_le_left _ _)
    have hd1_t : d₁ ≤ W₁.r_top := (min_le_left _ _).trans (min_le_right _ _)
    have hd1_s : d₁ ≤ D_V.stripRadius k_V := min_le_right _ _
    have hq_eq : (WithLp.toLp 2 ![q 0, q 1] : Euc 2) = q := by ext j; fin_cases j <;> rfl
    have h1' := hW1G (q 0) (q 1) (by linarith) (by linarith)
    rw [hq_eq] at h1'
    have h2' := T.sphere_eq k (q 0) (q 1) (by linarith [T.radius_pos k]) (by linarith [T.radius_pos k])
    rw [hq_eq] at h2'
    have h3' := hDV_strips.2 k_V q (by linarith [D_V.stripRadius_pos k_V])
      (by linarith [D_V.stripRadius_pos k_V])
    exact h1'.trans (h2'.trans h3'.symm)
  have hW1_noSelfFor : ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, p ≠ q →
      W₁.wCore p = W₁.wCore q → ∀ l : L', ∀ y ∈ parabLens2D, W₁.wCore p ≠ β l y := by
    intro p hp q hq hne he l y hy hβeq
    have hkl : k ≠ l.1 := fun e => l.2.2 (Set.mem_singleton_iff.mpr e.symm)
    have hpq_old : (T.framed k).wCore p = (T.framed k).wCore q := by
      rw [hW1core] at he; exact φ.injective he
    have hSelfMem : (T.framed k).wCore p ∈ T.selfDPImage k :=
      ⟨(p, q), ⟨hp, hq, hne, hpq_old⟩, rfl⟩
    have hIn : (T.framed l.1).wCore y ∈ φ '' T.selfDPImage k :=
      ⟨(T.framed k).wCore p, hSelfMem, by
        change φ ((T.framed k).wCore p) = β l y
        rw [← hβeq, hW1core]; rfl⟩
    exact hW1noSelfK l.1 l.2.1 hkl y hy hIn
  have hW1_guardCore : Disjoint (W₁.wCore '' parabLens2D) Q_clear := by
    apply hW1avoid.mono_left
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
      Metric.self_subset_thickening W₁.hrW_pos _ ⟨rfl, rfl, hp⟩, rfl⟩
  obtain ⟨ρ₂, d₂, Φ₂, W₂, hρ₂, hρ₂1, hd₂, _, hΦ₂sm, hΦ₂inj, hΦ₂bij,
    hW2sub_W1, hW2avoid_Q, hW2_hF_DV, hW2_hG_DV, _, _,
    hW2_trD, hW2_trG, hW2_noDp, hW2_fin, hW2_self, hW2_arc_DV,
    hW2_forIff, hW2_forGerm, hW2_trFor, _⟩ :=
    exists_stage3_preF_triple_clearance D_V k_V β (T.flip k) W₁ (T.radius_pos k)
      hW1_Φsm hW1inj hd₁ hW1_hF hW1_hG hW1_trD hW1_trG hW1_noDp
      (fun p hp l t => by rw [hDV_arcs.1 l, hDV_arcs.2.1 l]; exact hW1_arc p hp l.1 l.2 t)
      hW1_fin hβ_cont hβ_LF
      (fun p hp l y hy => hW1trF l.1 l.2.1 (fun e => l.2.2 (Set.mem_singleton_iff.mpr e.symm)) p hp y hy)
      hW1_noSelfFor hQclear_cl hW1_guardCore
  have hW2_cpt_sub_carrier : W₂.compactCarrier ⊆ T.carrier k :=
    (W₂.compactCarrier_sub.trans hW2sub_W1).trans hW1_cpt_sub_carrier
  have hW2_core_disj_Q : Disjoint (W₂.wCore '' parabLens2D) Q_clear := by
    apply hW2avoid_Q.mono_left
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
      Metric.self_subset_thickening W₂.hrW_pos _ ⟨rfl, rfl, hp⟩, rfl⟩
  let ForeignW : Set M := ⋃ l : L', β l '' parabLens2D
  have hForeignW_cl : IsClosed ForeignW :=
    hβ_LF.isClosed_iUnion (fun l => (isCompact_parabLens2D.image_of_continuousOn (hβ_cont l)).isClosed)
  let Z_for : Set (Euc 2) := {q | q ∈ parabLens2D ∧ W₂.wCore q ∈ ForeignW}
  have hZfor_fin : Z_for.Finite := by
    let J : Set L' := {l | (T.coreCarrier l.1 ∩ T.carrier k).Nonempty}
    have hJ_fin : J.Finite :=
      ((T.coreCarrier_locallyFinite.comp_injective (Subtype.val_injective (p := fun x => x ∈ L'))).finite_nonempty_inter_compact
        (T.carrier_compact k)).subset (fun l hl => hl)
    have hH_fin (l : L') : {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
        W₂.wCore pq.1 = β l pq.2}.Finite := by
      obtain ⟨U, hU, hLU, hsm⟩ := W₂.exists_open_smooth_core
      obtain ⟨U', hU', hLU', hsm'⟩ := (T.framed l.1).exists_open_smooth_core
      exact finite_manifold_transverse_intersections (by norm_num : 2 + 2 = 4)
        isCompact_parabLens2D hU hLU hsm isCompact_parabLens2D hU' hLU' hsm'
        (fun p hp y hy => hW2_trFor p hp l y hy)
    refine (hJ_fin.biUnion (fun l _ => (hH_fin l).image Prod.fst)).subset ?_
    rintro q ⟨hq, hmem⟩
    obtain ⟨l, y, hy, he⟩ := Set.mem_iUnion.mp hmem
    have hW2q_carr : W₂.wCore q ∈ T.carrier k :=
      hW2_cpt_sub_carrier (W₂.image_lens_subset_compactCarrier ⟨WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0], ⟨rfl, rfl, hq⟩, rfl⟩)
    have hlJ : l ∈ J := ⟨W₂.wCore q, he ▸ T.wCore_mem_coreCarrier l.1 y hy, hW2q_carr⟩
    exact Set.mem_iUnion₂.mpr ⟨l, hlJ, ⟨(q, y), ⟨hq, hy, he.symm⟩, rfl⟩⟩
  let d_W : ℝ := min d₂ (D_V.stripRadius k_V)
  have hdW : 0 < d_W := lt_min hd₂ (D_V.stripRadius_pos k_V)
  have hF0 : ∀ q : Euc 2, |q 0| ≤ 1 + d_W / 8 → |q 1| ≤ d_W / 8 →
      Φ₂ (parabSheetF q) = D.clearDiscCore k (T.flip k) q := by
    intro q h0 h1
    have h1' := hW2_hF_DV q (by linarith [min_le_left d₂ (D_V.stripRadius k_V)])
      (by linarith [min_le_left d₂ (D_V.stripRadius k_V)])
    have hz : (WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0] : Euc4) = euc2ProdToEuc4 (q, 0) := by
      ext j; fin_cases j <;> rfl
    have h2' := hDV_strips.1 k_V (T.flip k) q
      (by linarith [min_le_right d₂ (D_V.stripRadius k_V), D_V.stripRadius_pos k_V])
      (by linarith [min_le_right d₂ (D_V.stripRadius k_V), D_V.stripRadius_pos k_V])
    unfold Stage3MixedWhitneyArcs.clearDiscCore at h1' ⊢
    rw [hz] at h1' ⊢
    exact h1'.trans h2'
  have hG0 : ∀ q : Euc 2, |q 1| ≤ 1 + d_W / 8 → |q 0| ≤ d_W / 8 →
      Φ₂ (parabSheetG q) = D.sphereStripCore k q := by
    intro q h1 h0
    have h1' := hW2_hG_DV q (by linarith [min_le_left d₂ (D_V.stripRadius k_V)])
      (by linarith [min_le_left d₂ (D_V.stripRadius k_V)])
    have h2' := hDV_strips.2 k_V q
      (by linarith [min_le_right d₂ (D_V.stripRadius k_V), D_V.stripRadius_pos k_V])
      (by linarith [min_le_right d₂ (D_V.stripRadius k_V), D_V.stripRadius_pos k_V])
    exact h1'.trans h2'
  have hInit_clear : SwarmClearingReady D L W₂ E I_inc Z_for V V := by
    refine {
      carrier := R.carrier
      G_eq := fun _ => rfl
      F_fix_out := fun _ _ => rfl
      diag := R.diag
      exact_mixed := hExact
      mixed_sign := fun l hl s => (D_V.pair ⟨l, hl⟩).signed s
      axis_disc_clean := fun l hl t => by
        have h0 : |Stage3MixedWhitneyArcs.stripLine (D.discY l) t 0| ≤ 1 / 4 + dm l := by
          have hs : -(1 / 4 : ℝ) + (t : ℝ) / 2 ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4) :=
            ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
          have habs : |-(1 / 4 : ℝ) + (t : ℝ) / 2| ≤ 1 / 4 := abs_le.mpr hs
          change |-(1 / 4 : ℝ) + (t : ℝ) / 2| ≤ _
          linarith [(hdm l).1]
        have h1 : |Stage3MixedWhitneyArcs.stripLine (D.discY l) t 1 - D.discY l| ≤ dm l := by
          change |D.discY l - D.discY l| ≤ _
          rw [sub_self, abs_zero]
          exact (hdm l).1.le
        exact (D_V.discRect ⟨l, hl⟩ (Stage3MixedWhitneyArcs.stripLine (D.discY l) t) h0 h1).2
      axis_sphere_clean := fun l hl t => by
        have h0 : |Stage3MixedWhitneyArcs.stripLine (D.sphereY l) t 0| ≤ 1 / 4 + gm l := by
          have hs : -(1 / 4 : ℝ) + (t : ℝ) / 2 ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4) :=
            ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
          have habs : |-(1 / 4 : ℝ) + (t : ℝ) / 2| ≤ 1 / 4 := abs_le.mpr hs
          change |-(1 / 4 : ℝ) + (t : ℝ) / 2| ≤ _
          linarith [(hgm l).1]
        have h1 : |Stage3MixedWhitneyArcs.stripLine (D.sphereY l) t 1 - D.sphereY l| ≤ gm l := by
          change |D.sphereY l - D.sphereY l| ≤ _
          rw [sub_self, abs_zero]
          exact (hgm l).1.le
        exact D_V.sphereRect ⟨l, hl⟩ (Stage3MixedWhitneyArcs.stripLine (D.sphereY l) t) h0 h1
      axis_disc_germ := fun l hl t => by
        have hxN : (S.F₁ (D.pair l).disc).core (D.α l t) ∈ interior (N l) :=
          hNint l (Or.inl ⟨t, rfl⟩)
        have hEv := stage3_discCoreMap_eventuallyEq_of_protected
          (S.F₁ (D.pair l).disc) (V.F₁ (D.pair l).disc)
          (fun y hy => (R.guide l hl).1 _ y (Or.inl hy)) (D.α l t) (D.α_open l t) hxN
        exact hEv.comp_tendsto (D.discMap l).continuous.continuousAt
      axis_sphere_germ := fun l hl t => by
        have huN : (S.G₁ (D.pair l).sphere).core (D.β l t) ∈ interior (N l) :=
          hNint l (Or.inr ⟨t, rfl⟩)
        have hcont : Continuous (fun u => (S.G₁ (D.pair l).sphere).core (D.rawSphereParam l u)) :=
          (S.G₁ (D.pair l).sphere).core.continuous.comp (D.rawSphereParam_continuous l)
        filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds huN)] with u hu
        exact (R.guide l hl).2 _ (D.rawSphereParam l u) (Or.inl (interior_subset hu))
      F_transv := hW2_trD
      G_transv := hW2_trG
      no_sheet_double := hW2_noDp
      no_self_dp_at_hit := hW2_self
      finite_hits := hW2_fin
      avoids_arcs := fun q hq l hl t => by
        have h := hW2_arc_DV q hq ⟨l, hl⟩ t
        rw [hDV_arcs.1 ⟨l, hl⟩, hDV_arcs.2.1 ⟨l, hl⟩] at h
        exact h
      hit_not_ZB := fun q hq j y he hZ => by
        obtain ⟨l, u, hu, hfor⟩ := Set.mem_iUnion.mp hZ.2
        have hqL := parabLensInt2D_subset_parabLens2D hq
        have hkl : k ≠ l.1 := fun e => l.2.2 (Set.mem_singleton_iff.mpr e.symm)
        have hW1_for := (hW2_forIff q hqL l u hu).mp hfor.symm
        have hEq12 : W₂.wCore q = W₁.wCore q := (hW2_forGerm q hqL l u hu hfor.symm).eq_of_nhds
        exact hW1noTripleS l.1 l.2.1 hkl q hqL u hu hW1_for (Sum.inl (j, y)) (hEq12.symm.trans he)
      hit_in_Iinc := fun q hq j y he => by
        apply stage3NonincidentDiscObstacle_captures V y
        intro hmem
        exact Set.disjoint_left.mp hW2_core_disj_Q ⟨q, parabLensInt2D_subset_parabLens2D hq, rfl⟩
          (Or.inr (he ▸ hmem)) }
  refine ⟨ρ₂, d_W, Φ₂, W₂, Z_for, hρ₂, hρ₂1, hdW, hΦ₂sm, hΦ₂inj, hΦ₂bij,
    hW2_cpt_sub_carrier, hW2_core_disj_Q.mono_right Set.subset_union_left,
    hF0, hG0, hQclear_cl.union hForeignW_cl, hZfor_fin, ?_, hInit_clear, hβ_LF,
    hW2_trFor, ?_, ?_, ?_⟩
  · intro q hq _ hmem
    rcases hmem with hQ | hFor
    · exact (Set.disjoint_left.mp hW2_core_disj_Q ⟨q, hq, rfl⟩ hQ).elim
    · exact ⟨hq, hFor⟩
  · intro p hp l q hq he
    have hkl : k ≠ l.1 := fun e => l.2.2 (Set.mem_singleton_iff.mpr e.symm)
    have hW1_for := (hW2_forIff p hp l q hq).mp he
    constructor
    · by_contra hnot
      have hBdy1 : W₁.wCore p ∈ D.image k := by
        have h := swarm_wCore_boundary_in_guide D_V k_V (T.flip k) W₁ hd₁ hW1_hF hW1_hG ⟨p, ⟨hp, hnot⟩, rfl⟩
        rwa [hDV_arcs.2.2 k_V] at h
      have hInV : W₁.wCore p ∈ stage3CoreUnion V := by
        rcases hBdy1 with ⟨t, ht⟩ | ⟨t, ht⟩
        · have hVeq := (R.guide k hk).1 _ (D.α k t) (Or.inl (interior_subset (hNint k (Or.inl ⟨t, rfl⟩))))
          exact Set.mem_iUnion.mpr ⟨(D.pair k).disc, Or.inl ⟨D.α k t, hVeq.trans ht⟩⟩
        · have hVeq := (R.guide k hk).2 _ (D.β k t) (Or.inl (interior_subset (hNint k (Or.inr ⟨t, rfl⟩))))
          exact Set.mem_iUnion.mpr ⟨(D.pair k).sphere, Or.inr ⟨D.β k t, hVeq.trans ht⟩⟩
      obtain ⟨idx, hi⟩ := Set.mem_iUnion.mp hInV
      rcases hi with ⟨x, hx⟩ | ⟨u, hu⟩
      · exact hW1noTripleS l.1 l.2.1 hkl p hp q hq hW1_for (Sum.inl (idx, x)) hx.symm
      · exact hW1noTripleS l.1 l.2.1 hkl p hp q hq hW1_for (Sum.inr (idx, u)) hu.symm
    · by_contra hnot
      have hBdyL : β l q ∈ D.image l.1 := T.boundary_core_in_guide l.1 q hq hnot
      have hInN : β l q ∈ O_guide :=
        stage3PendingForeignGuideObstacle_contains N L l.2 (interior_subset (hNint l.1 hBdyL))
      exact Set.disjoint_left.mp hW2_core_disj_Q ⟨p, hp, rfl⟩ (Or.inl (he ▸ hInN))
  · intro p hp l q j v hq hv he1 he2
    have hW1_1 := (hW2_forIff p hp l q hq).mp he1
    have hW1_2 := (hW2_forIff p hp j v hv).mp he2
    have hkl : k ≠ l.1 := fun e => l.2.2 (Set.mem_singleton_iff.mpr e.symm)
    have hkj : k ≠ j.1 := fun e => j.2.2 (Set.mem_singleton_iff.mpr e.symm)
    have hlj : l = j := by
      by_contra hne
      have hne' : l.1 ≠ j.1 := fun e => hne (Subtype.ext e)
      exact hW1noTripleW l.1 l.2.1 j.1 j.2.1 hkl hkj hne' p hp q hq v hv hW1_1 hW1_2
    subst hlj
    refine ⟨rfl, ?_⟩
    by_contra hqv
    exact hW1noSelfL l.1 l.2.1 hkl p hp ⟨(q, v), ⟨hq, hv, hqv, hW1_1.symm.trans hW1_2⟩, hW1_1.symm⟩
  · intro p hp l q hq he hmem
    have hkl : k ≠ l.1 := fun e => l.2.2 (Set.mem_singleton_iff.mpr e.symm)
    have hW1_for := (hW2_forIff p hp l q hq).mp he
    have hEq12 : W₂.wCore p = W₁.wCore p := (hW2_forGerm p hp l q hq he).eq_of_nhds
    obtain ⟨idx, hi⟩ := Set.mem_iUnion.mp hmem
    rcases hi with ⟨x, hx⟩ | ⟨u, hu⟩
    · exact hW1noTripleS l.1 l.2.1 hkl p hp q hq hW1_for (Sum.inl (idx, x)) (hEq12.symm.trans hx.symm)
    · exact hW1noTripleS l.1 l.2.1 hkl p hp q hq hW1_for (Sum.inr (idx, u)) (hEq12.symm.trans hu.symm)

/-- Steps D–F over abstract radii: stationary F clearing, actual local master
move, sphere paste, and pending-geometry update. -/
theorem swarm_pending_label_one_move_abstract
    (hWhole : T.actualWholeGenericity)
    (hFinite : ∀ k, {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
      (T.framed k).wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}.Finite)
    (hWW : ∀ k l, k ≠ l → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      IsManifoldTransverseAt 4 (T.framed k).wCore (T.framed l).wCore p q)
    (hTriple : ∀ k l j, k ≠ l → k ≠ j → l ≠ j →
      ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, ∀ u ∈ parabLens2D,
      (T.framed k).wCore p = (T.framed l).wCore q →
      (T.framed k).wCore p ≠ (T.framed j).wCore u)
    (hElf : LocallyFinite (stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier))
    (hEsmall : ∀ i, HasControlDiameter r δ'
      (stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier i))
    (hEcarrier_sphere : ∀ k, T.carrier k ⊆
      stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier (D.pair k).sphere)
    (N : D.κ → Set M)
    (hNc : ∀ k, IsCompact (N k))
    (hNint : ∀ k, D.image k ⊆ interior (N k))
    (hNlf : LocallyFinite N)
    (hNdisj : ∀ k l, k ≠ l → Disjoint ((T.framed k).wCore '' parabLens2D) (N l))
    (dm gm : D.κ → ℝ)
    (hdm : ∀ k, 0 < dm k ∧ dm k ≤ D.discMargin k)
    (hgm : ∀ k, 0 < gm k ∧ gm k ≤ D.sphereMargin k)
    (hFmargin : ∀ k (u : Euc 2), |u 0| ≤ 1/4 + dm k → |u 1 - D.discY k| ≤ dm k →
      discCoreMap4D (S.F₁ (D.pair k).disc) (D.discMap k u) ∈ interior (N k))
    (hGmargin : ∀ k (u : Euc 2), |u 0| ≤ 1/4 + gm k → |u 1 - D.sphereY k| ≤ gm k →
      (S.G₁ (D.pair k).sphere).core (D.rawSphereParam k u) ∈ interior (N k))
    (V : Stage2BalancedDETData P δ') (L : Set D.κ) (k : D.κ)
    (R : Stage3PendingGeometry T N V L) (hk : k ∈ L)
    (hExact : ∀ i j, V.excessMixed i j = D.pendingMixed L i j) :
    let E := stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier
    ∃ V' : Stage2BalancedDETData P δ',
      Stage3PendingGeometry T N V' (L \ {k}) ∧
      (∀ i j, (D.pair k).disc = i ∧ (D.pair k).sphere = j →
        V'.excessMixed i j = V.excessMixed i j \ D.labelPoints k) ∧
      (∀ i j, ¬((D.pair k).disc = i ∧ (D.pair k).sphere = j) →
        V'.excessMixed i j = V.excessMixed i j) ∧
      (∀ i, Disjoint (T.carrier k) (E i) → V'.F₁ i = V.F₁ i ∧ V'.G₁ i = V.G₁ i) := by
  classical
  let E := stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier
  let L' : Set D.κ := L \ {k}
  let I_inc : Set ι := {i : ι | T.carrier k ⊆ E i}
  let β : L' → Euc 2 → M := fun l => (T.framed l.1).wCore
  let O_guide : Set M := stage3PendingForeignGuideObstacle N L k
  have hOguide_cl : IsClosed O_guide := stage3PendingForeignGuideObstacle_closed hNc hNlf L k
  obtain ⟨ρ₂, d_W, Φ₂, W₂, Z_for, hρ₂, hρ₂1, hdW, hΦ₂sm, hΦ₂inj, hΦ₂bij,
    hW2_cpt_sub_carrier, hW2_core_disj_Oguide, hF0, hG0, hBext_cl, hZfor_fin, hBext_hit,
    hInit_clear, hβ_LF, hW2_trFor, hFor_int, hFor_uniq, hFor_clearV⟩ :=
    swarm_pending_preF_prepare T hWhole hFinite hWW hTriple N hNc hNint hNlf hNdisj
      dm gm hdm hgm hFmargin hGmargin V L k R hk hExact
  -- Step D: Finite stationary F clearing on `W₂`.
  obtain ⟨V_F, U_F, hRF, hUFcpt, hUFsub, hUFdisj, hNoF_VF, hEditF, hGeq_VF, hFixF_VF,
    hDiag_VF, hMixed_VF, _⟩ :=
    swarm_finite_stationary_clearing D hk (T.flip k) W₂ hρ₂ hρ₂1 hΦ₂sm hΦ₂inj hdW hF0 hG0
      E hEsmall hElf I_inc (fun j hj => hW2_cpt_sub_carrier.trans hj) hBext_cl hZfor_fin hBext_hit V hInit_clear
  -- Step E: Rebase `D` to `D_F : Stage3MixedWhitneyArcs V_F`, run actual local master & paste.
  obtain ⟨D_F, k_F, d_F, hdF, hDF_disc, hDF_sph, hDF_dpt, hDF_spt, hDF_map, hDF_F, hDF_G⟩ :=
    hRF.exists_rebased_arcs D hk (T.flip k) hdW hF0 hG0
  choose Uβ hUβ hLUβ hβsm using (fun l : L' => (T.framed l.1).exists_open_smooth_core)
  have hFor_clear : ∀ p ∈ parabLens2D, ∀ l : L', ∀ q ∈ parabLens2D,
      W₂.wCore p = β l q → W₂.wCore p ∉ stage3CoreUnion V_F := by
    intro p hp l q hq he hmem
    have hNotUF : W₂.wCore p ∉ U_F := fun h =>
      Set.disjoint_left.mp hUFdisj h (Or.inr (Set.mem_iUnion.mpr ⟨l, ⟨q, hq, he.symm⟩⟩))
    obtain ⟨idx, hi⟩ := Set.mem_iUnion.mp hmem
    rcases hi with ⟨x, hx⟩ | ⟨u, hu⟩
    · have hxV : (V_F.F₁ idx).core x = (V.F₁ idx).core x :=
        (hEditF idx).eq_of_new_outside (hx.symm ▸ hNotUF)
      exact hFor_clearV p hp l q hq he (Set.mem_iUnion.mpr ⟨idx, Or.inl ⟨x, hxV.symm.trans hx⟩⟩)
    · have huV : (V_F.G₁ idx).core u = (V.G₁ idx).core u := by rw [hGeq_VF idx]
      exact hFor_clearV p hp l q hq he (Set.mem_iUnion.mpr ⟨idx, Or.inr ⟨u, huV.symm.trans hu⟩⟩)
  obtain ⟨A⟩ := exists_stage3_actual_master_local D_F k_F β (T.flip k) W₂
    hρ₂ hρ₂1 hΦ₂sm hΦ₂inj hΦ₂bij hdF hDF_F hDF_G hNoF_VF hRF.G_transv hRF.no_sheet_double
    (fun q hq l t => by
      obtain ⟨l₀, hl₀, _, _, _, _, hda, hsa⟩ := hDF_map l
      rw [hda, hsa]; exact hRF.avoids_arcs q hq l₀ hl₀ t)
    hRF.finite_hits Uβ hUβ hLUβ hβsm hβ_LF hW2_trFor hFor_int hFor_uniq hFor_clear
    hOguide_cl hW2_core_disj_Oguide
  have hA_carrier_E : A.carrier ⊆ E (D_F.pair k_F).sphere := by
    rw [hDF_sph]
    exact (A.carrierSub.trans hW2_cpt_sub_carrier).trans (hEcarrier_sphere k)
  obtain ⟨Gm, V', hPaste, hOut, hGerm, hV'_F, hV'_G, hV'_diag, hV'_excess, hV'_carr, hV'_editG⟩ :=
    A.exists_next_balanced_state E hEsmall hElf hRF.carrier hA_carrier_E
  -- Step F: Re-establish `Stage3PendingGeometry T N V' L'`, exact deletion, and fixity.
  have hEditF_V_V' : ∀ i, CoreEditSupported (V.F₁ i).core (V'.F₁ i).core U_F := by
    intro i; rw [hV'_F i]; exact hEditF i
  have hEditG_V_V' : ∀ i, CoreEditSupported (V.G₁ i).core (V'.G₁ i).core A.carrier := by
    intro i; rw [← hGeq_VF i]; exact hV'_editG i
  have hUF_for : ∀ l ∈ L', Disjoint U_F ((T.framed l).wCore '' parabLens2D) := fun l hl =>
    hUFdisj.mono_right (fun z hz => Or.inr (Set.mem_iUnion.mpr ⟨(⟨l, hl⟩ : L'), hz⟩))
  obtain ⟨hLocG, hLocDouble, hLocFor⟩ :=
    swarm_pending_geometry_local_of_actual_master T R Set.sdiff_subset A Gm
      hPaste hOut hGerm hV'_F hV'_G hGeq_VF hEditF_V_V' hUF_for
  have hGuideDisj : ∀ l ∈ L', Disjoint (U_F ∪ A.carrier) (N l) := fun l hl =>
    Disjoint.union_left
      (hUFdisj.mono_right ((stage3PendingForeignGuideObstacle_contains N L hl).trans
        (Set.subset_union_left.trans Set.subset_union_left)))
      (A.carrierDisj.mono_right (stage3PendingForeignGuideObstacle_contains N L hl))
  have hR' : Stage3PendingGeometry T N V' L' :=
    Stage3PendingGeometry.of_supported_edits T R Set.sdiff_subset hUFcpt.isClosed A.carrierCompact.isClosed
      hEditF_V_V' hEditG_V_V' hGuideDisj hUF_for hV'_carr
      (fun i => (hV'_diag i).trans (hDiag_VF i))
      (fun l hl p hp _ => hLocG l hl p hp)
      (fun l hl p hp _ => hLocDouble l hl p hp)
      (fun l hl l₂ hl₂ hne p hp q hq _ => hLocFor l hl l₂ hl₂ hne p hp q hq)
  refine ⟨V', hR', ?_, ?_, ?_⟩
  · intro i j hij
    rw [hV'_excess i j, hMixed_VF i j, hDF_disc, hDF_sph, hDF_dpt true, hDF_dpt false,
      hDF_spt true, hDF_spt false, D.mixedCut_eq_labelPoints k i j, ite_eq_left hij]
  · intro i j hij
    rw [hV'_excess i j, hMixed_VF i j, hDF_disc, hDF_sph, hDF_dpt true, hDF_dpt false,
      hDF_spt true, hDF_spt false, D.mixedCut_eq_labelPoints k i j, ite_eq_right hij, Set.sdiff_empty]
  · intro i hdisj
    have hne_carr : (T.carrier k).Nonempty :=
      ⟨D.discArc k (Stage3MixedWhitneyArcs.endParam false),
        T.image_subset_carrier k (Or.inl ⟨_, rfl⟩)⟩
    have hi_not_inc : i ∉ I_inc := fun hsub =>
      Set.disjoint_left.mp hdisj hne_carr.choose_spec (hsub hne_carr.choose_spec)
    have hi_ne_sph : i ≠ (D_F.pair k_F).sphere := by
      intro heq
      rw [hDF_sph] at heq
      subst i
      exact Set.disjoint_left.mp hdisj hne_carr.choose_spec (hEcarrier_sphere k hne_carr.choose_spec)
    refine ⟨(hV'_F i).trans (hFixF_VF i hi_not_inc), ?_⟩
    rw [hV'_G, V_F.replaceSphereFamily_ne _ Gm i hi_ne_sph, hGeq_VF i]

end AbstractPendingMove

section ConcreteClosure
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPreparedGeometricRadius η) K ι}
  {S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η)}
  {D : Stage3MixedWhitneyArcs S}
  (T : Stage3SelectedMixedWhitneyFamily D (p1aPreparedMixedWhitneyRadius η))

/-- Full closure of `Stage3SelectedMixedWhitneyFamily.PendingLabelCancellationRule`. -/
theorem swarm_pendingLabelCancellationRule
    (hWhole : T.actualWholeGenericity)
    (hFinite : ∀ k, {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
      (T.framed k).wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}.Finite)
    (hWW : ∀ k l, k ≠ l → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      IsManifoldTransverseAt 4 (T.framed k).wCore (T.framed l).wCore p q)
    (hClear : ∀ k l, k ≠ l → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      (T.framed k).wCore p = (T.framed l).wCore q →
      ∀ a : SheetDom ι, (T.framed k).wCore p ≠ sheetCore S.F₁ S.G₁ a)
    (hTriple : ∀ k l j, k ≠ l → k ≠ j → l ≠ j →
      ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, ∀ u ∈ parabLens2D,
      (T.framed k).wCore p = (T.framed l).wCore q →
      (T.framed k).wCore p ≠ (T.framed j).wCore u) :
    T.PendingLabelCancellationRule := by
  classical
  obtain ⟨_, hElf, hEsmall, _, hEcarrier_sphere⟩ :=
    T.control_envelopes (p1aPreparedCassonRadius η) (stage3WhitneySourceRadius_le_twoHop _) (fun _ => le_rfl)
  obtain ⟨N, hNc, hNint, _, hNlf, hNdisj⟩ := T.exists_pending_guide_protection hWhole
  obtain ⟨dm, gm, hdm, hgm, hFmargin, hGmargin⟩ := D.exists_protected_source_margins hNint
  unfold Stage3SelectedMixedWhitneyFamily.PendingLabelCancellationRule
  dsimp only
  refine ⟨Stage3PendingGeometry T N,
    Stage3PendingGeometry.initial T N (p1aPreparedBalancedRadius_le_casson η) hWhole hClear,
    fun _ _ hV => hV.carrier, ?_⟩
  intro V L k hV hk hExact
  obtain ⟨V', hR', hDel, hKeep, hFix⟩ :=
    swarm_pending_label_one_move_abstract T hWhole hFinite hWW hTriple
      hElf hEsmall hEcarrier_sphere N hNc hNint hNlf hNdisj
      dm gm hdm hgm hFmargin hGmargin V L k hV hk hExact
  refine ⟨V', hR', fun i j => ?_, hFix⟩
  split_ifs with hij
  · exact hDel i j hij
  · exact hKeep i j hij

end ConcreteClosure

/-- Unconditional proof of Frontier #1 (`Poincare4DModern.Core.P1ACassonSequentialPendingHyp`). -/
theorem swarm_p1a_casson_sequential_pending : P1ACassonSequentialPendingHyp := by
  intro η M _ _ _ _ r K ι P S D T hWhole hFinite hWW hClear hTriple _
  exact swarm_pendingLabelCancellationRule T hWhole hFinite hWW hClear hTriple

#print axioms swarm_pending_geometry_local_of_actual_master
#print axioms swarm_pending_preF_prepare
#print axioms swarm_pending_label_one_move_abstract
#print axioms swarm_pendingLabelCancellationRule
#print axioms swarm_p1a_casson_sequential_pending
end Poincare4DModern.Core
