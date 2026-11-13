import H1HandleTargetR2

/-!
# Handle sub-leaf, revision 2 — PROVED reductions (R5)

* `handleNeatTargetR2_subtract_of_attach` (subtraction = attachment to `{ρ ≤ c}`, all placements).
* `handleNeatTargetR2_attach_of_split`: HA0 ∧ HA1 ∧ HA2a ∧ HA2b ⇒ `handleNeatTargetR2 U .attach`.
* `runs_seqR2`: official programs run WITHOUT any handle hypothesis (non-vacuous by construction).
* `improveTarget_{one..four}_of_R2`: `iℓGeometryR2 R ⇒ improveTarget R (ℓ−1)`.
* `geometryR2_of_W`, `improveTarget_{one..four}_of_W`: weak geometry + `handleNeatTargetR2 U .attach`.
Original theorem INCOMPLETE.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Subtraction from attachment -/

def CocoreR2.transfer {Y Y' T T' O O' : Set (W U)} {p : Placement} {k : ℕ}
    (C : CocoreR2 Y T O p k) (hY : frontier Y = frontier Y') (hT : T = T') (hO : O ⊆ O') :
    CocoreR2 Y' T' O' p k where
  map := C.map
  continuous := C.continuous
  injOn := C.injOn
  boundary := by rw [← hY]; exact C.boundary
  inside := by rw [← hY, ← hT]; exact C.inside
  in_stratum := C.in_stratum
  in_support := C.in_support.trans hO

def HandleSiteR2.toComplement {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 X N .subtract) : HandleSiteR2 {x | N.ρ x ≤ N.c} (negNeat N) .attach where
  k := S.k
  one_le := S.one_le
  le_two := S.le_two
  placement := S.placement
  core := S.core
  smooth := S.smooth
  injOn := S.injOn
  immersion := S.immersion
  in_stratum := S.in_stratum
  attaching := by rw [neat_frontier_le_eq N]; exact S.attaching
  side := by
    intro y hy
    have h := S.side hy
    change y ∈ interior X at h
    rw [neat_interior_eq N] at h
    change y ∈ {x | N.ρ x ≤ N.c}ᶜ
    simpa using h
  transverse := by
    intro x hx
    have h := S.transverse x hx
    change fderiv ℝ (N.ρ ∘ S.core) x x < 0 at h
    change 0 < fderiv ℝ ((fun y => -N.ρ y) ∘ S.core) x x
    have he : ((fun y => -N.ρ y) ∘ S.core) = -(N.ρ ∘ S.core) := rfl
    rw [he, fderiv_neg]
    simpa using h
  face_transverse := S.face_transverse

theorem compact_coresR2 {X : Set (W U)} {N : NeatFrontier U X} {mode : Mode} {j : ℕ}
    (S : Fin j → HandleSiteR2 X N mode) : IsCompact (⋃ i, (S i).disk) := by
  refine isCompact_iUnion fun i => ?_
  have hc : IsCompact (coreDom (S i).placement (S i).k) := by
    cases h : (S i).placement with
    | interior => simp only [coreDom]; exact isCompact_closedBall _ _
    | half s => simp only [coreDom]; exact isCompact_closedBall _ _
    | mixed s =>
      simp only [coreDom]
      refine (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const ?_)
      unfold fc
      split
      · exact (EuclideanSpace.proj (𝕜 := ℝ) _).continuous
      · exact continuous_const
  exact hc.image (S i).smooth.continuous

/-- PROVED: the subtracting half of the R2 leaf follows from the attaching half. -/
theorem handleNeatTargetR2_subtract_of_attach (h : handleNeatTargetR2 U .attach) :
    handleNeatTargetR2 U .subtract := by
  intro X N j S hdisj O hO hcore
  have : LocallyCompactSpace (W U) := ActualImprovedCompactEndComponents.actual_locallyCompactSpace
  obtain ⟨O₀, hO₀, hK, hcl, -⟩ := exists_open_between_and_isCompact_closure (compact_coresR2 S) hO
    (iUnion_subset hcore)
  let S' : Fin j → HandleSiteR2 {x | N.ρ x ≤ N.c} (negNeat N) .attach := fun i => (S i).toComplement
  obtain ⟨Res⟩ := h _ (negNeat N) j S' hdisj O₀ hO₀
    (fun i => (subset_iUnion (fun i => (S i).disk) i).trans hK)
  let M := Res.neat
  have hO₀O : O₀ ⊆ O := subset_closure.trans hcl
  have hA' : closure Res.tailᶜ = {x | M.ρ x ≤ M.c} := neat_closure_compl_eq M
  have hX : closure {x | N.ρ x ≤ N.c}ᶜ = X := neat_closure_compl_le_eq N
  have hRes : Res.tail = {x | M.c ≤ M.ρ x} := M.eq
  have hagree : Res.tailᶜ ∩ (closure O₀)ᶜ = {x | N.ρ x ≤ N.c}ᶜ ∩ (closure O₀)ᶜ := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun hy => h1 ?_, h2⟩
      have : x ∈ {x | N.ρ x ≤ N.c} \ O₀ := ⟨hy, fun h' => h2 (subset_closure h')⟩
      rw [← Res.outside] at this
      exact this.1
    · rintro ⟨h1, h2⟩
      refine ⟨fun hy => h1 ?_, h2⟩
      have : x ∈ Res.tail \ O₀ := ⟨hy, fun h' => h2 (subset_closure h')⟩
      rw [Res.outside] at this
      exact this.1
  have hG : IsOpen (closure O₀)ᶜ := isClosed_closure.isOpen_compl
  have htrace : trace .attach {x | N.ρ x ≤ N.c} Res.tail = trace .subtract X {x | M.ρ x ≤ M.c} := by
    change Res.tail \ interior {x | N.ρ x ≤ N.c} = X \ interior {x | M.ρ x ≤ M.c}
    rw [neat_interior_le_eq N, neat_interior_le_eq M]
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      have h1' := h1; rw [hRes] at h1'
      exact ⟨by rw [N.eq]; exact not_lt.mp (show ¬ N.ρ x < N.c from h2),
        fun h3 => absurd (show M.ρ x < M.c from h3) (not_lt.mpr (show M.c ≤ M.ρ x from h1'))⟩
    · rintro ⟨h1, h2⟩
      rw [N.eq] at h1
      exact ⟨by rw [hRes]; exact not_lt.mp (show ¬ M.ρ x < M.c from h2),
        fun h3 => absurd (show N.ρ x < N.c from h3) (not_lt.mpr (show N.c ≤ N.ρ x from h1))⟩
  have hfrM : frontier Res.tail = frontier {x | M.ρ x ≤ M.c} := (neat_frontier_le_eq M).symm
  have hfrN : frontier {x | N.ρ x ≤ N.c} = frontier X := neat_frontier_le_eq N
  refine ⟨{
    tail := {x | M.ρ x ≤ M.c}
    closed := isClosed_le M.smooth.continuous continuous_const
    neat := negNeat M
    outside := ?_
    nested := ?_
    core_done := ?_
    cocore := fun i => (Res.cocore i).transfer hfrM htrace hO₀O
    retract_core := ?_
    retract_cocore := ?_ }⟩
  · ext x
    constructor
    · rintro ⟨h1, h2⟩
      have hxG : x ∈ (closure O₀)ᶜ := fun h' => h2 (hcl h')
      replace h1 := hA'.symm.subset h1
      exact ⟨hX.subset (mem_closure_of_inter_eq hG hagree hxG h1), h2⟩
    · rintro ⟨h1, h2⟩
      have hxG : x ∈ (closure O₀)ᶜ := fun h' => h2 (hcl h')
      exact ⟨hA'.subset (mem_closure_of_inter_eq hG hagree.symm hxG (hX.symm.subset h1)), h2⟩
  · intro x hx
    exact hX.subset (closure_mono (compl_subset_compl.mpr Res.nested) (hA'.symm.subset hx))
  · intro i
    have h1 : (S' i).disk ⊆ interior Res.tail := Res.core_done i
    change Disjoint (S i).disk {x | M.ρ x ≤ M.c}
    exact disjoint_left.mpr fun x hx hy =>
      absurd (show M.c < M.ρ x from (neat_interior_eq M).subset (h1 hx)) (not_lt.mpr hy)
  · exact stratRetract_congr htrace (by rw [hfrN]; rfl) Res.retract_core
  · exact stratRetract_congr htrace (by rw [hfrM]; rfl) Res.retract_cocore

theorem handleNeatTargetR2_of_attach (h : handleNeatTargetR2 U .attach) :
    ∀ mode, handleNeatTargetR2 U mode
  | .attach => h
  | .subtract => handleNeatTargetR2_subtract_of_attach h

/-! ## R4: the split assembles to the attaching leaf -/

theorem handleNeatTargetR2_attach_of_split (h0 : handleModelExistsTarget U)
    (h1 : handleNeatModelTarget U) (h2a : modelRetractTarget) (h2b : handleGlueTarget U) :
    handleNeatTargetR2 U .attach := by
  intro X N j S hd O hO hc
  obtain ⟨M⟩ := h0 X N j S hd O hO hc
  obtain ⟨hcl, ⟨NY⟩⟩ := h1 X N j S O M
  obtain ⟨Res, -⟩ := h2b h2a X N j S O M hcl NY
  exact ⟨Res⟩

/-! ## Programs: official steps run unconditionally -/

theorem runs_afterBatchR2 (mode : Mode) (a : Placement → ℕ → Prop) :
    Runs (AfterBatchR2 (U := U) mode a) := by
  intro B X N Q hp
  obtain ⟨j, S, -, -, O, -, -, hOB, ⟨Res⟩, hQ⟩ := hp
  exact ⟨Res.tail, Res.neat, Res.closed, diff_eq_of_diff_eq Res.outside hOB, hQ Res⟩

theorem runs_stepR2 (a : Mode → Placement → ℕ → Prop) : Runs (stepR2 (U := U) a) := by
  intro B X N Q ⟨mode, hp⟩
  exact runs_afterBatchR2 mode (a mode) B X N Q hp

theorem runs_iter {step : Program U} (hs : Runs step) : ∀ L, Runs (iterProg step L)
  | 0 => fun _ X N _ hQ => ⟨X, N, neat_isClosed N, rfl, hQ⟩
  | L + 1 => by
    intro B X N Q hp
    obtain ⟨Y, NY, -, hY, hI⟩ := hs B X N _ hp
    obtain ⟨Z, NZ, hZc, hZ, hQ⟩ := runs_iter hs L B Y NY Q hI
    exact ⟨Z, NZ, hZc, hZ.trans hY, hQ⟩

theorem runs_seq {step : Program U} (hs : Runs step) : Runs (seqProg step) := by
  intro B X N Q ⟨L, hL⟩
  exact runs_iter hs L B X N Q hL

theorem runs_seqR2 (a : Mode → Placement → ℕ → Prop) : Runs (seqProg (stepR2 (U := U) a)) :=
  runs_seq (runs_stepR2 a)

/-- R5 non-vacuity: an official batch step always yields an actual result meeting the goal. -/
theorem afterBatchR2_nonvacuous {mode : Mode} {a : Placement → ℕ → Prop} {B X : Set (W U)}
    {N : NeatFrontier U X} {Q : (Y : Set (W U)) → NeatFrontier U Y → Prop}
    (h : AfterBatchR2 mode a B X N Q) : ∃ Y : Set (W U), ∃ NY : NeatFrontier U Y, Q Y NY := by
  obtain ⟨Y, NY, -, -, hQ⟩ := runs_afterBatchR2 mode a B X N Q h
  exact ⟨Y, NY, hQ⟩

theorem improveTarget_one_of_R2 (R : OriginalRealization U) (hG : i2GeometryR2 R) :
    improveTarget R 1 := improveTarget_of_geometry R 1 _ (runs_seqR2 _) hG
theorem improveTarget_two_of_R2 (R : OriginalRealization U) (hG : i3GeometryR2 R) :
    improveTarget R 2 := improveTarget_of_geometry R 2 _ (runs_seqR2 _) hG
theorem improveTarget_three_of_R2 (R : OriginalRealization U) (hG : i4GeometryR2 R) :
    improveTarget R 3 := improveTarget_of_geometry R 3 _ (runs_seqR2 _) hG
theorem improveTarget_four_of_R2 (R : OriginalRealization U) (hG : i5GeometryR2 R) :
    improveTarget R 4 := improveTarget_of_geometry R 4 _ (runs_seqR2 _) hG

/-! ## Weak geometry + the handle leaf ⇒ official geometry -/

theorem stepR2_mono {a : Mode → Placement → ℕ → Prop} {B X : Set (W U)} {N : NeatFrontier U X}
    {Q Q' : (Y : Set (W U)) → NeatFrontier U Y → Prop} (hQ : ∀ Y NY, Q Y NY → Q' Y NY)
    (h : stepR2 a B X N Q) : stepR2 a B X N Q' := by
  obtain ⟨mode, j, S, ha, hd, O, hO, hc, hOB, hne, hall⟩ := h
  exact ⟨mode, j, S, ha, hd, O, hO, hc, hOB, hne, fun Res => hQ _ _ (hall Res)⟩

theorem stepR2_of_stepW (h : handleNeatTargetR2 U .attach) {a : Mode → Placement → ℕ → Prop}
    {B X : Set (W U)} {N : NeatFrontier U X} {Q : (Y : Set (W U)) → NeatFrontier U Y → Prop}
    (hw : stepW a B X N Q) : stepR2 a B X N Q := by
  obtain ⟨mode, j, S, ha, hd, O, hO, hc, hOB, hall⟩ := hw
  exact ⟨mode, j, S, ha, hd, O, hO, hc, hOB, handleNeatTargetR2_of_attach h mode X N j S hd O hO hc, hall⟩

theorem iterR2_of_iterW (h : handleNeatTargetR2 U .attach) (a : Mode → Placement → ℕ → Prop) :
    ∀ (L : ℕ) (B X : Set (W U)) (N : NeatFrontier U X) (Q : (Y : Set (W U)) → NeatFrontier U Y → Prop),
      iterProg (stepW a) L B X N Q → iterProg (stepR2 a) L B X N Q
  | 0, _, _, _, _, hp => hp
  | L + 1, B, X, N, Q, hp =>
    stepR2_mono (fun Y NY hY => iterR2_of_iterW h a L B Y NY Q hY) (stepR2_of_stepW h hp)

theorem improvementGeometry_mono {R : OriginalRealization U} {k : ℕ} {p p' : Program U}
    (hpp : ∀ B X N Q, p B X N Q → p' B X N Q) (h : improvementGeometry R k p) :
    improvementGeometry R k p' := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d, fun m n hn X N hX hI hlo h' hhi => ?_⟩
  obtain ⟨b, hb, hp⟩ := hd m n hn X N hX hI hlo h' hhi
  exact ⟨b, hb, hpp _ _ _ _ hp⟩

theorem seqR2_of_seqW (h : handleNeatTargetR2 U .attach) (a : Mode → Placement → ℕ → Prop) :
    ∀ B X N Q, seqProg (stepW (U := U) a) B X N Q → seqProg (stepR2 a) B X N Q :=
  fun B X N Q ⟨L, hL⟩ => ⟨L, iterR2_of_iterW h a L B X N Q hL⟩

theorem improveTarget_one_of_W (R : OriginalRealization U) (h : handleNeatTargetR2 U .attach)
    (hG : i2GeometryW R) : improveTarget R 1 :=
  improveTarget_one_of_R2 R (improvementGeometry_mono (seqR2_of_seqW h _) hG)
theorem improveTarget_two_of_W (R : OriginalRealization U) (h : handleNeatTargetR2 U .attach)
    (hG : i3GeometryW R) : improveTarget R 2 :=
  improveTarget_two_of_R2 R (improvementGeometry_mono (seqR2_of_seqW h _) hG)
theorem improveTarget_three_of_W (R : OriginalRealization U) (h : handleNeatTargetR2 U .attach)
    (hG : i4GeometryW R) : improveTarget R 3 :=
  improveTarget_three_of_R2 R (improvementGeometry_mono (seqR2_of_seqW h _) hG)
theorem improveTarget_four_of_W (R : OriginalRealization U) (h : handleNeatTargetR2 U .attach)
    (hG : i5GeometryW R) : improveTarget R 4 :=
  improveTarget_four_of_R2 R (improvementGeometry_mono (seqR2_of_seqW h _) hG)

/-- All five leaves from I1, the four OFFICIAL (non-vacuous) geometry statements. -/
theorem improveTargets_of_R2 (R : OriginalRealization U) (h0 : improveTarget R 0)
    (h2 : i2GeometryR2 R) (h3 : i3GeometryR2 R) (h4 : i4GeometryR2 R) (h5 : i5GeometryR2 R) :
    ∀ k, k < 5 → improveTarget R k
  | 0, _ => h0
  | 1, _ => improveTarget_one_of_R2 R h2
  | 2, _ => improveTarget_two_of_R2 R h3
  | 3, _ => improveTarget_three_of_R2 R h4
  | 4, _ => improveTarget_four_of_R2 R h5
  | _ + 5, hk => absurd hk (by omega)

/-- All five leaves from I1, the handle split HA0–HA2b and the four WEAK geometry statements. -/
theorem improveTargets_of_split (R : OriginalRealization U) (h0 : improveTarget R 0)
    (ha0 : handleModelExistsTarget U) (ha1 : handleNeatModelTarget U) (ha2a : modelRetractTarget)
    (ha2b : handleGlueTarget U) (h2 : i2GeometryW R) (h3 : i3GeometryW R) (h4 : i4GeometryW R)
    (h5 : i5GeometryW R) : ∀ k, k < 5 → improveTarget R k := by
  have h := handleNeatTargetR2_attach_of_split ha0 ha1 ha2a ha2b
  exact improveTargets_of_R2 R h0
    (improvementGeometry_mono (seqR2_of_seqW h _) h2) (improvementGeometry_mono (seqR2_of_seqW h _) h3)
    (improvementGeometry_mono (seqR2_of_seqW h _) h4) (improvementGeometry_mono (seqR2_of_seqW h _) h5)

end Poincare4D.H1.Handle
