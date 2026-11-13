import H1HandleTarget
import H1Thinning

/-!
# §10 H1 handle sub-leaf — PROVED reductions (LEAD-CL-H1-HANDLE)

* `NeatFrontier.neg` and the neat-set identities (from `neatLevelTarget_holds`).
* `handleNeatTarget_subtract_of_attach`: subtraction is attachment to the closed complement.
* `run_batch`, `runs_trade`: programs with support in a band change the tail only in the band.
* `improveTarget_of_geometry` and `improveTarget_one_of` … `improveTarget_four_of`:
  `handleNeatTarget U .attach` + the I2–I5 geometry ⇒ `improveTarget R 1 … 4`.
No improvement is constructed. The original theorem is INCOMPLETE.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

/-- The critical-point predicate does not see a sign change. -/
theorem critical_neg_iff {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
    (f : M → ℝ) (x : M) :
    Morse.IsCriticalPointAt I (fun y => -f y) x ↔ Morse.IsCriticalPointAt I f x := by
  unfold Morse.IsCriticalPointAt
  have hf : (fun y => -f y) = -f := rfl
  rw [hf, mfderiv_neg]
  exact neg_eq_zero

/-- Closures of two sets agree on an open set where the sets agree. -/
theorem mem_closure_of_inter_eq {α : Type*} [TopologicalSpace α] {S S' G : Set α} (hG : IsOpen G)
    (h : S ∩ G = S' ∩ G) {x : α} (hx : x ∈ G) (hs : x ∈ closure S) : x ∈ closure S' := by
  have h1 : x ∈ closure (G ∩ S) := hG.inter_closure ⟨hx, hs⟩
  rw [inter_comm, h] at h1
  exact closure_mono inter_subset_left h1

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Neat-set identities -/

/-- The closed complement side `{ρ ≤ c}` of a neat set is neat, with `(−ρ, −c)`. -/
def negNeat {A : Set (W U)} (N : NeatFrontier U A) : NeatFrontier U {x | N.ρ x ≤ N.c} where
  ρ := fun x => -N.ρ x
  c := -N.c
  smooth := N.smooth.neg
  eq := by ext x; simp
  regular x hx hc := N.regular x (neg_inj.mp hx) ((critical_neg_iff nativeModel N.ρ x).mp hc)
  bottom_regular p hp hc := N.bottom_regular p (neg_inj.mp hp)
    ((critical_neg_iff 𝓘(ℝ,Euclidean4) (fun q => N.ρ (bottom (U : Set P) q)) p).mp hc)
  top_regular u hu hc := N.top_regular u (neg_inj.mp hu)
    ((critical_neg_iff 𝓘(ℝ,Euclidean4) (fun q : U => N.ρ (top (U : Set P) q)) u).mp hc)

theorem neat_isClosed {A : Set (W U)} (N : NeatFrontier U A) : IsClosed A := by
  rw [N.eq]; exact isClosed_le continuous_const N.smooth.continuous

theorem neat_frontier_eq {A : Set (W U)} (N : NeatFrontier U A) :
    frontier A = {x | N.ρ x = N.c} :=
  neatLevelTarget_holds U A N

theorem neat_interior_eq {A : Set (W U)} (N : NeatFrontier U A) :
    interior A = {x | N.c < N.ρ x} := by
  ext x
  constructor
  · intro hx
    have hA := interior_subset hx
    rw [N.eq] at hA
    rcases (show N.c ≤ N.ρ x from hA).lt_or_eq with h | h
    · exact h
    · have hf : x ∈ frontier A := by rw [(neat_frontier_eq N)]; exact h.symm
      exact absurd hx hf.2
  · intro hx
    have ho : IsOpen {x | N.c < N.ρ x} := isOpen_lt continuous_const N.smooth.continuous
    exact interior_maximal (fun y hy => by rw [N.eq]; exact le_of_lt (show N.c < N.ρ y from hy)) ho hx

theorem neat_closure_compl_eq {A : Set (W U)} (N : NeatFrontier U A) :
    closure Aᶜ = {x | N.ρ x ≤ N.c} := by
  rw [closure_compl, (neat_interior_eq N)]; ext x; simp

theorem neat_interior_le_eq {A : Set (W U)} (N : NeatFrontier U A) :
    interior {x | N.ρ x ≤ N.c} = {x | N.ρ x < N.c} := by
  rw [(neat_interior_eq (negNeat N))]; ext x; simp [negNeat]

theorem neat_frontier_le_eq {A : Set (W U)} (N : NeatFrontier U A) :
    frontier {x | N.ρ x ≤ N.c} = frontier A := by
  rw [(neat_frontier_eq (negNeat N)), (neat_frontier_eq N)]; ext x; simp [negNeat]

theorem neat_closure_compl_le_eq {A : Set (W U)} (N : NeatFrontier U A) :
    closure {x | N.ρ x ≤ N.c}ᶜ = A := by
  rw [(neat_closure_compl_eq (negNeat N))]
  calc {x | (negNeat N).ρ x ≤ (negNeat N).c} = {x | N.c ≤ N.ρ x} := by ext x; simp [negNeat]
    _ = A := N.eq.symm

/-! ## Subtraction is attachment to the closed complement -/

theorem stratRetract_congr {T T' S S' : Set (W U)} (hT : T = T') (hS : S = S')
    (h : StratRetract U T S) : StratRetract U T' S' := by
  subst hT; subst hS; exact h

/-- Move a cocore to equal frontier/trace sets and a larger support. -/
def Cocore.transfer {Y Y' T T' O O' : Set (W U)} {m : ℕ} {s : Stratum} (C : Cocore Y T O m s)
    (hY : frontier Y = frontier Y') (hT : T = T') (hO : O ⊆ O') : Cocore Y' T' O' m s where
  map := C.map
  continuous := C.continuous
  injOn := C.injOn
  boundary := by rw [← hY]; exact C.boundary
  inside := by rw [← hY, ← hT]; exact C.inside
  in_stratum := C.in_stratum
  in_support := C.in_support.trans hO

/-- A subtraction site of `X` is an attaching site of `{ρ ≤ c}` (same core). -/
def HandleSite.toComplement {X : Set (W U)} {N : NeatFrontier U X} (S : HandleSite X N .subtract) :
    HandleSite {x | N.ρ x ≤ N.c} (negNeat N) .attach where
  k := S.k
  one_le := S.one_le
  le_two := S.le_two
  stratum := S.stratum
  core := S.core
  smooth := S.smooth
  injOn := S.injOn
  immersion := S.immersion
  in_stratum := S.in_stratum
  attaching := by rw [(neat_frontier_le_eq N)]; exact S.attaching
  side := by
    intro y hy
    have h := S.side hy
    change y ∈ interior X at h
    rw [(neat_interior_eq N)] at h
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

theorem compact_cores {X : Set (W U)} {N : NeatFrontier U X} {mode : Mode} {j : ℕ}
    (S : Fin j → HandleSite X N mode) : IsCompact (⋃ i, (S i).disk) :=
  isCompact_iUnion fun i => (isCompact_closedBall _ _).image (S i).smooth.continuous

/-- PROVED REDUCTION: the subtracting half of the handle leaf follows from the attaching half. -/
theorem handleNeatTarget_subtract_of_attach (h : handleNeatTarget U .attach) :
    handleNeatTarget U .subtract := by
  intro X N j S hdisj O hO hcore
  have : LocallyCompactSpace (W U) := ActualImprovedCompactEndComponents.actual_locallyCompactSpace
  obtain ⟨O₀, hO₀, hK, hcl, -⟩ := exists_open_between_and_isCompact_closure (compact_cores S) hO
    (iUnion_subset hcore)
  let S' : Fin j → HandleSite {x | N.ρ x ≤ N.c} (negNeat N) .attach := fun i => (S i).toComplement
  obtain ⟨Res⟩ := h _ (negNeat N) j S' hdisj O₀ hO₀ (fun i => (subset_iUnion (fun i => (S i).disk) i).trans hK)
  let M := Res.neat
  have hO₀O : O₀ ⊆ O := subset_closure.trans hcl
  have hA' : closure Res.tailᶜ = {x | M.ρ x ≤ M.c} := (neat_closure_compl_eq M)
  have hX : closure {x | N.ρ x ≤ N.c}ᶜ = X := (neat_closure_compl_le_eq N)
  have hRes : Res.tail = {x | M.c ≤ M.ρ x} := M.eq
  -- the two complements agree off `closure O₀`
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
    rw [(neat_interior_le_eq N), (neat_interior_le_eq M)]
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
  have hfrN : frontier {x | N.ρ x ≤ N.c} = frontier X := (neat_frontier_le_eq N)
  refine ⟨{
    tail := {x | M.ρ x ≤ M.c}
    closed := isClosed_le M.smooth.continuous continuous_const
    neat := (negNeat M)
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
      refine ⟨?_, h2⟩
      exact hX.subset (mem_closure_of_inter_eq hG hagree hxG h1)
    · rintro ⟨h1, h2⟩
      have hxG : x ∈ (closure O₀)ᶜ := fun h' => h2 (hcl h')
      refine ⟨?_, h2⟩
      exact hA'.subset (mem_closure_of_inter_eq hG hagree.symm hxG (hX.symm.subset h1))
  · intro x hx
    exact hX.subset (closure_mono (compl_subset_compl.mpr Res.nested) (hA'.symm.subset hx))
  · intro i
    have h1 : (S i).disk ⊆ interior Res.tail := Res.core_done i
    change Disjoint (S i).disk {x | M.ρ x ≤ M.c}
    exact disjoint_left.mpr fun x hx hy =>
      absurd (show M.c < M.ρ x from (neat_interior_eq M).subset (h1 hx)) (not_lt.mpr hy)
  · exact stratRetract_congr htrace (by rw [hfrN]; rfl) Res.retract_core
  · exact stratRetract_congr htrace (by rw [hfrM]; rfl) Res.retract_cocore

/-- Both modes of the handle leaf from the attaching one. -/
theorem handleNeatTarget_of_attach (h : handleNeatTarget U .attach) :
    ∀ mode, handleNeatTarget U mode
  | .attach => h
  | .subtract => handleNeatTarget_subtract_of_attach h

/-! ## Programs run inside their band -/

/-- A program RUNS if, whenever its geometry holds, some closed neat tail meeting the goal exists
and equals the old tail outside the band. -/
def Runs (prog : Program U) : Prop :=
  ∀ (B X : Set (W U)) (N : NeatFrontier U X) (Q : (Y : Set (W U)) → NeatFrontier U Y → Prop),
    prog B X N Q → ∃ Y : Set (W U), ∃ NY : NeatFrontier U Y, IsClosed Y ∧ Y \ B = X \ B ∧ Q Y NY

/-- One batch with support in `B`: the handle leaf gives a result equal to `X` outside `B`. -/
theorem run_batch {mode : Mode} (h : handleNeatTarget U mode) (allowed : Stratum → ℕ → Prop) :
    Runs (AfterBatch (U := U) mode allowed) := by
  intro B X N Q hp
  obtain ⟨j, S, -, hd, O, hO, hc, hOB, hQ⟩ := hp
  obtain ⟨Res⟩ := h X N j S hd O hO hc
  exact ⟨Res.tail, Res.neat, Res.closed, diff_eq_of_diff_eq Res.outside hOB, hQ Res⟩

/-- An attach batch followed by a subtract batch (the I5 trade). -/
theorem runs_trade (h : handleNeatTarget U .attach) (a₁ a₂ : Stratum → ℕ → Prop) :
    Runs (U := U) (fun B X N Q => AfterBatch .attach a₁ B X N (fun Y NY =>
      AfterBatch .subtract a₂ B Y NY Q)) := by
  intro B X N Q hp
  obtain ⟨Y, NY, -, hY, h2⟩ := run_batch h a₁ B X N _ hp
  obtain ⟨Z, NZ, hZc, hZ, hQ⟩ := run_batch (handleNeatTarget_subtract_of_attach h) a₂ B Y NY Q h2
  exact ⟨Z, NZ, hZc, hZ.trans hY, hQ⟩

/-- PROVED REDUCTION: a running program with Freedman's geometry gives the leaf
`improveTarget R k`. Selection `sel n = n + 2d` (parity kept), band floors `lo (sel n) - d`. -/
theorem improveTarget_of_geometry (R : OriginalRealization U) (k : ℕ) (prog : Program U)
    (hrun : Runs prog) (hG : improvementGeometry R k prog) : improveTarget R k := by
  intro T hT
  obtain ⟨d, hG⟩ := hG
  have key : ∀ n, ∃ Y : Set (W U), ∃ b : ℕ, T.provenance.hi (n + 2*d) ≤ b ∧
      (0 < n → IsClosed Y ∧ Nonempty (NeatFrontier U Y) ∧
        Y \ band R (T.provenance.lo (n + 2*d) - d) b =
          T.tail (n + 2*d) \ band R (T.provenance.lo (n + 2*d) - d) b ∧
        InvUpTo (k+1) n Y) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨univ, _, le_rfl, fun h => absurd h (lt_irrefl 0)⟩
    · have hs : 0 < n + 2*d := by omega
      have hlo : n + 2*d ≤ T.provenance.lo (n + 2*d) := T.provenance.le_lo _
      have hm : T.provenance.lo (n + 2*d) - d + d = T.provenance.lo (n + 2*d) := by omega
      obtain ⟨b, hb, hp⟩ := hG (T.provenance.lo (n + 2*d) - d) n hn (T.tail (n + 2*d))
        (T.neat _ hs) (T.closed _) ((hT _ hs).congr_parity (by omega))
        (fun x hx => by
          change R.inputs.level (T.provenance.lo (n + 2*d) - d + d) < R.function x
          rw [hm]; exact T.provenance.above hs hx)
        (T.provenance.hi (n + 2*d)) (fun x hx => T.provenance.deep hs hx)
      obtain ⟨Y, NY, hc, ho, hI⟩ := hrun _ _ _ _ hp
      exact ⟨Y, b, hb, fun _ => ⟨hc, ⟨NY⟩, ho, hI⟩⟩
  choose Y b hb hY using key
  refine ⟨{
    sel := fun n => n + 2*d
    sel_strict := fun x y hxy => by dsimp; omega
    sel_parity := fun n => by omega
    tail := Y
    a := fun n => T.provenance.lo (n + 2*d) - d
    b := b
    a_le := fun n => Nat.sub_le _ _
    le_b := hb
    a_unbounded := fun c => ⟨c, fun n hn => by
      have := T.provenance.le_lo (n + 2*d); omega⟩
    closed := fun n hn => (hY n hn).1
    neat := fun n hn => Classical.choice (hY n hn).2.1
    outside := fun n hn => (hY n hn).2.2.1 }, fun n hn => (hY n hn).2.2.2⟩

/-! ## I2–I5 reduced to the attaching handle leaf plus their own geometry -/

theorem improveTarget_one_of (R : OriginalRealization U) (h : handleNeatTarget U .attach)
    (hG : i2Geometry R) : improveTarget R 1 :=
  improveTarget_of_geometry R 1 _ (run_batch h _) hG

theorem improveTarget_two_of (R : OriginalRealization U) (h : handleNeatTarget U .attach)
    (hG : i3Geometry R) : improveTarget R 2 :=
  improveTarget_of_geometry R 2 _ (run_batch h _) hG

theorem improveTarget_three_of (R : OriginalRealization U) (h : handleNeatTarget U .attach)
    (hG : i4Geometry R) : improveTarget R 3 :=
  improveTarget_of_geometry R 3 _ (run_batch (handleNeatTarget_subtract_of_attach h) _) hG

theorem improveTarget_four_of (R : OriginalRealization U) (h : handleNeatTarget U .attach)
    (hG : i5Geometry R) : improveTarget R 4 :=
  improveTarget_of_geometry R 4 _ (runs_trade h _ _) hG

/-- With I1 (proved elsewhere, `improveTarget_zero_holds`), the five leaves of H1 are
`handleNeatTarget U .attach` and the four geometry statements. -/
theorem improveTargets_of_handle (R : OriginalRealization U) (h : handleNeatTarget U .attach)
    (h0 : improveTarget R 0) (h2 : i2Geometry R) (h3 : i3Geometry R) (h4 : i4Geometry R)
    (h5 : i5Geometry R) : ∀ k, k < 5 → improveTarget R k
  | 0, _ => h0
  | 1, _ => improveTarget_one_of R h h2
  | 2, _ => improveTarget_two_of R h h3
  | 3, _ => improveTarget_three_of R h h4
  | 4, _ => improveTarget_four_of R h h5
  | _ + 5, hk => absurd hk (by omega)

end Poincare4D.H1.Handle
