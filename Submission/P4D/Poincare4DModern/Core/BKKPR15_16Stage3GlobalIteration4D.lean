import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D
import Mathlib.Topology.Compactness.LocallyFinite

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Stage 3: locally finite iteration and passage to finalized families

A localized edit in block (n) is allowed to change sheet (i) only if its fixed
compact envelope meets block (n). Local finiteness of blocks makes each sheet
eventually constant (the entire framed object, not just its core). The
stabilization argument below passes geometric intersection certificates to the
final family. It does not construct the Whitney moves or the compact envelopes.
-/

set_option autoImplicit false

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Local finiteness of the edit supports and compactness of each fixed sheet
envelope suffice for exact stabilization of entire objects. -/
theorem stage3_stabilize_locallyFinite_edits
    {X : Type*} [TopologicalSpace X] {ι : Type*} {A : ι → Type*}
    (a : ℕ → ∀ i, A i) (U : ℕ → Set X) (E : ι → Set X)
    (hU : LocallyFinite U) (hE : ∀ i, IsCompact (E i))
    (hfixed : ∀ n i, Disjoint (U n) (E i) → a (n + 1) i = a n i) :
    ∃ (af : ∀ i, A i) (τ : ι → ℕ),
      ∀ i n, τ i ≤ n → a n i = af i := by
  classical
  have hbound : ∀ i, ∃ b : ℕ, ∀ n, b ≤ n → Disjoint (U n) (E i) := by
    intro i
    obtain ⟨b, hb⟩ := (hU.finite_nonempty_inter_compact (hE i)).bddAbove
    refine ⟨b + 1, fun n hn => Set.disjoint_left.mpr ?_⟩
    intro x hx hy
    have hnmem : n ∈ {m | (U m ∩ E i).Nonempty} := ⟨x, hx, hy⟩
    have hnle : n ≤ b := hb hnmem
    omega
  choose τ hτ using hbound
  refine ⟨fun i => a (τ i) i, τ, ?_⟩
  intro i n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  try clear hn
  induction d with
  | zero => simp
  | succ d ih =>
    have hn' : τ i ≤ τ i + d := by omega
    calc
      a (τ i + (d + 1)) i = a (τ i + d + 1) i := by rw [Nat.add_assoc]
      _ = a (τ i + d) i := hfixed _ _ (hτ i _ hn')
      _ = a (τ i) i := ih

/-- A single supported local-step rule can be iterated over the countable
family, with an invariant allowed to depend on the step number. -/
theorem stage3_iterate_local_step
    {X : Type*} [TopologicalSpace X] {ι : Type*} {A : ι → Type*}
    (U : ℕ → Set X) (E : ι → Set X)
    (I : ℕ → (∀ i, A i) → Prop)
    (a₀ : ∀ i, A i) (h₀ : I 0 a₀)
    (hU : LocallyFinite U) (hE : ∀ i, IsCompact (E i))
    (hstep : ∀ n a, I n a → ∃ b, I (n + 1) b ∧
      ∀ i, Disjoint (U n) (E i) → b i = a i) :
    ∃ (a : ℕ → ∀ i, A i) (af : ∀ i, A i) (τ : ι → ℕ),
      a 0 = a₀ ∧ (∀ n, I n (a n)) ∧
      (∀ i n, τ i ≤ n → a n i = af i) := by
  classical
  let b : ∀ n, {a : (∀ i, A i) // I n a} :=
    Nat.rec ⟨a₀, h₀⟩ fun n s =>
      ⟨(hstep n s.1 s.2).choose, (hstep n s.1 s.2).choose_spec.1⟩
  let a : ℕ → ∀ i, A i := fun n => (b n).1
  have hfix : ∀ n i, Disjoint (U n) (E i) → a (n + 1) i = a n i := by
    intro n i hi
    exact (hstep n (b n).1 (b n).2).choose_spec.2 i hi
  obtain ⟨af, τ, hτ⟩ := stage3_stabilize_locallyFinite_edits a U E hU hE hfix
  exact ⟨a, af, τ, rfl, fun n => (b n).2, hτ⟩

section Casson

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- The component at one index, retaining both smooth framed objects. -/
abbrev Stage3SheetPair (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι) (i : ι) :=
  CInfFramedDisc (P.boundary i) × CInfFramedSphere M K

/-- Locally finalized Casson data: the families before the second round of
Whitney-disc construction for disc–disc double points. -/
structure Stage3CassonGeometricData
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι) (δ : ControlRadius) where
  F : ∀ i, CInfFramedDisc (P.boundary i)
  G : ι → CInfFramedSphere M K
  F_small : ∀ i, HasControlDiameter r δ (Set.range (F i).framing)
  G_small : ∀ i, HasControlDiameter r δ (Set.range (G i).framing)
  FG_lf : LocallyFinite (fun i => Set.range (F i).framing ∪ Set.range (G i).framing)
  F_int_disj_bdy : ∀ i, Disjoint ((F i).framing '' handleInterior) (Set.range (P.boundary i).map)
  F_disj_bdy_ne : ∀ i j, i ≠ j →
    Disjoint (Set.range (F i).framing) (Set.range (P.boundary j).map)
  G_disj_bdy : ∀ i j, Disjoint (Set.range (G i).framing) (Set.range (P.boundary j).map)
  F_bij : ∀ i (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((F i).extMap (handleToEuc4 p)) ∘ (F i).extMap) (handleToEuc4 p))
  G_bij : ∀ i (x : SphereS2) (v : ClosedD2), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((G i).framing (x, v)) ∘ sphereLocalFramedMap4D (G i) x)
      (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))
  F_dp_open : ∀ i (x y : ClosedD2), x ≠ y → (F i).core x = (F i).core y →
    ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1
  diag : ∀ i, ∃ (x : ClosedD2) (u : SphereS2), (F i).core x = (G i).core u
  diag_unique : ∀ i x₁ x₂ u₁ u₂,
    (F i).core x₁ = (G i).core u₁ → (F i).core x₂ = (G i).core u₂ → x₁ = x₂ ∧ u₁ = u₂
  off_diag : ∀ i j, i ≠ j → Disjoint (Set.range (F i).core) (Set.range (G j).core)
  FG_transv : ∀ i j (x : ClosedD2) (u : SphereS2), (F i).core x = (G j).core u →
    manifoldTransverseSign4D P.orient (discCoreMap4D (F i)) (sphereLocalCoreMap4D (G j) u)
      x.1 (sphereLocalCoord4D u) ≠ 0
  FF_ne_balanced : ∀ i j : ι, i ≠ j →
    IsAlgebraicallyBalanced {p : ClosedD2 × ClosedD2 | (F i).core p.1 = (F j).core p.2}
      (fun p => manifoldTransverseSign4D P.orient
        (discCoreMap4D (F i)) (discCoreMap4D (F j)) p.1.1 p.2.1)
  FF_self_balanced : ∀ i : ι,
    IsAlgebraicallyBalanced
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (F i).core p.1 = (F i).core p.2}
      (fun p => manifoldTransverseSign4D P.orient
        (discCoreMap4D (F i)) (discCoreMap4D (F i)) p.1.1 p.2.1)
  GG_ne_balanced : ∀ i j : ι, i ≠ j →
    IsAlgebraicallyBalanced {p : SphereS2 × SphereS2 | (G i).core p.1 = (G j).core p.2}
      (fun p => manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (G i) p.1)
        (sphereLocalCoreMap4D (G j) p.2) (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2))
  GG_self_balanced : ∀ i : ι,
    IsAlgebraicallyBalanced {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (G i).core p.1 = (G i).core p.2}
      (fun p => manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (G i) p.1)
        (sphereLocalCoreMap4D (G i) p.2) (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2))
  no_triple : ∀ a b c : SheetDom ι, a ≠ b → a ≠ c → b ≠ c →
    sheetCore F G a = sheetCore F G b → sheetCore F G a ≠ sheetCore F G c

/-- Finalization of the Casson part of Stage 3, conditional on localized
edits preserving the Stage 2 certificates and eventually cleaning each
disc–dual pair. The envelopes in which all states live must be compact and
locally finite. No assertion about existence of the required edits is made. -/
theorem stage3_casson_finalize_of_local_edits
    (S : ℕ → Stage2BalancedDETData P δ)
    (U : ℕ → Set M) (E : ι → Set M)
    (hU : LocallyFinite U) (hE : ∀ i, IsCompact (E i)) (hE_lf : LocallyFinite E)
    (hE_sub : ∀ n i, Set.range ((S n).F₁ i).framing ∪ Set.range ((S n).G₁ i).framing ⊆ E i)
    (hfixed : ∀ n i, Disjoint (U n) (E i) →
      (S (n + 1)).F₁ i = (S n).F₁ i ∧ (S (n + 1)).G₁ i = (S n).G₁ i)
    (hdiag : ∀ i, ∃ b : ℕ, ∀ n, b ≤ n → ∀ x₁ x₂ u₁ u₂,
      ((S n).F₁ i).core x₁ = ((S n).G₁ i).core u₁ →
      ((S n).F₁ i).core x₂ = ((S n).G₁ i).core u₂ → x₁ = x₂ ∧ u₁ = u₂)
    (hoff : ∀ i j, i ≠ j → ∃ b : ℕ, ∀ n, b ≤ n →
      Disjoint (Set.range ((S n).F₁ i).core) (Set.range ((S n).G₁ j).core)) :
    Nonempty (Stage3CassonGeometricData P δ) := by
  classical
  let a (n : ℕ) (i : ι) : Stage3SheetPair P i := ((S n).F₁ i, (S n).G₁ i)
  have hfix : ∀ n i, Disjoint (U n) (E i) → a (n + 1) i = a n i := by
    intro n i h
    exact Prod.ext (hfixed n i h).1 (hfixed n i h).2
  obtain ⟨af, τ, ht⟩ := stage3_stabilize_locallyFinite_edits a U E hU hE hfix
  let F (i : ι) := (af i).1
  let G (i : ι) := (af i).2
  have hF (i : ι) (n : ℕ) (hn : τ i ≤ n) : (S n).F₁ i = F i :=
    congrArg Prod.fst (ht i n hn)
  have hG (i : ι) (n : ℕ) (hn : τ i ≤ n) : (S n).G₁ i = G i :=
    congrArg Prod.snd (ht i n hn)
  refine ⟨{
    F := F
    G := G
    F_small := ?_
    G_small := ?_
    FG_lf := ?_
    F_int_disj_bdy := ?_
    F_disj_bdy_ne := ?_
    G_disj_bdy := ?_
    F_bij := ?_
    G_bij := ?_
    F_dp_open := ?_
    diag := ?_
    diag_unique := ?_
    off_diag := ?_
    FG_transv := ?_
    FF_ne_balanced := ?_
    FF_self_balanced := ?_
    GG_ne_balanced := ?_
    GG_self_balanced := ?_
    no_triple := ?_ }⟩
  · intro i
    rw [← hF i (τ i) le_rfl]
    exact (S (τ i)).F₁_small i
  · intro i
    rw [← hG i (τ i) le_rfl]
    exact (S (τ i)).G₁_small i
  · refine hE_lf.subset fun i => ?_
    rw [← hF i (τ i) le_rfl, ← hG i (τ i) le_rfl]
    exact hE_sub (τ i) i
  · intro i
    rw [← hF i (τ i) le_rfl]
    exact (S (τ i)).F₁_int_disj_bdy i
  · intro i j hij
    rw [← hF i (τ i) le_rfl]
    exact (S (τ i)).F₁_disj_bdy_ne i j hij
  · intro i j
    rw [← hG i (τ i) le_rfl]
    exact (S (τ i)).G₁_disj_bdy i j
  · intro i p
    rw [← hF i (τ i) le_rfl]
    exact (S (τ i)).F₁_bij i p
  · intro i x v
    rw [← hG i (τ i) le_rfl]
    exact (S (τ i)).G₁_bij i x v
  · intro i
    rw [← hF i (τ i) le_rfl]
    exact (S (τ i)).F₁_dp_open i
  · intro i
    rw [← hF i (τ i) le_rfl, ← hG i (τ i) le_rfl]
    exact ⟨((S (τ i)).diag_dual_pt i).1.1, ((S (τ i)).diag_dual_pt i).1.2,
      ((S (τ i)).diag_dual_pt i).2⟩
  · intro i
    obtain ⟨b, hb⟩ := hdiag i
    let n := max b (τ i)
    rw [← hF i n (le_max_right _ _), ← hG i n (le_max_right _ _)]
    exact hb n (le_max_left _ _)
  · intro i j hij
    obtain ⟨b, hb⟩ := hoff i j hij
    let n := max b (max (τ i) (τ j))
    have hi : τ i ≤ n := by dsimp [n]; omega
    have hj : τ j ≤ n := by dsimp [n]; omega
    rw [← hF i n hi, ← hG j n hj]
    exact hb n (le_max_left _ _)
  · intro i j
    let n := max (τ i) (τ j)
    rw [← hF i n (le_max_left _ _), ← hG j n (le_max_right _ _)]
    exact (S n).FG_transv i j
  · intro i j hij
    let n := max (τ i) (τ j)
    rw [← hF i n (le_max_left _ _), ← hF j n (le_max_right _ _)]
    exact (S n).FF_ne_balanced i j hij
  · intro i
    rw [← hF i (τ i) le_rfl]
    exact (S (τ i)).FF_self_balanced i
  · intro i j hij
    let n := max (τ i) (τ j)
    rw [← hG i n (le_max_left _ _), ← hG j n (le_max_right _ _)]
    exact (S n).dual_off_diag_balanced i j hij
  · intro i
    rw [← hG i (τ i) le_rfl]
    exact (S (τ i)).dual_self_balanced i
  · intro a b c hab hac hbc
    let ix : SheetDom ι → ι
      | Sum.inl (i, _) => i
      | Sum.inr (i, _) => i
    let n := max (τ (ix a)) (max (τ (ix b)) (τ (ix c)))
    have hs (v : SheetDom ι) (hv : τ (ix v) ≤ n) :
        sheetCore (S n).F₁ (S n).G₁ v = sheetCore F G v := by
      rcases v with ⟨i, x⟩ | ⟨i, u⟩
      · change ((S n).F₁ i).core x = (F i).core x
        rw [hF i n hv]
      · change ((S n).G₁ i).core u = (G i).core u
        rw [hG i n hv]
    have ha : τ (ix a) ≤ n := le_max_left _ _
    have hb : τ (ix b) ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    have hc : τ (ix c) ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    rw [← hs a ha, ← hs b hb, ← hs c hc]
    exact (S n).no_triple a b c hab hac hbc

/-- Residual local-step package for a controlled Casson stage. Each step has a
fixed ambient support block, all state carriers are in fixed compact envelopes,
and the progressive invariant certifies that every diagonal is unique and every
off-diagonal pair is disjoint by some finite step. This is intentionally a
geometric hypothesis rather than an asserted construction of support blocks. -/
structure Stage3CassonIterationPlan (S₀ : Stage2BalancedDETData P δ) where
  U : ℕ → Set M
  E : ι → Set M
  U_lf : LocallyFinite U
  E_cpt : ∀ i, IsCompact (E i)
  E_lf : LocallyFinite E
  ready : ℕ → Stage2BalancedDETData P δ → Prop
  initial : ready 0 S₀
  carrier_sub : ∀ n (S : Stage2BalancedDETData P δ), ready n S → ∀ i,
    Set.range (S.F₁ i).framing ∪ Set.range (S.G₁ i).framing ⊆ E i
  local_step : ∀ n (S : Stage2BalancedDETData P δ), ready n S →
    ∃ T : Stage2BalancedDETData P δ, ready (n + 1) T ∧
      ∀ i, Disjoint (U n) (E i) → T.F₁ i = S.F₁ i ∧ T.G₁ i = S.G₁ i
  diag_done : ∀ i, ∃ b : ℕ, ∀ n, b ≤ n →
    ∀ (S : Stage2BalancedDETData P δ), ready n S → ∀ x₁ x₂ u₁ u₂,
    (S.F₁ i).core x₁ = (S.G₁ i).core u₁ →
    (S.F₁ i).core x₂ = (S.G₁ i).core u₂ → x₁ = x₂ ∧ u₁ = u₂
  off_done : ∀ i j, i ≠ j → ∃ b : ℕ, ∀ n, b ≤ n →
    ∀ (S : Stage2BalancedDETData P δ), ready n S →
      Disjoint (Set.range (S.F₁ i).core) (Set.range (S.G₁ j).core)

/-- Iterate a single localized geometric step of the plan and finalize the
actual smooth framed families from the countably many resulting states. -/
theorem stage3_casson_geometric_of_iteration_plan
    (S₀ : Stage2BalancedDETData P δ) (Q : Stage3CassonIterationPlan S₀) :
    Nonempty (Stage3CassonGeometricData P δ) := by
  classical
  let b : ∀ n, {S : Stage2BalancedDETData P δ // Q.ready n S} :=
    Nat.rec ⟨S₀, Q.initial⟩ fun n S =>
      ⟨(Q.local_step n S.1 S.2).choose, (Q.local_step n S.1 S.2).choose_spec.1⟩
  let S : ℕ → Stage2BalancedDETData P δ := fun n => (b n).1
  refine stage3_casson_finalize_of_local_edits S Q.U Q.E Q.U_lf Q.E_cpt Q.E_lf
    (fun n i => Q.carrier_sub n (S n) (b n).2 i) ?_ ?_ ?_
  · intro n i hi
    exact (Q.local_step n (b n).1 (b n).2).choose_spec.2 i hi
  · intro i
    obtain ⟨b₀, hb₀⟩ := Q.diag_done i
    exact ⟨b₀, fun n hn => hb₀ n hn (S n) (b n).2⟩
  · intro i j hij
    obtain ⟨b₀, hb₀⟩ := Q.off_done i j hij
    exact ⟨b₀, fun n hn => hb₀ n hn (S n) (b n).2⟩

end Casson

#print axioms stage3_stabilize_locallyFinite_edits
#print axioms stage3_iterate_local_step
#print axioms stage3_casson_finalize_of_local_edits
#print axioms stage3_casson_geometric_of_iteration_plan

end Poincare4DModern.Core
