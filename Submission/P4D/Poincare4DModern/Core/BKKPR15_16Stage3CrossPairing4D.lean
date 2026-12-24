import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Basic.Finite.Sigma

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- No triple points means that the tagged sphere preimage at any disc-sphere
intersection is unique once the tagged disc preimage is fixed. -/
lemma Stage2BalancedDETData.cross_sphere_preimage_unique
    (S : Stage2BalancedDETData P δ) {i : ι} {x : ClosedD2}
    {j j' : ι} {u u' : SphereS2}
    (h : (S.F₁ i).core x = (S.G₁ j).core u)
    (h' : (S.F₁ i).core x = (S.G₁ j').core u') :
    (j, u) = (j', u') := by
  classical
  by_contra hne
  exact S.no_triple (Sum.inl (i, x)) (Sum.inr (j, u)) (Sum.inr (j', u'))
    (by simp) (by simp) (fun heq => hne (Sum.inr.inj heq)) h h'

/-- The corresponding uniqueness on a tagged sphere. -/
lemma Stage2BalancedDETData.cross_disc_preimage_unique
    (S : Stage2BalancedDETData P δ) {j : ι} {u : SphereS2}
    {i i' : ι} {x x' : ClosedD2}
    (h : (S.F₁ i).core x = (S.G₁ j).core u)
    (h' : (S.F₁ i').core x' = (S.G₁ j).core u) :
    (i, x) = (i', x') := by
  classical
  by_contra hne
  exact S.no_triple (Sum.inr (j, u)) (Sum.inl (i, x)) (Sum.inl (i', x'))
    (by simp) (by simp) (fun heq => hne (Sum.inl.inj heq)) h.symm h'.symm

/-- At a disc-sphere intersection the disc parameter is strictly interior. -/
lemma Stage2BalancedDETData.cross_disc_interior
    (S : Stage2BalancedDETData P δ) {i j : ι} {x : ClosedD2} {u : SphereS2}
    (h : (S.F₁ i).core x = (S.G₁ j).core u) :
    (x : Euc 2) ∈ OpenD2 := by
  apply mem_ball_zero_iff.mpr
  refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) fun heq => ?_
  let p : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩),
    mem_sphere_zero_iff_norm.mpr heq⟩
  exact Set.disjoint_left.mp (S.G₁_disj_bdy j i)
    (h ▸ (S.G₁ j).range_core_subset ⟨u, rfl⟩) ⟨p, ((S.F₁ i).agrees_boundary p).symm⟩

/-- One opposite-sign pair in the mixed intersection locus. The distinguished
positive diagonal intersection is not used, even as a parameter on either sheet. -/
structure Stage3CrossWhitneyPair (S : Stage2BalancedDETData P δ) where
  disc : ι
  sphere : ι
  discPoint : Bool → ClosedD2
  spherePoint : Bool → SphereS2
  same_image : ∀ s, (S.F₁ disc).core (discPoint s) = (S.G₁ sphere).core (spherePoint s)
  signed : ∀ s, manifoldTransverseSign4D P.orient
    (discCoreMap4D (S.F₁ disc)) (sphereLocalCoreMap4D (S.G₁ sphere) (spherePoint s))
    (discPoint s).1 (sphereLocalCoord4D (spherePoint s)) = signToInt s
  disc_interior : ∀ s, (discPoint s : Euc 2) ∈ OpenD2
  disc_away_diag : ∀ s, discPoint s ≠ (S.diag_dual_pt disc).1.1
  sphere_away_diag : ∀ s, spherePoint s ≠ (S.diag_dual_pt sphere).1.2

/-- Actual cross-intersection pairing of the Stage 2 balanced families.
Every non-distinguished mixed intersection occurs in a paired label. The two
tagged endpoint maps are injective, and each disc or sphere has only finitely
many incident labels; these are the finiteness and distinctness conditions for
constructing Whitney boundary arcs on each parameter surface. -/
theorem exists_stage3_cross_whitney_pairs
    (S : Stage2BalancedDETData P δ) :
    ∃ (κ : Type) (pair : κ → Stage3CrossWhitneyPair S),
      (∀ (i j : ι) (x : ClosedD2) (u : SphereS2),
        (S.F₁ i).core x = (S.G₁ j).core u →
        (i = j → (x, u) ≠ (S.diag_dual_pt i).1) →
        ∃ k s, ((pair k).disc, (pair k).discPoint s) = (i, x) ∧
          ((pair k).sphere, (pair k).spherePoint s) = (j, u)) ∧
      Function.Injective (fun p : κ × Bool => ((pair p.1).disc, (pair p.1).discPoint p.2)) ∧
      Function.Injective (fun p : κ × Bool => ((pair p.1).sphere, (pair p.1).spherePoint p.2)) ∧
      (∀ i : ι, {k : κ | (pair k).disc = i}.Finite) ∧
      (∀ j : ι, {k : κ | (pair k).sphere = j}.Finite) := by
  classical
  let D (i j : ι) : Set (ClosedD2 × SphereS2) :=
    {p | (S.F₁ i).core p.1 = (S.G₁ j).core p.2 ∧
      (i = j → p ≠ (S.diag_dual_pt i).1)}
  let sig (i j : ι) (p : ClosedD2 × SphereS2) :=
    manifoldTransverseSign4D P.orient (discCoreMap4D (S.F₁ i))
      (sphereLocalCoreMap4D (S.G₁ j) p.2) p.1.1 (sphereLocalCoord4D p.2)
  have hD (i j : ι) : IsAlgebraicallyBalanced (D i j) (sig i j) := by
    by_cases hij : i = j
    · subst j
      have heq : D i i = {p : ClosedD2 × SphereS2 | (S.F₁ i).core p.1 = (S.G₁ i).core p.2} \
          {(S.diag_dual_pt i).1} := by
        ext p; simp [D]
      rw [heq]
      exact S.diag_rest_balanced i
    · have heq : D i j = {p : ClosedD2 × SphereS2 | (S.F₁ i).core p.1 = (S.G₁ j).core p.2} := by
        ext p; simp [D, hij]
      rw [heq]
      exact S.off_diag_balanced i j hij
  let Pos (i j : ι) := {p : ClosedD2 × SphereS2 // p ∈ D i j ∧ sig i j p = 1}
  let Neg (i j : ι) := {p : ClosedD2 × SphereS2 // p ∈ D i j ∧ sig i j p = -1}
  let e (i j : ι) : Pos i j ≃ Neg i j := (hD i j).2.2.some
  let κ := Σ i : ι, Σ j : ι, Pos i j
  let pt (k : κ) (s : Bool) : ClosedD2 × SphereS2 :=
    if s then k.2.2.1 else (e k.1 k.2.1 k.2.2).1
  have hpt (k : κ) (s : Bool) : pt k s ∈ D k.1 k.2.1 := by
    cases s
    · simpa [pt] using (e k.1 k.2.1 k.2.2).2.1
    · simpa [pt] using k.2.2.2.1
  have hsign (k : κ) (s : Bool) : sig k.1 k.2.1 (pt k s) = signToInt s := by
    cases s
    · simpa [pt, signToInt] using (e k.1 k.2.1 k.2.2).2.2
    · simpa [pt, signToInt] using k.2.2.2.2
  have hhit (k : κ) (s : Bool) :
      (S.F₁ k.1).core (pt k s).1 = (S.G₁ k.2.1).core (pt k s).2 :=
    (hpt k s).1
  have hdisc_diag (k : κ) (s : Bool) : (pt k s).1 ≠ (S.diag_dual_pt k.1).1.1 := by
    intro heq
    have heq' : (S.F₁ k.1).core (pt k s).1 = (S.G₁ k.1).core (S.diag_dual_pt k.1).1.2 := by
      rw [heq]
      exact (S.diag_dual_pt k.1).2
    have hother := S.cross_sphere_preimage_unique (hhit k s) heq'
    exact (hpt k s).2 (congrArg Prod.fst hother).symm
      (Prod.ext heq (congrArg (fun a : ι × SphereS2 => a.2) hother))
  have hsphere_diag (k : κ) (s : Bool) : (pt k s).2 ≠ (S.diag_dual_pt k.2.1).1.2 := by
    intro heq
    have heq' : (S.F₁ k.2.1).core (S.diag_dual_pt k.2.1).1.1 =
        (S.G₁ k.2.1).core (pt k s).2 := by
      rw [heq]
      exact (S.diag_dual_pt k.2.1).2
    have hother := S.cross_disc_preimage_unique (hhit k s) heq'
    have hij : k.1 = k.2.1 := congrArg Prod.fst hother
    have hp : (pt k s) = (S.diag_dual_pt k.2.1).1 :=
      Prod.ext (congrArg (fun a : ι × ClosedD2 => a.2) hother) heq
    exact (hpt k s).2 hij (hp.trans (congrArg (fun j => (S.diag_dual_pt j).1) hij).symm)
  let pair (k : κ) : Stage3CrossWhitneyPair S :=
    { disc := k.1
      sphere := k.2.1
      discPoint := fun s => (pt k s).1
      spherePoint := fun s => (pt k s).2
      same_image := hhit k
      signed := hsign k
      disc_interior := fun s => S.cross_disc_interior (hhit k s)
      disc_away_diag := hdisc_diag k
      sphere_away_diag := hsphere_diag k }
  have hlabel (k l : κ) (s t : Bool)
      (hi : k.1 = l.1) (hj : k.2.1 = l.2.1) (hp : pt k s = pt l t) :
      (k, s) = (l, t) := by
    rcases k with ⟨i, j, p⟩
    rcases l with ⟨i', j', q⟩
    change i = i' at hi
    change j = j' at hj
    subst i'
    subst j'
    have he : signToInt s = signToInt t := by
      calc
        signToInt s = sig i j (pt ⟨i, j, p⟩ s) := (hsign (⟨i, j, p⟩ : κ) s).symm
        _ = sig i j (pt ⟨i, j, q⟩ t) := congrArg (sig i j) hp
        _ = signToInt t := hsign (⟨i, j, q⟩ : κ) t
    have hst : s = t := by
      cases s <;> cases t <;> simp [signToInt] at he ⊢
    subst t
    cases s
    · change (e i j p).1 = (e i j q).1 at hp
      have hpq : p = q := (e i j).injective (Subtype.ext hp)
      subst q
      rfl
    · change p.1 = q.1 at hp
      have hpq : p = q := Subtype.ext hp
      subst q
      rfl
  have hfin_pos (i j : ι) : Finite (Pos i j) :=
    ((hD i j).1.subset (show {p | p ∈ D i j ∧ sig i j p = 1} ⊆ D i j from
      fun _ hp => hp.1)).to_subtype
  let A (i : ι) := Set.range (S.F₁ i).framing ∪ Set.range (S.G₁ i).framing
  let J (i : ι) : Set ι := {j | (A j ∩ A i).Nonempty}
  have hJ (i : ι) : (J i).Finite :=
    S.FG_lf.finite_nonempty_inter_compact
      ((isCompact_range (S.F₁ i).framing.continuous).union
        (isCompact_range (S.G₁ i).framing.continuous))
  have hmeet (i j : ι) (p : Pos i j) : j ∈ J i ∧ i ∈ J j := by
    have hEq : (S.F₁ i).core p.1.1 = (S.G₁ j).core p.1.2 := p.2.1.1
    have hi : (S.F₁ i).core p.1.1 ∈ A i :=
      Or.inl ((S.F₁ i).range_core_subset ⟨_, rfl⟩)
    have hj : (S.F₁ i).core p.1.1 ∈ A j :=
      Or.inr ((S.G₁ j).range_core_subset ⟨_, hEq.symm⟩)
    exact ⟨⟨_, hj, hi⟩, ⟨_, hi, hj⟩⟩
  have hfin_disc (i : ι) : {k : κ | k.1 = i}.Finite := by
    letI : Finite (J i) := (hJ i).to_subtype
    letI : ∀ j : J i, Finite (Pos i j.1) := fun j => hfin_pos i j.1
    let f (q : Σ j : J i, Pos i j.1) : κ := ⟨i, q.1.1, q.2⟩
    refine (Set.finite_range f).subset ?_
    rintro ⟨a, j, p⟩ hp
    change a = i at hp
    subst a
    exact ⟨⟨⟨j, (hmeet i j p).1⟩, p⟩, rfl⟩
  have hfin_sphere (j : ι) : {k : κ | k.2.1 = j}.Finite := by
    letI : Finite (J j) := (hJ j).to_subtype
    letI : ∀ i : J j, Finite (Pos i.1 j) := fun i => hfin_pos i.1 j
    let f (q : Σ i : J j, Pos i.1 j) : κ := ⟨q.1.1, j, q.2⟩
    refine (Set.finite_range f).subset ?_
    rintro ⟨i, b, p⟩ hp
    change b = j at hp
    subst b
    exact ⟨⟨⟨i, (hmeet i j p).2⟩, p⟩, rfl⟩
  refine ⟨κ, pair, ?_, ?_, ?_, hfin_disc, hfin_sphere⟩
  · intro i j x u heq hne
    have hm : (x, u) ∈ D i j := ⟨heq, hne⟩
    rcases (hD i j).2.1 (x, u) hm with hpos | hneg
    · let k : κ := ⟨i, j, ⟨(x, u), hm, hpos⟩⟩
      exact ⟨k, true, rfl, rfl⟩
    · let q : Neg i j := ⟨(x, u), hm, hneg⟩
      let k : κ := ⟨i, j, (e i j).symm q⟩
      refine ⟨k, false, ?_, ?_⟩
      · change (i, ((e i j) ((e i j).symm q)).1.1) = (i, x)
        rw [Equiv.apply_symm_apply]
      · change (j, ((e i j) ((e i j).symm q)).1.2) = (j, u)
        rw [Equiv.apply_symm_apply]
  · rintro ⟨k, s⟩ ⟨l, t⟩ heq
    change (k.1, (pt k s).1) = (l.1, (pt l t).1) at heq
    have hi : k.1 = l.1 := congrArg Prod.fst heq
    have hx : (pt k s).1 = (pt l t).1 := congrArg (fun a : ι × ClosedD2 => a.2) heq
    have h' : (S.F₁ k.1).core (pt k s).1 = (S.G₁ l.2.1).core (pt l t).2 := by
      rw [hi, hx]
      exact hhit l t
    have hj := S.cross_sphere_preimage_unique (hhit k s) h'
    exact hlabel k l s t hi (congrArg Prod.fst hj) (Prod.ext hx (congrArg (fun a : ι × SphereS2 => a.2) hj))
  · rintro ⟨k, s⟩ ⟨l, t⟩ heq
    change (k.2.1, (pt k s).2) = (l.2.1, (pt l t).2) at heq
    have hj : k.2.1 = l.2.1 := congrArg Prod.fst heq
    have hu : (pt k s).2 = (pt l t).2 := congrArg (fun a : ι × SphereS2 => a.2) heq
    have h' : (S.F₁ l.1).core (pt l t).1 = (S.G₁ k.2.1).core (pt k s).2 := by
      rw [hj, hu]
      exact hhit l t
    have hi := S.cross_disc_preimage_unique (hhit k s) h'
    exact hlabel k l s t (congrArg Prod.fst hi) hj (Prod.ext (congrArg (fun a : ι × ClosedD2 => a.2) hi) hu)

#print axioms exists_stage3_cross_whitney_pairs

end Poincare4DModern.Core
