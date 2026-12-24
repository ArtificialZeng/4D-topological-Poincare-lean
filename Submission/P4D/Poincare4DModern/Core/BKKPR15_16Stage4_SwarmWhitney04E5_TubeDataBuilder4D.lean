import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04E4_TubeAssemblyPushoffFin4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 04E5 — tubing data for a Whitney disc from the Casson data and one general-position bundle

Module 04E3's chain and Module 04E4's assembly need `SwarmW04ETubeData` (36 fields): the hits of a
Whitney disc `D₀` with the Casson discs `A.F`, one push-off `g p` of the dual sphere `A.G (i p)` per
hit, and the general-position facts between all of them. This module produces it.

Input: the Casson data `A` and **one explicit general-position bundle** `SwarmW04EDiscGP A D₀` for
the Whitney disc `D₀` alone (nothing about push-offs):
- regularity of `D₀` (bijective chart derivative, finitely many double points, all interior);
- `D₀` and its framed boundary miss `⋃ ∂`, the `F'` cores (boundary only) and the `G'` cores
  (boundary only);
- `D₀` meets the `F'` cores and each `G'` core in finitely many transverse points;
- `avoid_dp`: `D₀` misses every double point of the Casson family `A.F ∪ A.G`
  (codimension 4: finitely many points in each compact set);
- `dp_avoid`: the double points of `D₀` miss every `F'` and `G'` core.

Output (`swarmW04E_exists_tubeData`): a finite relevant index set `S`, the number `n` of hits and
`T : SwarmW04ETubeData P.orient A.F S D₀ n`, with push-off cores missing `⋃ ∂` and push-off
thickenings inside the dual-sphere thickenings. `swarmW04E_whitney_of_discGP` then gives the exact
`whitney k` field (Module 04E4).

Proof outline:
- `S` = the discs whose thickening meets `D₀` or the thickening of such a disc or its dual
  (local finiteness `A.FG_lf`, compactness);
- the dual spheres are thinned so their framings miss the Whitney boundary (Module 04E2);
- the family `{D₀} ∪ {F_l}_{l ∈ S}` with spheres `{G_l}_{l ∈ S}` satisfies the general-position
  invariant of Module 04E2 (`swarmW04E_initFamily`). Triple points are excluded by Casson's
  `no_triple`, `avoid_dp` and `dp_avoid` (`swarmW04E_triple_aux`);
- the push-offs come from `swarmW04E_exists_pushoffs_fin` (Module 04E4). Every field of
  `SwarmW04ETubeData` about a push-off follows from the invariant (no triple points), the
  disc-intersection bijections, Casson's `diag`/`diag_unique`/`off_diag`, or the finiteness
  tracking.

All results are unconditional (`[propext, Classical.choice, Quot.sound]`). The bundle
`SwarmW04EDiscGP` is a hypothesis; producing it for the actual A4 Whitney discs is NOT done here
(see the report: `avoid_dp` needs A4's point probes; `dp_avoid` needs a new genericity lemma).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Abstract

/-- Abstract triple-point exclusion. `isD` marks the sheets of the Whitney disc, `sph` the sphere
sheets. -/
lemma swarmW04E_triple_aux {X Y : Type*} (pt : X → Y) (act isD sph : X → Prop)
    (hDsph : ∀ s, isD s → ¬ sph s)
    (hND : ∀ s t u, act s → act t → act u → ¬ isD s → ¬ isD t → ¬ isD u → s ≠ t → s ≠ u → t ≠ u →
      pt s = pt t → pt s ≠ pt u)
    (hD1 : ∀ s t u, act t → act u → isD s → ¬ isD t → ¬ isD u → t ≠ u → pt t = pt u → pt s ≠ pt t)
    (hD2 : ∀ s t u, act u → isD s → isD t → ¬ isD u → s ≠ t → pt s = pt t → pt s ≠ pt u) :
    ∀ s₁ s₂ s₃, act s₁ → act s₂ → act s₃ → (sph s₁ ∨ sph s₂ ∨ sph s₃) → s₁ ≠ s₂ → s₁ ≠ s₃ →
      s₂ ≠ s₃ → pt s₁ = pt s₂ → pt s₁ ≠ pt s₃ := by
  intro s₁ s₂ s₃ a₁ a₂ a₃ hsph h12 h13 h23 e12 e13
  by_cases d₁ : isD s₁ <;> by_cases d₂ : isD s₂ <;> by_cases d₃ : isD s₃
  · rcases hsph with h | h | h
    · exact hDsph _ d₁ h
    · exact hDsph _ d₂ h
    · exact hDsph _ d₃ h
  · exact hD2 s₁ s₂ s₃ a₃ d₁ d₂ d₃ h12 e12 e13
  · exact hD2 s₁ s₃ s₂ a₂ d₁ d₃ d₂ h13 e13 e12
  · exact hD1 s₁ s₂ s₃ a₂ a₃ d₁ d₂ d₃ h23 (e12.symm.trans e13) e12
  · exact hD2 s₂ s₃ s₁ a₁ d₂ d₃ d₁ h23 (e12.symm.trans e13) e12.symm
  · exact hD1 s₂ s₁ s₃ a₁ a₃ d₂ d₁ d₃ h13 e13 e12.symm
  · exact hD1 s₃ s₁ s₂ a₁ a₂ d₃ d₁ d₂ h12 e12 e13.symm
  · exact hND s₁ s₂ s₃ a₁ a₂ a₃ d₁ d₂ d₃ h12 h13 h23 e12 e13

lemma swarmW04E_ne_zero_of_pm {z : ℤ} (h : z = 1 ∨ z = -1) : z ≠ 0 := by
  rcases h with h | h <;> simp [h]

end Abstract

section Builder

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}

/-- **General position of a Whitney disc `D₀` with respect to the Casson family.** -/
structure SwarmW04EDiscGP {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ) {b₀ : FramedDiskBoundary M K} (D₀ : CInfFramedDisc b₀) :
    Prop where
  bij : SwarmW04EDiscBij D₀
  dp_fin : {zz : ClosedD2 × ClosedD2 | zz.1 ≠ zz.2 ∧ D₀.core zz.1 = D₀.core zz.2}.Finite
  dp_open : ∀ z₁ z₂ : ClosedD2, z₁ ≠ z₂ → D₀.core z₁ = D₀.core z₂ →
    (z₁ : Euc 2) ∈ OpenD2 ∧ (z₂ : Euc 2) ∈ OpenD2
  bdy_avoid : ∀ z : ClosedD2, D₀.core z ∉ ⋃ l, Set.range (P.boundary l).map
  b_avoid_F : ∀ (q : attachingRegion) (l : ι) (w : ClosedD2), b₀.map q ≠ (A.F l).core w
  b_avoid_G : ∀ (q : attachingRegion) (l : ι) (u : SphereS2), b₀.map q ≠ (A.G l).core u
  hitF_fin : {q : ClosedD2 × ι × ClosedD2 | D₀.core q.1 = (A.F q.2.1).core q.2.2}.Finite
  hitF_tr : ∀ (z : ClosedD2) (l : ι) (w : ClosedD2), D₀.core z = (A.F l).core w →
    manifoldTransverseSign4D P.orient (discCoreMap4D D₀) (discCoreMap4D (A.F l))
      (z : Euc 2) (w : Euc 2) ≠ 0
  hitG_fin : ∀ l : ι, {q : ClosedD2 × SphereS2 | D₀.core q.1 = (A.G l).core q.2}.Finite
  hitG_tr : ∀ (z : ClosedD2) (l : ι) (u : SphereS2), D₀.core z = (A.G l).core u →
    manifoldTransverseSign4D P.orient (discCoreMap4D D₀) (sphereLocalCoreMap4D (A.G l) u)
      (z : Euc 2) (sphereLocalCoord4D u) ≠ 0
  avoid_dp : ∀ (z : ClosedD2) (a b : SheetDom ι), a ≠ b →
    sheetCore A.F A.G a = sheetCore A.F A.G b → D₀.core z ≠ sheetCore A.F A.G a
  dp_avoid : ∀ z₁ z₂ : ClosedD2, z₁ ≠ z₂ → D₀.core z₁ = D₀.core z₂ →
    ∀ a : SheetDom ι, D₀.core z₁ ≠ sheetCore A.F A.G a

omit [SecondCountableTopology M] in
lemma swarmW04E_isCompact_range_disc {K₁ : Set M} {b : FramedDiskBoundary M K₁}
    (D : CInfFramedDisc b) : IsCompact (Set.range D.framing) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact isCompact_range D.framing.continuous

omit [SecondCountableTopology M] in
lemma swarmW04E_isCompact_range_sphere (G : CInfFramedSphere M K) :
    IsCompact (Set.range G.framing) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact isCompact_range G.framing.continuous

/-- **The relevant finite index set.** Every disc whose thickening meets `C₀` is in `S`; every disc
outside `S` has thickening and dual thickening disjoint from those of every disc meeting `C₀`. -/
theorem swarmW04E_exists_relevant {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ) {C₀ : Set M} (hC₀ : IsCompact C₀) :
    ∃ S : Finset ι,
      (∀ l, (Set.range (A.F l).framing ∩ C₀).Nonempty → l ∈ S) ∧
      (∀ l j, l ∉ S → (Set.range (A.F j).framing ∩ C₀).Nonempty →
        Disjoint (Set.range (A.F l).framing ∪ Set.range (A.G l).framing)
          (Set.range (A.F j).framing ∪ Set.range (A.G j).framing)) := by
  classical
  set U : ι → Set M := fun l => Set.range (A.F l).framing ∪ Set.range (A.G l).framing with hU
  have hUc : ∀ l, IsCompact (U l) := fun l =>
    (swarmW04E_isCompact_range_disc (A.F l)).union (swarmW04E_isCompact_range_sphere (A.G l))
  have hI₀ : {l | (U l ∩ C₀).Nonempty}.Finite := A.FG_lf.finite_nonempty_inter_compact hC₀
  set C₁ : Set M := C₀ ∪ ⋃ l ∈ {l | (U l ∩ C₀).Nonempty}, U l with hC₁
  have hC₁c : IsCompact C₁ := hC₀.union (hI₀.isCompact_biUnion fun l _ => hUc l)
  have hS₁ : {l | (U l ∩ C₁).Nonempty}.Finite := A.FG_lf.finite_nonempty_inter_compact hC₁c
  refine ⟨hS₁.toFinset, fun l hl => ?_, fun l j hl hj => ?_⟩
  · rw [Set.Finite.mem_toFinset]
    obtain ⟨v, hv1, hv2⟩ := hl
    exact ⟨v, Or.inl hv1, Or.inl hv2⟩
  · rw [Set.Finite.mem_toFinset] at hl
    rw [Set.disjoint_left]
    intro v hv hv'
    apply hl
    obtain ⟨w, hw1, hw2⟩ := hj
    exact ⟨v, hv, Or.inr (mem_iUnion₂.mpr ⟨j, ⟨w, Or.inl hw1, hw2⟩, hv'⟩)⟩

/-- Thin dual spheres whose framings miss a compact set that their cores miss. -/
theorem swarmW04E_exists_thinDuals {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ) {C : Set M} (hC : IsCompact C)
    (hcore : ∀ l (u : SphereS2), (A.G l).core u ∉ C) :
    ∃ Gt : ι → CInfFramedSphere M K,
      (∀ l y, (Gt l).core y = (A.G l).core y) ∧
      (∀ l, sphereLocalCoreMap4D (Gt l) = sphereLocalCoreMap4D (A.G l)) ∧
      (∀ l, Set.range (Gt l).framing ⊆ Set.range (A.G l).framing) ∧
      (∀ l, SwarmW04ESphereBij (Gt l)) ∧
      (∀ l, Disjoint (Set.range (Gt l).framing) C) := by
  have h : ∀ l, ∃ G' : CInfFramedSphere M K,
      (∀ y, G'.core y = (A.G l).core y) ∧
      sphereLocalCoreMap4D G' = sphereLocalCoreMap4D (A.G l) ∧
      Set.range G'.framing ⊆ Set.range (A.G l).framing ∧
      SwarmW04ESphereBij G' ∧ Disjoint (Set.range G'.framing) C := by
    intro l
    have hd : Disjoint (Set.range (A.G l).core) C := by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩; exact hcore l u
    obtain ⟨s, hs, hs1, hdisj⟩ := swarmW04E_exists_thinSphere_avoid (A.G l) hC hd
    exact ⟨swarmW04EThinSphere (A.G l) hs hs1, swarmW04EThinSphere_core (A.G l) hs hs1,
      swarmW04EThinSphere_localCore (A.G l) hs hs1, swarmW04EThinSphere_range_subset (A.G l) hs hs1,
      swarmW04EThinSphere_bij (A.G l) hs hs1 (A.G_bij l), hdisj⟩
  choose Gt h1 h2 h3 h4 h5 using h
  exact ⟨Gt, h1, h2, h3, h4, h5⟩

/-- The disc family `{D₀} ∪ {F_l}_{l ∈ S}`. -/
def swarmW04EDd {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ) {b₀ : FramedDiskBoundary M K} (D₀ : CInfFramedDisc b₀)
    (S : Finset ι) : Option {l // l ∈ S} → SwarmW04EDiscPack M K
  | none => ⟨b₀, D₀⟩
  | some l => ⟨P.boundary l.1, A.F l.1⟩

/-- The sphere family: original (thinned) duals in `inl`, push-off slots in `inr`. -/
def swarmW04EGs {S : Finset ι} {n : ℕ} (Gt : ι → CInfFramedSphere M K)
    (src : Fin n → {l // l ∈ S}) : {l // l ∈ S} ⊕ Fin n → CInfFramedSphere M K
  | Sum.inl l => Gt l.1
  | Sum.inr p => Gt (src p).1

/-- Casson sheet of a non-Whitney sheet of the family. -/
def swarmW04EToSD {S : Finset ι} {n : ℕ} :
    SwarmW04ESheet (Option {l // l ∈ S}) ({l // l ∈ S} ⊕ Fin n) → Option (SheetDom ι)
  | Sum.inl (none, _) => none
  | Sum.inl (some l, x) => some (Sum.inl (l.1, x))
  | Sum.inr (Sum.inl l, y) => some (Sum.inr (l.1, y))
  | Sum.inr (Sum.inr _, _) => none

lemma swarmW04EToSD_inj {S : Finset ι} {n : ℕ}
    {s t : SwarmW04ESheet (Option {l // l ∈ S}) ({l // l ∈ S} ⊕ Fin n)} {c : SheetDom ι}
    (hs : swarmW04EToSD s = some c) (ht : swarmW04EToSD t = some c) : s = t := by
  rcases s with ⟨_ | ⟨l, hl⟩, x⟩ | ⟨⟨l, hl⟩ | p, y⟩ <;>
    rcases t with ⟨_ | ⟨l', hl'⟩, x'⟩ | ⟨⟨l', hl'⟩ | p', y'⟩ <;>
    simp only [swarmW04EToSD, Option.some.injEq, reduceCtorEq] at hs ht <;>
    subst ht <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at hs <;>
    obtain ⟨rfl, rfl⟩ := hs <;> rfl

/-- **The initial general-position family.** -/
theorem swarmW04E_initFamily {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ) {b₀ : FramedDiskBoundary M K} {D₀ : CInfFramedDisc b₀}
    (hGP : SwarmW04EDiscGP A D₀) (S : Finset ι) {n : ℕ}
    (Gt : ι → CInfFramedSphere M K)
    (hGt_core : ∀ l y, (Gt l).core y = (A.G l).core y)
    (hGt_loc : ∀ l, sphereLocalCoreMap4D (Gt l) = sphereLocalCoreMap4D (A.G l))
    (hGt_rng : ∀ l, Set.range (Gt l).framing ⊆ Set.range (A.G l).framing)
    (hGt_bij : ∀ l, SwarmW04ESphereBij (Gt l))
    (hGt_b : ∀ l, Disjoint (Set.range (Gt l).framing) (Set.range b₀.map))
    (src : Fin n → {l // l ∈ S}) :
    SwarmW04EGenFamily P.orient (swarmW04EDd A D₀ S) (swarmW04EGs Gt src)
      (swarmW04EActUpTo 0) := by
  classical
  set Dd := swarmW04EDd A D₀ S with hDd
  set Gs := swarmW04EGs Gt src with hGs
  -- sheet points of non-Whitney active sheets are Casson sheet points
  have hSD : ∀ s : SwarmW04ESheet (Option {l // l ∈ S}) ({l // l ∈ S} ⊕ Fin n),
      swarmW04ESheetAct (swarmW04EActUpTo 0) s → (¬ ∃ z, s = Sum.inl (none, z)) →
      ∃ c, swarmW04EToSD s = some c ∧ swarmW04ESheetCore Dd Gs s = sheetCore A.F A.G c := by
    rintro (⟨_ | l, x⟩ | ⟨l | p, y⟩) hact hD
    · exact absurd ⟨x, rfl⟩ hD
    · exact ⟨Sum.inl (l.1, x), rfl, rfl⟩
    · exact ⟨Sum.inr (l.1, y), rfl, hGt_core l.1 y⟩
    · exact absurd hact (Nat.not_lt_zero _)
  refine ⟨fun a => ?_, fun b hb => ?_, fun a b hb => ?_, fun a b x y hb heq => ?_,
    fun b₁ b₂ y₁ y₂ hb₁ hb₂ hne heq => ?_, ?_⟩
  · rcases a with _ | l
    · exact hGP.bij
    · exact A.F_bij l.1
  · rcases b with l | p
    · exact hGt_bij l.1
    · exact absurd hb (Nat.not_lt_zero _)
  · rcases b with l | p
    · rcases a with _ | l'
      · exact hGt_b l.1
      · exact (A.G_disj_bdy l.1 l'.1).mono_left (hGt_rng l.1)
    · exact absurd hb (Nat.not_lt_zero _)
  · rcases b with l | p
    · rcases a with _ | l'
      · change D₀.core x = (Gt l.1).core y at heq
        rw [hGt_core] at heq
        change manifoldTransverseSign4D P.orient (discCoreMap4D D₀)
          (sphereLocalCoreMap4D (Gt l.1) y) x.1 (sphereLocalCoord4D y) ≠ 0
        rw [hGt_loc]
        exact hGP.hitG_tr x l.1 y heq
      · change (A.F l'.1).core x = (Gt l.1).core y at heq
        rw [hGt_core] at heq
        change manifoldTransverseSign4D P.orient (discCoreMap4D (A.F l'.1))
          (sphereLocalCoreMap4D (Gt l.1) y) x.1 (sphereLocalCoord4D y) ≠ 0
        rw [hGt_loc]
        exact A.FG_transv l'.1 l.1 x y heq
    · exact absurd hb (Nat.not_lt_zero _)
  · rcases b₁ with l₁ | p₁
    · rcases b₂ with l₂ | p₂
      · change (Gt l₁.1).core y₁ = (Gt l₂.1).core y₂ at heq
        rw [hGt_core, hGt_core] at heq
        change manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (Gt l₁.1) y₁)
          (sphereLocalCoreMap4D (Gt l₂.1) y₂) (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0
        rw [hGt_loc, hGt_loc]
        by_cases hl : l₁ = l₂
        · subst hl
          have hy : y₁ ≠ y₂ := fun h => hne (by rw [h])
          exact swarmW04E_ne_zero_of_pm ((A.GG_self_balanced l₁.1).2.1 (y₁, y₂) ⟨hy, heq⟩)
        · have hl' : l₁.1 ≠ l₂.1 := fun h => hl (Subtype.ext h)
          exact swarmW04E_ne_zero_of_pm ((A.GG_ne_balanced l₁.1 l₂.1 hl').2.1 (y₁, y₂) heq)
      · exact absurd hb₂ (Nat.not_lt_zero _)
    · exact absurd hb₁ (Nat.not_lt_zero _)
  · refine swarmW04E_triple_aux (swarmW04ESheetCore Dd Gs) (swarmW04ESheetAct (swarmW04EActUpTo 0))
      (fun s => ∃ z, s = Sum.inl (none, z)) swarmW04EIsSph ?_ ?_ ?_ ?_
    · rintro s ⟨z, rfl⟩ h; exact h
    · intro s t u as at' au ds dt du hst hsu htu e
      obtain ⟨cs, hcs, ps⟩ := hSD s as ds
      obtain ⟨ct, hct, pt'⟩ := hSD t at' dt
      obtain ⟨cu, hcu, pu⟩ := hSD u au du
      have h1 : cs ≠ ct := fun h => hst (swarmW04EToSD_inj hcs (h ▸ hct))
      have h2 : cs ≠ cu := fun h => hsu (swarmW04EToSD_inj hcs (h ▸ hcu))
      have h3 : ct ≠ cu := fun h => htu (swarmW04EToSD_inj hct (h ▸ hcu))
      rw [ps, pu]
      exact A.no_triple cs ct cu h1 h2 h3 (ps ▸ pt' ▸ e)
    · rintro s t u at' au ⟨z, rfl⟩ dt du htu e
      obtain ⟨ct, hct, pt'⟩ := hSD t at' dt
      obtain ⟨cu, hcu, pu⟩ := hSD u au du
      have h3 : ct ≠ cu := fun h => htu (swarmW04EToSD_inj hct (h ▸ hcu))
      rw [pt']
      exact hGP.avoid_dp z ct cu h3 (pt' ▸ pu ▸ e)
    · rintro s t u au ⟨z₁, rfl⟩ ⟨z₂, rfl⟩ du hst e
      obtain ⟨cu, hcu, pu⟩ := hSD u au du
      have hz : z₁ ≠ z₂ := fun h => hst (by rw [h])
      rw [pu]
      exact hGP.dp_avoid z₁ z₂ hz e cu

/-- **Tubing data from the Casson data and the general-position bundle of `D₀`.** -/
theorem swarmW04E_exists_tubeData {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ) {b₀ : FramedDiskBoundary M K} {D₀ : CInfFramedDisc b₀}
    (hGP : SwarmW04EDiscGP A D₀) :
    ∃ (S : Finset ι) (n : ℕ) (T : SwarmW04ETubeData P.orient A.F S D₀ n),
      (∀ (p : Fin n) (w : SphereS2), (T.g p).core w ∉ ⋃ l, Set.range (P.boundary l).map) ∧
      (∀ p : Fin n, Set.range (T.g p).framing ⊆ Set.range (A.G (T.i p)).framing) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  -- the relevant finite index set
  obtain ⟨S, hS_in, hS_out⟩ := swarmW04E_exists_relevant A (swarmW04E_isCompact_range_disc D₀)
  -- thin duals missing the Whitney boundary
  have hAc : IsCompact (attachingRegion : Set StandardHandle) :=
    (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp hAc
  have hbc : IsCompact (Set.range b₀.map) := isCompact_range b₀.isEmbedding.continuous
  obtain ⟨Gt, hGt_core, hGt_loc, hGt_rng, hGt_bij, hGt_b⟩ := swarmW04E_exists_thinDuals A hbc
    (fun l u hu => by obtain ⟨q, hq⟩ := hu; exact hGP.b_avoid_G q l u hq)
  -- enumeration of the hits
  obtain ⟨n, y, i, x, hit_eq, hit_all', hyix⟩ : ∃ (n : ℕ) (y : Fin n → ClosedD2) (i : Fin n → ι)
      (x : Fin n → ClosedD2), (∀ p, D₀.core (y p) = (A.F (i p)).core (x p)) ∧
      (∀ z l w, D₀.core z = (A.F l).core w → ∃ p, z = y p ∧ l = i p ∧ w = x p) ∧
      (∀ p q, y p = y q → i p = i q → x p = x q → p = q) := by
    have := hGP.hitF_fin.to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {q : ClosedD2 × ι × ClosedD2 |
      D₀.core q.1 = (A.F q.2.1).core q.2.2}
    refine ⟨n, fun p => (e.symm p).1.1, fun p => (e.symm p).1.2.1, fun p => (e.symm p).1.2.2,
      fun p => (e.symm p).2, fun z l w h => ⟨e ⟨(z, l, w), h⟩, by simp⟩, fun p q h1 h2 h3 => ?_⟩
    refine e.symm.injective (Subtype.ext ?_)
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hFmeet : ∀ p, (Set.range (A.F (i p)).framing ∩ Set.range D₀.framing).Nonempty := fun p =>
    ⟨D₀.core (y p), by rw [hit_eq p]; exact (A.F (i p)).range_core_subset ⟨_, rfl⟩,
      D₀.range_core_subset ⟨_, rfl⟩⟩
  have i_mem : ∀ p, i p ∈ S := fun p => hS_in (i p) (hFmeet p)
  set src : Fin n → {l // l ∈ S} := fun p => ⟨i p, i_mem p⟩ with hsrc_def
  -- the initial family and the push-offs
  have hF0 := swarmW04E_initFamily A hGP S Gt hGt_core hGt_loc hGt_rng hGt_bij hGt_b src
  have hGG : ∀ l l' : {l // l ∈ S}, l ≠ l' → {ww : SphereS2 × SphereS2 |
      (swarmW04EGs Gt src (Sum.inl l)).core ww.1 =
        (swarmW04EGs Gt src (Sum.inl l')).core ww.2}.Finite := fun l l' hne =>
    (A.GG_ne_balanced l.1 l'.1 (fun h => hne (Subtype.ext h))).1.subset fun ww hww => by
      change (Gt l.1).core ww.1 = (Gt l'.1).core ww.2 at hww
      change (A.G l.1).core ww.1 = (A.G l'.1).core ww.2
      rw [← hGt_core, ← hGt_core]; exact hww
  have hGself : ∀ l : {l // l ∈ S}, {ww : SphereS2 × SphereS2 | ww.1 ≠ ww.2 ∧
      (swarmW04EGs Gt src (Sum.inl l)).core ww.1 =
        (swarmW04EGs Gt src (Sum.inl l)).core ww.2}.Finite := fun l =>
    (A.GG_self_balanced l.1).1.subset fun ww hww => by
      obtain ⟨hne, hww⟩ := hww
      change (Gt l.1).core ww.1 = (Gt l.1).core ww.2 at hww
      refine ⟨hne, ?_⟩
      rw [← hGt_core, ← hGt_core]; exact hww
  obtain ⟨Gs', hI⟩ := swarmW04E_exists_pushoffs_fin hF0 src hGG hGself
  set g : Fin n → CInfFramedSphere M K := fun p => Gs' (Sum.inr p) with hg_def
  have hg_sub : ∀ p, Set.range (g p).framing ⊆ Set.range (A.G (i p)).framing := fun p =>
    (hI.rng p p.2).trans (hGt_rng (i p))
  have hg_core : ∀ p w, (g p).core w ∈ Set.range (A.G (i p)).framing := fun p w =>
    hg_sub p ((g p).range_core_subset ⟨w, rfl⟩)
  have hg_bdy' : ∀ p (w : SphereS2), (g p).core w ∉ ⋃ l, Set.range (P.boundary l).map := by
    intro p w hb
    obtain ⟨l, hl⟩ := mem_iUnion.mp hb
    exact Set.disjoint_left.mp (A.G_disj_bdy (i p) l) (hg_core p w) hl
  -- discs outside `S` miss every push-off
  have hout : ∀ p l, l ∉ S → ∀ (w : SphereS2) (z : ClosedD2), (A.F l).core z ≠ (g p).core w := by
    intro p l hl w z h
    exact Set.disjoint_left.mp (hS_out l (i p) hl (hFmeet p))
      (Or.inl ((A.F l).range_core_subset ⟨z, rfl⟩)) (Or.inr (h ▸ hg_core p w))
  -- the unique point of `F_{i p} ∩ g p`
  have hdiag : ∀ p, ∃ q : ClosedD2 × SphereS2, (A.F (i p)).core q.1 = (g p).core q.2 ∧
      ∀ q' : ClosedD2 × SphereS2, (A.F (i p)).core q'.1 = (g p).core q'.2 → q' = q := by
    intro p
    obtain ⟨E⟩ := hI.disc p p.2 (some (src p))
    obtain ⟨x₀, u₀, h₀⟩ := A.diag (i p)
    have h₀' : (A.F (i p)).core x₀ = (Gt (i p)).core u₀ := by rw [hGt_core]; exact h₀
    let q₀ : {q : ClosedD2 × SphereS2 | (swarmW04EDd A D₀ S (some (src p))).2.core q.1 =
        (swarmW04EGs Gt src (Sum.inl (src p))).core q.2} := ⟨(x₀, u₀), h₀'⟩
    refine ⟨(E q₀).1, (E q₀).2, fun q' hq' => ?_⟩
    set t := E.symm ⟨q', hq'⟩ with ht_def
    have ht : (A.F (i p)).core t.1.1 = (A.G (i p)).core t.1.2 := by
      have := t.2
      change (A.F (i p)).core t.1.1 = (Gt (i p)).core t.1.2 at this
      rw [this, hGt_core]
    obtain ⟨h1, h2⟩ := A.diag_unique (i p) _ _ _ _ ht h₀
    have htq : t = q₀ := Subtype.ext (Prod.ext h1 h2)
    have : (⟨q', hq'⟩ : {q : ClosedD2 × SphereS2 |
        (swarmW04EDd A D₀ S (some (src p))).2.core q.1 = (Gs' (Sum.inr p)).core q.2}) = E q₀ := by
      rw [← htq, ht_def, Equiv.apply_symm_apply]
    exact congrArg Subtype.val this
  choose qd hqd hqdu using hdiag
  -- no-triple-point applications
  have act_g : ∀ (p : Fin n) (w : SphereS2), swarmW04ESheetAct (swarmW04EActUpTo n)
      (Sum.inr (Sum.inr p, w) : SwarmW04ESheet (Option {l // l ∈ S}) ({l // l ∈ S} ⊕ Fin n)) :=
    fun p _ => p.2
  have nt := hI.gen.nt
  refine ⟨S, n, {
    y := y
    i := i
    x := x
    g := g
    u := fun p => (qd p).2
    xe := fun p => (qd p).1
    F_bij := fun l => A.F_bij l
    F_dp_open := fun l w₁ w₂ hne h =>
      ⟨mem_ball_zero_iff.mpr (A.F_dp_open l w₁ w₂ hne h).1,
        mem_ball_zero_iff.mpr (A.F_dp_open l w₁ w₂ hne h).2⟩
    F_dp_fin := fun l => (A.FF_self_balanced l).1
    F_F_fin := fun l l' hne => (A.FF_ne_balanced l l' hne).1
    S_rel := fun p l hl => (hS_out l (i p) hl (hFmeet p)).mono
      ((A.F l).range_core_subset.trans Set.subset_union_left) Set.subset_union_left
    i_mem := i_mem
    D₀_bij := hGP.bij
    D₀_dp_fin := hGP.dp_fin
    D₀_dp_open := hGP.dp_open
    hit_eq := hit_eq
    hit_all := fun z l w h => let ⟨p, hz, _, _⟩ := hit_all' z l w h; ⟨p, hz⟩
    y_inj := ?_
    y_open := fun p => swarmW04E_core_open_of_not_bdy D₀ fun ⟨q, hq⟩ =>
      hGP.b_avoid_F q (i p) (x p) (hq.trans (hit_eq p))
    x_open := fun p => swarmW04E_core_open_of_not_bdy (A.F (i p)) fun ⟨q, hq⟩ =>
      hGP.bdy_avoid (y p) (mem_iUnion.mpr ⟨i p, ⟨q, hq.trans (hit_eq p).symm⟩⟩)
    hit_tr := fun p => hGP.hitF_tr (y p) (i p) (x p) (hit_eq p)
    hit_simple := ?_
    D₀_dp_F := fun z₁ z₂ l w hne heq => hGP.dp_avoid z₁ z₂ hne heq (Sum.inl (l, w))
    g_bij := fun p => hI.gen.sbij (Sum.inr p) p.2
    g_hit := fun p => (hqd p).symm
    g_tr := fun p => hI.gen.trDS (some (src p)) (Sum.inr p) (qd p).1 (qd p).2 p.2 (hqd p)
    g_unique := ?_
    xe_open := fun p => swarmW04E_core_open_of_not_bdy (A.F (i p)) fun ⟨q, hq⟩ =>
      hg_bdy' p (qd p).2 (mem_iUnion.mpr ⟨i p, ⟨q, hq.trans (hqd p)⟩⟩)
    xe_simple_F := ?_
    xe_simple_D := fun p z heq => nt (Sum.inr (Sum.inr p, (qd p).2))
      (Sum.inl (some (src p), (qd p).1)) (Sum.inl (none, z)) (act_g p _) trivial trivial
      (Or.inl trivial) (by simp) (by simp) (by simp) (hqd p).symm heq.symm
    xe_simple_g := fun p q w hqp heq => nt (Sum.inr (Sum.inr p, (qd p).2))
      (Sum.inl (some (src p), (qd p).1)) (Sum.inr (Sum.inr q, w)) (act_g p _) trivial (act_g q _)
      (Or.inl trivial) (by simp)
      (fun h => hqp (by simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact h.1.symm))
      (by simp) (hqd p).symm heq.symm
    g_avoid_hits := fun p q w heq => nt (Sum.inl (none, y p)) (Sum.inl (some (src p), x p))
      (Sum.inr (Sum.inr q, w)) trivial trivial (act_g q _) (Or.inr (Or.inr trivial)) (by simp)
      (by simp) (by simp) (hit_eq p) heq.symm
    g_D₀_fin := ?_
    g_self_fin := fun p => hI.self_fin p p.2
    g_g_fin := fun p q hpq => hI.push_fin p q p.2 q.2 hpq
    g_bdy := fun p w hb => Set.disjoint_left.mp (hI.gen.disj none (Sum.inr p) p.2)
      ((g p).range_core_subset ⟨w, rfl⟩) hb }, hg_bdy', hg_sub⟩
  · -- `y_inj`
    intro p q hpq
    by_contra hne
    have hsheet : (Sum.inl (i p, x p) : SheetDom ι) ≠ Sum.inl (i q, x q) := by
      intro h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      exact hne (hyix p q hpq h.1 h.2)
    exact hGP.avoid_dp (y p) _ _ hsheet
      (show (A.F (i p)).core (x p) = (A.F (i q)).core (x q) by
        rw [← hit_eq p, ← hit_eq q, hpq]) (hit_eq p)
  · -- `hit_simple`
    intro p l w hne heq
    have hsheet : (Sum.inl (i p, x p) : SheetDom ι) ≠ Sum.inl (l, w) := by
      intro h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      exact hne (by rw [h.1, h.2])
    exact hGP.avoid_dp (y p) _ _ hsheet
      (show (A.F (i p)).core (x p) = (A.F l).core w by rw [← hit_eq p, heq]) (hit_eq p)
  · -- `g_unique`
    intro p l w z h
    by_cases hl : l ∈ S
    · by_cases hli : l = i p
      · subst hli
        have := hqdu p (z, w) h.symm
        exact ⟨rfl, congrArg Prod.snd this, congrArg Prod.fst this⟩
      · exfalso
        obtain ⟨E⟩ := hI.disc p p.2 (some ⟨l, hl⟩)
        have hmem : (A.F l).core z = (Gs' (Sum.inr p)).core w := h.symm
        set t := E.symm ⟨(z, w), hmem⟩
        have ht : (A.F l).core t.1.1 = (A.G (i p)).core t.1.2 := by
          have := t.2
          change (A.F l).core t.1.1 = (Gt (i p)).core t.1.2 at this
          rw [this, hGt_core]
        exact Set.disjoint_left.mp (A.off_diag l (i p) hli) ⟨t.1.1, rfl⟩ ⟨t.1.2, ht.symm⟩
    · exact absurd h.symm (hout p l hl w z)
  · -- `xe_simple_F`
    intro p l w hne heq
    by_cases hl : l ∈ S
    · refine nt (Sum.inr (Sum.inr p, (qd p).2)) (Sum.inl (some (src p), (qd p).1))
        (Sum.inl (some ⟨l, hl⟩, w)) (act_g p _) trivial trivial (Or.inl trivial) (by simp)
        (by simp) (fun h => ?_) (hqd p).symm heq.symm
      simp only [Sum.inl.injEq, Prod.mk.injEq, Option.some.injEq, Subtype.mk.injEq, hsrc_def] at h
      exact hne (by rw [h.1, h.2])
    · exact hout p l hl _ w heq
  · -- `g_D₀_fin`
    intro p
    obtain ⟨E⟩ := hI.disc p p.2 none
    have hsrcfin : {q : ClosedD2 × SphereS2 | (swarmW04EDd A D₀ S none).2.core q.1 =
        (swarmW04EGs Gt src (Sum.inl (src p))).core q.2}.Finite :=
      (hGP.hitG_fin (i p)).subset fun q hq => by
        change D₀.core q.1 = (Gt (i p)).core q.2 at hq
        change D₀.core q.1 = (A.G (i p)).core q.2
        rw [hq, hGt_core]
    exact swarmW04E_finite_swap (swarmW04E_finite_of_equiv hsrcfin ⟨E⟩)

/-- **End to end: the exact `whitney k` field from the general-position bundle.** For a Whitney
disc `D₀` on `b₀` (obstacle `K`) in general position with respect to the Casson family, and a framed
boundary `b_W` on the same map typed for `stage3WhitneyObstacle P A.F`, there is
`W : CInfFramedDisc b_W` with bijective chart derivative and finitely many double points, all
interior, whose thickening lies in `D₀`'s thickening and the thickenings of finitely many Casson
discs and duals, each of which meets `D₀`'s thickening. -/
theorem swarmW04E_whitney_of_discGP {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ) {b₀ : FramedDiskBoundary M K} {D₀ : CInfFramedDisc b₀}
    (hGP : SwarmW04EDiscGP A D₀)
    (b_W : FramedDiskBoundary M (stage3WhitneyObstacle P A.F)) (hmap : ∀ p, b_W.map p = b₀.map p) :
    ∃ W : CInfFramedDisc b_W, SwarmW04EDiscBij W ∧
      (∀ z₁ z₂ : ClosedD2, z₁ ≠ z₂ → W.core z₁ = W.core z₂ →
        (z₁ : Euc 2) ∈ OpenD2 ∧ (z₂ : Euc 2) ∈ OpenD2) ∧
      {zz : ClosedD2 × ClosedD2 | zz.1 ≠ zz.2 ∧ W.core zz.1 = W.core zz.2}.Finite ∧
      ∃ I : Set ι, I.Finite ∧
        (∀ l ∈ I, (Set.range (A.F l).framing ∩ Set.range D₀.framing).Nonempty) ∧
        Set.range W.framing ⊆ Set.range D₀.framing ∪
          ⋃ l ∈ I, (Set.range (A.F l).framing ∪ Set.range (A.G l).framing) := by
  obtain ⟨S, n, T, hgb, hgs⟩ := swarmW04E_exists_tubeData A hGP
  obtain ⟨W, hb, hdo, hdf, hr⟩ :=
    swarmW04E_whitney_of_tubeData A T b_W hmap hGP.bdy_avoid hgb
  refine ⟨W, hb, hdo, hdf, Set.range T.i, Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨D₀.core (T.y p), by rw [T.hit_eq p]; exact (A.F (T.i p)).range_core_subset ⟨_, rfl⟩,
      D₀.range_core_subset ⟨_, rfl⟩⟩
  · intro v hv
    rcases hr hv with h | h
    · exact Or.inl h
    · obtain ⟨p, hp⟩ := mem_iUnion.mp h
      refine Or.inr (mem_iUnion₂.mpr ⟨T.i p, ⟨p, rfl⟩, ?_⟩)
      rcases hp with h' | h'
      · exact Or.inl h'
      · exact Or.inr (hgs p h')

end Builder

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarmW04E_triple_aux
#print axioms Poincare4DModern.Core.swarmW04E_exists_relevant
#print axioms Poincare4DModern.Core.swarmW04E_exists_thinDuals
#print axioms Poincare4DModern.Core.swarmW04E_initFamily
#print axioms Poincare4DModern.Core.swarmW04E_exists_tubeData
#print axioms Poincare4DModern.Core.swarmW04E_whitney_of_discGP
