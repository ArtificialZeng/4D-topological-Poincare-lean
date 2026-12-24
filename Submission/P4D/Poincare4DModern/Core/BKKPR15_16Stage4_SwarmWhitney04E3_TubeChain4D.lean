import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04E2_PushoffFamily4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 04E3 — tubing all intersection points of a Whitney disc with the `F'` cores

The Whitney disc `D₀` of a pair meets the `F'` cores in finitely many transverse points
`D₀ (y p) = F_{i p} (x p)`. Each point is removed by the library move
`disc_tube_along_guiding_arc_4d` (Stage 2 pipe tubing along a guiding arc in `F_{i p}`, ending in a
push-off `g p` of the dual sphere of `F_{i p}`). The move keeps the bijective chart derivative of
the disc, so no `SmoothPipeTubingData` has to be built by hand (Module 04C's route is superseded).

`SwarmW04ETubeData` lists the general-position facts used at the hits (they come from the Casson data,
from the general position of `D₀`, and from the push-off family of Module 04E2).
`swarmW04E_tube_chain` performs the `n` tubings one after the other and returns a disc `D` on the SAME
framed boundary with:
- bijective chart derivative at every handle point;
- core disjoint from EVERY `F` core;
- finitely many double points, all in the open disc;
- thickening inside `D₀`'s thickening, the `F_{i p}` thickenings and the push-off thickenings;
- core inside `D₀`'s core, the INTERIOR images `F_{i p}.framing '' handleInterior` (the tube pieces)
  and the push-off cores. So the core avoids every set that these three avoid (e.g. `K ∪ ⋃ ∂`).

All results are unconditional given the data (`[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Helpers

lemma swarmW04E_sign_congr_nhds
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {α₁ α₂ β : Euc 2 → M} {x y : Euc 2} (hα : α₁ =ᶠ[𝓝 x] α₂) :
    manifoldTransverseSign4D orient α₁ β x y = manifoldTransverseSign4D orient α₂ β x y := by
  unfold manifoldTransverseSign4D
  have hx : α₁ x = α₂ x := hα.eq_of_nhds
  rw [hx]
  unfold transverseSign
  have hfd1 : fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₁) x = fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₂) x :=
    (hα.fun_comp (chartAt Euc4 (α₂ x))).fderiv_eq
  simp only [transverseDiffMap, hfd1]
  rfl

/-- Finite self-coincidence set ⇒ finite fibres. -/
lemma swarmW04E_fiber_finite {X Y : Type*} (f : X → Y)
    (hQ : {zz : X × X | zz.1 ≠ zz.2 ∧ f zz.1 = f zz.2}.Finite) (v : Y) : {z | f z = v}.Finite := by
  by_cases hne : {z | f z = v}.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    refine ((hQ.image Prod.fst).insert z₀).subset fun z hz => ?_
    by_cases h : z = z₀
    · exact Or.inl h
    · exact Or.inr ⟨(z, z₀), ⟨h, (hz : f z = v).trans hz₀.symm⟩, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne]; exact Set.finite_empty

lemma swarmW04E_preimage_finite {X Y : Type*} (f : X → Y)
    (hQ : {zz : X × X | zz.1 ≠ zz.2 ∧ f zz.1 = f zz.2}.Finite) {V : Set Y} (hV : V.Finite) :
    (f ⁻¹' V).Finite := by
  have : f ⁻¹' V = ⋃ v ∈ V, {z | f z = v} := by ext z; simp
  rw [this]
  exact hV.biUnion fun v _ => swarmW04E_fiber_finite f hQ v

lemma swarmW04E_core_open_of_not_bdy {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {x : ClosedD2} (h : D.core x ∉ Set.range b.map) : (x : Euc 2) ∈ OpenD2 := by
  rw [OpenD2, mem_ball_zero_iff]
  refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) fun heq => h ?_
  exact ⟨⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr heq⟩,
    (D.agrees_boundary _).symm⟩

end Helpers

section Data

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- The general-position data used by the tubing chain. -/
structure SwarmW04ETubeData (orient : SmoothOrientation4D M) {K : Set M} {ι : Type}
    {bF : ι → FramedDiskBoundary M K} (F : ∀ i, CInfFramedDisc (bF i)) (S : Finset ι)
    {b₀ : FramedDiskBoundary M K} (D₀ : CInfFramedDisc b₀) (n : ℕ) where
  y : Fin n → ClosedD2
  i : Fin n → ι
  x : Fin n → ClosedD2
  g : Fin n → CInfFramedSphere M K
  u : Fin n → SphereS2
  xe : Fin n → ClosedD2
  F_bij : ∀ l, SwarmW04EDiscBij (F l)
  F_dp_open : ∀ l (w₁ w₂ : ClosedD2), w₁ ≠ w₂ → (F l).core w₁ = (F l).core w₂ →
    (w₁ : Euc 2) ∈ OpenD2 ∧ (w₂ : Euc 2) ∈ OpenD2
  F_dp_fin : ∀ l, {ww : ClosedD2 × ClosedD2 | ww.1 ≠ ww.2 ∧ (F l).core ww.1 = (F l).core ww.2}.Finite
  F_F_fin : ∀ l l', l ≠ l' → {ww : ClosedD2 × ClosedD2 | (F l).core ww.1 = (F l').core ww.2}.Finite
  S_rel : ∀ p l, l ∉ S → Disjoint (Set.range (F l).core) (Set.range (F (i p)).framing)
  i_mem : ∀ p, i p ∈ S
  D₀_bij : SwarmW04EDiscBij D₀
  D₀_dp_fin : {zz : ClosedD2 × ClosedD2 | zz.1 ≠ zz.2 ∧ D₀.core zz.1 = D₀.core zz.2}.Finite
  D₀_dp_open : ∀ z₁ z₂ : ClosedD2, z₁ ≠ z₂ → D₀.core z₁ = D₀.core z₂ →
    (z₁ : Euc 2) ∈ OpenD2 ∧ (z₂ : Euc 2) ∈ OpenD2
  hit_eq : ∀ p, D₀.core (y p) = (F (i p)).core (x p)
  hit_all : ∀ (z : ClosedD2) l (w : ClosedD2), D₀.core z = (F l).core w → ∃ p, z = y p
  y_inj : Function.Injective y
  y_open : ∀ p, (y p : Euc 2) ∈ OpenD2
  x_open : ∀ p, (x p : Euc 2) ∈ OpenD2
  hit_tr : ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D₀) (discCoreMap4D (F (i p)))
    (y p : Euc 2) (x p : Euc 2) ≠ 0
  hit_simple : ∀ p l (w : ClosedD2), (l, w) ≠ (i p, x p) → (F l).core w ≠ D₀.core (y p)
  D₀_dp_F : ∀ (z₁ z₂ : ClosedD2) l (w : ClosedD2), z₁ ≠ z₂ → D₀.core z₁ = D₀.core z₂ →
    D₀.core z₁ ≠ (F l).core w
  g_bij : ∀ p, SwarmW04ESphereBij (g p)
  g_hit : ∀ p, (g p).core (u p) = (F (i p)).core (xe p)
  g_tr : ∀ p, manifoldTransverseSign4D orient (discCoreMap4D (F (i p)))
    (sphereLocalCoreMap4D (g p) (u p)) (xe p : Euc 2) (sphereLocalCoord4D (u p)) ≠ 0
  g_unique : ∀ p l (w : SphereS2) (z : ClosedD2), (g p).core w = (F l).core z →
    l = i p ∧ w = u p ∧ z = xe p
  xe_open : ∀ p, (xe p : Euc 2) ∈ OpenD2
  xe_simple_F : ∀ p l (w : ClosedD2), (l, w) ≠ (i p, xe p) → (F l).core w ≠ (g p).core (u p)
  xe_simple_D : ∀ p (z : ClosedD2), D₀.core z ≠ (g p).core (u p)
  xe_simple_g : ∀ p q (w : SphereS2), q ≠ p → (g q).core w ≠ (g p).core (u p)
  g_avoid_hits : ∀ p q (w : SphereS2), (g q).core w ≠ D₀.core (y p)
  g_D₀_fin : ∀ p, {wz : SphereS2 × ClosedD2 | (g p).core wz.1 = D₀.core wz.2}.Finite
  g_self_fin : ∀ p, {ww : SphereS2 × SphereS2 | ww.1 ≠ ww.2 ∧ (g p).core ww.1 = (g p).core ww.2}.Finite
  g_g_fin : ∀ p q, p ≠ q → {ww : SphereS2 × SphereS2 | (g p).core ww.1 = (g q).core ww.2}.Finite
  g_bdy : ∀ p (w : SphereS2), (g p).core w ∉ Set.range b₀.map

end Data

section Chain

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {orient : SmoothOrientation4D M} {K : Set M} {ι : Type}
  {bF : ι → FramedDiskBoundary M K} {F : ∀ i, CInfFramedDisc (bF i)} {S : Finset ι}
  {b₀ : FramedDiskBoundary M K} {D₀ : CInfFramedDisc b₀} {n : ℕ}

/-- The state of the tubing chain after the first `m` hits. -/
structure SwarmW04EChainState (T : SwarmW04ETubeData orient F S D₀ n) (m : ℕ)
    (D : CInfFramedDisc b₀) : Prop where
  bij : SwarmW04EDiscBij D
  balls : ∃ ρ : Fin n → ℝ,
    (∀ p : Fin n, p.1 < m → 0 < ρ p ∧ Metric.closedBall (T.y p : Euc 2) (ρ p) ⊆ OpenD2) ∧
    (∀ p q : Fin n, p.1 < m → q ≠ p → (T.y q : Euc 2) ∉ Metric.closedBall (T.y p : Euc 2) (ρ p)) ∧
    (∀ p q : Fin n, p.1 < m → q.1 < m → p ≠ q →
      Disjoint (Metric.closedBall (T.y p : Euc 2) (ρ p)) (Metric.closedBall (T.y q : Euc 2) (ρ q))) ∧
    (∀ z : ClosedD2, (∀ p : Fin n, p.1 < m → ρ p < ‖(z : Euc 2) - T.y p‖) → D.core z = D₀.core z)
  rng : ∃ Tu : Fin n → Set M,
    (∀ p q : Fin n, p ≠ q → Disjoint (Tu p) (Set.range (T.g q).core)) ∧
    (∀ p : Fin n, Tu p ⊆ (F (T.i p)).framing '' handleInterior) ∧
    ∀ z : ClosedD2, D.core z ∈ Set.range D₀.core ∪ (⋃ p ∈ {p : Fin n | p.1 < m}, Tu p) ∪
      ⋃ p ∈ {p : Fin n | p.1 < m}, Set.range (T.g p).core
  clean : ∀ (z : ClosedD2) l (w : ClosedD2), D.core z = (F l).core w → ∃ q : Fin n, m ≤ q.1 ∧ z = T.y q
  dp_fin : {zz : ClosedD2 × ClosedD2 | zz.1 ≠ zz.2 ∧ D.core zz.1 = D.core zz.2}.Finite
  dp_open : ∀ z₁ z₂ : ClosedD2, z₁ ≠ z₂ → D.core z₁ = D.core z₂ →
    (z₁ : Euc 2) ∈ OpenD2 ∧ (z₂ : Euc 2) ∈ OpenD2
  frange : Set.range D.framing ⊆ Set.range D₀.framing ∪
    ⋃ p ∈ {p : Fin n | p.1 < m}, (Set.range (F (T.i p)).framing ∪ Set.range (T.g p).framing)

theorem SwarmW04EChainState.zero (T : SwarmW04ETubeData orient F S D₀ n) :
    SwarmW04EChainState T 0 D₀ := by
  refine ⟨T.D₀_bij, ⟨fun _ => 1, fun p hp => absurd hp (Nat.not_lt_zero _),
    fun p q hp => absurd hp (Nat.not_lt_zero _), fun p q hp => absurd hp (Nat.not_lt_zero _),
    fun z _ => rfl⟩, ⟨fun _ => ∅, fun _ _ _ => Set.empty_disjoint _, fun _ => Set.empty_subset _,
      fun z => Or.inl (Or.inl ⟨z, rfl⟩)⟩,
    fun z l w h => ?_, T.D₀_dp_fin, T.D₀_dp_open, fun _ h => Or.inl h⟩
  obtain ⟨p, rfl⟩ := T.hit_all z l w h
  exact ⟨p, Nat.zero_le _, rfl⟩

theorem SwarmW04EChainState.step (T : SwarmW04ETubeData orient F S D₀ n) {m : ℕ} (hm : m < n)
    {D : CInfFramedDisc b₀} (hS : SwarmW04EChainState T m D) :
    ∃ D' : CInfFramedDisc b₀, SwarmW04EChainState T (m + 1) D' := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  set p₀ : Fin n := ⟨m, hm⟩ with hp₀_def
  set l₀ : ι := T.i p₀ with hl₀_def
  set F₀ := F l₀ with hF₀_def
  set yc : Euc 2 := (T.y p₀ : Euc 2) with hyc_def
  obtain ⟨ρ, hρ1, hρ2, hρ3, hρout⟩ := hS.balls
  obtain ⟨Tu, hTu, hTuI, hTu_mem⟩ := hS.rng
  have hlt_ne : ∀ p : Fin n, p.1 < m → p ≠ p₀ := fun p hp h => by
    rw [h] at hp; exact lt_irrefl m hp
  -- the closed set that the new ball must avoid
  set B : Set (Euc 2) := (⋃ p ∈ {p : Fin n | p.1 < m}, Metric.closedBall (T.y p : Euc 2) (ρ p)) ∪
      ((fun q : Fin n => (T.y q : Euc 2)) '' {q | q ≠ p₀}) with hB_def
  have hB_closed : IsClosed B :=
    ((Set.toFinite _).isClosed_biUnion fun p _ => isClosed_closedBall).union
      ((Set.toFinite _).image _).isClosed
  have hyB : yc ∉ B := by
    rintro (h | ⟨q, hq, hqe⟩)
    · obtain ⟨p, hp, hmem⟩ := mem_iUnion₂.mp h
      exact hρ2 p p₀ hp (hlt_ne p hp).symm hmem
    · exact hq (T.y_inj (Subtype.ext hqe))
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.mp hB_closed.isOpen_compl yc hyB
  -- the neighbourhood of `yc` where `D = D₀`
  have hnear : ∀ u ∈ Metric.ball yc r, ∀ p : Fin n, p.1 < m → ρ p < ‖u - (T.y p : Euc 2)‖ := by
    intro u hu p hp
    have hnot : u ∉ Metric.closedBall (T.y p : Euc 2) (ρ p) := fun hc =>
      hrB hu (Or.inl (mem_iUnion₂.mpr ⟨p, hp, hc⟩))
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
    exact hnot
  -- the finite avoided set `Z` in the parameter disc of `F₀`
  set Zdp : Set (Euc 2) := (fun ww : ClosedD2 × ClosedD2 => (ww.1 : Euc 2)) ''
    {ww | ww.1 ≠ ww.2 ∧ F₀.core ww.1 = F₀.core ww.2} with hZdp
  set ZFF : Set (Euc 2) := ⋃ l ∈ S.erase l₀, (fun ww : ClosedD2 × ClosedD2 => (ww.1 : Euc 2)) ''
    {ww | F₀.core ww.1 = (F l).core ww.2} with hZFF
  set Zg : Set (Euc 2) := (fun q : Fin n => (T.xe q : Euc 2)) '' {q | q ≠ p₀ ∧ T.i q = l₀} with hZg
  set ZD : Set (Euc 2) := (fun q : Fin n => (T.x q : Euc 2)) '' {q | q ≠ p₀ ∧ T.i q = l₀} with hZD
  set Z : Set (Euc 2) := Zdp ∪ ZFF ∪ Zg ∪ ZD with hZ_def
  have hZ_fin : Z.Finite := by
    refine (((T.F_dp_fin l₀).image _).union ?_).union ((Set.toFinite _).image _) |>.union
      ((Set.toFinite _).image _)
    exact (Finset.finite_toSet _).biUnion fun l hl =>
      (T.F_F_fin l₀ l (Finset.ne_of_mem_erase hl).symm).image _
  have hcl : ∀ w : Euc 2, w ∈ OpenD2 → w ∈ ClosedD2 := fun w hw => Metric.ball_subset_closedBall hw
  have hdcm : ∀ (w : Euc 2) (hw : w ∈ ClosedD2), discCoreMap4D F₀ w = F₀.core ⟨w, hw⟩ :=
    fun w hw => discCoreMap4D_eq_core F₀ ⟨w, hw⟩
  -- the start and end points are not avoided
  have hxs_Z : (T.x p₀ : Euc 2) ∉ Z := by
    rintro (((h | h) | h) | h)
    · obtain ⟨ww, ⟨hne, heq⟩, hw1⟩ := h
      have h1 : ww.1 = T.x p₀ := Subtype.ext hw1
      rw [h1] at hne heq
      exact T.hit_simple p₀ l₀ ww.2 (fun h => hne (congrArg Prod.snd h).symm)
        (heq.symm.trans (T.hit_eq p₀).symm)
    · obtain ⟨l, hl, ww, heq, hw1⟩ := mem_iUnion₂.mp h
      have h1 : ww.1 = T.x p₀ := Subtype.ext hw1
      have heq : F₀.core ww.1 = (F l).core ww.2 := heq
      rw [h1] at heq
      exact T.hit_simple p₀ l ww.2 (fun h => Finset.ne_of_mem_erase hl (congrArg Prod.fst h))
        (heq.symm.trans (T.hit_eq p₀).symm)
    · obtain ⟨q, ⟨hq, hqi⟩, hqe⟩ := h
      have h1 : T.xe q = T.x p₀ := Subtype.ext hqe
      have h2 : (T.g q).core (T.u q) = D₀.core (T.y p₀) := by
        rw [T.g_hit q, hqi, h1, ← T.hit_eq p₀]
      exact T.g_avoid_hits p₀ q (T.u q) h2
    · obtain ⟨q, ⟨hq, hqi⟩, hqe⟩ := h
      have h1 : T.x q = T.x p₀ := Subtype.ext hqe
      have hyne : T.y q ≠ T.y p₀ := fun h => hq (T.y_inj h)
      have h2 : D₀.core (T.y q) = D₀.core (T.y p₀) := by
        rw [T.hit_eq q, T.hit_eq p₀, hqi, h1]
      exact T.D₀_dp_F (T.y q) (T.y p₀) l₀ (T.x p₀) hyne h2 (h2.trans (T.hit_eq p₀))
  have hxe_Z : (T.xe p₀ : Euc 2) ∉ Z := by
    rintro (((h | h) | h) | h)
    · obtain ⟨ww, ⟨hne, heq⟩, hw1⟩ := h
      have h1 : ww.1 = T.xe p₀ := Subtype.ext hw1
      rw [h1] at hne heq
      exact T.xe_simple_F p₀ l₀ ww.2 (fun h => hne (congrArg Prod.snd h).symm)
        (heq.symm.trans (T.g_hit p₀).symm)
    · obtain ⟨l, hl, ww, heq, hw1⟩ := mem_iUnion₂.mp h
      have h1 : ww.1 = T.xe p₀ := Subtype.ext hw1
      have heq : F₀.core ww.1 = (F l).core ww.2 := heq
      rw [h1] at heq
      exact T.xe_simple_F p₀ l ww.2 (fun h => Finset.ne_of_mem_erase hl (congrArg Prod.fst h))
        (heq.symm.trans (T.g_hit p₀).symm)
    · obtain ⟨q, ⟨hq, hqi⟩, hqe⟩ := h
      have h1 : T.xe q = T.xe p₀ := Subtype.ext hqe
      exact T.xe_simple_g p₀ q (T.u q) hq (by rw [T.g_hit q, T.g_hit p₀, hqi, h1])
    · obtain ⟨q, ⟨hq, hqi⟩, hqe⟩ := h
      have h1 : T.x q = T.xe p₀ := Subtype.ext hqe
      exact T.xe_simple_D p₀ (T.y q) (by rw [T.hit_eq q, T.g_hit p₀, hqi, h1])
  have hx_ne : (T.x p₀ : Euc 2) ≠ (T.xe p₀ : Euc 2) := by
    intro h
    have h1 : T.x p₀ = T.xe p₀ := Subtype.ext h
    exact T.g_avoid_hits p₀ p₀ (T.u p₀) (by rw [T.g_hit p₀, ← h1, T.hit_eq p₀])
  -- `F₀` has no other preimage on the arc region
  have hF_strong : ∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2, F₀.core x₂ = discCoreMap4D F₀ x₁ →
      (x₂ : Euc 2) = x₁ := by
    rintro x₁ ⟨hx1o, hx1Z⟩ x₂ heq
    by_contra hne
    rw [hdcm x₁ (hcl x₁ hx1o)] at heq
    exact hx1Z (Or.inl (Or.inl (Or.inl ⟨(⟨x₁, hcl x₁ hx1o⟩, x₂),
      ⟨fun h => hne (congrArg Subtype.val h).symm, heq.symm⟩, rfl⟩)))
  have hF_arc_inj : ∀ x₁ x₂ : Euc 2, x₁ ∈ OpenD2 \ Z → x₂ ∈ OpenD2 \ Z →
      discCoreMap4D F₀ x₁ = discCoreMap4D F₀ x₂ → x₁ = x₂ := by
    intro x₁ x₂ hx1 hx2 heq
    have := hF_strong x₂ hx2 ⟨x₁, hcl x₁ hx1.1⟩ (by rw [← hdcm x₁ (hcl x₁ hx1.1)]; exact heq)
    exact this
  have hF_no_self : ∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2, F₀.core x₂ = discCoreMap4D F₀ x₁ →
      x₂.1 = x₁ ∨ x₂.1 = yc := fun x₁ hx₁ x₂ heq => Or.inl (hF_strong x₁ hx₁ x₂ heq)
  -- `D` meets the arc region only at the hit
  have hD_avoid : ∀ z : ClosedD2, D.core z ∈ discCoreMap4D F₀ '' (OpenD2 \ Z) → z.1 = yc := by
    rintro z ⟨w, ⟨hwo, hwZ⟩, hw⟩
    rw [hdcm w (hcl w hwo)] at hw
    obtain ⟨q, hqm, rfl⟩ := hS.clean z l₀ ⟨w, hcl w hwo⟩ hw.symm
    by_cases hq : q = p₀
    · rw [hq]
    · exfalso
      have hqm' : m < q.1 := lt_of_le_of_ne hqm fun h => hq (Fin.ext h.symm)
      have hout : ∀ p : Fin n, p.1 < m → ρ p < ‖(T.y q : Euc 2) - T.y p‖ := by
        intro p hp
        have hnot := hρ2 p q hp (fun h => by subst h; omega)
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
        exact hnot
      have hval : F₀.core ⟨w, hcl w hwo⟩ = (F (T.i q)).core (T.x q) := by
        rw [hw, hρout _ hout, T.hit_eq q]
      by_cases hiq : T.i q = l₀
      · -- same sheet: `w` is the parameter of another hit
        rw [hiq] at hval
        by_cases hwx : (⟨w, hcl w hwo⟩ : ClosedD2) = T.x q
        · exact hwZ (Or.inr ⟨q, ⟨hq, hiq⟩, by show (T.x q : Euc 2) = w; rw [← hwx]⟩)
        · exact hwZ (Or.inl (Or.inl (Or.inl ⟨(⟨w, hcl w hwo⟩, T.x q), ⟨hwx, hval⟩, rfl⟩)))
      · exact hwZ (Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨T.i q,
          Finset.mem_erase.mpr ⟨hiq, T.i_mem q⟩, ⟨(⟨w, hcl w hwo⟩, T.x q), hval, rfl⟩⟩))))
  have hg_only : ∀ w : SphereS2, (T.g p₀).core w ∈ discCoreMap4D F₀ '' (OpenD2 \ Z) →
      w = T.u p₀ := by
    rintro w ⟨v, ⟨hvo, _⟩, hv⟩
    rw [hdcm v (hcl v hvo)] at hv
    exact (T.g_unique p₀ l₀ w ⟨v, hcl v hvo⟩ hv.symm).2.1
  -- the compact set avoided by the tube
  set C_avoid : Set M := (⋃ l ∈ S.erase l₀, Set.range (F l).core) ∪
      ⋃ q ∈ {q : Fin n | q ≠ p₀}, Set.range (T.g q).core with hC_def
  have hC_cpt : IsCompact C_avoid :=
    ((Finset.finite_toSet _).isCompact_biUnion fun l _ => isCompact_range (F l).core.continuous).union
      ((Set.toFinite _).isCompact_biUnion fun q _ => isCompact_range (T.g q).core.continuous)
  have hC_disj : Disjoint (discCoreMap4D F₀ '' (OpenD2 \ Z)) C_avoid := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, ⟨hwo, hwZ⟩, rfl⟩ hC
    rw [hdcm w (hcl w hwo)] at hC
    rcases hC with h | h
    · obtain ⟨l, hl, v, hv⟩ := mem_iUnion₂.mp h
      exact hwZ (Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨l, hl, ⟨(⟨w, hcl w hwo⟩, v), hv.symm, rfl⟩⟩))))
    · obtain ⟨q, hq, v, hv⟩ := mem_iUnion₂.mp h
      obtain ⟨hli, -, hz⟩ := T.g_unique q l₀ v ⟨w, hcl w hwo⟩ hv
      exact hwZ (Or.inl (Or.inr ⟨q, ⟨hq, hli.symm⟩, by show (T.xe q : Euc 2) = w; rw [← hz]⟩))
  -- transversality and coincidence at the hit
  have hDF_eq : discCoreMap4D D yc = discCoreMap4D F₀ (T.x p₀ : Euc 2) := by
    rw [discCoreMap4D_eq_core D (T.y p₀), discCoreMap4D_eq_core F₀ (T.x p₀),
      hρout _ (hnear yc (Metric.mem_ball_self hr)), T.hit_eq p₀]
  have hgerm : discCoreMap4D D =ᶠ[𝓝 yc] discCoreMap4D D₀ := by
    have hU : Metric.ball yc r ∩ OpenD2 ∈ 𝓝 yc :=
      Filter.inter_mem (Metric.ball_mem_nhds yc hr) (Metric.isOpen_ball.mem_nhds (T.y_open p₀))
    filter_upwards [hU] with u hu
    rw [discCoreMap4D_eq_core D ⟨u, hcl u hu.2⟩, discCoreMap4D_eq_core D₀ ⟨u, hcl u hu.2⟩]
    exact hρout _ (hnear u hu.1)
  have hDF_tr : manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D F₀) yc
      (T.x p₀ : Euc 2) ≠ 0 := by
    rw [swarmW04E_sign_congr_nhds orient hgerm]; exact T.hit_tr p₀
  have hgF_eq : (T.g p₀).core (T.u p₀) = discCoreMap4D F₀ (T.xe p₀ : Euc 2) := by
    rw [discCoreMap4D_eq_core F₀ (T.xe p₀)]; exact T.g_hit p₀
  -- the move
  obtain ⟨D', ρ₀, r_in, r_out, flip_b, K_arc, U_tube, hρ₀, hρ₀cap, hball, hr_in, hr_io, hr_out,
      hKc, hKZ, hxsK, hxeK, hU, hUC, hbij', hout', hin', hinj', htube', hsep1, hsep2, hsepF, hrng',
      -⟩ :=
    disc_tube_along_guiding_arc_4d orient F₀ (T.F_bij l₀) D hS.bij (T.g p₀) (T.g_bij p₀)
      (T.x_open p₀) (T.xe_open p₀) hx_ne hZ_fin hxs_Z hxe_Z (T.y_open p₀)
      hDF_eq hDF_tr (T.u p₀) hgF_eq (T.g_tr p₀) hF_arc_inj hF_no_self (Or.inl hD_avoid) hg_only
      hC_cpt hC_disj (r_tube_max := 1) one_pos (ρ_cap := r / 2) (by linarith)
  -- regions of the parameter disc relative to the new ball
  have htri : ∀ z : ClosedD2, ρ₀ ≤ ‖(z : Euc 2) - yc‖ ∨ ‖(z : Euc 2) - yc‖ < 1 / 2 * ρ₀ ∨
      (1 / 2 * ρ₀ ≤ ‖(z : Euc 2) - yc‖ ∧ ‖(z : Euc 2) - yc‖ < ρ₀) := by
    intro z
    rcases le_or_gt ρ₀ ‖(z : Euc 2) - yc‖ with h | h
    · exact Or.inl h
    · rcases lt_or_ge ‖(z : Euc 2) - yc‖ (1 / 2 * ρ₀) with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨h', h⟩)
  have hball_r : Metric.closedBall yc ρ₀ ⊆ Metric.ball yc r :=
    Metric.closedBall_subset_ball (by linarith)
  have hin_open : ∀ z : ClosedD2, ‖(z : Euc 2) - yc‖ < ρ₀ → (z : Euc 2) ∈ OpenD2 := fun z hz =>
    hball (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.le)
  set Φ : Euc 2 → SphereS2 := zone3SphereParam (T.u p₀) yc flip_b ρ₀ with hΦ_def
  have hΦinj : Function.Injective Φ := zone3SphereParam_injective (T.u p₀) yc flip_b hρ₀
  have hin'' : ∀ z : ClosedD2, ‖(z : Euc 2) - yc‖ < 1 / 2 * ρ₀ →
      D'.core z = (T.g p₀).core (Φ z) := hin'
  -- the tube set of this step
  set TU : Set M := F₀.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out))
    with hTU_def
  have hTU_fr : TU ⊆ Set.range F₀.framing := by
    rintro _ ⟨_, ⟨⟨xF, bF⟩, ⟨hxF, hbF⟩, rfl⟩, rfl⟩
    have hxF' : xF ∈ ClosedD2 := hcl xF (hKZ hxF).1
    have hbF' : bF ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      have := mem_ball_zero_iff.mp hbF
      have h1 : r_out ≤ 1 := hr_out.trans (min_le_left _ _)
      linarith
    exact ⟨(⟨xF, hxF'⟩, ⟨bF, hbF'⟩), (F₀.extMap_eq _).symm⟩
  have hTU_int : TU ⊆ F₀.framing '' handleInterior := by
    rintro _ ⟨_, ⟨⟨xF, bF⟩, ⟨hxF, hbF⟩, rfl⟩, rfl⟩
    have hxo : xF ∈ OpenD2 := (hKZ hxF).1
    have hbo : bF ∈ OpenD2 := by
      rw [mem_ball_zero_iff]
      have := mem_ball_zero_iff.mp hbF
      have h1 : r_out ≤ 1 := hr_out.trans (min_le_left _ _)
      linarith
    exact ⟨(⟨xF, hcl xF hxo⟩, ⟨bF, hcl bF hbo⟩), ⟨hxo, hbo⟩, (F₀.extMap_eq _).symm⟩
  have htube : ∀ z : ClosedD2, 1 / 2 * ρ₀ ≤ ‖(z : Euc 2) - yc‖ → ‖(z : Euc 2) - yc‖ < ρ₀ →
      D'.core z ∈ TU := fun z h1 h2 => by
    obtain ⟨xF, hxF, bF, -, hbF, hval⟩ := htube' z h1 h2
    exact ⟨_, ⟨(xF, bF), ⟨hxF, mem_ball_zero_iff.mpr hbF⟩, rfl⟩, hval.symm⟩
  have hTU_g : ∀ q : Fin n, q ≠ p₀ → Disjoint TU (Set.range (T.g q).core) := fun q hq =>
    hUC.mono_right fun v hv => Or.inr (mem_iUnion₂.mpr ⟨q, hq, hv⟩)
  have hTU_F : ∀ l ∈ S.erase l₀, Disjoint TU (Set.range (F l).core) := fun l hl =>
    hUC.mono_right fun v hv => Or.inl (mem_iUnion₂.mpr ⟨l, hl, hv⟩)
  -- double points: finite sets controlling the new ones
  set Vg : Set SphereS2 :=
    (Prod.fst '' {wz : SphereS2 × ClosedD2 | (T.g p₀).core wz.1 = D₀.core wz.2}) ∪
      ⋃ q ∈ {q : Fin n | q.1 < m},
        Prod.fst '' {ww : SphereS2 × SphereS2 | (T.g p₀).core ww.1 = (T.g q).core ww.2} with hVg_def
  have hVg : Vg.Finite :=
    ((T.g_D₀_fin p₀).image _).union ((Set.toFinite _).biUnion fun q hq =>
      (T.g_g_fin p₀ q (hlt_ne q hq).symm).image _)
  set Vs : Set SphereS2 :=
    (Prod.fst '' {ww : SphereS2 × SphereS2 | ww.1 ≠ ww.2 ∧ (T.g p₀).core ww.1 = (T.g p₀).core ww.2}) ∪
      (Prod.snd '' {ww : SphereS2 × SphereS2 | ww.1 ≠ ww.2 ∧ (T.g p₀).core ww.1 = (T.g p₀).core ww.2})
    with hVs_def
  have hVs : Vs.Finite := ((T.g_self_fin p₀).image _).union ((T.g_self_fin p₀).image _)
  set Xin : Set ClosedD2 := (fun z : ClosedD2 => Φ z) ⁻¹' (Vg ∪ Vs) with hXin_def
  have hXin : Xin.Finite :=
    (hVg.union hVs).preimage ((hΦinj.comp Subtype.val_injective).injOn)
  set Xout : Set ClosedD2 := D.core ⁻¹' ((T.g p₀).core '' Vg) with hXout_def
  have hXout : Xout.Finite := swarmW04E_preimage_finite D.core hS.dp_fin (hVg.image _)
  have hcross : ∀ z₁ z₂ : ClosedD2, ‖(z₁ : Euc 2) - yc‖ < 1 / 2 * ρ₀ → ρ₀ ≤ ‖(z₂ : Euc 2) - yc‖ →
      D'.core z₁ = D'.core z₂ → z₁ ∈ Xin ∧ z₂ ∈ Xout ∧ (z₂ : Euc 2) ∈ OpenD2 := by
    intro z₁ z₂ h1 h2 heq
    rw [hin'' z₁ h1, hout' z₂ h2] at heq
    have hopen : (z₂ : Euc 2) ∈ OpenD2 :=
      swarmW04E_core_open_of_not_bdy D (heq ▸ T.g_bdy p₀ (Φ z₁))
    have hΦV : Φ z₁ ∈ Vg := by
      rcases hTu_mem z₂ with (⟨z', hz'⟩ | h) | h
      · exact Or.inl ⟨(Φ z₁, z'), heq.trans hz'.symm, rfl⟩
      · exfalso
        obtain ⟨p, hp, hmem⟩ := mem_iUnion₂.mp h
        exact Set.disjoint_left.mp (hTu p p₀ (hlt_ne p hp)) hmem ⟨Φ z₁, heq⟩
      · obtain ⟨p, hp, w', hw'⟩ := mem_iUnion₂.mp h
        exact Or.inr (mem_iUnion₂.mpr ⟨p, hp, ⟨(Φ z₁, w'), heq.trans hw'.symm, rfl⟩⟩)
    exact ⟨Or.inl hΦV, ⟨Φ z₁, hΦV, heq⟩, hopen⟩
  refine ⟨D', ⟨hbij', ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- balls
    refine ⟨Function.update ρ p₀ ρ₀, fun p hp => ?_, fun p q hp hq => ?_, fun p q hp hq hpq => ?_,
      fun z hz => ?_⟩
    · by_cases hpp : p = p₀
      · subst hpp; rw [Function.update_self]; exact ⟨hρ₀, hball⟩
      · have hp' : p.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp hp) fun h => hpp (Fin.ext h)
        rw [Function.update_of_ne hpp]; exact hρ1 p hp'
    · by_cases hpp : p = p₀
      · subst hpp
        rw [Function.update_self]
        intro hmem
        exact hrB (hball_r hmem) (Or.inr ⟨q, hq, rfl⟩)
      · have hp' : p.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp hp) fun h => hpp (Fin.ext h)
        rw [Function.update_of_ne hpp]; exact hρ2 p q hp' hq
    · have hfar : ∀ q : Fin n, q.1 < m →
          Disjoint (Metric.closedBall yc ρ₀) (Metric.closedBall (T.y q : Euc 2) (ρ q)) := by
        intro q hq'
        rw [Set.disjoint_left]
        intro v hv hv'
        exact hrB (hball_r hv) (Or.inl (mem_iUnion₂.mpr ⟨q, hq', hv'⟩))
      by_cases hpp : p = p₀
      · subst hpp
        have hq' : q.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp hq) fun h => hpq (Fin.ext h.symm)
        rw [Function.update_self, Function.update_of_ne (Ne.symm hpq)]
        exact hfar q hq'
      · by_cases hqq : q = p₀
        · subst hqq
          have hp' : p.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp hp) fun h => hpp (Fin.ext h)
          rw [Function.update_self, Function.update_of_ne hpp]
          exact (hfar p hp').symm
        · have hp' : p.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp hp) fun h => hpp (Fin.ext h)
          have hq' : q.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp hq) fun h => hqq (Fin.ext h)
          rw [Function.update_of_ne hpp, Function.update_of_ne hqq]
          exact hρ3 p q hp' hq' hpq
    · have h0 := hz p₀ (Nat.lt_succ_self m)
      rw [Function.update_self] at h0
      rw [hout' z h0.le]
      refine hρout z fun p hp => ?_
      have := hz p (Nat.lt_succ_of_lt hp)
      rwa [Function.update_of_ne (hlt_ne p hp)] at this
  · -- range of the core
    refine ⟨Function.update Tu p₀ TU, fun p q hpq => ?_, fun p => ?_, fun z => ?_⟩
    · by_cases hpp : p = p₀
      · subst hpp; rw [Function.update_self]; exact hTU_g q (Ne.symm hpq)
      · rw [Function.update_of_ne hpp]; exact hTu p q hpq
    · by_cases hpp : p = p₀
      · subst hpp; rw [Function.update_self]; exact hTU_int
      · rw [Function.update_of_ne hpp]; exact hTuI p
    · rcases htri z with h | h | ⟨h1, h2⟩
      · rw [hout' z h]
        rcases hTu_mem z with (h' | h') | h'
        · exact Or.inl (Or.inl h')
        · obtain ⟨p, hp, hmem⟩ := mem_iUnion₂.mp h'
          refine Or.inl (Or.inr (mem_iUnion₂.mpr ⟨p, Nat.lt_succ_of_lt hp, ?_⟩))
          rw [Function.update_of_ne (hlt_ne p hp)]; exact hmem
        · obtain ⟨p, hp, hmem⟩ := mem_iUnion₂.mp h'
          exact Or.inr (mem_iUnion₂.mpr ⟨p, Nat.lt_succ_of_lt hp, hmem⟩)
      · rw [hin'' z h]
        exact Or.inr (mem_iUnion₂.mpr ⟨p₀, Nat.lt_succ_self m, ⟨Φ z, rfl⟩⟩)
      · refine Or.inl (Or.inr (mem_iUnion₂.mpr ⟨p₀, Nat.lt_succ_self m, ?_⟩))
        rw [Function.update_self]; exact htube z h1 h2
  · -- clean
    intro z l w hzw
    rcases htri z with h | h | ⟨h1, h2⟩
    · rw [hout' z h] at hzw
      obtain ⟨q, hqm, rfl⟩ := hS.clean z l w hzw
      refine ⟨q, ?_, rfl⟩
      refine Nat.succ_le_of_lt (lt_of_le_of_ne hqm fun hq => ?_)
      have hqe : q = p₀ := Fin.ext hq.symm
      rw [hqe] at h
      have : ‖(T.y p₀ : Euc 2) - yc‖ = 0 := by rw [hyc_def, sub_self, norm_zero]
      linarith
    · exfalso
      rw [hin'' z h] at hzw
      exact zone3SphereParam_ne_pole (T.u p₀) yc flip_b ρ₀ (z : Euc 2)
        (T.g_unique p₀ l (Φ z) w hzw).2.1
    · exfalso
      by_cases hl : l = l₀
      · subst hl
        exact hsepF hF_strong z w h1 h2 hzw
      · by_cases hlS : l ∈ S
        · exact Set.disjoint_left.mp (hTU_F l (Finset.mem_erase.mpr ⟨hl, hlS⟩)) (htube z h1 h2)
            ⟨w, hzw.symm⟩
        · exact Set.disjoint_left.mp (T.S_rel p₀ l hlS) ⟨w, hzw.symm⟩ (hTU_fr (htube z h1 h2))
  · -- finitely many double points
    refine (((hS.dp_fin.union (hXin.prod hXin)).union (hXin.prod hXout)).union
      (hXout.prod hXin)).subset ?_
    rintro ⟨z₁, z₂⟩ ⟨hne, heq⟩
    change z₁ ≠ z₂ at hne
    change D'.core z₁ = D'.core z₂ at heq
    rcases htri z₁ with a1 | a1 | ⟨a1, b1⟩ <;> rcases htri z₂ with a2 | a2 | ⟨a2, b2⟩
    · left; left; left
      exact ⟨hne, by rw [← hout' z₁ a1, ← hout' z₂ a2]; exact heq⟩
    · right
      obtain ⟨h1, h2, -⟩ := hcross z₂ z₁ a2 a1 heq.symm
      exact ⟨h2, h1⟩
    · exact absurd (heq.symm.trans (hout' z₁ a1)) (hsep1 z₂ z₁ a2 b2 a1)
    · left; right
      obtain ⟨h1, h2, -⟩ := hcross z₁ z₂ a1 a2 heq
      exact ⟨h1, h2⟩
    · left; left; right
      have hΦne : Φ z₁ ≠ Φ z₂ := fun h => hne (Subtype.ext (hΦinj h))
      rw [hin'' z₁ a1, hin'' z₂ a2] at heq
      exact ⟨Or.inr (Or.inl ⟨(Φ z₁, Φ z₂), ⟨hΦne, heq⟩, rfl⟩),
        Or.inr (Or.inr ⟨(Φ z₁, Φ z₂), ⟨hΦne, heq⟩, rfl⟩)⟩
    · exact absurd heq.symm (hsep2 z₂ z₁ a2 b2 a1)
    · exact absurd (heq.trans (hout' z₂ a2)) (hsep1 z₁ z₂ a1 b1 a2)
    · exact absurd heq (hsep2 z₁ z₂ a1 b1 a2)
    · exact absurd (hinj' ⟨a1, b1⟩ ⟨a2, b2⟩ heq) hne
  · -- double points lie in the open disc
    intro z₁ z₂ hne heq
    rcases htri z₁ with a1 | a1 | ⟨a1, b1⟩ <;> rcases htri z₂ with a2 | a2 | ⟨a2, b2⟩
    · exact hS.dp_open z₁ z₂ hne (by rw [← hout' z₁ a1, ← hout' z₂ a2]; exact heq)
    · exact ⟨(hcross z₂ z₁ a2 a1 heq.symm).2.2, hin_open z₂ (by linarith)⟩
    · exact absurd (heq.symm.trans (hout' z₁ a1)) (hsep1 z₂ z₁ a2 b2 a1)
    · exact ⟨hin_open z₁ (by linarith), (hcross z₁ z₂ a1 a2 heq).2.2⟩
    · exact ⟨hin_open z₁ (by linarith), hin_open z₂ (by linarith)⟩
    · exact absurd heq.symm (hsep2 z₂ z₁ a2 b2 a1)
    · exact absurd (heq.trans (hout' z₂ a2)) (hsep1 z₁ z₂ a1 b1 a2)
    · exact absurd heq (hsep2 z₁ z₂ a1 b1 a2)
    · exact absurd (hinj' ⟨a1, b1⟩ ⟨a2, b2⟩ heq) hne
  · -- range of the thickening
    intro v hv
    rcases hrng' hv with (h | h) | h
    · rcases hS.frange h with h' | h'
      · exact Or.inl h'
      · obtain ⟨p, hp, hmem⟩ := mem_iUnion₂.mp h'
        exact Or.inr (mem_iUnion₂.mpr ⟨p, Nat.lt_succ_of_lt hp, hmem⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨p₀, Nat.lt_succ_self m, Or.inl (hTU_fr (hU h))⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨p₀, Nat.lt_succ_self m, Or.inr h⟩)

/-- **The tubing chain.** All `n` intersection points of `D₀` with the `F` cores are tubed into the
push-offs `g p`, one after the other. The result is a disc on the same framed boundary whose CORE
misses every `F` core, with bijective chart derivative, finitely many double points (all in the
open disc), core inside the old core, the interior `F_{i p}` images and the push-off cores, and
thickening inside the old thickening, the `F_{i p}` thickenings and the push-off
thickenings. -/
theorem swarmW04E_tube_chain (T : SwarmW04ETubeData orient F S D₀ n) :
    ∃ D : CInfFramedDisc b₀, SwarmW04EDiscBij D ∧
      (∀ (z : ClosedD2) l (w : ClosedD2), D.core z ≠ (F l).core w) ∧
      {zz : ClosedD2 × ClosedD2 | zz.1 ≠ zz.2 ∧ D.core zz.1 = D.core zz.2}.Finite ∧
      (∀ z₁ z₂ : ClosedD2, z₁ ≠ z₂ → D.core z₁ = D.core z₂ →
        (z₁ : Euc 2) ∈ OpenD2 ∧ (z₂ : Euc 2) ∈ OpenD2) ∧
      Set.range D.framing ⊆ Set.range D₀.framing ∪
        ⋃ p, (Set.range (F (T.i p)).framing ∪ Set.range (T.g p).framing) ∧
      (∀ z : ClosedD2, D.core z ∈ Set.range D₀.core ∪
        (⋃ p, (F (T.i p)).framing '' handleInterior) ∪ ⋃ p, Set.range (T.g p).core) := by
  have key : ∀ m : ℕ, m ≤ n → ∃ D : CInfFramedDisc b₀, SwarmW04EChainState T m D := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨D₀, SwarmW04EChainState.zero T⟩
    | succ m ih =>
      intro hm
      obtain ⟨D, hD⟩ := ih (Nat.le_of_succ_le hm)
      exact SwarmW04EChainState.step T (Nat.lt_of_succ_le hm) hD
  obtain ⟨D, hD⟩ := key n le_rfl
  obtain ⟨Tu, -, hTuI, hTu_mem⟩ := hD.rng
  refine ⟨D, hD.bij, fun z l w h => ?_, hD.dp_fin, hD.dp_open, ?_, fun z => ?_⟩
  · obtain ⟨q, hq, -⟩ := hD.clean z l w h
    exact absurd q.2 (not_lt.mpr hq)
  · intro v hv
    rcases hD.frange hv with h | h
    · exact Or.inl h
    · obtain ⟨p, -, hp⟩ := mem_iUnion₂.mp h
      exact Or.inr (mem_iUnion.mpr ⟨p, hp⟩)
  · rcases hTu_mem z with (h | h) | h
    · exact Or.inl (Or.inl h)
    · obtain ⟨p, -, hp⟩ := mem_iUnion₂.mp h
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨p, hTuI p hp⟩))
    · obtain ⟨p, -, hp⟩ := mem_iUnion₂.mp h
      exact Or.inr (mem_iUnion.mpr ⟨p, hp⟩)

end Chain

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SwarmW04EChainState.zero
#print axioms Poincare4DModern.Core.SwarmW04EChainState.step
#print axioms Poincare4DModern.Core.swarmW04E_tube_chain
