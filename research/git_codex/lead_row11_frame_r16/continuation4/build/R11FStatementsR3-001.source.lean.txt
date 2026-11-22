import R11FBandR3

noncomputable section

namespace Poincare4D.R11F.R3

open Set Function Topology TopologicalSpace
open scoped ContinuousMap unitInterval

/-- Parameterized by the actual H3/H4 actions for the formal consumer.
The reference example uses the same belt and pairing output type. -/
structure BeltWorld (W V : Type) [TopologicalSpace W] [TopologicalSpace V] where
  BAction : Type
  XAction : BAction → Type
  H : ℕ → Type
  P : ℕ → Type
  M : ℕ → Type
  Row : ℕ → Type
  level : ℕ → Set W
  flow : TransportFlow W
  height : W → ℝ
  dir : ℕ → ℝ
  endpoint : BAction → ℕ → W ≃ₜ W
  rawA : ∀ i, P i → C(V,W)
  rawD : ∀ i, M i → C(V,W)
  obstacles : ℕ → Set W
  clearing : ∀ b i c, Disjoint (endpoint b i '' obstacles i) (range (rawA i c))
  honestCarrier : ∀ i, H i → Set W
  movedA : BAction → ∀ i, H i ⊕ (P i ⊕ M i) → Set W
  movedD : {b : BAction} → XAction b → ∀ i, Row i → Set W
  matching : ∀ i, Row i → H i ⊕ (P i ⊕ M i)
  transverse : ℕ → Set W → Set W → W → Prop

variable {W V : Type} [TopologicalSpace W] [TopologicalSpace V]

abbrev BeltWorld.Column (G : BeltWorld W V) (i : ℕ) := G.H i ⊕ (G.P i ⊕ G.M i)

/-- Pull the fixed A side back across the full B endpoint. This uses the
same asymmetric clearing equation as the pushed raw D on the minus side. -/
def plusSource (G : BeltWorld W V) (b : G.BAction) (i : ℕ) (c : G.P i) (s : V) : W :=
  (G.endpoint b i).symm (G.rawA i c s)

def minusSource (G : BeltWorld W V) (b : G.BAction) (i : ℕ) (c : G.M i) (s : V) : W :=
  G.endpoint b (i+1) (G.rawD i c s)

theorem plusSource_clear (G : BeltWorld W V) (b : G.BAction) (i : ℕ) (c : G.P i) (s : V) :
    plusSource G b i c s ∉ G.obstacles i := by
  intro h
  have hmove : G.rawA i c s ∈ G.endpoint b i '' G.obstacles i :=
    ⟨plusSource G b i c s,h,(G.endpoint b i).apply_symm_apply _⟩
  exact Set.disjoint_left.mp (G.clearing b i c) hmove (mem_range_self s)

structure PlusExitBand (G : BeltWorld W V) (b : G.BAction) (i : ℕ) (c : G.P i) where
  band : ClearingBand G.flow (plusSource G b i c) (G.obstacles i) (G.level i)
  levelHeight : ℝ
  direction : ∀ s, 0 < G.dir i * band.duration s
  score_read : ∀ t s, band.score (t,s) = G.dir i * (G.height (band.trace (t,s)) - levelHeight)

structure BeltDataR3 (G : BeltWorld W V) (b : G.BAction) where
  belt : ∀ i, G.Column i → C(V,W)
  honest : ∀ i j, range (belt i (Sum.inl j)) = G.honestCarrier i j
  plus : ∀ i c, TransportSegment G.flow (plusSource G b i c) (belt i (Sum.inr (Sum.inl c)))
  minus : ∀ i c, TransportSegment G.flow (minusSource G b i c) (belt i (Sum.inr (Sum.inr c)))

/-- Read the retained X crossing at the common level. It is an incidence
and a transverse germ at that level, with no continuation of the flow. -/
def FinalPairingR3 (G : BeltWorld W V) {b : G.BAction} (x : G.XAction b)
    (L : BeltDataR3 G b) : Prop :=
  ∀ i k a,
    let D := G.movedD x i k
    let A := G.movedA b i a
    D ∩ range (L.belt i a) = D ∩ A ∧
      (G.matching i k = a → ∀ p, D ∩ A = {p} → G.transverse i (range (L.belt i a)) D p)

structure H5OutputR3 (G : BeltWorld W V) where
  b : G.BAction
  x : G.XAction b
  belts : BeltDataR3 G b
  belt_embedding : ∀ i a, IsEmbedding (belts.belt i a)
  belt_level : ∀ i a, range (belts.belt i a) ⊆ G.level i
  final_pairing : FinalPairingR3 G x belts

/-- The plus section hit is constructed from the signed comparison window.
The two other columns keep their original honest and minus suppliers. -/
structure BeltWindowsR3 (G : BeltWorld W V) (b : G.BAction) where
  honest : ∀ i, G.H i → C(V,W)
  honest_range : ∀ i j, range (honest i j) = G.honestCarrier i j
  honest_level : ∀ i j, range (honest i j) ⊆ G.level i
  minus : ∀ i, G.M i → C(V,W)
  minus_flow : ∀ i c, TransportSegment G.flow (minusSource G b i c) (minus i c)
  minus_level : ∀ i c, range (minus i c) ⊆ G.level i
  plus_window : ∀ i c, PlusExitBand G b i c

section Assemble
variable [CompactSpace V] [T2Space V] {G : BeltWorld W V} {b : G.BAction}

def BeltWindowsR3.belts (L : BeltWindowsR3 G b) : BeltDataR3 G b where
  belt i := Sum.elim (L.honest i) (Sum.elim
    (fun c => (L.plus_window i c).band.exit (plusSource_clear G b i c)) (L.minus i))
  honest := L.honest_range
  plus := fun i c => (L.plus_window i c).band.exit_transport (plusSource_clear G b i c)
  minus := L.minus_flow

theorem BeltWindowsR3.level (L : BeltWindowsR3 G b) :
    ∀ i a, range (L.belts.belt i a) ⊆ G.level i := by
  intro i a
  rcases a with j | (c | c)
  · exact L.honest_level i j
  · rintro _ ⟨s,rfl⟩
    exact (L.plus_window i c).band.exit_level (plusSource_clear G b i c) s
  · exact L.minus_level i c

def H5OutputR3.ofWindows (x : G.XAction b) (L : BeltWindowsR3 G b)
    (embed : ∀ i a, IsEmbedding (L.belts.belt i a)) (pair : FinalPairingR3 G x L.belts) :
    H5OutputR3 G :=
  ⟨b,x,L.belts,embed,L.level,pair⟩

theorem h5TargetAt_of_leaves_R3 (x : G.XAction b) (L : BeltWindowsR3 G b)
    (embed : ∀ i a, IsEmbedding (L.belts.belt i a)) (pair : FinalPairingR3 G x L.belts) :
    Nonempty (H5OutputR3 G) :=
  ⟨H5OutputR3.ofWindows x L embed pair⟩

end Assemble

theorem H5OutputR3.plus_hits_common_level {G : BeltWorld W V} (out : H5OutputR3 G)
    (i : ℕ) (c : G.P i) (s : V) :
    G.flow.map ((out.belts.plus i c).time s) (plusSource G out.b i c s) ∈ G.level i :=
  (out.belts.plus i c).arrive s ▸ out.belt_level i _ (mem_range_self s)

theorem H5OutputR3.no_trapped_plus {G : BeltWorld W V} (out : H5OutputR3 G)
    (i : ℕ) (c : G.P i) (s : V) :
    ¬ (∀ t, G.flow.map t (plusSource G out.b i c s) ∉ G.level i) :=
  fun trap => trap _ (out.plus_hits_common_level i c s)

end Poincare4D.R11F.R3
