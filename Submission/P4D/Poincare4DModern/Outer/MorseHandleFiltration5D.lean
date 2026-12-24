import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.SlabMorseComplex5D
import Submission.P4D.Poincare4DModern.Outer.ControlledHandleElimination5D
import Submission.P4D.Poincare4DModern.Algebra.ControlledChainFolding

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Controlled 5D Morse Handle-Filtration Homology, Local-Acyclicity Contraction & Sublevel Self-Indexing
(Milnor *Lectures on the h-Cobordism Theorem* §4 & §7, Freedman–Quinn §§7.6–7.7, Ranicki)

This module proves two fundamental controlled algebraic/differential-topological theorems bridging
`Outer.SlabMorseComplex5D` to `Outer.ControlledHandleElimination5D`:

1. **Part 1 — Slab-Basis Linear Maps & Controlled Whitehead/Ranicki Acyclic-Implies-Contractible
   Theorem (`exists_controlled5DContraction_of_local_acyclicity`)**:
   - `slabGen a n i : GradedFreeZ a`: canonical `i`-th basis generator in slab `n`.
   - `mkGradedLinearMap img`: constructs a `ℤ`-linear map `GradedFreeZ a →ₗ[ℤ] GradedFreeZ b`
     from arbitrary images `img n i : GradedFreeZ b`, proving `mkGradedLinearMap_slabGen`,
     `gradedFreeZ_linearMap_ext_slabGen`, and **`hasSpread_mkGradedLinearMap`**!
   - `IsLocallyAcyclic5D C D`: a `Controlled5DChainComplex c₀ c₁ c₂ c₃ c₄ c₅ d` is `D`-locally
     acyclic if every cycle supported within radius `R` of a slab `n` bounds a chain supported
     within radius `R + D` of `n` (and `d₅` is injective, `H₅ = 0`) — which is precisely what a
     controlled proper deformation retraction `H₀ : W × I → W` onto `M₀` induces on the relative
     handle-filtration complex `H_k(W^k, W^{k-1}; ℤ)`.
   - **`exists_controlled5DContraction_of_local_acyclicity`**: UNCONDITIONALLY constructs a full
     bounded-spread `Controlled5DContraction` (with explicit spread `4 * d + 5 * D`) inductively
     degree-by-degree (`s₀, s₁, s₂, s₃, s₄`) from `IsLocallyAcyclic5D C D`!
   - **`controlled_5d_diagonalization_of_local_acyclicity`**: chains directly with
     `ControlledChainFolding.controlled_5d_chain_diagonalization` to produce `(U, V, perm)`
     diagonalizing the rebinned folded 2/3-handle matrix to the exact Kronecker delta!

2. **Part 2 — Sublevel Self-Indexing on `CappedCylinderSlabMorseStructure`**:
   - **`exists_sublevel_self_indexed_morse_on_cappedCylinder`**: combines our unconditional
     `CappedCylinderSlabMorseStructure` (finite critical points in every sublevel `r_sm ≤ slabCut N`
     with unique Sylvester-inertia Morse indices `critIdx : CappedInterior U → Fin 6`) with
     `MorseRearrangement5D.milnor_self_indexing_values` to self-index the Morse function on any
     open neighborhood of the critical points with `r_sm ≤ slabCut N` into `(idx - 1/4, idx + 1/4)`,
     separating `{0, 1, 2}`-handles below from `{3, 4, 5}`-handles above at the regular level `5 / 2`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open DirectSum Set Metric Topology Function
open Poincare4DModern.Core Poincare4DModern.Algebra Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Part 1 — Slab-Basis Linear Maps & Controlled Local-Acyclicity Contraction -/

section LocalAcyclicityContraction

/-- Canonical basis generator `e_{n, i}` in slab `n`, index `i : Fin (a n)` of `GradedFreeZ a`. -/
def slabGen (a : ℕ → ℕ) (n : ℕ) (i : Fin (a n)) : GradedFreeZ a :=
  DirectSum.of (fun k => Fin (a k) → ℤ) n (Pi.single i (1 : ℤ))

/-- Support radius condition: every nonzero coordinate of `x : GradedFreeZ a` lies within slab
distance `≤ R` of slab `n`. -/
def SupportedWithin {a : ℕ → ℕ} (n R : ℕ) (x : GradedFreeZ a) : Prop :=
  ∀ m : ℕ, (R : ℤ) < |(m : ℤ) - (n : ℤ)| → x m = 0

lemma supportedWithin_slabGen (a : ℕ → ℕ) (n : ℕ) (i : Fin (a n)) (R : ℕ) :
    SupportedWithin n R (slabGen a n i) := by
  intro m hm
  have hne : m ≠ n := fun h => by subst h; simp at hm; omega
  exact DirectSum.of_eq_of_ne (β := fun k => Fin (a k) → ℤ) n m (Pi.single i (1 : ℤ)) hne

lemma supportedWithin_mono {a : ℕ → ℕ} {n R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) {x : GradedFreeZ a}
    (hx : SupportedWithin n R₁ x) : SupportedWithin n R₂ x := fun m hm =>
  hx m (lt_of_le_of_lt (by exact_mod_cast hR) hm)

lemma supportedWithin_sub {a : ℕ → ℕ} {n R : ℕ} {x y : GradedFreeZ a}
    (hx : SupportedWithin n R x) (hy : SupportedWithin n R y) :
    SupportedWithin n R (x - y) := fun m hm => by
  rw [DirectSum.sub_apply, hx m hm, hy m hm, sub_zero]

/-- Applying a spread-`≤ d` linear map increases support radius around slab `n` by at most `d`! -/
lemma supportedWithin_map_of_hasSpread {a b : ℕ → ℕ} {d n R : ℕ}
    {L : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b} (hL : HasSpread d L)
    {x : GradedFreeZ a} (hx : SupportedWithin n R x) :
    SupportedWithin n (R + d) (L x) := by
  intro m hm
  have hx_eq : x = ∑ k ∈ x.support, DirectSum.of (fun j => Fin (a j) → ℤ) k (x k) :=
    (DFinsupp.sum_single (f := x)).symm
  rw [hx_eq, map_sum, DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hkn : (R : ℤ) < |(k : ℤ) - (n : ℤ)|
  · rw [hx k hkn, map_zero, map_zero]
    exact DirectSum.zero_apply m
  · have hkn' : |(k : ℤ) - (n : ℤ)| ≤ (R : ℤ) := not_lt.mp hkn
    have hmk : (d : ℤ) < |(m : ℤ) - (k : ℤ)| := by
      have htri : |(m : ℤ) - (n : ℤ)| ≤ |(m : ℤ) - (k : ℤ)| + |(k : ℤ) - (n : ℤ)| := by
        have := abs_add_le ((m : ℤ) - (k : ℤ)) ((k : ℤ) - (n : ℤ))
        simpa [sub_add_sub_cancel] using this
      push_cast at hm
      linarith
    exact hL k m (x k) hmk

/-- Build a `ℤ`-linear map `GradedFreeZ a →ₗ[ℤ] GradedFreeZ b` from images of every slab basis
generator `slabGen a n i`. -/
def mkGradedLinearMap {a b : ℕ → ℕ} (img : ∀ (n : ℕ), Fin (a n) → GradedFreeZ b) :
    GradedFreeZ a →ₗ[ℤ] GradedFreeZ b :=
  DirectSum.toModule ℤ ℕ (GradedFreeZ b) fun n =>
    { toFun := fun v => ∑ i : Fin (a n), v i • img n i
      map_add' := fun v w => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }

lemma mkGradedLinearMap_of {a b : ℕ → ℕ} (img : ∀ (n : ℕ), Fin (a n) → GradedFreeZ b)
    (n : ℕ) (v : Fin (a n) → ℤ) :
    mkGradedLinearMap img (DirectSum.of (fun k => Fin (a k) → ℤ) n v) =
      ∑ i : Fin (a n), v i • img n i := by
  change (DirectSum.toModule ℤ ℕ (GradedFreeZ b) fun m =>
      { toFun := fun w => ∑ i : Fin (a m), w i • img m i
        map_add' := fun w₁ w₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r w => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] })
      (DirectSum.lof ℤ ℕ (fun k => Fin (a k) → ℤ) n v) =
    ∑ i : Fin (a n), v i • img n i
  rw [DirectSum.toModule_lof]
  rfl

lemma mkGradedLinearMap_slabGen {a b : ℕ → ℕ} (img : ∀ (n : ℕ), Fin (a n) → GradedFreeZ b)
    (n : ℕ) (i : Fin (a n)) :
    mkGradedLinearMap img (slabGen a n i) = img n i := by
  unfold slabGen
  rw [mkGradedLinearMap_of]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

lemma hasSpread_mkGradedLinearMap {a b : ℕ → ℕ} {D : ℕ}
    (img : ∀ (n : ℕ), Fin (a n) → GradedFreeZ b)
    (himg : ∀ n i, SupportedWithin n D (img n i)) :
    HasSpread D (mkGradedLinearMap img) := by
  intro n m v hnm
  rw [mkGradedLinearMap_of, DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [DirectSum.smul_apply, himg n i m hnm, smul_zero]

/-- Two `ℤ`-linear maps `F, G : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b` agree globally iff they agree
on every slab basis generator `slabGen a n i`! -/
lemma gradedFreeZ_linearMap_ext_slabGen {a b : ℕ → ℕ}
    {F G : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b}
    (h : ∀ (n : ℕ) (i : Fin (a n)), F (slabGen a n i) = G (slabGen a n i)) :
    F = G := by
  ext n i m j
  exact congrArg (fun f : GradedFreeZ b => f m j) (h n i)

/-- **Spread-Widening Cast for `Controlled5DChainComplex`**:
Any `Controlled5DChainComplex c₀..c₅ d` is also a `Controlled5DChainComplex c₀..c₅ d'` whenever
`d ≤ d'`. -/
def Controlled5DChainComplex.castSpread {c₀ c₁ c₂ c₃ c₄ c₅ : ℕ → ℕ} {d d' : ℕ}
    (C : Controlled5DChainComplex c₀ c₁ c₂ c₃ c₄ c₅ d) (hd : d ≤ d') :
    Controlled5DChainComplex c₀ c₁ c₂ c₃ c₄ c₅ d' where
  d₁ := C.d₁
  d₂ := C.d₂
  d₃ := C.d₃
  d₄ := C.d₄
  d₅ := C.d₅
  d₁₂ := C.d₁₂
  d₂₃ := C.d₂₃
  d₃₄ := C.d₃₄
  d₄₅ := C.d₄₅
  spread_d₁ := C.spread_d₁.mono hd
  spread_d₂ := C.spread_d₂.mono hd
  spread_d₃ := C.spread_d₃.mono hd
  spread_d₄ := C.spread_d₄.mono hd
  spread_d₅ := C.spread_d₅.mono hd

/-- **`D`-Local Acyclicity of a Controlled 5D Chain Complex**:
Every `k`-cycle (`k = 0, 1, 2, 3, 4`) supported within slab radius `R` of slab `n` bounds a
`(k + 1)`-chain supported within slab radius `R + D` of slab `n`, and `d₅` is injective (`H₅ = 0`).
In a controlled proper 5D h-cobordism `(W; M₀, M₁)`, this is induced directly by the `< δ`-controlled
proper deformation retraction `H₀ : W × I → W` onto `M₀`! -/
structure IsLocallyAcyclic5D {c₀ c₁ c₂ c₃ c₄ c₅ : ℕ → ℕ} {d : ℕ}
    (C : Controlled5DChainComplex c₀ c₁ c₂ c₃ c₄ c₅ d) (D : ℕ) : Prop where
  exact₀ : ∀ (n R : ℕ) (z : GradedFreeZ c₀), SupportedWithin n R z →
    ∃ w : GradedFreeZ c₁, SupportedWithin n (R + D) w ∧ C.d₁ w = z
  exact₁ : ∀ (n R : ℕ) (z : GradedFreeZ c₁), SupportedWithin n R z → C.d₁ z = 0 →
    ∃ w : GradedFreeZ c₂, SupportedWithin n (R + D) w ∧ C.d₂ w = z
  exact₂ : ∀ (n R : ℕ) (z : GradedFreeZ c₂), SupportedWithin n R z → C.d₂ z = 0 →
    ∃ w : GradedFreeZ c₃, SupportedWithin n (R + D) w ∧ C.d₃ w = z
  exact₃ : ∀ (n R : ℕ) (z : GradedFreeZ c₃), SupportedWithin n R z → C.d₃ z = 0 →
    ∃ w : GradedFreeZ c₄, SupportedWithin n (R + D) w ∧ C.d₄ w = z
  exact₄ : ∀ (n R : ℕ) (z : GradedFreeZ c₄), SupportedWithin n R z → C.d₄ z = 0 →
    ∃ w : GradedFreeZ c₅, SupportedWithin n (R + D) w ∧ C.d₅ w = z
  inj₅ : Function.Injective C.d₅

/-- **Controlled Whitehead / Ranicki Acyclic-Implies-Contractible Theorem**:
Every `D`-locally acyclic `Controlled5DChainComplex c₀ c₁ c₂ c₃ c₄ c₅ d` unconditionally admits a
bounded-spread `Controlled5DContraction` (at uniform spread `D_tot := 4 * d + 5 * D`)! -/
theorem exists_controlled5DContraction_of_local_acyclicity
    {c₀ c₁ c₂ c₃ c₄ c₅ : ℕ → ℕ} {d D : ℕ}
    (C : Controlled5DChainComplex c₀ c₁ c₂ c₃ c₄ c₅ d)
    (hAc : IsLocallyAcyclic5D C D) :
    Nonempty (Controlled5DContraction (C.castSpread (show d ≤ 4 * d + 5 * D by omega))) := by
  classical
  -- Step 0: build `s₀ : C₀ → C₁` with spread `≤ D` and `d₁ ∘ s₀ = id`.
  have h0_ex : ∀ (n : ℕ) (i : Fin (c₀ n)),
      ∃ w : GradedFreeZ c₁, SupportedWithin n (0 + D) w ∧ C.d₁ w = slabGen c₀ n i :=
    fun n i => hAc.exact₀ n 0 (slabGen c₀ n i) (supportedWithin_slabGen c₀ n i 0)
  let img₀ : ∀ n, Fin (c₀ n) → GradedFreeZ c₁ := fun n i => (h0_ex n i).choose
  have himg₀_supp : ∀ n i, SupportedWithin n D (img₀ n i) := fun n i =>
    supportedWithin_mono (by omega) (h0_ex n i).choose_spec.1
  have himg₀_eq : ∀ n i, C.d₁ (img₀ n i) = slabGen c₀ n i := fun n i => (h0_ex n i).choose_spec.2
  let s₀ : GradedFreeZ c₀ →ₗ[ℤ] GradedFreeZ c₁ := mkGradedLinearMap img₀
  have hs₀_spread : HasSpread D s₀ := hasSpread_mkGradedLinearMap img₀ himg₀_supp
  have hh₀ : C.d₁.comp s₀ = LinearMap.id := by
    refine gradedFreeZ_linearMap_ext_slabGen fun n i => ?_
    change C.d₁ (s₀ (slabGen c₀ n i)) = slabGen c₀ n i
    rw [mkGradedLinearMap_slabGen, himg₀_eq]
  -- Step 1: build `s₁ : C₁ → C₂` with spread `≤ d + 2 * D` and `d₂ ∘ s₁ + s₀ ∘ d₁ = id`.
  have h1_ex : ∀ (n : ℕ) (i : Fin (c₁ n)),
      ∃ w : GradedFreeZ c₂, SupportedWithin n ((d + D) + D) w ∧
        C.d₂ w = slabGen c₁ n i - s₀ (C.d₁ (slabGen c₁ n i)) := by
    intro n i
    let z : GradedFreeZ c₁ := slabGen c₁ n i - s₀ (C.d₁ (slabGen c₁ n i))
    have hz_supp : SupportedWithin n (d + D) z := by
      refine supportedWithin_sub (supportedWithin_slabGen c₁ n i (d + D)) ?_
      have h1 : SupportedWithin n (0 + d) (C.d₁ (slabGen c₁ n i)) :=
        supportedWithin_map_of_hasSpread C.spread_d₁ (supportedWithin_slabGen c₁ n i 0)
      simpa [Nat.zero_add] using supportedWithin_map_of_hasSpread hs₀_spread h1
    have hz_cyc : C.d₁ z = 0 := by
      dsimp [z]
      rw [map_sub]
      have hcomp : C.d₁ (s₀ (C.d₁ (slabGen c₁ n i))) = C.d₁ (slabGen c₁ n i) :=
        LinearMap.congr_fun hh₀ (C.d₁ (slabGen c₁ n i))
      rw [hcomp, sub_self]
    exact hAc.exact₁ n (d + D) z hz_supp hz_cyc
  let img₁ : ∀ n, Fin (c₁ n) → GradedFreeZ c₂ := fun n i => (h1_ex n i).choose
  have himg₁_supp : ∀ n i, SupportedWithin n (d + 2 * D) (img₁ n i) := fun n i =>
    supportedWithin_mono (by omega) (h1_ex n i).choose_spec.1
  have himg₁_eq : ∀ n i, C.d₂ (img₁ n i) = slabGen c₁ n i - s₀ (C.d₁ (slabGen c₁ n i)) :=
    fun n i => (h1_ex n i).choose_spec.2
  let s₁ : GradedFreeZ c₁ →ₗ[ℤ] GradedFreeZ c₂ := mkGradedLinearMap img₁
  have hs₁_spread : HasSpread (d + 2 * D) s₁ := hasSpread_mkGradedLinearMap img₁ himg₁_supp
  have hh₁ : C.d₂.comp s₁ + s₀.comp C.d₁ = LinearMap.id := by
    refine gradedFreeZ_linearMap_ext_slabGen fun n i => ?_
    change C.d₂ (s₁ (slabGen c₁ n i)) + s₀ (C.d₁ (slabGen c₁ n i)) = slabGen c₁ n i
    rw [mkGradedLinearMap_slabGen, himg₁_eq, sub_add_cancel]
  -- Step 2: build `s₂ : C₂ → C₃` with spread `≤ 2 * d + 3 * D` and `d₃ ∘ s₂ + s₁ ∘ d₂ = id`.
  have h2_ex : ∀ (n : ℕ) (i : Fin (c₂ n)),
      ∃ w : GradedFreeZ c₃, SupportedWithin n ((2 * d + 2 * D) + D) w ∧
        C.d₃ w = slabGen c₂ n i - s₁ (C.d₂ (slabGen c₂ n i)) := by
    intro n i
    let z : GradedFreeZ c₂ := slabGen c₂ n i - s₁ (C.d₂ (slabGen c₂ n i))
    have hz_supp : SupportedWithin n (2 * d + 2 * D) z := by
      refine supportedWithin_sub (supportedWithin_slabGen c₂ n i (2 * d + 2 * D)) ?_
      have h1 : SupportedWithin n (0 + d) (C.d₂ (slabGen c₂ n i)) :=
        supportedWithin_map_of_hasSpread C.spread_d₂ (supportedWithin_slabGen c₂ n i 0)
      exact supportedWithin_mono (by omega) (supportedWithin_map_of_hasSpread hs₁_spread h1)
    have hz_cyc : C.d₂ z = 0 := by
      dsimp [z]
      rw [map_sub]
      have hcomp := LinearMap.congr_fun hh₁ (C.d₂ (slabGen c₂ n i))
      have hd12 : C.d₁ (C.d₂ (slabGen c₂ n i)) = 0 := LinearMap.congr_fun C.d₁₂ (slabGen c₂ n i)
      change C.d₂ (s₁ (C.d₂ (slabGen c₂ n i))) + s₀ (C.d₁ (C.d₂ (slabGen c₂ n i))) =
        C.d₂ (slabGen c₂ n i) at hcomp
      rw [hd12, map_zero, add_zero] at hcomp
      rw [hcomp, sub_self]
    exact hAc.exact₂ n (2 * d + 2 * D) z hz_supp hz_cyc
  let img₂ : ∀ n, Fin (c₂ n) → GradedFreeZ c₃ := fun n i => (h2_ex n i).choose
  have himg₂_supp : ∀ n i, SupportedWithin n (2 * d + 3 * D) (img₂ n i) := fun n i =>
    supportedWithin_mono (by omega) (h2_ex n i).choose_spec.1
  have himg₂_eq : ∀ n i, C.d₃ (img₂ n i) = slabGen c₂ n i - s₁ (C.d₂ (slabGen c₂ n i)) :=
    fun n i => (h2_ex n i).choose_spec.2
  let s₂ : GradedFreeZ c₂ →ₗ[ℤ] GradedFreeZ c₃ := mkGradedLinearMap img₂
  have hs₂_spread : HasSpread (2 * d + 3 * D) s₂ := hasSpread_mkGradedLinearMap img₂ himg₂_supp
  have hh₂ : C.d₃.comp s₂ + s₁.comp C.d₂ = LinearMap.id := by
    refine gradedFreeZ_linearMap_ext_slabGen fun n i => ?_
    change C.d₃ (s₂ (slabGen c₂ n i)) + s₁ (C.d₂ (slabGen c₂ n i)) = slabGen c₂ n i
    rw [mkGradedLinearMap_slabGen, himg₂_eq, sub_add_cancel]
  -- Step 3: build `s₃ : C₃ → C₄` with spread `≤ 3 * d + 4 * D` and `d₄ ∘ s₃ + s₂ ∘ d₃ = id`.
  have h3_ex : ∀ (n : ℕ) (i : Fin (c₃ n)),
      ∃ w : GradedFreeZ c₄, SupportedWithin n ((3 * d + 3 * D) + D) w ∧
        C.d₄ w = slabGen c₃ n i - s₂ (C.d₃ (slabGen c₃ n i)) := by
    intro n i
    let z : GradedFreeZ c₃ := slabGen c₃ n i - s₂ (C.d₃ (slabGen c₃ n i))
    have hz_supp : SupportedWithin n (3 * d + 3 * D) z := by
      refine supportedWithin_sub (supportedWithin_slabGen c₃ n i (3 * d + 3 * D)) ?_
      have h1 : SupportedWithin n (0 + d) (C.d₃ (slabGen c₃ n i)) :=
        supportedWithin_map_of_hasSpread C.spread_d₃ (supportedWithin_slabGen c₃ n i 0)
      exact supportedWithin_mono (by omega) (supportedWithin_map_of_hasSpread hs₂_spread h1)
    have hz_cyc : C.d₃ z = 0 := by
      dsimp [z]
      rw [map_sub]
      have hcomp := LinearMap.congr_fun hh₂ (C.d₃ (slabGen c₃ n i))
      have hd23 : C.d₂ (C.d₃ (slabGen c₃ n i)) = 0 := LinearMap.congr_fun C.d₂₃ (slabGen c₃ n i)
      change C.d₃ (s₂ (C.d₃ (slabGen c₃ n i))) + s₁ (C.d₂ (C.d₃ (slabGen c₃ n i))) =
        C.d₃ (slabGen c₃ n i) at hcomp
      rw [hd23, map_zero, add_zero] at hcomp
      rw [hcomp, sub_self]
    exact hAc.exact₃ n (3 * d + 3 * D) z hz_supp hz_cyc
  let img₃ : ∀ n, Fin (c₃ n) → GradedFreeZ c₄ := fun n i => (h3_ex n i).choose
  have himg₃_supp : ∀ n i, SupportedWithin n (3 * d + 4 * D) (img₃ n i) := fun n i =>
    supportedWithin_mono (by omega) (h3_ex n i).choose_spec.1
  have himg₃_eq : ∀ n i, C.d₄ (img₃ n i) = slabGen c₃ n i - s₂ (C.d₃ (slabGen c₃ n i)) :=
    fun n i => (h3_ex n i).choose_spec.2
  let s₃ : GradedFreeZ c₃ →ₗ[ℤ] GradedFreeZ c₄ := mkGradedLinearMap img₃
  have hs₃_spread : HasSpread (3 * d + 4 * D) s₃ := hasSpread_mkGradedLinearMap img₃ himg₃_supp
  have hh₃ : C.d₄.comp s₃ + s₂.comp C.d₃ = LinearMap.id := by
    refine gradedFreeZ_linearMap_ext_slabGen fun n i => ?_
    change C.d₄ (s₃ (slabGen c₃ n i)) + s₂ (C.d₃ (slabGen c₃ n i)) = slabGen c₃ n i
    rw [mkGradedLinearMap_slabGen, himg₃_eq, sub_add_cancel]
  -- Step 4: build `s₄ : C₄ → C₅` with spread `≤ 4 * d + 5 * D` and `d₅ ∘ s₄ + s₃ ∘ d₄ = id`.
  have h4_ex : ∀ (n : ℕ) (i : Fin (c₄ n)),
      ∃ w : GradedFreeZ c₅, SupportedWithin n ((4 * d + 4 * D) + D) w ∧
        C.d₅ w = slabGen c₄ n i - s₃ (C.d₄ (slabGen c₄ n i)) := by
    intro n i
    let z : GradedFreeZ c₄ := slabGen c₄ n i - s₃ (C.d₄ (slabGen c₄ n i))
    have hz_supp : SupportedWithin n (4 * d + 4 * D) z := by
      refine supportedWithin_sub (supportedWithin_slabGen c₄ n i (4 * d + 4 * D)) ?_
      have h1 : SupportedWithin n (0 + d) (C.d₄ (slabGen c₄ n i)) :=
        supportedWithin_map_of_hasSpread C.spread_d₄ (supportedWithin_slabGen c₄ n i 0)
      exact supportedWithin_mono (by omega) (supportedWithin_map_of_hasSpread hs₃_spread h1)
    have hz_cyc : C.d₄ z = 0 := by
      dsimp [z]
      rw [map_sub]
      have hcomp := LinearMap.congr_fun hh₃ (C.d₄ (slabGen c₄ n i))
      have hd34 : C.d₃ (C.d₄ (slabGen c₄ n i)) = 0 := LinearMap.congr_fun C.d₃₄ (slabGen c₄ n i)
      change C.d₄ (s₃ (C.d₄ (slabGen c₄ n i))) + s₂ (C.d₃ (C.d₄ (slabGen c₄ n i))) =
        C.d₄ (slabGen c₄ n i) at hcomp
      rw [hd34, map_zero, add_zero] at hcomp
      rw [hcomp, sub_self]
    exact hAc.exact₄ n (4 * d + 4 * D) z hz_supp hz_cyc
  let img₄ : ∀ n, Fin (c₄ n) → GradedFreeZ c₅ := fun n i => (h4_ex n i).choose
  have himg₄_supp : ∀ n i, SupportedWithin n (4 * d + 5 * D) (img₄ n i) := fun n i =>
    supportedWithin_mono (by omega) (h4_ex n i).choose_spec.1
  have himg₄_eq : ∀ n i, C.d₅ (img₄ n i) = slabGen c₄ n i - s₃ (C.d₄ (slabGen c₄ n i)) :=
    fun n i => (h4_ex n i).choose_spec.2
  let s₄ : GradedFreeZ c₄ →ₗ[ℤ] GradedFreeZ c₅ := mkGradedLinearMap img₄
  have hs₄_spread : HasSpread (4 * d + 5 * D) s₄ := hasSpread_mkGradedLinearMap img₄ himg₄_supp
  have hh₄ : C.d₅.comp s₄ + s₃.comp C.d₄ = LinearMap.id := by
    refine gradedFreeZ_linearMap_ext_slabGen fun n i => ?_
    change C.d₅ (s₄ (slabGen c₄ n i)) + s₃ (C.d₄ (slabGen c₄ n i)) = slabGen c₄ n i
    rw [mkGradedLinearMap_slabGen, himg₄_eq, sub_add_cancel]
  -- Step 5: `s₄ ∘ d₅ = id` follows automatically from `inj₅` and `d₄ ∘ d₅ = 0`!
  have hh₅ : s₄.comp C.d₅ = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    apply hAc.inj₅
    have hcomp := LinearMap.congr_fun hh₄ (C.d₅ x)
    have hd45 : C.d₄ (C.d₅ x) = 0 := LinearMap.congr_fun C.d₄₅ x
    change C.d₅ (s₄ (C.d₅ x)) + s₃ (C.d₄ (C.d₅ x)) = C.d₅ x at hcomp
    rw [hd45, map_zero, add_zero] at hcomp
    exact hcomp
  exact ⟨{
    s₀ := s₀
    s₁ := s₁
    s₂ := s₂
    s₃ := s₃
    s₄ := s₄
    h₀ := hh₀
    h₁ := hh₁
    h₂ := hh₂
    h₃ := hh₃
    h₄ := hh₄
    h₅ := hh₅
    spread_s₀ := hs₀_spread.mono (by omega)
    spread_s₁ := hs₁_spread.mono (by omega)
    spread_s₂ := hs₂_spread.mono (by omega)
    spread_s₃ := hs₃_spread.mono (by omega)
    spread_s₄ := hs₄_spread }⟩

/-- **Controlled 5D Diagonalization Directly from Local Acyclicity**:
Given ANY `D`-locally acyclic `Controlled5DChainComplex c₀ c₁ c₂ c₃ c₄ c₅ d`, unconditionally
produces the rebinned folded `SpreadOneIso`, parallel bounded-spread slide operators `(U, V)`, and
spread-`≤ 2` bijection `perm` diagonalizing the folded 2/3-handle matrix to the Kronecker delta! -/
theorem controlled_5d_diagonalization_of_local_acyclicity
    {c₀ c₁ c₂ c₃ c₄ c₅ : ℕ → ℕ} {d D : ℕ}
    (C : Controlled5DChainComplex c₀ c₁ c₂ c₃ c₄ c₅ d)
    (hAc : IsLocallyAcyclic5D C D) :
    let dTot : ℕ := 4 * d + 5 * D
    let a : ℕ → ℕ := foldedRank2 c₀ c₂ c₄ dTot
    let b : ℕ → ℕ := foldedRank3 c₁ c₃ c₅ dTot
    ∃ (I : SpreadOneIso a b)
      (U : BlockElementaryG b) (V : BlockElementaryF a)
      (perm : (Σ n : ℕ, Fin (a n)) ≃ (Σ m : ℕ, Fin (b m))),
      (∀ (n : ℕ) (i : Fin (a n)), |((perm ⟨n, i⟩).1 : ℤ) - (n : ℤ)| ≤ 2) ∧
      (∀ x y, pairingMatrixEntry
        ((U.toLinearEquiv.toLinearMap.comp I.equiv.toLinearMap).comp
          V.toLinearEquiv.toLinearMap) x y = if perm x = y then 1 else 0) := by
  obtain ⟨S⟩ := exists_controlled5DContraction_of_local_acyclicity C hAc
  let dTot : ℕ := 4 * d + 5 * D
  let K := S.toControlledComplex6
  let I₀ : SpreadOneIso (rebinRank (foldedWidth dTot) (tripleSumRank c₁ c₃ c₅))
      (rebinRank (foldedWidth dTot) (tripleSumRank c₀ c₂ c₄)) :=
    rebin_to_spreadOneIso (D := foldedWidth dTot) (foldedWidth_pos dTot)
      K.foldingGradedEquiv
      (K.foldingGradedEquiv_fwd_spread.mono (le_trans (by omega) (le_max_right 1 (5 * dTot))))
      (K.foldingGradedEquiv_inv_spread.mono (le_max_right 1 (5 * dTot)))
  have hodd : rebinRank (foldedWidth dTot) (tripleSumRank c₁ c₃ c₅) =
      foldedRank3 c₁ c₃ c₅ dTot := by
    unfold foldedRank3
    congr 1; funext n; unfold tripleSumRank; omega
  have heven : rebinRank (foldedWidth dTot) (tripleSumRank c₀ c₂ c₄) =
      foldedRank2 c₀ c₂ c₄ dTot := by
    unfold foldedRank2
    congr 1; funext n; unfold tripleSumRank; omega
  let I : SpreadOneIso (foldedRank2 c₀ c₂ c₄ dTot) (foldedRank3 c₁ c₃ c₅ dTot) :=
    spreadOneIsoSymm (spreadOneIsoCast hodd heven I₀)
  obtain ⟨U, V, perm, hspread, hbasis⟩ := controlled_unimodular_reduction I
  refine ⟨I, U, V, perm, hspread, fun x y => ?_⟩
  rcases x with ⟨n, i⟩
  rcases y with ⟨m, j⟩
  change (((U.toLinearEquiv (I.equiv (V.toLinearEquiv
    (DirectSum.of (fun k => Fin (foldedRank2 c₀ c₂ c₄ (4 * d + 5 * D) k) → ℤ) n (Pi.single i 1))))) m) j) =
    if perm ⟨n, i⟩ = ⟨m, j⟩ then 1 else 0
  rw [hbasis n i]
  by_cases hm : m = (perm ⟨n, i⟩).1
  · subst hm
    rw [DirectSum.of_eq_same, Pi.single_apply]
    by_cases hj : j = (perm ⟨n, i⟩).2
    · subst hj
      simp
    · have hne : perm ⟨n, i⟩ ≠ ⟨(perm ⟨n, i⟩).1, j⟩ := fun h =>
        hj (eq_of_heq (Sigma.ext_iff.mp h).2.symm)
      simp [hj, hne]
  · rw [DirectSum.of_eq_of_ne _ _ _ hm]
    have hne : perm ⟨n, i⟩ ≠ ⟨m, j⟩ := fun h => hm (congrArg Sigma.fst h).symm
    simp [hne]

end LocalAcyclicityContraction

/-! ## Part 2 — Sublevel Self-Indexing on `CappedCylinderSlabMorseStructure` -/

section SublevelSelfIndexing

/-- **Sublevel Milnor Self-Indexing on `CappedCylinder U`**:
Given ANY `CappedCylinderSlabMorseStructure hU D eU δ`, ANY open subset `W_open ⊆ CappedInterior U`
whose critical points of `S.morseFun` form a finite set `Set.range p` (`p : Fin m → W_open`) — in
particular any open sublevel `{w : CappedInterior U | S.r_sm w.1 < S.slabCut N}` — together with
disjoint compact gradient-like trajectory tubes `T i` around `p i` and trajectory-invariant bump
functions `ρ i`, invokes `MorseRearrangement5D.milnor_self_indexing_values` to produce a smooth
Morse function `f_self : W_open → ℝ` with:
- identical critical points and nondegeneracy,
- pairwise distinct critical values `f_self (p i) ∈ (idx i - 1/4, idx i + 1/4)`,
- strict index monotonicity, and
- **clean regular middle level `5 / 2`** separating `{0, 1, 2}`-handles below from
  `{3, 4, 5}`-handles above! -/
theorem exists_sublevel_self_indexed_morse_on_cappedCylinder
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : CappedCylinderSlabMorseStructure hU D eU δ)
    (W_open : TopologicalSpace.Opens (CappedInterior U))
    {m : ℕ} (p : Fin m → W_open)
    (hcrit_set : {x : W_open | IsCriticalPt 5 (fun z : W_open => (6 : ℝ) * S.morseFun z.1.1 - 1 / 2) x} =
      Set.range p)
    {T : Fin m → Set W_open} (hT_comp : ∀ i, IsCompact (T i)) (hT_mem : ∀ i, p i ∈ T i)
    (hT_disj_le : ∀ i j : Fin m, i ≠ j → S.critIdx (p i).1 ≤ S.critIdx (p j).1 → Disjoint (T i) (T j))
    {ρ : Fin m → W_open → ℝ}
    (hρ_sm : ∀ i, ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (ρ i))
    (hρ_Icc : ∀ i x, ρ i x ∈ Set.Icc (0 : ℝ) 1)
    (hρ_zero : ∀ i x, x ∉ T i → ρ i x = 0)
    (hρ_one : ∀ i, ρ i =ᶠ[𝓝 (p i)] fun _ => (1 : ℝ))
    (hgrad : ∀ i, ∀ x ∈ T i,
      ¬ IsCriticalPt 5 (fun z : W_open => (6 : ℝ) * S.morseFun z.1.1 - 1 / 2) x →
      ∃ v : TangentSpace (𝓘(ℝ, Euc 5)) x,
        0 < mfderivReal 5 (fun z : W_open => (6 : ℝ) * S.morseFun z.1.1 - 1 / 2) x v ∧
        mfderivReal 5 (ρ i) x v = 0) :
    ∃ f_self : W_open → ℝ,
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ f_self ∧
      (∀ x : W_open, (∀ i : Fin m, x ∉ T i) → f_self x = (6 : ℝ) * S.morseFun x.1.1 - 1 / 2) ∧
      {x : W_open | IsCriticalPt 5 f_self x} = Set.range p ∧
      (∀ i : Fin m, f_self (p i) ∈ Set.Ioo ((S.critIdx (p i).1 : ℝ) - 1 / 4)
        ((S.critIdx (p i).1 : ℝ) + 1 / 4)) ∧
      Function.Injective (fun i : Fin m => f_self (p i)) ∧
      (∀ i j : Fin m, S.critIdx (p i).1 < S.critIdx (p j).1 → f_self (p i) < f_self (p j)) ∧
      (∀ x : W_open, f_self x = 5 / 2 → ¬ IsCriticalPt 5 f_self x) := by
  let g : W_open → ℝ := fun z => (6 : ℝ) * S.morseFun z.1.1 - 1 / 2
  have hval_sm : ContMDiff (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (Subtype.val : W_open → CappedInterior U) :=
    contMDiff_subtype_val
  have hg_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g :=
    (contMDiff_const.mul (S.morseFun_smooth_int.comp hval_sm)).sub contMDiff_const
  have hg_Ioo : ∀ i : Fin m, g (p i) ∈ Set.Ioo (-1 / 2 : ℝ) (11 / 2) := fun i => by
    have hb := S.morseFun_int_bounds (p i).1
    constructor <;> dsimp [g] <;> linarith
  obtain ⟨f_self, hf_sm, hf_crit, _, hf_out, hf_Ioo, hf_inj, hf_mono, hf_reg, _, _⟩ :=
    milnor_self_indexing_values (n := 5) hg_sm (a := -1 / 2) (b := 11 / 2)
      (by norm_num) (by norm_num) hcrit_set hg_Ioo (fun i => S.critIdx (p i).1)
      hT_comp hT_mem hT_disj_le hρ_sm hρ_Icc hρ_zero hρ_one hgrad
  exact ⟨f_self, hf_sm, hf_out, hf_crit.trans hcrit_set, hf_Ioo, hf_inj, hf_mono, hf_reg⟩

end SublevelSelfIndexing

end Poincare4DModern.Outer
