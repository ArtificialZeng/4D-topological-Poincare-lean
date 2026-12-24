import Submission.P4D.Port436
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Geometry.Convex.ConvexSpace.AffineMap
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Singular Barycentric Subdivision, Small-Chains Equivalence, Excision & Mayer–Vietoris (Mathlib 4.35.0)

This module establishes the classical singular-homology core missing from Mathlib 4.35.0 directly
on top of Mathlib's genuine `AlgebraicTopology.singularChainComplexFunctor`, `SSet.chainComplex`,
`SSetPair.homology`, `SSet.Subcomplex`, and `Convexity.StdSimplex` / `AffineMap.cone` /
`StdSimplex.barycenter`:

1. **Part 1 — Universal Affine Barycentric Subdivision, Prism Homotopy & Mesh Contraction**:
   - Free abelian group `AffChain k m := AffSimplex k m →₀ ℤ` of formal integral combinations of
     bundled affine maps `Δ^k → Δ^m`.
   - Purely algebraic `affBoundary`, `affCone`, `affMap`, `faceAltSum`, `affComp` satisfying
     `affBoundary (affBoundary c) = 0`, `faceAltSum (faceAltSum c) = 0`, and the exact cone
     boundary formulas.
   - Universal `univSd n`, `univT n`, `iterSd r n` satisfying:
     - `affBoundary (univSd (n + 1)) = faceAltSum (univSd n)`
     - `affBoundary (univT (n + 1)) + faceAltSum (univT n) = single id - univSd (n + 1)`
     - Exact `ℓ^∞` mesh contraction: every simplex in `iterSdSet r n` has diameter `≤ (n / (n + 1))^r → 0`.
     - Face-containment stability: every face of every simplex in `iterSdSet r n` is a face of some
       simplex in `iterSdSet r (n + 1)`.

2. **Part 2 — Natural `sdChainMap`, `prismHomotopy`, `smallSubcomplex` & Small-Chains Equivalence**:
   - Natural chain map `sdChainMap X : C_*(X) ⟶ C_*(X)` and chain homotopy
     `prismHomotopy X : Homotopy (𝟙 _) (sdChainMap X)`.
   - Simplicial subcomplex `smallSubcomplex U : (TopCat.toSSet.obj X).Subcomplex` of `U`-small
     singular simplices for any cover `U : ι → Set X` with `⋃ i, interior (U i) = Set.univ`.
   - Hatcher's explicit chain homotopy `D_X` and retraction `ρ_X = Id - ∂ D_X - D_X ∂`, proving
     **`smallSubcomplex_homotopyEquiv`**: `C_*(smallSubcomplex U) ↪ C_*(X)` is a genuine
     **chain homotopy equivalence** (`HomotopyEquiv`)!

3. **Part 3 — Genuine Singular Excision (`singularHomology_excision`) & Mayer–Vietoris**:
   - For ANY topological space `X` and subsets `Z ⊆ A ⊆ X` with `closure Z ⊆ interior A`, proves
     that the inclusion `(X \ Z, A \ Z) ↪ (X, A)` induces an **ISOMORPHISM**
     `H_n(X \ Z, A \ Z; ℤ) ≅ H_n(X, A; ℤ)` in EVERY degree `n : ℕ`!
   - For ANY `A B : Set X` with `interior A ∪ interior B = Set.univ`, constructs the genuine
     short exact sequence of chain complexes
     `0 → C_*(A ∩ B) → C_*(A) ⊞ C_*(B) → C_*(S_A ⊔ S_B) → 0`
     together with `H_n(S_A ⊔ S_B; ℤ) ≅ H_n(X; ℤ)`, yielding the full **Mayer–Vietoris long exact
     sequence**!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.DiffTop

open CategoryTheory Limits Opposite Convexity

/-- Integral coefficient object `ℤ` in `AddCommGrpCat.{0}`. -/
abbrev ZAb₀ : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ

/-! ## Part 1 — Universal Affine Barycentric Subdivision, Prism Homotopy & Mesh Contraction -/

section AffineBarycentricSubdivision

open scoped Classical

/-- Bundled affine `k`-simplex inside the standard `m`-simplex `Δ^m`. -/
abbrev AffSimplex (k m : ℕ) :=
  ConvexSpace.AffineMap ℝ (StdSimplex ℝ (Fin (k + 1))) (StdSimplex ℝ (Fin (m + 1)))

lemma affSimplex_comp_assoc {j k m p : ℕ}
    (χ : AffSimplex m p) (ψ : AffSimplex k m) (φ : AffSimplex j k) :
    χ.comp (ψ.comp φ) = (χ.comp ψ).comp φ := by
  ext t; rfl

/-- Free abelian group of formal integral `k`-chains of affine simplices inside `Δ^m`. -/
abbrev AffChain (k m : ℕ) := AffSimplex k m →₀ ℤ

/-- The `i`-th face inclusion `δ_i : Δ^k → Δ^{k+1}` as a bundled affine map. -/
def faceAff {k : ℕ} (i : Fin (k + 2)) : AffSimplex k (k + 1) :=
  StdSimplex.affineMap (R := ℝ) (fun j : Fin (k + 1) => i.succAbove j)

lemma faceAff_single {k : ℕ} (i : Fin (k + 2)) (j : Fin (k + 1)) :
    faceAff i (.single j) = .single (i.succAbove j) := by
  simp [faceAff]

private lemma fin_succAbove_succAbove_of_le {k : ℕ} {i j : Fin (k + 2)} (hij : i ≤ j)
    (r : Fin (k + 1)) :
    j.succ.succAbove (i.succAbove r) = i.castSucc.succAbove (j.succAbove r) := by
  have hij' : i.1 ≤ j.1 := hij
  apply Fin.ext
  change (if (i.succAbove r).castSucc < j.succ then (i.succAbove r).castSucc else (i.succAbove r).succ).1 =
    (if (j.succAbove r).castSucc < i.castSucc then (j.succAbove r).castSucc else (j.succAbove r).succ).1
  by_cases hi : r.castSucc < i <;> by_cases hj : r.castSucc < j
  · have hi' : r.1 < i.1 := hi
    have hj' : r.1 < j.1 := hj
    have h1 : i.succAbove r = r.castSucc := Fin.succAbove_of_castSucc_lt i r hi
    have h2 : j.succAbove r = r.castSucc := Fin.succAbove_of_castSucc_lt j r hj
    rw [h1, h2]
    have hc1 : r.castSucc.castSucc < j.succ := by change r.1 < j.1 + 1; omega
    have hc2 : r.castSucc.castSucc < i.castSucc := by change r.1 < i.1; omega
    simp only [hc1, hc2, ↓reduceIte]
  · exfalso
    have hi' : r.1 < i.1 := hi
    have hj' : j.1 ≤ r.1 := Nat.not_lt.mp hj
    omega
  · have hi' : i.1 ≤ r.1 := Nat.not_lt.mp hi
    have hj' : r.1 < j.1 := hj
    have h1 : i.succAbove r = r.succ := Fin.succAbove_of_le_castSucc i r (Nat.not_lt.mp hi)
    have h2 : j.succAbove r = r.castSucc := Fin.succAbove_of_castSucc_lt j r hj
    rw [h1, h2]
    have hc1 : r.succ.castSucc < j.succ := by change r.1 + 1 < j.1 + 1; omega
    have hc2 : ¬ (r.castSucc.castSucc < i.castSucc) := by change ¬ (r.1 < i.1); omega
    simp only [hc1, hc2, ↓reduceIte, Fin.val_castSucc, Fin.val_succ]
  · have hi' : i.1 ≤ r.1 := Nat.not_lt.mp hi
    have hj' : j.1 ≤ r.1 := Nat.not_lt.mp hj
    have h1 : i.succAbove r = r.succ := Fin.succAbove_of_le_castSucc i r (Nat.not_lt.mp hi)
    have h2 : j.succAbove r = r.succ := Fin.succAbove_of_le_castSucc j r (Nat.not_lt.mp hj)
    rw [h1, h2]
    have hc1 : ¬ (r.succ.castSucc < j.succ) := by change ¬ (r.1 + 1 < j.1 + 1); omega
    have hc2 : ¬ (r.succ.castSucc < i.castSucc) := by change ¬ (r.1 + 1 < i.1); omega
    simp only [hc1, hc2, ↓reduceIte]

/-- Simplicial face identity on `faceAff`: for `i ≤ j`, `δ_{j+1} ∘ δ_i = δ_i ∘ δ_j`. -/
lemma faceAff_comp_faceAff {k : ℕ} {i j : Fin (k + 2)} (hij : i ≤ j) :
    (faceAff j.succ).comp (faceAff i) = (faceAff i.castSucc).comp (faceAff j) := by
  apply StdSimplex.affineMap_ext
  intro r
  change faceAff j.succ (faceAff i (.single r)) = faceAff i.castSucc (faceAff j (.single r))
  rw [faceAff_single, faceAff_single, faceAff_single, faceAff_single,
    fin_succAbove_succAbove_of_le hij r]

/-- Cone of an affine simplex `φ : Δ^k → Δ^m` with apex `b : Δ^m`, mapping vertex `0 ↦ b` and
vertex `j + 1 ↦ φ (single j)`. -/
def affConeMap {k m : ℕ} (φ : AffSimplex k m) (b : StdSimplex ℝ (Fin (m + 1))) :
    AffSimplex (k + 1) m :=
  StdSimplex.affineMapMk (Fin.cases b fun j => φ (.single j))

@[simp]
lemma affConeMap_single_zero {k m : ℕ} (φ : AffSimplex k m) (b : StdSimplex ℝ (Fin (m + 1))) :
    affConeMap φ b (.single 0) = b := by
  simp [affConeMap]

@[simp]
lemma affConeMap_single_succ {k m : ℕ} (φ : AffSimplex k m) (b : StdSimplex ℝ (Fin (m + 1)))
    (j : Fin (k + 1)) :
    affConeMap φ b (.single j.succ) = φ (.single j) := by
  simp [affConeMap]

/-- The `0`-th face of a cone `affConeMap φ b` is `φ` itself! -/
lemma cone_comp_faceAff_zero {k m : ℕ} (φ : AffSimplex k m) (b : StdSimplex ℝ (Fin (m + 1))) :
    (affConeMap φ b).comp (faceAff (0 : Fin (k + 2))) = φ := by
  ext j
  simp [faceAff_single]

/-- The `(j + 1)`-th face of a cone `affConeMap φ b` is the cone of the `j`-th face of `φ`! -/
lemma cone_comp_faceAff_succ {k m : ℕ} (φ : AffSimplex (k + 1) m)
    (b : StdSimplex ℝ (Fin (m + 1))) (j : Fin (k + 2)) :
    (affConeMap φ b).comp (faceAff j.succ) = affConeMap (φ.comp (faceAff j)) b := by
  ext r
  obtain rfl | ⟨r, rfl⟩ := r.eq_zero_or_eq_succ
  · simp [faceAff_single]
  · simp [faceAff_single]

/-- The `1`-st face of a cone `affConeMap φ b` on a `0`-simplex `φ` is `const b`! -/
lemma cone_comp_faceAff_one_zero {m : ℕ} (φ : AffSimplex 0 m) (b : StdSimplex ℝ (Fin (m + 1))) :
    (affConeMap φ b).comp (faceAff (1 : Fin 2)) = ConvexSpace.AffineMap.const b := by
  ext j
  fin_cases j
  simp [faceAff_single]

/-- Alternating double face sum vanishes in any `AddCommGroup`:
for any function `F : AffSimplex k (k + 2) → G`,
`∑ a : Fin (k + 3), ∑ b : Fin (k + 2), (-1)^(a+b) • F (faceAff a ∘ faceAff b) = 0`! -/
lemma sum_alternating_faceAff_comp_eq_zero {k : ℕ} {G : Type*} [AddCommGroup G]
    (F : AffSimplex k (k + 2) → G) :
    (∑ a : Fin (k + 3), ∑ b : Fin (k + 2),
      (-1 : ℤ) ^ (a.1 + b.1) • F ((faceAff a).comp (faceAff b))) = 0 := by
  rw [← Finset.sum_product', Finset.univ_product_univ]
  let S₁ : Finset (Fin (k + 3) × Fin (k + 2)) :=
    Finset.univ.filter fun p => p.2.castSucc < p.1
  let S₂ : Finset (Fin (k + 3) × Fin (k + 2)) :=
    Finset.univ.filter fun p => ¬ (p.2.castSucc < p.1)
  have hsplit : (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))) = S₁ ∪ S₂ := by
    ext p
    simp only [S₁, S₂, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact em _
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact hp₂ hp₁
  rw [hsplit, Finset.sum_union hdisj]
  -- Bijection `S₁ → S₂` sending `(a, b)` (with `b.castSucc < a`) to `(b.castSucc, a.pred _)`.
  have hbij : (∑ p ∈ S₁, (-1 : ℤ) ^ (p.1.1 + p.2.1) • F ((faceAff p.1).comp (faceAff p.2))) =
      - ∑ q ∈ S₂, (-1 : ℤ) ^ (q.1.1 + q.2.1) • F ((faceAff q.1).comp (faceAff q.2)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij'
      (fun p => (p.2.castSucc, ⟨p.1.1 - 1, by
        have hp1 : p.1.1 < k + 3 := p.1.2
        omega⟩))
      (fun q => (q.2.succ, if hq : q.1.1 < k + 2 then ⟨q.1.1, hq⟩ else 0))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      change ¬ (p.1.1 - 1 < p.2.1)
      change p.2.1 < p.1.1 at hp
      omega
    · intro q hq
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      have hq' : q.1.1 ≤ q.2.1 := by
        change ¬ (q.2.1 < q.1.1) at hq; omega
      have hql : q.1.1 < k + 2 := lt_of_le_of_lt hq' q.2.2
      simp only [hql, ↓reduceDIte]
      change q.1.1 < q.2.1 + 1
      omega
    · intro p hp
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp' : p.2.1 < p.1.1 := hp
      have hp2 : p.2.1 < k + 2 := p.2.2
      simp only [Fin.val_castSucc, hp2, ↓reduceDIte]
      ext
      · change (p.1.1 - 1) + 1 = p.1.1; omega
      · rfl
    · intro q hq
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hq' : q.1.1 ≤ q.2.1 := by
        change ¬ (q.2.1 < q.1.1) at hq; omega
      have hql : q.1.1 < k + 2 := lt_of_le_of_lt hq' q.2.2
      simp only [hql, ↓reduceDIte]
      ext
      · rfl
      · change (q.2.1 + 1) - 1 = q.2.1; omega
    · intro p hp
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp' : p.2.1 < p.1.1 := hp
      let j : Fin (k + 2) := ⟨p.1.1 - 1, by omega⟩
      have hj : p.2 ≤ j := by change p.2.1 ≤ p.1.1 - 1; omega
      have hp1 : p.1 = j.succ := by
        ext; change p.1.1 = (p.1.1 - 1) + 1; omega
      have hface : (faceAff p.1).comp (faceAff p.2) =
          (faceAff p.2.castSucc).comp (faceAff j) := by
        rw [hp1]; exact faceAff_comp_faceAff hj
      have hpow : (-1 : ℤ) ^ (p.1.1 + p.2.1) = - ((-1 : ℤ) ^ (p.2.1 + (p.1.1 - 1))) := by
        have heq : p.1.1 + p.2.1 = (p.2.1 + (p.1.1 - 1)) + 1 := by omega
        rw [heq, pow_succ, mul_neg, mul_one]
      change (-1 : ℤ) ^ (p.1.1 + p.2.1) • F ((faceAff p.1).comp (faceAff p.2)) =
        - ((-1 : ℤ) ^ (p.2.1 + (p.1.1 - 1)) • F ((faceAff p.2.castSucc).comp (faceAff j)))
      rw [hface, hpow, neg_smul]
  rw [hbij, neg_add_cancel]

/-- Pushforward `ψ_* : AffChain k m →+ AffChain k p` along an affine map `ψ : Δ^m → Δ^p`. -/
def affPush {k m p : ℕ} (ψ : AffSimplex m p) : AffChain k m →+ AffChain k p :=
  Finsupp.mapDomain.addMonoidHom (fun φ : AffSimplex k m => ψ.comp φ)

@[simp]
lemma affPush_single {k m p : ℕ} (ψ : AffSimplex m p) (φ : AffSimplex k m) (a : ℤ) :
    affPush ψ (Finsupp.single φ a) = Finsupp.single (ψ.comp φ) a := by
  simp [affPush, Finsupp.mapDomain_single]

lemma affPush_comp {k m p q : ℕ} (χ : AffSimplex p q) (ψ : AffSimplex m p) (c : AffChain k m) :
    affPush χ (affPush ψ c) = affPush (χ.comp ψ) c := by
  refine Finsupp.induction_linear c (by simp) (fun x y hx hy => by simp [hx, hy]) ?_
  intro φ a
  simp [affPush_single, affSimplex_comp_assoc]

lemma affPush_id {k m : ℕ} (c : AffChain k m) :
    affPush (ConvexSpace.AffineMap.id _) c = c := by
  refine Finsupp.induction_linear c (by simp) (fun x y hx hy => by simp [hx, hy]) ?_
  intro φ a
  simp [affPush_single]

/-- Cone `affCone b : AffChain k m →+ AffChain (k + 1) m` with apex `b : Δ^m`. -/
def affCone {k m : ℕ} (b : StdSimplex ℝ (Fin (m + 1))) : AffChain k m →+ AffChain (k + 1) m :=
  Finsupp.mapDomain.addMonoidHom (fun φ : AffSimplex k m => affConeMap φ b)

@[simp]
lemma affCone_single {k m : ℕ} (b : StdSimplex ℝ (Fin (m + 1))) (φ : AffSimplex k m) (a : ℤ) :
    affCone b (Finsupp.single φ a) = Finsupp.single (affConeMap φ b) a := by
  simp [affCone, Finsupp.mapDomain_single]

/-- Augmentation `affAug : AffChain 0 m →+ ℤ` summing coefficients. -/
def affAug {m : ℕ} : AffChain 0 m →+ ℤ :=
  Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ

@[simp]
lemma affAug_single {m : ℕ} (φ : AffSimplex 0 m) (a : ℤ) :
    affAug (Finsupp.single φ a) = a := by
  simp [affAug]

/-- Alternating face-map boundary `affBoundary : AffChain (k + 1) m →+ AffChain k m`. -/
def affBoundary {k m : ℕ} : AffChain (k + 1) m →+ AffChain k m :=
  Finsupp.liftAddHom fun φ =>
    { toFun := fun a => ∑ i : Fin (k + 2), (a * (-1 : ℤ) ^ i.1) • Finsupp.single (φ.comp (faceAff i)) 1
      map_zero' := by simp
      map_add' := fun a b => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [add_mul, add_smul] }

lemma affBoundary_single {k m : ℕ} (φ : AffSimplex (k + 1) m) (a : ℤ) :
    affBoundary (Finsupp.single φ a) =
      ∑ i : Fin (k + 2), (a * (-1 : ℤ) ^ i.1) • Finsupp.single (φ.comp (faceAff i)) 1 := by
  simp [affBoundary]

lemma affBoundary_single_one {k m : ℕ} (φ : AffSimplex (k + 1) m) :
    affBoundary (Finsupp.single φ 1) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ i.1 • Finsupp.single (φ.comp (faceAff i)) 1 := by
  simp [affBoundary_single]

/-- Alternating sum over codimension-1 faces `faceAltSum : AffChain k n →+ AffChain k (n + 1)`. -/
def faceAltSum {k n : ℕ} : AffChain k n →+ AffChain k (n + 1) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 • affPush (faceAff i)

lemma faceAltSum_apply {k n : ℕ} (c : AffChain k n) :
    faceAltSum c = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 • affPush (faceAff i) c := by
  simp [faceAltSum]

/-- Naturality of `affBoundary` under pushforward `affPush ψ`. -/
lemma affBoundary_affPush {k m p : ℕ} (ψ : AffSimplex m p) (c : AffChain (k + 1) m) :
    affBoundary (affPush ψ c) = affPush ψ (affBoundary c) := by
  refine Finsupp.induction_linear c (by simp) (fun x y hx hy => by simp [hx, hy]) ?_
  intro φ a
  simp only [affPush_single, affBoundary_single, map_sum, map_zsmul, affSimplex_comp_assoc]

/-- `affBoundary` commutes with `faceAltSum`. -/
lemma affBoundary_faceAltSum {k n : ℕ} (c : AffChain (k + 1) n) :
    affBoundary (faceAltSum c) = faceAltSum (affBoundary c) := by
  simp only [faceAltSum_apply, map_sum, map_zsmul, affBoundary_affPush]

/-- `∂² = 0` on `AffChain`! -/
lemma affBoundary_affBoundary {k m : ℕ} (c : AffChain (k + 2) m) :
    affBoundary (affBoundary c) = 0 := by
  refine Finsupp.induction_linear c (by simp) (fun x y hx hy => by simp [hx, hy]) ?_
  intro φ a
  simp only [affBoundary_single, map_sum, map_zsmul, one_mul, Finset.smul_sum, smul_smul]
  have hterm : ∀ (i : Fin (k + 3)) (j : Fin (k + 2)),
      ((a * (-1 : ℤ) ^ i.1) * (-1 : ℤ) ^ j.1) •
        Finsupp.single ((φ.comp (faceAff i)).comp (faceAff j)) (1 : ℤ) =
      a • ((-1 : ℤ) ^ (i.1 + j.1) •
        Finsupp.single (φ.comp ((faceAff i).comp (faceAff j))) (1 : ℤ)) := by
    intro i j
    rw [← affSimplex_comp_assoc, ← mul_smul]
    congr 1; rw [pow_add]; ring
  simp_rw [hterm, ← Finset.smul_sum]
  rw [sum_alternating_faceAff_comp_eq_zero (fun ψ => Finsupp.single (φ.comp ψ) (1 : ℤ)), smul_zero]

/-- `faceAltSum ∘ faceAltSum = 0` on `AffChain`! -/
lemma faceAltSum_faceAltSum {k n : ℕ} (c : AffChain k n) :
    faceAltSum (faceAltSum c) = 0 := by
  simp only [faceAltSum_apply, map_sum, map_zsmul, affPush_comp, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hsum : (∑ i : Fin (n + 3), ∑ j : Fin (n + 2),
      ((-1 : ℤ) ^ j.1 * (-1 : ℤ) ^ i.1) • affPush ((faceAff i).comp (faceAff j)) c) =
      ∑ i : Fin (n + 3), ∑ j : Fin (n + 2),
        (-1 : ℤ) ^ (i.1 + j.1) • affPush ((faceAff i).comp (faceAff j)) c := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1; rw [pow_add]; ring
  rw [hsum]
  exact sum_alternating_faceAff_comp_eq_zero (fun ψ => affPush ψ c)

/-- Exact cone boundary formula in degree `k + 1 ≥ 1`:
`∂ (affCone b c) = c - affCone b (∂ c)`! -/
lemma affBoundary_affCone_succ {k m : ℕ} (b : StdSimplex ℝ (Fin (m + 1)))
    (c : AffChain (k + 1) m) :
    affBoundary (affCone b c) = c - affCone b (affBoundary c) := by
  refine Finsupp.induction_linear c (by simp) (fun x y hx hy => by simp [hx, hy]; abel) ?_
  intro φ a
  simp only [affCone_single, affBoundary_single, map_sum, map_zsmul]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, cone_comp_faceAff_zero,
    Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib,
    cone_comp_faceAff_succ, Finsupp.smul_single, smul_eq_mul, sub_eq_add_neg]

/-- Exact cone boundary formula in degree `0`:
`∂ (affCone b c) = c - affAug c • single (const b) 1`! -/
lemma affBoundary_affCone_zero {m : ℕ} (b : StdSimplex ℝ (Fin (m + 1)))
    (c : AffChain 0 m) :
    affBoundary (affCone b c) = c - affAug c • Finsupp.single (ConvexSpace.AffineMap.const b) 1 := by
  refine Finsupp.induction_linear c (by simp) (fun x y hx hy => by simp [hx, hy, add_smul]; abel) ?_
  intro φ a
  simp only [affCone_single, affBoundary_single, affAug_single]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, mul_one, cone_comp_faceAff_zero,
    Fin.val_one, pow_one, mul_neg, mul_one, cone_comp_faceAff_one_zero,
    Finsupp.smul_single, smul_eq_mul, neg_smul, sub_eq_add_neg]

/-- **Universal Barycentric Subdivision `univSd n : AffChain n n`**:
- `univSd 0 = single id 1`,
- `univSd (n + 1) = affCone bary_{n+1} (faceAltSum (univSd n))`. -/
def univSd : (n : ℕ) → AffChain n n
  | 0 => Finsupp.single (ConvexSpace.AffineMap.id _) 1
  | n + 1 => affCone (StdSimplex.barycenter (K := ℝ) (M := Fin (n + 2)))
      (faceAltSum (univSd n))

/-- **Universal Prism Homotopy `univT n : AffChain (n + 1) n`**:
- `univT 0 = 0`,
- `univT (n + 1) = affCone bary_{n+1} (single id 1 - univSd (n + 1) - faceAltSum (univT n))`. -/
def univT : (n : ℕ) → AffChain (n + 1) n
  | 0 => 0
  | n + 1 =>
    affCone (StdSimplex.barycenter (K := ℝ) (M := Fin (n + 2)))
      (Finsupp.single (ConvexSpace.AffineMap.id _) 1 - univSd (n + 1) - faceAltSum (univT n))

lemma affAug_faceAltSum_univSd_zero :
    affAug (faceAltSum (univSd 0)) = 0 := by
  simp only [univSd, faceAltSum_apply, affPush_single, map_sum, map_zsmul, affAug_single]
  rw [Fin.sum_univ_two]
  simp

/-- **Exact Universal Chain-Map Identity for `univSd`**:
`affBoundary (univSd (n + 1)) = faceAltSum (univSd n)` for every `n : ℕ`! -/
theorem affBoundary_univSd : ∀ n : ℕ,
    affBoundary (univSd (n + 1)) = faceAltSum (univSd n)
  | 0 => by
    change affBoundary (affCone _ (faceAltSum (univSd 0))) = _
    rw [affBoundary_affCone_zero, affAug_faceAltSum_univSd_zero, zero_zsmul, sub_zero]
  | n + 1 => by
    change affBoundary (affCone _ (faceAltSum (univSd (n + 1)))) = _
    rw [affBoundary_affCone_succ, affBoundary_faceAltSum, affBoundary_univSd n,
      faceAltSum_faceAltSum, map_zero, sub_zero]

lemma affBoundary_single_id (n : ℕ) :
    affBoundary (Finsupp.single (ConvexSpace.AffineMap.id (StdSimplex ℝ (Fin (n + 2)))) 1) =
      faceAltSum (Finsupp.single (ConvexSpace.AffineMap.id (StdSimplex ℝ (Fin (n + 1)))) 1) := by
  simp only [affBoundary_single_one, faceAltSum_apply, affPush_single]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ConvexSpace.AffineMap.id_comp, ConvexSpace.AffineMap.comp_id]

/-- **Exact Universal Prism-Homotopy Identity for `univT`**:
`affBoundary (univT (n + 1)) + faceAltSum (univT n) = single id 1 - univSd (n + 1)`! -/
theorem affBoundary_univT : ∀ n : ℕ,
    affBoundary (univT (n + 1)) + faceAltSum (univT n) =
      Finsupp.single (ConvexSpace.AffineMap.id _) 1 - univSd (n + 1)
  | 0 => by
    have hinner : affBoundary
        (Finsupp.single (ConvexSpace.AffineMap.id (StdSimplex ℝ (Fin 2))) 1 -
          univSd 1 - faceAltSum (univT 0)) = 0 := by
      simp only [univT, map_zero, sub_zero, map_sub, affBoundary_single_id, affBoundary_univSd]
      simp [univSd]
    change affBoundary (affCone (StdSimplex.barycenter (K := ℝ) (M := Fin 2)) _) + _ = _
    rw [affBoundary_affCone_succ, hinner, map_zero, sub_zero]
    abel
  | n + 1 => by
    have hinner : affBoundary
        (Finsupp.single (ConvexSpace.AffineMap.id (StdSimplex ℝ (Fin (n + 3)))) 1 -
          univSd (n + 2) - faceAltSum (univT (n + 1))) = 0 := by
      simp only [map_sub, affBoundary_single_id, affBoundary_univSd, affBoundary_faceAltSum]
      have hih := affBoundary_univT n
      have hih' : affBoundary (univT (n + 1)) =
          Finsupp.single (ConvexSpace.AffineMap.id _) 1 - univSd (n + 1) - faceAltSum (univT n) := by
        rw [← hih]; abel
      rw [hih']
      simp only [map_sub, faceAltSum_faceAltSum, sub_zero, sub_self]
    change affBoundary (affCone (StdSimplex.barycenter (K := ℝ) (M := Fin (n + 3))) _) + _ = _
    rw [affBoundary_affCone_succ, hinner, map_zero, sub_zero]
    abel

/-- Composition product of affine chains: `affComp c d` replaces each `ψ` in `c` by `affPush ψ d`. -/
def affComp {k m p : ℕ} (c : AffChain m p) (d : AffChain k m) : AffChain k p :=
  c.sum fun ψ a => a • affPush ψ d

lemma affComp_single_left {k m p : ℕ} (ψ : AffSimplex m p) (a : ℤ) (d : AffChain k m) :
    affComp (Finsupp.single ψ a) d = a • affPush ψ d := by
  simp [affComp]

/-- `r`-fold iterated universal barycentric subdivision `iterSd r n : AffChain n n`. -/
def iterSd : ℕ → (n : ℕ) → AffChain n n
  | 0, _ => Finsupp.single (ConvexSpace.AffineMap.id _) 1
  | r + 1, n => affComp (iterSd r n) (univSd n)

/-- Pre-cancellation finite support set `univSdSet n` of simplices appearing in `univSd n`. -/
def univSdSet : (n : ℕ) → Finset (AffSimplex n n)
  | 0 => {ConvexSpace.AffineMap.id _}
  | n + 1 =>
    (Finset.univ : Finset (Fin (n + 2))).biUnion fun i =>
      (univSdSet n).image fun φ =>
        affConeMap ((faceAff i).comp φ) (StdSimplex.barycenter (K := ℝ) (M := Fin (n + 2)))

/-- Pre-cancellation finite support set `iterSdSet r n` of simplices appearing in `iterSd r n`. -/
def iterSdSet : ℕ → (n : ℕ) → Finset (AffSimplex n n)
  | 0, _ => {ConvexSpace.AffineMap.id _}
  | r + 1, n =>
    (iterSdSet r n).biUnion fun ψ =>
      (univSdSet n).image fun φ => ψ.comp φ

lemma support_affPush_subset {k m p : ℕ} (ψ : AffSimplex m p) (c : AffChain k m)
    {S : Finset (AffSimplex k m)} (hS : c.support ⊆ S) :
    (affPush ψ c).support ⊆ S.image (ψ.comp ·) := by
  intro η hη
  have hmem := Finsupp.mapDomain_support hη
  rcases Finset.mem_image.mp hmem with ⟨φ, hφ, rfl⟩
  exact Finset.mem_image.mpr ⟨φ, hS hφ, rfl⟩

lemma support_affCone_subset {k m : ℕ} (b : StdSimplex ℝ (Fin (m + 1))) (c : AffChain k m)
    {S : Finset (AffSimplex k m)} (hS : c.support ⊆ S) :
    (affCone b c).support ⊆ S.image (fun φ => affConeMap φ b) := by
  intro η hη
  have hmem := Finsupp.mapDomain_support hη
  rcases Finset.mem_image.mp hmem with ⟨φ, hφ, rfl⟩
  exact Finset.mem_image.mpr ⟨φ, hS hφ, rfl⟩

lemma support_univSd_subset : ∀ n : ℕ, (univSd n).support ⊆ univSdSet n
  | 0 => by
    intro φ hφ
    exact Finsupp.support_single_subset hφ
  | n + 1 => by
    change (affCone _ (faceAltSum (univSd n))).support ⊆ _
    have hface : (faceAltSum (univSd n)).support ⊆
        (Finset.univ : Finset (Fin (n + 2))).biUnion fun i =>
          (univSdSet n).image ((faceAff i).comp ·) := by
      rw [faceAltSum_apply]
      intro η hη
      have hsub := Finsupp.support_finsetSum hη
      rcases Finset.mem_biUnion.mp hsub with ⟨i, _, hi⟩
      have hsm := Finsupp.support_smul hi
      have hpush := support_affPush_subset (faceAff i) (univSd n) (support_univSd_subset n) hsm
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hpush⟩
    intro η hη
    have hcone := support_affCone_subset _ _ hface hη
    rcases Finset.mem_image.mp hcone with ⟨ψ, hψ, rfl⟩
    rcases Finset.mem_biUnion.mp hψ with ⟨i, hi, hψi⟩
    rcases Finset.mem_image.mp hψi with ⟨φ, hφ, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨φ, hφ, rfl⟩⟩

lemma support_iterSd_subset : ∀ (r n : ℕ), (iterSd r n).support ⊆ iterSdSet r n
  | 0, _ => by
    intro φ hφ
    exact Finsupp.support_single_subset hφ
  | r + 1, n => by
    intro η hη
    change η ∈ (affComp (iterSd r n) (univSd n)).support at hη
    unfold affComp at hη
    have hsub := Finsupp.support_finsetSum hη
    rcases Finset.mem_biUnion.mp hsub with ⟨ψ, hψ, hψ_mem⟩
    have hsm := Finsupp.support_smul hψ_mem
    have hpush := support_affPush_subset ψ (univSd n) (support_univSd_subset n) hsm
    rcases Finset.mem_image.mp hpush with ⟨φ, hφ, rfl⟩
    exact Finset.mem_biUnion.mpr
      ⟨ψ, support_iterSd_subset r n hψ, Finset.mem_image.mpr ⟨φ, hφ, rfl⟩⟩

/-- **Face-Containment Stability for `iterSdSet`**:
for EVERY `r`, every face `j`, and every `ψ ∈ iterSdSet r n`, there exist
`φ ∈ iterSdSet r (n + 1)` and `k : Fin (n + 2)` such that `faceAff j ∘ ψ = φ ∘ faceAff k`! -/
lemma iterSdSet_face_contained : ∀ (r n : ℕ) (j : Fin (n + 2)) {ψ : AffSimplex n n},
    ψ ∈ iterSdSet r n →
    ∃ φ ∈ iterSdSet r (n + 1), ∃ k : Fin (n + 2), (faceAff j).comp ψ = φ.comp (faceAff k)
  | 0, n, j, ψ, hψ => by
    simp only [iterSdSet, Finset.mem_singleton] at hψ
    subst hψ
    refine ⟨ConvexSpace.AffineMap.id _, by simp [iterSdSet], j, ?_⟩
    simp [ConvexSpace.AffineMap.comp_id, ConvexSpace.AffineMap.id_comp]
  | r + 1, n, j, ψ, hψ => by
    change ψ ∈ (iterSdSet r n).biUnion _ at hψ
    rcases Finset.mem_biUnion.mp hψ with ⟨ψ₁, hψ₁, hψ₂_img⟩
    rcases Finset.mem_image.mp hψ₂_img with ⟨ψ₂, hψ₂, rfl⟩
    rcases iterSdSet_face_contained r n j hψ₁ with ⟨φ₁, hφ₁, k, hface⟩
    let θ : AffSimplex (n + 1) (n + 1) :=
      affConeMap ((faceAff k).comp ψ₂) (StdSimplex.barycenter (K := ℝ) (M := Fin (n + 2)))
    have hθ_mem : θ ∈ univSdSet (n + 1) :=
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image.mpr ⟨ψ₂, hψ₂, rfl⟩⟩
    refine ⟨φ₁.comp θ, Finset.mem_biUnion.mpr ⟨φ₁, hφ₁, Finset.mem_image.mpr ⟨θ, hθ_mem, rfl⟩⟩,
      (0 : Fin (n + 2)), ?_⟩
    rw [← affSimplex_comp_assoc, cone_comp_faceAff_zero,
      affSimplex_comp_assoc, hface, ← affSimplex_comp_assoc]

/-- Decomposition of `iterSdSet (r + s) n`: every simplex in `iterSdSet (r + s) n` factors as
`ψ₁ ∘ ψ₂` with `ψ₁ ∈ iterSdSet r n`! -/
lemma iterSdSet_add_factor (r : ℕ) : ∀ (s n : ℕ) {φ : AffSimplex n n},
    φ ∈ iterSdSet (r + s) n →
    ∃ ψ₁ ∈ iterSdSet r n, ∃ ψ₂ : AffSimplex n n, φ = ψ₁.comp ψ₂
  | 0, n, φ, hφ => ⟨φ, hφ, ConvexSpace.AffineMap.id _, by simp⟩
  | s + 1, n, φ, hφ => by
    change φ ∈ (iterSdSet (r + s) n).biUnion _ at hφ
    rcases Finset.mem_biUnion.mp hφ with ⟨χ, hχ, hη_img⟩
    rcases Finset.mem_image.mp hη_img with ⟨η, _, rfl⟩
    rcases iterSdSet_add_factor r s n hχ with ⟨ψ₁, hψ₁, ψ₂, rfl⟩
    exact ⟨ψ₁, hψ₁, ψ₂.comp η, (affSimplex_comp_assoc ψ₁ ψ₂ η).symm⟩

/-! ### `ℓ^∞` Diameter & Exact Mesh Contraction -/

/-- `ℓ^∞` distance between two points of `StdSimplex ℝ (Fin (m + 1))` (agrees with `Pi.metricSpace`). -/
def simplexDist {m : ℕ} (x y : StdSimplex ℝ (Fin (m + 1))) : ℝ :=
  dist (fun r : Fin (m + 1) => x.weights r) (fun r : Fin (m + 1) => y.weights r)

lemma simplexDist_nonneg {m : ℕ} (x y : StdSimplex ℝ (Fin (m + 1))) :
    0 ≤ simplexDist x y := dist_nonneg

lemma simplexDist_le_iff {m : ℕ} {x y : StdSimplex ℝ (Fin (m + 1))} {c : ℝ} (hc : 0 ≤ c) :
    simplexDist x y ≤ c ↔ ∀ r : Fin (m + 1), |x.weights r - y.weights r| ≤ c := by
  simp only [simplexDist, dist_pi_le_iff hc, Real.dist_eq]

lemma simplexDist_le_one {m : ℕ} (x y : StdSimplex ℝ (Fin (m + 1))) :
    simplexDist x y ≤ 1 := by
  rw [simplexDist_le_iff zero_le_one]
  intro r
  have hx0 := x.weights_nonneg r
  have hx1 := x.weights_apply_le_one r
  have hy0 := y.weights_nonneg r
  have hy1 := y.weights_apply_le_one r
  rw [abs_le]; constructor <;> linarith

/-- Vertex `ℓ^∞`-diameter of an affine simplex `φ : AffSimplex k m`. -/
def affDiam {k m : ℕ} (φ : AffSimplex k m) : ℝ :=
  Finset.sup' (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1)))
    ⟨(0, 0), Finset.mem_univ _⟩ (fun p => simplexDist (φ (.single p.1)) (φ (.single p.2)))

lemma affDiam_nonneg {k m : ℕ} (φ : AffSimplex k m) : 0 ≤ affDiam φ :=
  le_trans (simplexDist_nonneg _ _)
    (Finset.le_sup' (f := fun p : Fin (k + 1) × Fin (k + 1) =>
      simplexDist (φ (.single p.1)) (φ (.single p.2))) (Finset.mem_univ (0, 0)))

lemma simplexDist_vertices_le_affDiam {k m : ℕ} (φ : AffSimplex k m) (i j : Fin (k + 1)) :
    simplexDist (φ (.single i)) (φ (.single j)) ≤ affDiam φ :=
  Finset.le_sup' (f := fun p : Fin (k + 1) × Fin (k + 1) =>
    simplexDist (φ (.single p.1)) (φ (.single p.2))) (Finset.mem_univ (i, j))

lemma affDiam_le_iff {k m : ℕ} {φ : AffSimplex k m} {c : ℝ} :
    affDiam φ ≤ c ↔ ∀ i j : Fin (k + 1), simplexDist (φ (.single i)) (φ (.single j)) ≤ c := by
  constructor
  · intro h i j
    exact le_trans (simplexDist_vertices_le_affDiam φ i j) h
  · intro h
    exact Finset.sup'_le _ _ fun p _ => h p.1 p.2

lemma affDiam_le_one {k m : ℕ} (φ : AffSimplex k m) : affDiam φ ≤ 1 :=
  affDiam_le_iff.mpr fun _ _ => simplexDist_le_one _ _

lemma affSimplex_weights_eq_sum {k m : ℕ} (φ : AffSimplex k m)
    (t : StdSimplex ℝ (Fin (k + 1))) (r : Fin (m + 1)) :
    (φ t).weights r = ∑ i : Fin (k + 1), t.weights i * (φ (.single i)).weights r := by
  have hcomb := φ.isAffineMap.map_iConvexComb t (fun i => StdSimplex.single (R := ℝ) i)
  rw [StdSimplex.iConvexComb_single] at hcomb
  rw [hcomb]
  simp only [iConvexComb, sConvexComb, StdSimplex.weights_join, StdSimplex.weights_map]
  rw [Finsupp.sum_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul]),
    Finsupp.sum_fintype _ _ (by simp)]
  rfl

/-- For ANY affine map `φ : AffSimplex k m` and ANY two points `t₁ t₂ ∈ Δ^k`,
`simplexDist (φ t₁) (φ t₂) ≤ affDiam φ`! -/
lemma simplexDist_apply_le_affDiam {k m : ℕ} (φ : AffSimplex k m)
    (t₁ t₂ : StdSimplex ℝ (Fin (k + 1))) :
    simplexDist (φ t₁) (φ t₂) ≤ affDiam φ := by
  rw [simplexDist_le_iff (affDiam_nonneg φ)]
  intro r
  rw [affSimplex_weights_eq_sum, affSimplex_weights_eq_sum]
  have hdiff : (∑ i : Fin (k + 1), t₁.weights i * (φ (.single i)).weights r) -
      (∑ j : Fin (k + 1), t₂.weights j * (φ (.single j)).weights r) =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        (t₁.weights i * t₂.weights j) * ((φ (.single i)).weights r - (φ (.single j)).weights r) := by
    have h1 : ∑ i : Fin (k + 1), t₁.weights i * (φ (.single i)).weights r =
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
          (t₁.weights i * t₂.weights j) * (φ (.single i)).weights r := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have htot := t₂.total_of_fintype
      calc t₁.weights i * (φ (.single i)).weights r
          = t₁.weights i * (φ (.single i)).weights r * 1 := (mul_one _).symm
        _ = t₁.weights i * (φ (.single i)).weights r * ∑ j : Fin (k + 1), t₂.weights j := by rw [htot]
        _ = ∑ j : Fin (k + 1), (t₁.weights i * t₂.weights j) * (φ (.single i)).weights r := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ j : Fin (k + 1), t₂.weights j * (φ (.single j)).weights r =
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
          (t₁.weights i * t₂.weights j) * (φ (.single j)).weights r := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have htot := t₁.total_of_fintype
      calc t₂.weights j * (φ (.single j)).weights r
          = t₂.weights j * (φ (.single j)).weights r * 1 := (mul_one _).symm
        _ = t₂.weights j * (φ (.single j)).weights r * ∑ i : Fin (k + 1), t₁.weights i := by rw [htot]
        _ = ∑ i : Fin (k + 1), (t₁.weights i * t₂.weights j) * (φ (.single j)).weights r := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  calc |∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
          (t₁.weights i * t₂.weights j) * ((φ (.single i)).weights r - (φ (.single j)).weights r)|
      ≤ ∑ i : Fin (k + 1), |∑ j : Fin (k + 1),
          (t₁.weights i * t₂.weights j) * ((φ (.single i)).weights r - (φ (.single j)).weights r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
          |(t₁.weights i * t₂.weights j) * ((φ (.single i)).weights r - (φ (.single j)).weights r)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), (t₁.weights i * t₂.weights j) * affDiam φ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (t₁.weights_nonneg i) (t₂.weights_nonneg j))]
        have hbd : |(φ (.single i)).weights r - (φ (.single j)).weights r| ≤ affDiam φ :=
          (simplexDist_le_iff (affDiam_nonneg φ)).mp (simplexDist_vertices_le_affDiam φ i j) r
        exact mul_le_mul_of_nonneg_left hbd (mul_nonneg (t₁.weights_nonneg i) (t₂.weights_nonneg j))
    _ = (∑ i : Fin (k + 1), t₁.weights i) * (∑ j : Fin (k + 1), t₂.weights j) * affDiam φ := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = affDiam φ := by rw [t₁.total_of_fintype, t₂.total_of_fintype, one_mul, one_mul]

/-- Distance from the barycenter `ψ (barycenter)` to any point `ψ y` (`y ∈ Δ^n`) is at most
`(n / (n + 1)) * affDiam ψ`! -/
lemma simplexDist_barycenter_le {n m : ℕ} (ψ : AffSimplex n m)
    (y : StdSimplex ℝ (Fin (n + 1))) :
    simplexDist (ψ (StdSimplex.barycenter (K := ℝ) (M := Fin (n + 1)))) (ψ y) ≤
      ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * affDiam ψ := by
  have hfac_nonneg : 0 ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * affDiam ψ :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg _)) (affDiam_nonneg ψ)
  rw [simplexDist_le_iff hfac_nonneg]
  intro r
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  -- First show `|(ψ bary).weights r - (ψ (.single k)).weights r| ≤ (n / (n + 1)) * affDiam ψ`.
  have hvert : ∀ k : Fin (n + 1),
      |(ψ (StdSimplex.barycenter (K := ℝ) (M := Fin (n + 1)))).weights r -
        (ψ (.single k)).weights r| ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * affDiam ψ := by
    intro k
    rw [affSimplex_weights_eq_sum]
    have hbw : ∀ i : Fin (n + 1),
        (StdSimplex.barycenter (K := ℝ) (M := Fin (n + 1))).weights i =
          (((n + 1 : ℕ) : ℝ))⁻¹ := by
      intro i
      simp [StdSimplex.barycenter, StdSimplex.subBarycenter, Fintype.card_fin]
    simp_rw [hbw, ← Finset.mul_sum]
    have hrewrite : (((n + 1 : ℕ) : ℝ))⁻¹ * (∑ i : Fin (n + 1), (ψ (.single i)).weights r) -
        (ψ (.single k)).weights r =
        (((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i ∈ Finset.univ.erase k,
          ((ψ (.single i)).weights r - (ψ (.single k)).weights r) := by
      have hcard : (Finset.univ : Finset (Fin (n + 1))).card = n + 1 := by simp
      have hsum_eq : ∑ i : Fin (n + 1), ((ψ (.single i)).weights r - (ψ (.single k)).weights r) =
          (∑ i : Fin (n + 1), (ψ (.single i)).weights r) -
            ((n + 1 : ℕ) : ℝ) * (ψ (.single k)).weights r := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
      have herase : ∑ i : Fin (n + 1), ((ψ (.single i)).weights r - (ψ (.single k)).weights r) =
          ∑ i ∈ Finset.univ.erase k, ((ψ (.single i)).weights r - (ψ (.single k)).weights r) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), sub_self, zero_add]
      rw [← herase, hsum_eq, mul_sub, inv_mul_cancel_left₀ hpos.ne']
    rw [hrewrite, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    calc (((n + 1 : ℕ) : ℝ))⁻¹ *
            |∑ i ∈ Finset.univ.erase k, ((ψ (.single i)).weights r - (ψ (.single k)).weights r)|
        ≤ (((n + 1 : ℕ) : ℝ))⁻¹ *
            ∑ i ∈ Finset.univ.erase k, |(ψ (.single i)).weights r - (ψ (.single k)).weights r| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hpos.le)
      _ ≤ (((n + 1 : ℕ) : ℝ))⁻¹ * ∑ _i ∈ Finset.univ.erase k, affDiam ψ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (inv_nonneg.mpr hpos.le)
          exact (simplexDist_le_iff (affDiam_nonneg ψ)).mp (simplexDist_vertices_le_affDiam ψ i k) r
      _ = ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * affDiam ψ := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
            Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
          ring
  -- Now average over `y.weights k`:
  have hy : (ψ (StdSimplex.barycenter (K := ℝ) (M := Fin (n + 1)))).weights r - (ψ y).weights r =
      ∑ k : Fin (n + 1), y.weights k *
        ((ψ (StdSimplex.barycenter (K := ℝ) (M := Fin (n + 1)))).weights r -
          (ψ (.single k)).weights r) := by
    have h1 : (ψ (StdSimplex.barycenter (K := ℝ) (M := Fin (n + 1)))).weights r =
        ∑ k : Fin (n + 1), y.weights k *
          (ψ (StdSimplex.barycenter (K := ℝ) (M := Fin (n + 1)))).weights r := by
      rw [← Finset.sum_mul, y.total_of_fintype, one_mul]
    rw [affSimplex_weights_eq_sum ψ y r]
    conv_lhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hy]
  calc |∑ k : Fin (n + 1), y.weights k *
          ((ψ (StdSimplex.barycenter (K := ℝ) (M := Fin (n + 1)))).weights r -
            (ψ (.single k)).weights r)|
      ≤ ∑ k : Fin (n + 1), |y.weights k *
          ((ψ (StdSimplex.barycenter (K := ℝ) (M := Fin (n + 1)))).weights r -
            (ψ (.single k)).weights r)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (n + 1), y.weights k * (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * affDiam ψ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_of_nonneg (y.weights_nonneg k)]
        exact mul_le_mul_of_nonneg_left (hvert k) (y.weights_nonneg k)
    _ = ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * affDiam ψ := by
        rw [← Finset.sum_mul, y.total_of_fintype, one_mul]

/-- **Single-Step Barycentric Mesh Contraction**:
for EVERY `ψ : AffSimplex n m` and EVERY `φ ∈ univSdSet n`,
`affDiam (ψ.comp φ) ≤ (n / (n + 1)) * affDiam ψ`! -/
theorem affDiam_comp_univSdSet_le : ∀ {n m : ℕ} (ψ : AffSimplex n m) {φ : AffSimplex n n},
    φ ∈ univSdSet n → affDiam (ψ.comp φ) ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * affDiam ψ
  | 0, m, ψ, φ, hφ => by
    simp only [univSdSet, Finset.mem_singleton] at hφ
    subst hφ
    rw [affDiam_le_iff]
    intro i j
    fin_cases i; fin_cases j
    simp [simplexDist]
  | n + 1, m, ψ, φ, hφ => by
    change φ ∈ (Finset.univ : Finset (Fin (n + 2))).biUnion _ at hφ
    rcases Finset.mem_biUnion.mp hφ with ⟨i, _, hφ_img⟩
    rcases Finset.mem_image.mp hφ_img with ⟨φ', hφ', rfl⟩
    rw [affDiam_le_iff]
    intro a b
    obtain rfl | ⟨a', rfl⟩ := a.eq_zero_or_eq_succ <;> obtain rfl | ⟨b', rfl⟩ := b.eq_zero_or_eq_succ
    · simp only [simplexDist, dist_self]
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (affDiam_nonneg ψ)
    · simpa [ConvexSpace.AffineMap.comp_apply] using
        simplexDist_barycenter_le ψ ((faceAff i).comp φ' (.single b'))
    · rw [simplexDist, dist_comm]
      simpa [simplexDist, ConvexSpace.AffineMap.comp_apply] using
        simplexDist_barycenter_le ψ ((faceAff i).comp φ' (.single a'))
    · have hih := affDiam_comp_univSdSet_le (ψ.comp (faceAff i)) hφ'
      have hsub : affDiam (ψ.comp (faceAff i)) ≤ affDiam ψ := by
        rw [affDiam_le_iff]
        intro u v
        simpa [ConvexSpace.AffineMap.comp_apply, faceAff_single] using
          simplexDist_vertices_le_affDiam ψ (i.succAbove u) (i.succAbove v)
      have hmono : ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast; nlinarith
      have hv : simplexDist
          ((ψ.comp (affConeMap ((faceAff i).comp φ') (StdSimplex.barycenter (K := ℝ) (M := Fin (n + 2))))) (.single a'.succ))
          ((ψ.comp (affConeMap ((faceAff i).comp φ') (StdSimplex.barycenter (K := ℝ) (M := Fin (n + 2))))) (.single b'.succ)) ≤
          affDiam ((ψ.comp (faceAff i)).comp φ') := by
        simpa [ConvexSpace.AffineMap.comp_apply] using
          simplexDist_vertices_le_affDiam ((ψ.comp (faceAff i)).comp φ') a' b'
      calc simplexDist _ _
          ≤ affDiam ((ψ.comp (faceAff i)).comp φ') := hv
        _ ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * affDiam (ψ.comp (faceAff i)) := hih
        _ ≤ (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * affDiam ψ :=
          mul_le_mul hmono hsub (affDiam_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- **`r`-Fold Iterated Barycentric Mesh Contraction**:
for EVERY `r n : ℕ` and EVERY `φ ∈ iterSdSet r n`,
`affDiam φ ≤ (n / (n + 1))^r`! -/
theorem affDiam_iterSdSet_le : ∀ (r n : ℕ) {φ : AffSimplex n n},
    φ ∈ iterSdSet r n → affDiam φ ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ r
  | 0, n, φ, _ => by
    rw [pow_zero]; exact affDiam_le_one φ
  | r + 1, n, φ, hφ => by
    change φ ∈ (iterSdSet r n).biUnion _ at hφ
    rcases Finset.mem_biUnion.mp hφ with ⟨ψ, hψ, hη_img⟩
    rcases Finset.mem_image.mp hη_img with ⟨η, hη, rfl⟩
    have h1 := affDiam_comp_univSdSet_le ψ hη
    have h2 := affDiam_iterSdSet_le r n hψ
    calc affDiam (ψ.comp η)
        ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * affDiam ψ := h1
      _ ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ r :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (r + 1) := (pow_succ' _ r).symm

end AffineBarycentricSubdivision

/-! ## Part 2 — Natural `sdChainMap`, `prismHomotopy`, `smallSubcomplex` & Small-Chains Equivalence -/

section SmallChainsEquivalence

open scoped Classical

/-- Every bundled affine map `φ : AffSimplex k m` is continuous! -/
lemma continuous_affSimplex {k m : ℕ} (φ : AffSimplex k m) : Continuous φ := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 1))).continuous_iff]
  refine continuous_pi fun j => ?_
  have hEq : (fun t : StdSimplex ℝ (Fin (k + 1)) => (φ t).weights j) =
      fun t => ∑ i : Fin (k + 1), t.weights i * (φ (.single i)).weights j := by
    ext t; exact affSimplex_weights_eq_sum φ t j
  change Continuous (fun t : StdSimplex ℝ (Fin (k + 1)) => (φ t).weights j)
  rw [hEq]
  refine continuous_finsetSum _ fun i _ => ?_
  have hti : Continuous (fun t : StdSimplex ℝ (Fin (k + 1)) => t.weights i) :=
    (continuous_apply i).comp (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k + 1))).continuous
  exact hti.mul continuous_const

/-- Pushforward of a singular `m`-simplex `σ` in `X` along an affine map `φ : Δ^k → Δ^m`. -/
def pushAffSimplex {X : TopCat.{0}} {k m : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk m)))
    (φ : AffSimplex k m) :
    (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk k)) :=
  (TopCat.toSSetObjEquiv X (op (SimplexCategory.mk k))).symm
    ((TopCat.toSSetObjEquiv X (op (SimplexCategory.mk m)) σ).comp ⟨φ, continuous_affSimplex φ⟩)

lemma pushAffSimplex_id {X : TopCat.{0}} {m : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk m))) :
    pushAffSimplex σ (ConvexSpace.AffineMap.id _) = σ := by
  unfold pushAffSimplex
  have hcomp : (TopCat.toSSetObjEquiv X (op (SimplexCategory.mk m)) σ).comp
      ⟨ConvexSpace.AffineMap.id _, continuous_affSimplex _⟩ =
      TopCat.toSSetObjEquiv X (op (SimplexCategory.mk m)) σ := by
    ext t; rfl
  rw [hcomp, Equiv.symm_apply_apply]

lemma pushAffSimplex_comp {X : TopCat.{0}} {j k m : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk m)))
    (ψ : AffSimplex k m) (φ : AffSimplex j k) :
    pushAffSimplex (pushAffSimplex σ ψ) φ = pushAffSimplex σ (ψ.comp φ) := by
  unfold pushAffSimplex
  rw [Equiv.apply_symm_apply]
  congr 1

lemma pushAffSimplex_faceAff {X : TopCat.{0}} {m : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk (m + 1))))
    (i : Fin (m + 2)) :
    pushAffSimplex σ (faceAff i) = (TopCat.toSSet.obj X).δ i σ := by
  unfold pushAffSimplex faceAff
  apply (TopCat.toSSetObjEquiv X (op (SimplexCategory.mk m))).injective
  rw [Equiv.apply_symm_apply]
  ext t
  rfl

lemma pushAffSimplex_δ {X : TopCat.{0}} {k m : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk m)))
    (φ : AffSimplex (k + 1) m) (i : Fin (k + 2)) :
    (TopCat.toSSet.obj X).δ i (pushAffSimplex σ φ) = pushAffSimplex σ (φ.comp (faceAff i)) := by
  rw [← pushAffSimplex_faceAff, pushAffSimplex_comp]

lemma pushAffSimplex_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) {k m : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk m)))
    (φ : AffSimplex k m) :
    (TopCat.toSSet.map f).app (op (SimplexCategory.mk k)) (pushAffSimplex σ φ) =
      pushAffSimplex ((TopCat.toSSet.map f).app (op (SimplexCategory.mk m)) σ) φ := by
  apply (TopCat.toSSetObjEquiv Y (op (SimplexCategory.mk k))).injective
  ext t
  simp [pushAffSimplex, TopCat.toSSetObjEquiv, TopCat.toSSet]
  rfl

/-- Evaluate a formal affine chain `c : AffChain k m` along a singular `m`-simplex `σ` in `X`
as an additive homomorphism into `ZAb₀ ⟶ ((TopCat.toSSet.obj X).chainComplex ZAb₀).X k`! -/
def evalAffChain {X : TopCat.{0}} {k m : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk m))) :
    AffChain k m →+ (ZAb₀ ⟶ ((TopCat.toSSet.obj X).chainComplex ZAb₀).X k) :=
  Finsupp.liftAddHom fun φ =>
    { toFun := fun a => a • (TopCat.toSSet.obj X).ιChainComplex (pushAffSimplex σ φ)
      map_zero' := by simp
      map_add' := fun a b => add_smul a b _ }

@[simp]
lemma evalAffChain_single {X : TopCat.{0}} {k m : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk m)))
    (φ : AffSimplex k m) (a : ℤ) :
    evalAffChain σ (Finsupp.single φ a) =
      a • (TopCat.toSSet.obj X).ιChainComplex (pushAffSimplex σ φ) := by
  simp [evalAffChain]

lemma evalAffChain_affPush {X : TopCat.{0}} {k m p : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk p)))
    (ψ : AffSimplex m p) (c : AffChain k m) :
    evalAffChain σ (affPush ψ c) = evalAffChain (pushAffSimplex σ ψ) c := by
  refine Finsupp.induction_linear c (by simp) (fun x y hx hy => by simp [hx, hy]) ?_
  intro φ a
  simp [affPush_single, pushAffSimplex_comp]

lemma evalAffChain_faceAltSum {X : TopCat.{0}} {k n : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk (n + 1))))
    (c : AffChain k n) :
    evalAffChain σ (faceAltSum c) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 • evalAffChain ((TopCat.toSSet.obj X).δ i σ) c := by
  simp only [faceAltSum_apply, map_sum, map_zsmul, evalAffChain_affPush, pushAffSimplex_faceAff]

lemma evalAffChain_d {X : TopCat.{0}} {k m : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk m)))
    (c : AffChain (k + 1) m) :
    evalAffChain σ c ≫ ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (k + 1) k =
      evalAffChain σ (affBoundary c) := by
  refine Finsupp.induction_linear c (by simp)
    (fun x y hx hy => by simp only [map_add, Preadditive.add_comp, hx, hy]) ?_
  intro φ a
  simp only [evalAffChain_single, affBoundary_single, Preadditive.zsmul_comp,
    SSet.ιChainComplex_d, Finset.smul_sum, map_sum, map_zsmul, one_zsmul, mul_smul,
    pushAffSimplex_δ]

lemma evalAffChain_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) {k m : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk m)))
    (c : AffChain k m) :
    evalAffChain σ c ≫ (SSet.chainComplexMap (TopCat.toSSet.map f) ZAb₀).f k =
      evalAffChain ((TopCat.toSSet.map f).app (op (SimplexCategory.mk m)) σ) c := by
  refine Finsupp.induction_linear c (by simp)
    (fun x y hx hy => by simp only [map_add, Preadditive.add_comp, hx, hy]) ?_
  intro φ a
  simp [evalAffChain_single, SSet.ι_chainComplexMap_f, pushAffSimplex_naturality]

/-- **Natural Barycentric Subdivision Chain Map** `sdChainMap X : C_*(X) ⟶ C_*(X)`! -/
def sdChainMap (X : TopCat.{0}) :
    (TopCat.toSSet.obj X).chainComplex ZAb₀ ⟶ (TopCat.toSSet.obj X).chainComplex ZAb₀ where
  f n := Sigma.desc fun σ => evalAffChain σ (univSd n)
  comm' i j hij := by
    have hij' : j + 1 = i := hij
    subst hij'
    apply SSet.chainComplex_hom_ext
    intro σ
    have hL : (TopCat.toSSet.obj X).ιChainComplex σ ≫
        (Sigma.desc fun τ => evalAffChain τ (univSd (j + 1))) ≫
          ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (j + 1) j =
        evalAffChain σ (univSd (j + 1)) ≫ ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (j + 1) j := by
      rw [← Category.assoc]
      change (Sigma.ι (fun _ => ZAb₀) σ ≫ Sigma.desc _) ≫ _ = _
      rw [Sigma.ι_comp_desc]
    rw [hL, evalAffChain_d, affBoundary_univSd, evalAffChain_faceAltSum,
      SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Preadditive.zsmul_comp]
    congr 1
    symm
    change Sigma.ι (fun _ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk j)) => ZAb₀) _ ≫
      Sigma.desc _ = _
    rw [Sigma.ι_comp_desc]

@[reassoc (attr := simp)]
lemma ιChainComplex_sdChainMap_f (X : TopCat.{0}) (n : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk n))) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ (sdChainMap X).f n = evalAffChain σ (univSd n) := by
  change Sigma.ι (fun _ => ZAb₀) σ ≫ Sigma.desc _ = _
  exact Sigma.ι_comp_desc _ _

/-- Naturality of `sdChainMap` in `X : TopCat.{0}`! -/
lemma sdChainMap_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    sdChainMap X ≫ SSet.chainComplexMap (TopCat.toSSet.map f) ZAb₀ =
      SSet.chainComplexMap (TopCat.toSSet.map f) ZAb₀ ≫ sdChainMap Y := by
  apply HomologicalComplex.hom_ext
  intro n
  apply SSet.chainComplex_hom_ext
  intro σ
  simp only [HomologicalComplex.comp_f, ιChainComplex_sdChainMap_f_assoc,
    SSet.ι_chainComplexMap_f_assoc, ιChainComplex_sdChainMap_f, evalAffChain_naturality]

/-- Degree-`n` prism homotopy operator `T_n : C_n(X) ⟶ C_{n+1}(X)`. -/
def prismOp (X : TopCat.{0}) (n : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex ZAb₀).X n ⟶
      ((TopCat.toSSet.obj X).chainComplex ZAb₀).X (n + 1) :=
  Sigma.desc fun σ => evalAffChain σ (univT n)

@[reassoc (attr := simp)]
lemma ιChainComplex_prismOp (X : TopCat.{0}) (n : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk n))) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ prismOp X n = evalAffChain σ (univT n) := by
  change Sigma.ι (fun _ => ZAb₀) σ ≫ Sigma.desc _ = _
  exact Sigma.ι_comp_desc _ _

/-- Key prism homotopy equation on each generator `σ`:
`T_n σ ≫ ∂ + (if n = 0 then 0 else ∂ σ ≫ T_{n-1}) = ι σ - sd_n σ`! -/
lemma prismOp_comm_zero (X : TopCat.{0}) :
    prismOp X 0 ≫ ((TopCat.toSSet.obj X).chainComplex ZAb₀).d 1 0 =
      𝟙 _ - (sdChainMap X).f 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  simp only [ιChainComplex_prismOp_assoc, Preadditive.comp_sub, Category.comp_id,
    ιChainComplex_sdChainMap_f, univT, map_zero, Limits.zero_comp, univSd,
    evalAffChain_single, one_zsmul, pushAffSimplex_id, sub_self]

lemma prismOp_comm_succ (X : TopCat.{0}) (n : ℕ) :
    prismOp X (n + 1) ≫ ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (n + 2) (n + 1) +
      ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (n + 1) n ≫ prismOp X n =
      𝟙 _ - (sdChainMap X).f (n + 1) := by
  apply SSet.chainComplex_hom_ext
  intro σ
  simp only [Preadditive.comp_add, Preadditive.comp_sub, Category.comp_id,
    ιChainComplex_prismOp_assoc, ιChainComplex_sdChainMap_f]
  rw [evalAffChain_d, SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
  have h2 : ∑ i : Fin (n + 2),
      ((-1 : ℤ) ^ i.1 • (TopCat.toSSet.obj X).ιChainComplex ((TopCat.toSSet.obj X).δ i σ)) ≫
        prismOp X n = evalAffChain σ (faceAltSum (univT n)) := by
    rw [evalAffChain_faceAltSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.zsmul_comp, ιChainComplex_prismOp]
  rw [h2, ← map_add, affBoundary_univT, map_sub, evalAffChain_single, one_zsmul, pushAffSimplex_id]

/-- **Chain Homotopy `prismHomotopy X : Homotopy (𝟙 _) (sdChainMap X)`**! -/
def prismHomotopy (X : TopCat.{0}) :
    Homotopy (𝟙 ((TopCat.toSSet.obj X).chainComplex ZAb₀)) (sdChainMap X) where
  hom i j := if h : i + 1 = j then prismOp X i ≫ eqToHom (by rw [h]) else 0
  zero i j h := by
    have hne : ¬ (i + 1 = j) := fun heq => h heq
    simp [hne]
  comm i := by
    cases i with
    | zero =>
      have hd0 : dNext 0 (fun i j => if h : i + 1 = j then prismOp X i ≫ eqToHom (by rw [h]) else 0) = 0 :=
        dNext_eq_zero _ 0 (by intro h; change _ + 1 = 0 at h; omega)
      rw [HomologicalComplex.id_f, hd0, zero_add,
        prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl)]
      simp only [↓reduceDIte, eqToHom_refl, Category.comp_id, prismOp_comm_zero, sub_add_cancel]
    | succ n =>
      have hrel1 : (ComplexShape.down ℕ).Rel (n + 1) n := rfl
      have hrel2 : (ComplexShape.down ℕ).Rel (n + 2) (n + 1) := rfl
      rw [HomologicalComplex.id_f, dNext_eq _ hrel1, prevD_eq _ hrel2]
      simp only [↓reduceDIte, eqToHom_refl, Category.comp_id]
      rw [add_comm (((TopCat.toSSet.obj X).chainComplex ZAb₀).d (n + 1) n ≫ prismOp X n)
        (prismOp X (n + 1) ≫ ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (n + 2) (n + 1)),
        prismOp_comm_succ, sub_add_cancel]

/-- Iterated chain map `sdChainMapPow X r := (sdChainMap X)^r`. -/
def sdChainMapPow (X : TopCat.{0}) : ℕ →
    ((TopCat.toSSet.obj X).chainComplex ZAb₀ ⟶ (TopCat.toSSet.obj X).chainComplex ZAb₀)
  | 0 => 𝟙 _
  | r + 1 => sdChainMapPow X r ≫ sdChainMap X

lemma ιChainComplex_sdChainMapPow_f (X : TopCat.{0}) :
    ∀ (r n : ℕ) (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk n))),
      (TopCat.toSSet.obj X).ιChainComplex σ ≫ (sdChainMapPow X r).f n =
        evalAffChain σ (iterSd r n)
  | 0, _n, _σ => by
    simp [sdChainMapPow, iterSd, pushAffSimplex_id]
  | r + 1, n, σ => by
    simp only [sdChainMapPow, HomologicalComplex.comp_f]
    have hcomp : ∀ (c : AffChain n n),
        evalAffChain σ c ≫ (sdChainMap X).f n = evalAffChain σ (affComp c (univSd n)) := by
      intro c
      refine Finsupp.induction_linear c (by simp [affComp])
        (fun x y hx hy => by
          rw [map_add, Preadditive.add_comp, hx, hy, ← map_add]
          congr 1
          simp only [affComp]
          exact (Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_smul])).symm) ?_
      intro ψ a
      simp only [evalAffChain_single, Preadditive.zsmul_comp, ιChainComplex_sdChainMap_f,
        affComp_single_left, map_zsmul, evalAffChain_affPush]
    rw [← Category.assoc, ιChainComplex_sdChainMapPow_f X r n σ, hcomp]
    rfl

/-! ### `U`-Small Subcomplex and Lebesgue-Number Subdivision Bound -/

/-- Predicate that a singular `n`-simplex `σ` in `X` has image contained in some `U i`. -/
def IsUSmall {X : TopCat.{0}} {ι : Type*} (U : ι → Set X) {n : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk n))) : Prop :=
  ∃ i : ι, Set.range (TopCat.toSSetObjEquiv X (op (SimplexCategory.mk n)) σ) ⊆ U i

lemma IsUSmall.map_simplex {X : TopCat.{0}} {ι : Type*} {U : ι → Set X}
    {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    {σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk n))}
    (hσ : IsUSmall U σ) :
    IsUSmall U ((TopCat.toSSet.obj X).map f.op σ) := by
  rcases hσ with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hi ⟨StdSimplex.map f.toOrderHom t, rfl⟩

lemma IsUSmall.pushAffSimplex {X : TopCat.{0}} {ι : Type*} {U : ι → Set X}
    {k m : ℕ} {σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk m))}
    (hσ : IsUSmall U σ) (φ : AffSimplex k m) :
    IsUSmall U (Poincare4DModern.DiffTop.pushAffSimplex σ φ) := by
  rcases hσ with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  rintro _ ⟨t, rfl⟩
  simp only [Poincare4DModern.DiffTop.pushAffSimplex, Equiv.apply_symm_apply,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  exact hi ⟨φ t, rfl⟩

/-- The simplicial subcomplex `smallSubcomplex U : (TopCat.toSSet.obj X).Subcomplex` of
`U`-small singular simplices in `X`. -/
def smallSubcomplex {X : TopCat.{0}} {ι : Type*} (U : ι → Set X) :
    (TopCat.toSSet.obj X).Subcomplex where
  obj _n := {σ | IsUSmall U σ}
  map f _σ hσ := hσ.map_simplex f.unop

/-- **Lebesgue-Number Subdivision Existence**:
for any cover `U : ι → Set X` with `⋃ i, interior (U i) = Set.univ` and any singular `n`-simplex
`σ` in `X`, there exists `m : ℕ` such that EVERY `φ ∈ iterSdSet m n` has `pushAffSimplex σ φ`
`U`-small! -/
theorem exists_iterSdSet_small {X : TopCat.{0}} {ι : Type*} (U : ι → Set X)
    (hU : (⋃ i, interior (U i)) = Set.univ) {n : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk n))) :
    ∃ m : ℕ, ∀ φ ∈ iterSdSet m n, IsUSmall U (pushAffSimplex σ φ) := by
  let g : C(StdSimplex ℝ (Fin (n + 1)), X) :=
    TopCat.toSSetObjEquiv X (op (SimplexCategory.mk n)) σ
  -- Pull back the `Pi.metricSpace` from `Fin (n + 1) → ℝ` onto `StdSimplex ℝ (Fin (n + 1))` via
  -- `isEmbedding_toFun_comp_weights` to apply Mathlib's `lebesgue_number_lemma_of_metric`!
  let emb : StdSimplex ℝ (Fin (n + 1)) → (Fin (n + 1) → ℝ) := fun t r => t.weights r
  have hemb := StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))
  let K : Set (Fin (n + 1) → ℝ) := Set.range emb
  have hK_compact : IsCompact K := isCompact_range hemb.continuous
  -- Lift open sets `g ⁻¹' interior (U i)` to open sets in `Fin (n + 1) → ℝ`.
  have hopen_pull : ∀ i : ι, ∃ V : Set (Fin (n + 1) → ℝ),
      IsOpen V ∧ emb ⁻¹' V = g ⁻¹' interior (U i) := by
    intro i
    exact hemb.isInducing.isOpen_iff.mp (isOpen_interior.preimage g.continuous)
  choose V hV_open hV_eq using hopen_pull
  have hcover : K ⊆ ⋃ i, V i := by
    rintro _ ⟨t, rfl⟩
    have ht : g t ∈ ⋃ i, interior (U i) := by rw [hU]; trivial
    rcases Set.mem_iUnion.mp ht with ⟨i, hi⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    have : t ∈ emb ⁻¹' V i := by rw [hV_eq i]; exact hi
    exact this
  rcases lebesgue_number_lemma_of_metric hK_compact hV_open hcover with ⟨δ, hδ_pos, hδ⟩
  -- Find `m : ℕ` with `(n / (n + 1))^m < δ`!
  have hratio_lt : ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]; push_cast; linarith
  have hratio_nonneg : 0 ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have htend : Filter.Tendsto (fun m : ℕ => ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ m)
      Filter.atTop (nhds 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt
  rcases (Metric.tendsto_atTop.mp htend δ hδ_pos) with ⟨m, hm⟩
  have hm_lt : ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ m < δ := by
    have := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hratio_nonneg m)] at this
    exact this
  refine ⟨m, fun φ hφ => ?_⟩
  let x₀ : StdSimplex ℝ (Fin (n + 1)) := φ (.single 0)
  rcases hδ (emb x₀) ⟨x₀, rfl⟩ with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  rintro _ ⟨t, rfl⟩
  simp only [pushAffSimplex, Equiv.apply_symm_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  have hdist : dist (emb (φ t)) (emb x₀) < δ := by
    have hd1 : simplexDist (φ t) (φ (.single 0)) ≤ affDiam φ :=
      simplexDist_apply_le_affDiam φ t (.single 0)
    have hd2 : affDiam φ ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ m := affDiam_iterSdSet_le m n hφ
    exact lt_of_le_of_lt (le_trans hd1 hd2) hm_lt
  have hmemV : emb (φ t) ∈ V i := hi (Metric.mem_ball.mpr hdist)
  have hmemInt : g (φ t) ∈ interior (U i) := by
    have : φ t ∈ emb ⁻¹' V i := hmemV
    rw [hV_eq i] at this
    exact this
  exact interior_subset hmemInt

/-- Minimal subdivision exponent `subdivCount U hU σ : ℕ` making all `iterSdSet`-simplices `U`-small. -/
def subdivCount {X : TopCat.{0}} {ι : Type*} (U : ι → Set X)
    (hU : (⋃ i, interior (U i)) = Set.univ) {n : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk n))) : ℕ :=
  Nat.find (exists_iterSdSet_small U hU σ)

lemma subdivCount_spec {X : TopCat.{0}} {ι : Type*} (U : ι → Set X)
    (hU : (⋃ i, interior (U i)) = Set.univ) {n : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk n))) :
    ∀ φ ∈ iterSdSet (subdivCount U hU σ) n, IsUSmall U (pushAffSimplex σ φ) :=
  Nat.find_spec (exists_iterSdSet_small U hU σ)

lemma subdivCount_eq_zero_of_small {X : TopCat.{0}} {ι : Type*} (U : ι → Set X)
    (hU : (⋃ i, interior (U i)) = Set.univ) {n : ℕ}
    {σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk n))}
    (hσ : IsUSmall U σ) :
    subdivCount U hU σ = 0 := by
  rw [subdivCount, Nat.find_eq_zero]
  intro φ hφ
  simp only [iterSdSet, Finset.mem_singleton] at hφ
  subst hφ
  rwa [pushAffSimplex_id]

/-- Monotonicity under faces: `subdivCount (δ_j σ) ≤ subdivCount σ`! -/
lemma subdivCount_δ_le {X : TopCat.{0}} {ι : Type*} (U : ι → Set X)
    (hU : (⋃ i, interior (U i)) = Set.univ) {n : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk (n + 1))))
    (j : Fin (n + 2)) :
    subdivCount U hU ((TopCat.toSSet.obj X).δ j σ) ≤ subdivCount U hU σ := by
  refine Nat.find_min' _ ?_
  intro ψ hψ
  rcases iterSdSet_face_contained (subdivCount U hU σ) n j hψ with ⟨φ, hφ, k, hface⟩
  have hsmall := subdivCount_spec U hU σ φ hφ
  have heq : pushAffSimplex ((TopCat.toSSet.obj X).δ j σ) ψ =
      pushAffSimplex (pushAffSimplex σ φ) (faceAff k) := by
    rw [← pushAffSimplex_faceAff, pushAffSimplex_comp, pushAffSimplex_comp, hface]
  rw [heq]
  exact hsmall.pushAffSimplex (faceAff k)

/-- Hatcher's adaptive prism homotopy operator `D_n : C_n(X) ⟶ C_{n+1}(X)`:
`D_n (ι σ) = ∑_{k < m(σ)} (ι σ ≫ sd^k ≫ T_n)`! -/
def hatcherD {X : TopCat.{0}} {ι : Type*} (U : ι → Set X)
    (hU : (⋃ i, interior (U i)) = Set.univ) (n : ℕ) :
    ((TopCat.toSSet.obj X).chainComplex ZAb₀).X n ⟶
      ((TopCat.toSSet.obj X).chainComplex ZAb₀).X (n + 1) :=
  Sigma.desc fun σ =>
    ∑ k ∈ Finset.range (subdivCount U hU σ),
      (TopCat.toSSet.obj X).ιChainComplex σ ≫ (sdChainMapPow X k).f n ≫ prismOp X n

@[reassoc (attr := simp)]
lemma ιChainComplex_hatcherD {X : TopCat.{0}} {ι : Type*} (U : ι → Set X)
    (hU : (⋃ i, interior (U i)) = Set.univ) (n : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk n))) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ hatcherD U hU n =
      ∑ k ∈ Finset.range (subdivCount U hU σ),
        (TopCat.toSSet.obj X).ιChainComplex σ ≫ (sdChainMapPow X k).f n ≫ prismOp X n := by
  change Sigma.ι (fun _ => ZAb₀) σ ≫ Sigma.desc _ = _
  exact Sigma.ι_comp_desc _ _

/-- Telescoping sum for `sdChainMapPow`:
`∑_{k < m} (sd^k - sd^{k+1}) = 𝟙 - sd^m`! -/
lemma sum_sdChainMapPow_sub (X : TopCat.{0}) (n : ℕ) : ∀ m : ℕ,
    (∑ k ∈ Finset.range m, ((sdChainMapPow X k).f n - (sdChainMapPow X (k + 1)).f n)) =
      𝟙 _ - (sdChainMapPow X m).f n
  | 0 => by simp [sdChainMapPow]
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_sdChainMapPow_sub X n m]
    abel

/-- Every `evalAffChain σ c` whose `c.support` consists solely of simplices `φ` with
`IsUSmall U (pushAffSimplex σ φ)` factors through `(smallSubcomplex U).ι`! -/
def evalAffChainToSmall {X : TopCat.{0}} {ι : Type*} (U : ι → Set X) {k m : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk m)))
    (c : AffChain k m)
    (hc : ∀ φ ∈ c.support, IsUSmall U (pushAffSimplex σ φ)) :
    ZAb₀ ⟶ (((smallSubcomplex U : SSet.{0}).chainComplex ZAb₀).X k) :=
  c.support.attach.sum fun φ =>
    (c φ.1) • (smallSubcomplex U : SSet.{0}).ιChainComplex ⟨pushAffSimplex σ φ.1, hc φ.1 φ.2⟩

lemma evalAffChainToSmall_comp_ι {X : TopCat.{0}} {ι : Type*} (U : ι → Set X) {k m : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk m)))
    (c : AffChain k m)
    (hc : ∀ φ ∈ c.support, IsUSmall U (pushAffSimplex σ φ)) :
    evalAffChainToSmall U σ c hc ≫ (SSet.chainComplexMap (smallSubcomplex U).ι ZAb₀).f k =
      evalAffChain σ c := by
  unfold evalAffChainToSmall
  rw [Preadditive.sum_comp]
  have hsum : evalAffChain σ c =
      c.support.sum fun φ =>
        (c φ) • (TopCat.toSSet.obj X).ιChainComplex (pushAffSimplex σ φ) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    simp only [Finsupp.sum, map_sum, evalAffChain_single]
  rw [hsum, ← Finset.sum_attach c.support]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Preadditive.zsmul_comp, SSet.ι_chainComplexMap_f]
  rfl

/-- Helper: `(ι σ ≫ sd^k ≫ prismOp)` factors through `smallSubcomplex U` whenever `subdivCount σ ≤ k`! -/
lemma ι_sdPow_prismOp_small_support {X : TopCat.{0}} {ι : Type*} (U : ι → Set X)
    (hU : (⋃ i, interior (U i)) = Set.univ) {n k : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk n)))
    (hk : subdivCount U hU σ ≤ k) :
    ∀ φ ∈ (affComp (iterSd k n) (univT n)).support, IsUSmall U (pushAffSimplex σ φ) := by
  intro φ hφ
  unfold affComp at hφ
  have hsub := Finsupp.support_finsetSum hφ
  rcases Finset.mem_biUnion.mp hsub with ⟨ψ, hψ, hψ_mem⟩
  have hsm := Finsupp.support_smul hψ_mem
  have hdom := Finsupp.mapDomain_support hsm
  rcases Finset.mem_image.mp hdom with ⟨η, _, rfl⟩
  have hψ_set : ψ ∈ iterSdSet k n := support_iterSd_subset k n hψ
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rcases iterSdSet_add_factor (subdivCount U hU σ) d n hψ_set with ⟨ψ₁, hψ₁, ψ₂, rfl⟩
  have hsmall := subdivCount_spec U hU σ ψ₁ hψ₁
  rw [← affSimplex_comp_assoc, ← pushAffSimplex_comp]
  exact hsmall.pushAffSimplex (ψ₂.comp η)

lemma ι_sdPow_prismOp_eq_evalAffChain (X : TopCat.{0}) (k n : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk n))) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ (sdChainMapPow X k).f n ≫ prismOp X n =
      evalAffChain σ (affComp (iterSd k n) (univT n)) := by
  rw [← Category.assoc, ιChainComplex_sdChainMapPow_f]
  have hcomp : ∀ (c : AffChain n n),
      evalAffChain σ c ≫ prismOp X n = evalAffChain σ (affComp c (univT n)) := by
    intro c
    refine Finsupp.induction_linear c (by simp [affComp])
      (fun x y hx hy => by
        rw [map_add, Preadditive.add_comp, hx, hy, ← map_add]
        congr 1
        simp only [affComp]
        exact (Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_smul])).symm) ?_
    intro ψ a
    simp only [evalAffChain_single, Preadditive.zsmul_comp, ιChainComplex_prismOp,
      affComp_single_left, map_zsmul, evalAffChain_affPush]
  exact hcomp (iterSd k n)

/-- Hatcher's ambient chain map `ρ_raw := 𝟙 - (∂ D + D ∂) : C_*(X) ⟶ C_*(X)` (in degree `n`)! -/
def hatcherRhoRawF {X : TopCat.{0}} {ι : Type*} (U : ι → Set X)
    (hU : (⋃ i, interior (U i)) = Set.univ) : (n : ℕ) →
    (((TopCat.toSSet.obj X).chainComplex ZAb₀).X n ⟶
      ((TopCat.toSSet.obj X).chainComplex ZAb₀).X n)
  | 0 => 𝟙 _ - hatcherD U hU 0 ≫ ((TopCat.toSSet.obj X).chainComplex ZAb₀).d 1 0
  | n + 1 =>
    𝟙 _ - hatcherD U hU (n + 1) ≫ ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (n + 2) (n + 1) -
      ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (n + 1) n ≫ hatcherD U hU n

/-- Key identity: `ι σ ≫ hatcherRhoRawF` equals the explicit `U`-small combination
`sd^{m(σ)} σ + ∑_i (-1)^i ∑_{k ∈ [m(δ_i σ), m(σ))} T (sd^k (δ_i σ))`! -/
lemma ι_hatcherRhoRawF_zero {X : TopCat.{0}} {ι : Type*} (U : ι → Set X)
    (hU : (⋃ i, interior (U i)) = Set.univ)
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk 0))) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ hatcherRhoRawF U hU 0 =
      evalAffChain σ (iterSd (subdivCount U hU σ) 0) := by
  simp only [hatcherRhoRawF, Preadditive.comp_sub, Category.comp_id, ιChainComplex_hatcherD_assoc,
    Preadditive.sum_comp, Category.assoc]
  have hterm : ∀ k ∈ Finset.range (subdivCount U hU σ),
      (TopCat.toSSet.obj X).ιChainComplex σ ≫ (sdChainMapPow X k).f 0 ≫ prismOp X 0 ≫
        ((TopCat.toSSet.obj X).chainComplex ZAb₀).d 1 0 =
        (TopCat.toSSet.obj X).ιChainComplex σ ≫
          ((sdChainMapPow X k).f 0 - (sdChainMapPow X (k + 1)).f 0) := by
    intro k _
    rw [prismOp_comm_zero, Preadditive.comp_sub, Category.comp_id]
    rfl
  rw [Finset.sum_congr rfl hterm, ← Preadditive.comp_sum, sum_sdChainMapPow_sub,
    Preadditive.comp_sub, Category.comp_id, sub_sub_cancel, ιChainComplex_sdChainMapPow_f]

lemma ι_hatcherRhoRawF_succ {X : TopCat.{0}} {ι : Type*} (U : ι → Set X)
    (hU : (⋃ i, interior (U i)) = Set.univ) (n : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk (n + 1)))) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ hatcherRhoRawF U hU (n + 1) =
      evalAffChain σ (iterSd (subdivCount U hU σ) (n + 1)) +
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 •
          ∑ k ∈ Finset.Ico (subdivCount U hU ((TopCat.toSSet.obj X).δ i σ)) (subdivCount U hU σ),
            evalAffChain ((TopCat.toSSet.obj X).δ i σ) (affComp (iterSd k n) (univT n)) := by
  simp only [hatcherRhoRawF, Preadditive.comp_sub, Category.comp_id, ιChainComplex_hatcherD_assoc,
    Preadditive.sum_comp, Category.assoc]
  have h1 : ∑ k ∈ Finset.range (subdivCount U hU σ),
      (TopCat.toSSet.obj X).ιChainComplex σ ≫ (sdChainMapPow X k).f (n + 1) ≫
        prismOp X (n + 1) ≫ ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (n + 2) (n + 1) =
      ((TopCat.toSSet.obj X).ιChainComplex σ -
        evalAffChain σ (iterSd (subdivCount U hU σ) (n + 1))) -
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 •
        ∑ k ∈ Finset.range (subdivCount U hU σ),
          (TopCat.toSSet.obj X).ιChainComplex ((TopCat.toSSet.obj X).δ i σ) ≫
            (sdChainMapPow X k).f n ≫ prismOp X n := by
    have hstep : ∀ k : ℕ,
        (TopCat.toSSet.obj X).ιChainComplex σ ≫ (sdChainMapPow X k).f (n + 1) ≫
          prismOp X (n + 1) ≫ ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (n + 2) (n + 1) =
        (TopCat.toSSet.obj X).ιChainComplex σ ≫
          ((sdChainMapPow X k).f (n + 1) - (sdChainMapPow X (k + 1)).f (n + 1)) -
        (TopCat.toSSet.obj X).ιChainComplex σ ≫ ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (n + 1) n ≫
          (sdChainMapPow X k).f n ≫ prismOp X n := by
      intro k
      have hcomm := prismOp_comm_succ X n
      have hsub : prismOp X (n + 1) ≫ ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (n + 2) (n + 1) =
          (𝟙 _ - (sdChainMap X).f (n + 1)) -
            ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (n + 1) n ≫ prismOp X n := by
        rw [← hcomm]; abel
      rw [hsub, Preadditive.comp_sub, Preadditive.comp_sub, Preadditive.comp_sub, Category.comp_id]
      have hcomm_d : (sdChainMapPow X k).f (n + 1) ≫
          ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (n + 1) n =
          ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (n + 1) n ≫ (sdChainMapPow X k).f n :=
        (sdChainMapPow X k).comm (n + 1) n
      have hright : (TopCat.toSSet.obj X).ιChainComplex σ ≫
          (sdChainMapPow X k).f (n + 1) ≫
            ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (n + 1) n ≫ prismOp X n =
          (TopCat.toSSet.obj X).ιChainComplex σ ≫
            ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (n + 1) n ≫
              (sdChainMapPow X k).f n ≫ prismOp X n := by
        rw [← Category.assoc ((sdChainMapPow X k).f (n + 1)), hcomm_d, Category.assoc]
      rw [hright]
      rfl
    simp_rw [hstep, Finset.sum_sub_distrib, ← Preadditive.comp_sum, sum_sdChainMapPow_sub,
      Preadditive.comp_sub, Category.comp_id, ιChainComplex_sdChainMapPow_f,
      SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, Preadditive.zsmul_comp]
  -- Expand the second term `ι σ ≫ d ≫ hatcherD`:
  have h2 : (TopCat.toSSet.obj X).ιChainComplex σ ≫
      ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (n + 1) n ≫ hatcherD U hU n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 •
        ∑ k ∈ Finset.range (subdivCount U hU ((TopCat.toSSet.obj X).δ i σ)),
          (TopCat.toSSet.obj X).ιChainComplex ((TopCat.toSSet.obj X).δ i σ) ≫
            (sdChainMapPow X k).f n ≫ prismOp X n := by
    rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.zsmul_comp, ιChainComplex_hatcherD]
  rw [h1, h2]
  -- Cancel `ι σ` and simplify `range m(σ) \ range m(δ_i σ) = Ico m(δ_i σ) m(σ)`!
  have hdiff :
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 •
        ∑ k ∈ Finset.range (subdivCount U hU σ),
          (TopCat.toSSet.obj X).ιChainComplex ((TopCat.toSSet.obj X).δ i σ) ≫
            (sdChainMapPow X k).f n ≫ prismOp X n) -
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 •
        ∑ k ∈ Finset.range (subdivCount U hU ((TopCat.toSSet.obj X).δ i σ)),
          (TopCat.toSSet.obj X).ιChainComplex ((TopCat.toSSet.obj X).δ i σ) ≫
            (sdChainMapPow X k).f n ≫ prismOp X n) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 •
        ∑ k ∈ Finset.Ico (subdivCount U hU ((TopCat.toSSet.obj X).δ i σ)) (subdivCount U hU σ),
          evalAffChain ((TopCat.toSSet.obj X).δ i σ) (affComp (iterSd k n) (univT n)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_sub]
    congr 1
    have hle := subdivCount_δ_le U hU σ i
    have hsplit : Finset.range (subdivCount U hU σ) =
        Finset.range (subdivCount U hU ((TopCat.toSSet.obj X).δ i σ)) ∪
          Finset.Ico (subdivCount U hU ((TopCat.toSSet.obj X).δ i σ)) (subdivCount U hU σ) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (subdivCount U hU ((TopCat.toSSet.obj X).δ i σ)))
        (Finset.Ico (subdivCount U hU ((TopCat.toSSet.obj X).δ i σ)) (subdivCount U hU σ)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun k _ => ι_sdPow_prismOp_eq_evalAffChain X k n _
  calc (TopCat.toSSet.obj X).ιChainComplex σ -
          ((TopCat.toSSet.obj X).ιChainComplex σ -
            evalAffChain σ (iterSd (subdivCount U hU σ) (n + 1)) -
          ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 •
            ∑ k ∈ Finset.range (subdivCount U hU σ),
              (TopCat.toSSet.obj X).ιChainComplex ((TopCat.toSSet.obj X).δ i σ) ≫
                (sdChainMapPow X k).f n ≫ prismOp X n) -
          ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 •
            ∑ k ∈ Finset.range (subdivCount U hU ((TopCat.toSSet.obj X).δ i σ)),
              (TopCat.toSSet.obj X).ιChainComplex ((TopCat.toSSet.obj X).δ i σ) ≫
                (sdChainMapPow X k).f n ≫ prismOp X n
      = evalAffChain σ (iterSd (subdivCount U hU σ) (n + 1)) +
          ((∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 •
              ∑ k ∈ Finset.range (subdivCount U hU σ),
                (TopCat.toSSet.obj X).ιChainComplex ((TopCat.toSSet.obj X).δ i σ) ≫
                  (sdChainMapPow X k).f n ≫ prismOp X n) -
            (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 •
              ∑ k ∈ Finset.range (subdivCount U hU ((TopCat.toSSet.obj X).δ i σ)),
                (TopCat.toSSet.obj X).ιChainComplex ((TopCat.toSSet.obj X).δ i σ) ≫
                  (sdChainMapPow X k).f n ≫ prismOp X n)) := by abel
    _ = _ := by rw [hdiff]

/-- Lift `hatcherRhoRawF` directly into `C_*(smallSubcomplex U)`! -/
def hatcherRhoF {X : TopCat.{0}} {ι : Type*} (U : ι → Set X)
    (hU : (⋃ i, interior (U i)) = Set.univ) : (n : ℕ) →
    (((TopCat.toSSet.obj X).chainComplex ZAb₀).X n ⟶
      ((smallSubcomplex U : SSet.{0}).chainComplex ZAb₀).X n)
  | 0 => Sigma.desc fun σ =>
      evalAffChainToSmall U σ (iterSd (subdivCount U hU σ) 0) fun φ hφ =>
        subdivCount_spec U hU σ φ (support_iterSd_subset _ 0 hφ)
  | n + 1 => Sigma.desc fun σ =>
      evalAffChainToSmall U σ (iterSd (subdivCount U hU σ) (n + 1)) (fun φ hφ =>
        subdivCount_spec U hU σ φ (support_iterSd_subset _ (n + 1) hφ)) +
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 •
        (Finset.Ico (subdivCount U hU ((TopCat.toSSet.obj X).δ i σ)) (subdivCount U hU σ)).attach.sum
          fun k =>
            evalAffChainToSmall U ((TopCat.toSSet.obj X).δ i σ) (affComp (iterSd k.1 n) (univT n))
              (ι_sdPow_prismOp_small_support U hU _ (Finset.mem_Ico.mp k.2).1)

lemma hatcherRhoF_comp_ι {X : TopCat.{0}} {ι : Type*} (U : ι → Set X)
    (hU : (⋃ i, interior (U i)) = Set.univ) (n : ℕ) :
    hatcherRhoF U hU n ≫ (SSet.chainComplexMap (smallSubcomplex U).ι ZAb₀).f n =
      hatcherRhoRawF U hU n := by
  cases n with
  | zero =>
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [← Category.assoc]
    change (Sigma.ι (fun _ => ZAb₀) σ ≫ Sigma.desc _) ≫ _ = _
    rw [Sigma.ι_comp_desc, evalAffChainToSmall_comp_ι]
    exact (ι_hatcherRhoRawF_zero U hU σ).symm
  | succ n =>
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [← Category.assoc]
    change (Sigma.ι (fun _ => ZAb₀) σ ≫ Sigma.desc _) ≫ _ = _
    rw [Sigma.ι_comp_desc, Preadditive.add_comp, evalAffChainToSmall_comp_ι,
      Preadditive.sum_comp, ι_hatcherRhoRawF_succ U hU n σ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.zsmul_comp]
    congr 1
    rw [Preadditive.sum_comp, ← Finset.sum_attach (Finset.Ico _ _)]
    refine Finset.sum_congr rfl fun k _ => evalAffChainToSmall_comp_ι U _ _ _

/-- `hatcherRhoRaw` is a chain map `C_*(X) ⟶ C_*(X)` (automatic from `∂² = 0`!). -/
def hatcherRhoRaw {X : TopCat.{0}} {ι : Type*} (U : ι → Set X)
    (hU : (⋃ i, interior (U i)) = Set.univ) :
    (TopCat.toSSet.obj X).chainComplex ZAb₀ ⟶ (TopCat.toSSet.obj X).chainComplex ZAb₀ where
  f := hatcherRhoRawF U hU
  comm' i j hij := by
    have hij' : j + 1 = i := hij
    subst hij'
    cases j with
    | zero =>
      simp only [hatcherRhoRawF, Preadditive.sub_comp, Preadditive.comp_sub,
        Category.id_comp, Category.comp_id, Category.assoc]
      have hd2 : ((TopCat.toSSet.obj X).chainComplex ZAb₀).d 2 1 ≫
          ((TopCat.toSSet.obj X).chainComplex ZAb₀).d 1 0 = 0 :=
        ((TopCat.toSSet.obj X).chainComplex ZAb₀).d_comp_d 2 1 0
      rw [hd2, Limits.comp_zero, sub_zero]
    | succ k =>
      simp only [hatcherRhoRawF, Preadditive.sub_comp, Preadditive.comp_sub,
        Category.id_comp, Category.comp_id, Category.assoc]
      have hd1 : ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (k + 3) (k + 2) ≫
          ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (k + 2) (k + 1) = 0 :=
        ((TopCat.toSSet.obj X).chainComplex ZAb₀).d_comp_d (k + 3) (k + 2) (k + 1)
      have hd2 : ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (k + 2) (k + 1) ≫
          ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (k + 1) k = 0 :=
        ((TopCat.toSSet.obj X).chainComplex ZAb₀).d_comp_d (k + 2) (k + 1) k
      have hL : hatcherD U hU (k + 2) ≫
          ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (k + 3) (k + 2) ≫
            ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (k + 2) (k + 1) = 0 := by
        rw [hd1, Limits.comp_zero]
      have hR : ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (k + 2) (k + 1) ≫
          ((TopCat.toSSet.obj X).chainComplex ZAb₀).d (k + 1) k ≫ hatcherD U hU k = 0 := by
        rw [← Category.assoc, hd2, Limits.zero_comp]
      rw [hL, sub_zero, hR, sub_zero]

/-- Hatcher's retraction chain map `hatcherRho : C_*(X) ⟶ C_*(smallSubcomplex U)`! -/
def hatcherRho {X : TopCat.{0}} {ι : Type*} (U : ι → Set X)
    (hU : (⋃ i, interior (U i)) = Set.univ) :
    (TopCat.toSSet.obj X).chainComplex ZAb₀ ⟶ (smallSubcomplex U : SSet.{0}).chainComplex ZAb₀ where
  f := hatcherRhoF U hU
  comm' i j hij := by
    have : Mono ((SSet.chainComplexMap (smallSubcomplex U).ι ZAb₀).f j) := by
      change Mono ((SSet.chainComplexMap (SSetPair.of (smallSubcomplex U).ι).hom ZAb₀).f j)
      infer_instance
    rw [← cancel_mono ((SSet.chainComplexMap (smallSubcomplex U).ι ZAb₀).f j), Category.assoc,
      Category.assoc, ← (SSet.chainComplexMap (smallSubcomplex U).ι ZAb₀).comm i j,
      ← Category.assoc (hatcherRhoF U hU i), hatcherRhoF_comp_ι, hatcherRhoF_comp_ι]
    exact (hatcherRhoRaw U hU).comm i j

lemma hatcherRho_comp_ι {X : TopCat.{0}} {ι : Type*} (U : ι → Set X)
    (hU : (⋃ i, interior (U i)) = Set.univ) :
    hatcherRho U hU ≫ SSet.chainComplexMap (smallSubcomplex U).ι ZAb₀ = hatcherRhoRaw U hU := by
  apply HomologicalComplex.hom_ext
  intro n
  exact hatcherRhoF_comp_ι U hU n

/-- On `U`-small simplices, `ι ≫ hatcherRho = 𝟙` ON THE NOSE! -/
lemma ι_comp_hatcherRho {X : TopCat.{0}} {ι : Type*} (U : ι → Set X)
    (hU : (⋃ i, interior (U i)) = Set.univ) :
    SSet.chainComplexMap (smallSubcomplex U).ι ZAb₀ ≫ hatcherRho U hU = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply SSet.chainComplex_hom_ext
  intro σ
  have : Mono ((SSet.chainComplexMap (smallSubcomplex U).ι ZAb₀).f n) := by
    change Mono ((SSet.chainComplexMap (SSetPair.of (smallSubcomplex U).ι).hom ZAb₀).f n)
    infer_instance
  rw [← cancel_mono ((SSet.chainComplexMap (smallSubcomplex U).ι ZAb₀).f n)]
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.comp_id,
    Category.assoc, SSet.ι_chainComplexMap_f_assoc, SSet.ι_chainComplexMap_f]
  change (TopCat.toSSet.obj X).ιChainComplex σ.1 ≫
      hatcherRhoF U hU n ≫ (SSet.chainComplexMap (smallSubcomplex U).ι ZAb₀).f n = _
  rw [hatcherRhoF_comp_ι]
  have hσ_small : IsUSmall U σ.1 := σ.2
  have hm0 : subdivCount U hU σ.1 = 0 := subdivCount_eq_zero_of_small U hU hσ_small
  cases n with
  | zero =>
    rw [ι_hatcherRhoRawF_zero, hm0]
    simp [iterSd, pushAffSimplex_id]
  | succ k =>
    rw [ι_hatcherRhoRawF_succ, hm0]
    simp [iterSd, pushAffSimplex_id]

/-- **Genuine Chain Homotopy Equivalence `smallSubcomplex_homotopyEquiv`**:
for ANY topological space `X` and ANY cover `U : ι → Set X` with `⋃ i, interior (U i) = Set.univ`,
the inclusion `C_*(smallSubcomplex U; ℤ) ↪ C_*(X; ℤ)` is a **HomotopyEquiv**! -/
def smallSubcomplex_homotopyEquiv {X : TopCat.{0}} {ι : Type*} (U : ι → Set X)
    (hU : (⋃ i, interior (U i)) = Set.univ) :
    HomotopyEquiv
      ((smallSubcomplex U : SSet.{0}).chainComplex ZAb₀)
      ((TopCat.toSSet.obj X).chainComplex ZAb₀) where
  hom := SSet.chainComplexMap (smallSubcomplex U).ι ZAb₀
  inv := hatcherRho U hU
  homotopyHomInvId := Homotopy.ofEq (ι_comp_hatcherRho U hU)
  homotopyInvHomId :=
    (Homotopy.ofEq (hatcherRho_comp_ι U hU)).trans
      { hom := fun i j => if h : i + 1 = j then - hatcherD U hU i ≫ eqToHom (by rw [h]) else 0
        zero := fun i j h => by
          have hne : ¬ (i + 1 = j) := fun heq => h heq
          simp [hne]
        comm := fun i => by
          cases i with
          | zero =>
            have hd0 : dNext 0 (fun i j => if h : i + 1 = j then - hatcherD U hU i ≫ eqToHom (by rw [h]) else 0) = 0 :=
              dNext_eq_zero _ 0 (by intro h; change _ + 1 = 0 at h; omega)
            rw [hd0, zero_add, prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl)]
            simp only [hatcherRhoRaw, hatcherRhoRawF, HomologicalComplex.id_f, ↓reduceDIte,
              eqToHom_refl, Category.comp_id, Preadditive.neg_comp]
            abel
          | succ k =>
            have hrel1 : (ComplexShape.down ℕ).Rel (k + 1) k := rfl
            have hrel2 : (ComplexShape.down ℕ).Rel (k + 2) (k + 1) := rfl
            rw [dNext_eq _ hrel1, prevD_eq _ hrel2]
            simp only [hatcherRhoRaw, hatcherRhoRawF, HomologicalComplex.id_f, ↓reduceDIte,
              eqToHom_refl, Category.comp_id, Preadditive.comp_neg, Preadditive.neg_comp]
            abel }

/-- The inclusion `smallSubcomplex U ↪ TopCat.toSSet.obj X` is a `QuasiIso`! -/
lemma quasiIso_smallSubcomplex_ι {X : TopCat.{0}} {ι : Type*} (U : ι → Set X)
    (hU : (⋃ i, interior (U i)) = Set.univ) :
    QuasiIso (SSet.chainComplexMap (smallSubcomplex U).ι ZAb₀) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso ((smallSubcomplex_homotopyEquiv U hU).toHomologyIso n).hom
  infer_instance

end SmallChainsEquivalence

/-! ## Part 3 — Genuine Singular Excision (`singularHomology_excision`) & Mayer–Vietoris -/

section ExcisionAndMayerVietoris

open scoped Classical

/-- Subcomplex of `TopCat.toSSet.obj X` consisting of singular simplices whose image lies in `A`. -/
def subsetSubcomplex {X : TopCat.{0}} (A : Set X) : (TopCat.toSSet.obj X).Subcomplex where
  obj n := {σ | Set.range (TopCat.toSSetObjEquiv X n σ) ⊆ A}
  map f σ hσ := by
    rintro _ ⟨t, rfl⟩
    exact hσ ⟨StdSimplex.map f.unop.toOrderHom t, rfl⟩

/-- Canonical isomorphism `TopCat.toSSet.obj (TopCat.of A) ≅ subsetSubcomplex A`! -/
def toSSetSubsetIso {X : TopCat.{0}} (A : Set X) :
    TopCat.toSSet.obj (TopCat.of A) ≅ (subsetSubcomplex A : SSet.{0}) :=
  let inclA : TopCat.of A ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  NatIso.ofComponents (fun n =>
    (Equiv.mk
      (fun σ : (TopCat.toSSet.obj (TopCat.of A)).obj n =>
        (⟨(TopCat.toSSet.map inclA).app n σ, by
          rintro _ ⟨t, rfl⟩
          exact ((TopCat.toSSetObjEquiv (TopCat.of A) n σ) t).2⟩ :
          ((subsetSubcomplex A : SSet.{0}).obj n)))
      (fun τ : ((subsetSubcomplex A : SSet.{0}).obj n) =>
        (TopCat.toSSetObjEquiv (TopCat.of A) n).symm
          ⟨fun t => ⟨(TopCat.toSSetObjEquiv X n τ.1) t, τ.2 ⟨t, rfl⟩⟩,
            ((TopCat.toSSetObjEquiv X n τ.1).continuous).subtype_mk _⟩)
      (fun σ => by
        apply (TopCat.toSSetObjEquiv (TopCat.of A) n).injective
        rw [Equiv.apply_symm_apply]
        ext t; rfl)
      (fun τ => by
        apply Subtype.ext
        apply (TopCat.toSSetObjEquiv X n).injective
        ext t
        have hval : (TopCat.toSSetObjEquiv X n
            ((TopCat.toSSet.map inclA).app n
              ((TopCat.toSSetObjEquiv (TopCat.of A) n).symm
                ⟨fun t => ⟨(TopCat.toSSetObjEquiv X n τ.1) t, τ.2 ⟨t, rfl⟩⟩,
                  ((TopCat.toSSetObjEquiv X n τ.1).continuous).subtype_mk _⟩))) t =
            (TopCat.toSSetObjEquiv (TopCat.of A) n
              ((TopCat.toSSetObjEquiv (TopCat.of A) n).symm
                ⟨fun t => ⟨(TopCat.toSSetObjEquiv X n τ.1) t, τ.2 ⟨t, rfl⟩⟩,
                  ((TopCat.toSSetObjEquiv X n τ.1).continuous).subtype_mk _⟩) t).1 := rfl
        rw [hval, Equiv.apply_symm_apply]; rfl)).toIso)
    (fun f => by
      ext σ
      apply Subtype.ext
      exact congrArg (fun g => g σ) ((TopCat.toSSet.map inclA).naturality f))

lemma toSSetSubsetIso_hom_comp_ι {X : TopCat.{0}} (A : Set X) :
    (toSSetSubsetIso A).hom ≫ (subsetSubcomplex A).ι =
      TopCat.toSSet.map (TopCat.ofHom (X := TopCat.of A) (Y := X) ⟨Subtype.val, continuous_subtype_val⟩) := by
  ext n σ; rfl

/-- Inclusion of subspace `TopCat.of A ⟶ TopCat.of B` for `A ⊆ B`. -/
def topSubIncl {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B) :
    TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨Set.inclusion hAB, continuous_inclusion hAB⟩

lemma mono_toSSet_topSubIncl {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B) :
    Mono (TopCat.toSSet.map (topSubIncl hAB)) := by
  have : Mono (topSubIncl hAB) :=
    (TopCat.mono_iff_injective (topSubIncl hAB)).mpr (Set.inclusion_injective hAB)
  exact CategoryTheory.Functor.map_mono TopCat.toSSet (topSubIncl hAB)

/-- Pair of simplicial sets `SSetPair` for a topological pair `A ⊆ B` inside `X`. -/
def topSSetPair {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B) : SSetPair.{0} :=
  @SSetPair.of _ _ (TopCat.toSSet.map (topSubIncl hAB)) (mono_toSSet_topSubIncl hAB)

/-- Canonical `SSetPair` morphism `(A ⊆ B) ⟶ (C ⊆ D)` for `A ⊆ C`, `B ⊆ D`. -/
def topSSetPairHom {X : Type} [TopologicalSpace X] {A B C D : Set X}
    (hAB : A ⊆ B) (hCD : C ⊆ D) (hAC : A ⊆ C) (hBD : B ⊆ D) :
    topSSetPair hAB ⟶ topSSetPair hCD :=
  SSetPair.homMk (TopCat.toSSet.map (topSubIncl hAC)) (TopCat.toSSet.map (topSubIncl hBD)) (by
    change TopCat.toSSet.map (topSubIncl hAC) ≫ TopCat.toSSet.map (topSubIncl hCD) =
      TopCat.toSSet.map (topSubIncl hAB) ≫ TopCat.toSSet.map (topSubIncl hBD)
    rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp]
    congr 1)

/-- For ANY two subcomplexes `S₁ S₂ : Y.Subcomplex`, the inclusion of pairs
`(S₁ ⊓ S₂ ↪ S₂) ⟶ (S₁ ↪ S₁ ⊔ S₂)` induces an **ISOMORPHISM** of relative chain complexes! -/
def subcomplexUnionRelativeIso {Y : SSet.{0}} (S₁ S₂ : Y.Subcomplex) :
    let P₁ : SSetPair.{0} := SSetPair.of (SSet.Subcomplex.homOfLE (inf_le_right : S₁ ⊓ S₂ ≤ S₂))
    let P₂ : SSetPair.{0} := SSetPair.of (SSet.Subcomplex.homOfLE (le_sup_left : S₁ ≤ S₁ ⊔ S₂))
    P₁.chainComplex ZAb₀ ≅ P₂.chainComplex ZAb₀ := by
  intro P₁ P₂
  let φ : P₁ ⟶ P₂ := SSetPair.homMk
    (SSet.Subcomplex.homOfLE inf_le_left)
    (SSet.Subcomplex.homOfLE le_sup_right)
    (by ext n σ; rfl)
  let S₁₂ : Y.Subcomplex := S₁ ⊔ S₂
  let S_inf : Y.Subcomplex := S₁ ⊓ S₂
  let f : P₁.chainComplex ZAb₀ ⟶ P₂.chainComplex ZAb₀ := SSetPair.chainComplexMap φ ZAb₀
  let q : (S₁₂ : SSet.{0}).chainComplex ZAb₀ ⟶ P₁.chainComplex ZAb₀ :=
    { f := fun n => Sigma.desc fun σ =>
        if h₁ : σ.1 ∈ S₁.obj (op (SimplexCategory.mk n)) then 0
        else
          have h₂ : σ.1 ∈ S₂.obj (op (SimplexCategory.mk n)) :=
            Or.resolve_left σ.2 h₁
          ((S₂ : SSet.{0}).ιChainComplex ⟨σ.1, h₂⟩) ≫ (P₁.chainComplexπ ZAb₀).f n
      comm' := fun i j hij => by
        have hij' : j + 1 = i := hij
        subst hij'
        apply SSet.chainComplex_hom_ext
        intro σ
        have hdesc : (S₁₂ : SSet.{0}).ιChainComplex σ ≫
            (Sigma.desc fun τ =>
              if h₁ : τ.1 ∈ S₁.obj (op (SimplexCategory.mk (j + 1))) then 0
              else ((S₂ : SSet.{0}).ιChainComplex ⟨τ.1, Or.resolve_left τ.2 h₁⟩) ≫
                (P₁.chainComplexπ ZAb₀).f (j + 1)) =
            if h₁ : σ.1 ∈ S₁.obj (op (SimplexCategory.mk (j + 1))) then 0
            else ((S₂ : SSet.{0}).ιChainComplex ⟨σ.1, Or.resolve_left σ.2 h₁⟩) ≫
              (P₁.chainComplexπ ZAb₀).f (j + 1) := by
          change Sigma.ι (fun _ => ZAb₀) σ ≫ Sigma.desc _ = _
          exact Sigma.ι_comp_desc _ _
        rw [← Category.assoc, hdesc]
        by_cases h₁ : σ.1 ∈ S₁.obj (op (SimplexCategory.mk (j + 1)))
        · simp only [h₁, ↓reduceDIte, Limits.zero_comp]
          rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
          symm
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [Preadditive.zsmul_comp]
          have hk₁ : ((S₁₂ : SSet.{0}).δ k σ).1 ∈ S₁.obj (op (SimplexCategory.mk j)) :=
            S₁.map (SimplexCategory.δ k).op h₁
          have hdk : (S₁₂ : SSet.{0}).ιChainComplex ((S₁₂ : SSet.{0}).δ k σ) ≫
              (Sigma.desc fun τ =>
                if h₁ : τ.1 ∈ S₁.obj (op (SimplexCategory.mk j)) then 0
                else ((S₂ : SSet.{0}).ιChainComplex ⟨τ.1, Or.resolve_left τ.2 h₁⟩) ≫
                  (P₁.chainComplexπ ZAb₀).f j) = 0 := by
            change Sigma.ι (fun _ => ZAb₀) _ ≫ Sigma.desc _ = 0
            rw [Sigma.ι_comp_desc]
            simp only [hk₁, ↓reduceDIte]
          rw [hdk, smul_zero]
        · have h₂ : σ.1 ∈ S₂.obj (op (SimplexCategory.mk (j + 1))) := Or.resolve_left σ.2 h₁
          simp only [h₁, ↓reduceDIte]
          have hcomm_π : (P₁.chainComplexπ ZAb₀).f (j + 1) ≫ (P₁.chainComplex ZAb₀).d (j + 1) j =
              ((S₂ : SSet.{0}).chainComplex ZAb₀).d (j + 1) j ≫ (P₁.chainComplexπ ZAb₀).f j :=
            (P₁.chainComplexπ ZAb₀).comm (j + 1) j
          let πj : ((S₂ : SSet.{0}).chainComplex ZAb₀).X j ⟶ (P₁.chainComplex ZAb₀).X j :=
            (P₁.chainComplexπ ZAb₀).f j
          have hπL : ((S₂ : SSet.{0}).ιChainComplex ⟨σ.1, h₂⟩ ≫ (P₁.chainComplexπ ZAb₀).f (j + 1)) ≫
              (P₁.chainComplex ZAb₀).d (j + 1) j =
              ((S₂ : SSet.{0}).ιChainComplex ⟨σ.1, h₂⟩ ≫ ((S₂ : SSet.{0}).chainComplex ZAb₀).d (j + 1) j) ≫ πj :=
            (Category.assoc _ _ _).trans
              ((congrArg ((S₂ : SSet.{0}).ιChainComplex ⟨σ.1, h₂⟩ ≫ ·) hcomm_π).trans
                (Category.assoc _ _ _).symm)
          rw [hπL, SSet.ιChainComplex_d, Preadditive.sum_comp,
            SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Preadditive.zsmul_comp, Preadditive.zsmul_comp]
          congr 1
          have hdk : (S₁₂ : SSet.{0}).ιChainComplex ((S₁₂ : SSet.{0}).δ k σ) ≫
              (Sigma.desc fun τ =>
                if h₁ : τ.1 ∈ S₁.obj (op (SimplexCategory.mk j)) then 0
                else ((S₂ : SSet.{0}).ιChainComplex ⟨τ.1, Or.resolve_left τ.2 h₁⟩) ≫
                  (P₁.chainComplexπ ZAb₀).f j) =
              if h₁ : ((S₁₂ : SSet.{0}).δ k σ).1 ∈ S₁.obj (op (SimplexCategory.mk j)) then 0
              else ((S₂ : SSet.{0}).ιChainComplex
                ⟨((S₁₂ : SSet.{0}).δ k σ).1, Or.resolve_left ((S₁₂ : SSet.{0}).δ k σ).2 h₁⟩) ≫
                  (P₁.chainComplexπ ZAb₀).f j := by
            change Sigma.ι (fun _ => ZAb₀) _ ≫ Sigma.desc _ = _
            exact Sigma.ι_comp_desc _ _
          rw [hdk]
          by_cases hk₁ : ((S₁₂ : SSet.{0}).δ k σ).1 ∈ S₁.obj (op (SimplexCategory.mk j))
          · simp only [hk₁, ↓reduceDIte]
            have hk₂ : (Y.δ k σ.1) ∈ S₂.obj (op (SimplexCategory.mk j)) :=
              S₂.map (SimplexCategory.δ k).op h₂
            have hk_inf : (Y.δ k σ.1) ∈ S_inf.obj (op (SimplexCategory.mk j)) := ⟨hk₁, hk₂⟩
            have hcond : (SSet.chainComplexMap
                (SSet.Subcomplex.homOfLE (inf_le_right : S₁ ⊓ S₂ ≤ S₂)) ZAb₀).f j ≫
                (P₁.chainComplexπ ZAb₀).f j = 0 := SSetPair.chainComplex_condition_f P₁ ZAb₀ j
            have hzero : ((S_inf : SSet.{0}).ιChainComplex ⟨Y.δ k σ.1, hk_inf⟩ ≫
                (SSet.chainComplexMap
                  (SSet.Subcomplex.homOfLE (inf_le_right : S₁ ⊓ S₂ ≤ S₂)) ZAb₀).f j) ≫
                (P₁.chainComplexπ ZAb₀).f j = 0 :=
              (Category.assoc _ _ _).trans
                ((congrArg ((S_inf : SSet.{0}).ιChainComplex ⟨Y.δ k σ.1, hk_inf⟩ ≫ ·) hcond).trans
                  Limits.comp_zero)
            rw [SSet.ι_chainComplexMap_f (X := (S_inf : SSet.{0})) (Y := (S₂ : SSet.{0}))
              (f := SSet.Subcomplex.homOfLE (inf_le_right : S₁ ⊓ S₂ ≤ S₂)) (R := ZAb₀)] at hzero
            exact hzero
          · simp only [hk₁, ↓reduceDIte]
            rfl }
  have hq_cond : SSet.chainComplexMap P₂.hom ZAb₀ ≫ q = 0 := by
    apply HomologicalComplex.hom_ext
    intro n
    apply SSet.chainComplex_hom_ext
    intro σ
    have hi : (S₁ : SSet.{0}).ιChainComplex σ ≫
        (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_left : S₁ ≤ S₁ ⊔ S₂)) ZAb₀).f n =
        (S₁₂ : SSet.{0}).ιChainComplex ⟨σ.1, Or.inl σ.2⟩ :=
      SSet.ι_chainComplexMap_f (X := (S₁ : SSet.{0})) (Y := (S₁₂ : SSet.{0}))
        (f := SSet.Subcomplex.homOfLE (le_sup_left : S₁ ≤ S₁ ⊔ S₂)) (R := ZAb₀) σ
    change ((S₁ : SSet.{0}).ιChainComplex σ ≫
        (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_left : S₁ ≤ S₁ ⊔ S₂)) ZAb₀).f n) ≫
          q.f n = 0
    rw [hi]
    change Sigma.ι (fun _ : (S₁₂ : SSet.{0}).obj (op (SimplexCategory.mk n)) => ZAb₀) _ ≫
      Sigma.desc _ = 0
    rw [Sigma.ι_comp_desc]
    simp only [σ.2, ↓reduceDIte]
  let g : P₂.chainComplex ZAb₀ ⟶ P₁.chainComplex ZAb₀ :=
    (P₂.isColimitCokernelCoforkChainComplex ZAb₀).desc (CokernelCofork.ofπ q hq_cond)
  have hg_fac : P₂.chainComplexπ ZAb₀ ≫ g = q :=
    (P₂.isColimitCokernelCoforkChainComplex ZAb₀).fac (CokernelCofork.ofπ q hq_cond) WalkingParallelPair.one
  have hfg : f ≫ g = 𝟙 (P₁.chainComplex ZAb₀) := by
    have : Epi (P₁.chainComplexπ ZAb₀) := (P₁.shortExact_chainComplexShortComplex ZAb₀).epi_g
    rw [← cancel_epi (P₁.chainComplexπ ZAb₀), Category.comp_id]
    have hnat : P₁.chainComplexπ ZAb₀ ≫ f =
        SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_right : S₂ ≤ S₁ ⊔ S₂)) ZAb₀ ≫
          P₂.chainComplexπ ZAb₀ :=
      (((SSetPair.chainComplexFunctorπ.{0} AddCommGrpCat.{0}).app ZAb₀).naturality φ).symm
    have hstep : P₁.chainComplexπ ZAb₀ ≫ f ≫ g =
        SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_right : S₂ ≤ S₁ ⊔ S₂)) ZAb₀ ≫ q := by
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g) hnat).trans
          ((Category.assoc _ _ _).trans
            (congrArg (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_right : S₂ ≤ S₁ ⊔ S₂)) ZAb₀ ≫ ·) hg_fac)))
    rw [hstep]
    apply HomologicalComplex.hom_ext
    intro n
    apply SSet.chainComplex_hom_ext
    intro σ
    have hi : (S₂ : SSet.{0}).ιChainComplex σ ≫
        (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_right : S₂ ≤ S₁ ⊔ S₂)) ZAb₀).f n =
        (S₁₂ : SSet.{0}).ιChainComplex ⟨σ.1, Or.inr σ.2⟩ :=
      SSet.ι_chainComplexMap_f (X := (S₂ : SSet.{0})) (Y := (S₁₂ : SSet.{0}))
        (f := SSet.Subcomplex.homOfLE (le_sup_right : S₂ ≤ S₁ ⊔ S₂)) (R := ZAb₀) σ
    change ((S₂ : SSet.{0}).ιChainComplex σ ≫
        (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_right : S₂ ≤ S₁ ⊔ S₂)) ZAb₀).f n) ≫
          q.f n = (S₂ : SSet.{0}).ιChainComplex σ ≫ (P₁.chainComplexπ ZAb₀).f n
    rw [hi]
    change Sigma.ι (fun _ : (S₁₂ : SSet.{0}).obj (op (SimplexCategory.mk n)) => ZAb₀) _ ≫
      Sigma.desc _ = _
    rw [Sigma.ι_comp_desc]
    by_cases h₁ : σ.1 ∈ S₁.obj (op (SimplexCategory.mk n))
    · simp only [h₁, ↓reduceDIte]
      have hcond : (SSet.chainComplexMap
          (SSet.Subcomplex.homOfLE (inf_le_right : S₁ ⊓ S₂ ≤ S₂)) ZAb₀).f n ≫
          (P₁.chainComplexπ ZAb₀).f n = 0 := SSetPair.chainComplex_condition_f P₁ ZAb₀ n
      have hzero : ((S_inf : SSet.{0}).ιChainComplex ⟨σ.1, ⟨h₁, σ.2⟩⟩ ≫
          (SSet.chainComplexMap
            (SSet.Subcomplex.homOfLE (inf_le_right : S₁ ⊓ S₂ ≤ S₂)) ZAb₀).f n) ≫
          (P₁.chainComplexπ ZAb₀).f n = 0 :=
        (Category.assoc _ _ _).trans
          ((congrArg ((S_inf : SSet.{0}).ιChainComplex ⟨σ.1, ⟨h₁, σ.2⟩⟩ ≫ ·) hcond).trans
            Limits.comp_zero)
      rw [SSet.ι_chainComplexMap_f (X := (S_inf : SSet.{0})) (Y := (S₂ : SSet.{0}))
        (f := SSet.Subcomplex.homOfLE (inf_le_right : S₁ ⊓ S₂ ≤ S₂)) (R := ZAb₀)] at hzero
      exact hzero.symm
    · simp only [h₁, ↓reduceDIte]; rfl
  have hgf : g ≫ f = 𝟙 (P₂.chainComplex ZAb₀) := by
    have : Epi (P₂.chainComplexπ ZAb₀) := (P₂.shortExact_chainComplexShortComplex ZAb₀).epi_g
    rw [← cancel_epi (P₂.chainComplexπ ZAb₀), Category.comp_id, ← Category.assoc, hg_fac]
    have hnat : P₁.chainComplexπ ZAb₀ ≫ f =
        SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_right : S₂ ≤ S₁ ⊔ S₂)) ZAb₀ ≫
          P₂.chainComplexπ ZAb₀ :=
      (((SSetPair.chainComplexFunctorπ.{0} AddCommGrpCat.{0}).app ZAb₀).naturality φ).symm
    apply HomologicalComplex.hom_ext
    intro n
    apply SSet.chainComplex_hom_ext
    intro σ
    have hq_ev : (S₁₂ : SSet.{0}).ιChainComplex σ ≫ q.f n =
        if h₁ : σ.1 ∈ S₁.obj (op (SimplexCategory.mk n)) then 0
        else ((S₂ : SSet.{0}).ιChainComplex ⟨σ.1, Or.resolve_left σ.2 h₁⟩) ≫
          (P₁.chainComplexπ ZAb₀).f n := by
      change Sigma.ι (fun _ : (S₁₂ : SSet.{0}).obj (op (SimplexCategory.mk n)) => ZAb₀) σ ≫
        Sigma.desc _ = _
      exact Sigma.ι_comp_desc _ _
    change ((S₁₂ : SSet.{0}).ιChainComplex σ ≫ q.f n) ≫ f.f n =
      (S₁₂ : SSet.{0}).ιChainComplex σ ≫ (P₂.chainComplexπ ZAb₀).f n
    rw [hq_ev]
    by_cases h₁ : σ.1 ∈ S₁.obj (op (SimplexCategory.mk n))
    · simp only [h₁, ↓reduceDIte, Limits.zero_comp]
      have hcond : (SSet.chainComplexMap
          (SSet.Subcomplex.homOfLE (le_sup_left : S₁ ≤ S₁ ⊔ S₂)) ZAb₀).f n ≫
          (P₂.chainComplexπ ZAb₀).f n = 0 := SSetPair.chainComplex_condition_f P₂ ZAb₀ n
      have hzero : ((S₁ : SSet.{0}).ιChainComplex ⟨σ.1, h₁⟩ ≫
          (SSet.chainComplexMap
            (SSet.Subcomplex.homOfLE (le_sup_left : S₁ ≤ S₁ ⊔ S₂)) ZAb₀).f n) ≫
          (P₂.chainComplexπ ZAb₀).f n = 0 :=
        (Category.assoc _ _ _).trans
          ((congrArg ((S₁ : SSet.{0}).ιChainComplex ⟨σ.1, h₁⟩ ≫ ·) hcond).trans Limits.comp_zero)
      rw [SSet.ι_chainComplexMap_f (X := (S₁ : SSet.{0})) (Y := (S₁₂ : SSet.{0}))
        (f := SSet.Subcomplex.homOfLE (le_sup_left : S₁ ≤ S₁ ⊔ S₂)) (R := ZAb₀)] at hzero
      exact hzero.symm
    · simp only [h₁, ↓reduceDIte]
      have hnat_f : (P₁.chainComplexπ ZAb₀).f n ≫ f.f n =
          (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_right : S₂ ≤ S₁ ⊔ S₂)) ZAb₀).f n ≫
            (P₂.chainComplexπ ZAb₀).f n := congrArg (fun m => m.f n) hnat
      have hassoc := (Category.assoc
        ((S₂ : SSet.{0}).ιChainComplex ⟨σ.1, Or.resolve_left σ.2 h₁⟩)
        ((P₁.chainComplexπ ZAb₀).f n) (f.f n)).trans
        ((congrArg ((S₂ : SSet.{0}).ιChainComplex ⟨σ.1, Or.resolve_left σ.2 h₁⟩ ≫ ·) hnat_f).trans
          (Category.assoc _ _ _).symm)
      rw [hassoc,
        SSet.ι_chainComplexMap_f (X := (S₂ : SSet.{0})) (Y := (S₁₂ : SSet.{0}))
          (f := SSet.Subcomplex.homOfLE (le_sup_right : S₂ ≤ S₁ ⊔ S₂)) (R := ZAb₀)]
      rfl
  exact { hom := f, inv := g, hom_inv_id := hfg, inv_hom_id := hgf }

/-- **THEOREM (GENUINE SINGULAR EXCISION)**:
For ANY topological space `X : Type` and subsets `Z ⊆ A ⊆ X` with `closure Z ⊆ interior A`,
the inclusion of pairs `(X \ Z, A \ Z) ↪ (X, A)` induces an **ISOMORPHISM** in singular homology
`H_n(X \ Z, A \ Z; ℤ) ≅ H_n(X, A; ℤ)` in EVERY degree `n : ℕ`! -/
theorem singularHomology_excision_isIso {X : Type} [TopologicalSpace X]
    {Z A : Set X} (_hZA : Z ⊆ A) (hclos : closure Z ⊆ interior A) (n : ℕ) :
    IsIso (SSetPair.homologyMap
      (topSSetPairHom
        (A := A \ Z) (B := Set.univ \ Z) (C := A) (D := Set.univ)
        (Set.sdiff_subset_sdiff_left (Set.subset_univ A)) (Set.subset_univ A)
        Set.sdiff_subset (Set.subset_univ _)) ZAb₀ n) := by
  let XT : TopCat.{0} := TopCat.of X
  let B : Set X := Set.univ \ Z
  let S₁ : (TopCat.toSSet.obj XT).Subcomplex := subsetSubcomplex A
  let S₂ : (TopCat.toSSet.obj XT).Subcomplex := subsetSubcomplex B
  let U : Bool → Set XT := fun b => if b then A else B
  have hU : (⋃ b : Bool, interior (U b)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ closure Z
    · exact ⟨true, hclos hx⟩
    · refine ⟨false, ?_⟩
      have hopen : IsOpen ((closure Z)ᶜ) := isClosed_closure.isOpen_compl
      have hsub : (closure Z)ᶜ ⊆ B := fun y hy => ⟨trivial, fun hyZ => hy (subset_closure hyZ)⟩
      exact interior_maximal hsub hopen hx
  have hSU : smallSubcomplex U = S₁ ⊔ S₂ := by
    ext m σ
    change (∃ b : Bool, Set.range (TopCat.toSSetObjEquiv XT m σ) ⊆ U b) ↔
      (Set.range (TopCat.toSSetObjEquiv XT m σ) ⊆ A ∨
       Set.range (TopCat.toSSetObjEquiv XT m σ) ⊆ B)
    constructor
    · rintro ⟨b, hb⟩; cases b <;> [exact Or.inr hb; exact Or.inl hb]
    · rintro (h | h); exact ⟨true, h⟩; exact ⟨false, h⟩
  let P_diff : SSetPair.{0} := topSSetPair (Set.sdiff_subset_sdiff_left (t := Z) (Set.subset_univ A))
  let P_univ : SSetPair.{0} := topSSetPair (Set.subset_univ A)
  let Q₁ : SSetPair.{0} := SSetPair.of (SSet.Subcomplex.homOfLE (inf_le_right : S₁ ⊓ S₂ ≤ S₂))
  let Q₂ : SSetPair.{0} := SSetPair.of (SSet.Subcomplex.homOfLE (le_sup_left : S₁ ≤ S₁ ⊔ S₂))
  let Q₃ : SSetPair.{0} := SSetPair.of S₁.ι
  let φ₁₂ : Q₁ ⟶ Q₂ := SSetPair.homMk
    (SSet.Subcomplex.homOfLE inf_le_left) (SSet.Subcomplex.homOfLE le_sup_right) (by ext m σ; rfl)
  have hiso₁₂ : IsIso (SSetPair.chainComplexMap φ₁₂ ZAb₀) := by
    change IsIso (subcomplexUnionRelativeIso S₁ S₂).hom
    infer_instance
  have hH₁₂ : IsIso (SSetPair.homologyMap φ₁₂ ZAb₀ n) :=
    inferInstanceAs (IsIso (HomologicalComplex.homologyMap (SSetPair.chainComplexMap φ₁₂ ZAb₀) n))
  let φ₂₃ : Q₂ ⟶ Q₃ := SSetPair.homMk (𝟙 _) (S₁ ⊔ S₂).ι (by ext m σ; rfl)
  have hQ₂₃ : QuasiIso (SSetPair.chainComplexMap φ₂₃ ZAb₀) := by
    let S_dom := Q₂.chainComplexShortComplex ZAb₀
    let S_cod := Q₃.chainComplexShortComplex ZAb₀
    let hS_dom := Q₂.shortExact_chainComplexShortComplex ZAb₀
    let hS_cod := Q₃.shortExact_chainComplexShortComplex ZAb₀
    let ψ : S_dom ⟶ S_cod :=
      { τ₁ := 𝟙 _
        τ₂ := SSet.chainComplexMap (S₁ ⊔ S₂).ι ZAb₀
        τ₃ := SSetPair.chainComplexMap φ₂₃ ZAb₀
        comm₁₂ := by
          change 𝟙 _ ≫ SSet.chainComplexMap S₁.ι ZAb₀ =
            SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_left : S₁ ≤ S₁ ⊔ S₂)) ZAb₀ ≫
              SSet.chainComplexMap (S₁ ⊔ S₂).ι ZAb₀
          rw [Category.id_comp]
          change ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map S₁.ι =
            ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map _ ≫
              ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map _
          rw [← ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map_comp]
          rfl
        comm₂₃ := by
          change SSet.chainComplexMap (S₁ ⊔ S₂).ι ZAb₀ ≫ Q₃.chainComplexπ ZAb₀ =
            Q₂.chainComplexπ ZAb₀ ≫ SSetPair.chainComplexMap φ₂₃ ZAb₀
          exact (((SSetPair.chainComplexFunctorπ.{0} AddCommGrpCat.{0}).app ZAb₀).naturality φ₂₃) }
    have hq₁ : QuasiIso ψ.τ₁ := inferInstanceAs (QuasiIso (𝟙 _))
    have hq₂ : QuasiIso ψ.τ₂ := by
      have := quasiIso_smallSubcomplex_ι U hU
      have heq : (S₁ ⊔ S₂).ι = (SSet.Subcomplex.eqToIso hSU.symm).hom ≫ (smallSubcomplex U).ι := by
        ext m σ; rfl
      change QuasiIso (((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map (S₁ ⊔ S₂).ι)
      rw [heq, ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map_comp]
      have : IsIso (((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map
          (SSet.Subcomplex.eqToIso hSU.symm).hom) :=
        inferInstanceAs (IsIso (((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).mapIso
          (SSet.Subcomplex.eqToIso hSU.symm)).hom)
      exact quasiIso_comp _ _
    exact HomologicalComplex.HomologySequence.quasiIso_τ₃ ψ hS_dom hS_cod hq₁ hq₂
  have hH₂₃ : IsIso (SSetPair.homologyMap φ₂₃ ZAb₀ n) := by
    have := hQ₂₃
    exact (quasiIsoAt_iff_isIso_homologyMap (SSetPair.chainComplexMap φ₂₃ ZAb₀) n).mp inferInstance
  have hS_inf : subsetSubcomplex (X := XT) (A \ Z) = S₁ ⊓ S₂ := by
    ext m σ
    change Set.range (TopCat.toSSetObjEquiv XT m σ) ⊆ A \ Z ↔
      Set.range (TopCat.toSSetObjEquiv XT m σ) ⊆ A ∧ Set.range (TopCat.toSSetObjEquiv XT m σ) ⊆ B
    constructor
    · intro h; exact ⟨fun x hx => (h hx).1, fun x hx => ⟨trivial, (h hx).2⟩⟩
    · rintro ⟨h1, h2⟩ x hx; exact ⟨h1 hx, (h2 hx).2⟩
  let eL₁ : P_diff.left ≅ Q₁.left :=
    (toSSetSubsetIso (X := XT) (A \ Z)).trans (SSet.Subcomplex.eqToIso hS_inf)
  let eR₁ : P_diff.right ≅ Q₁.right := toSSetSubsetIso (X := XT) B
  have he₁_comm : eL₁.hom ≫ Q₁.hom = P_diff.hom ≫ eR₁.hom := by
    ext m σ; apply Subtype.ext; rfl
  let e₁ : P_diff ≅ Q₁ :=
    { hom := SSetPair.homMk eL₁.hom eR₁.hom he₁_comm
      inv := SSetPair.homMk eL₁.inv eR₁.inv (by
        rw [Iso.inv_comp_eq, ← Category.assoc, he₁_comm, Category.assoc, eR₁.hom_inv_id]
        exact (Category.comp_id _).symm)
      hom_inv_id := by
        ext m σ
        · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) eL₁.hom_inv_id)
        · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) eR₁.hom_inv_id)
      inv_hom_id := by
        ext m σ
        · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) eL₁.inv_hom_id)
        · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) eR₁.inv_hom_id) }
  let eL₂ : P_univ.left ≅ Q₃.left := toSSetSubsetIso (X := XT) A
  let eR₂ : P_univ.right ≅ Q₃.right :=
    (toSSetSubsetIso (X := XT) (Set.univ : Set X)).trans
      ((SSet.Subcomplex.eqToIso (by
        ext m σ; simp [subsetSubcomplex])).trans (SSet.Subcomplex.topIso _))
  have he₂_comm : eL₂.hom ≫ Q₃.hom = P_univ.hom ≫ eR₂.hom := by
    ext m σ; rfl
  let e₂ : P_univ ≅ Q₃ :=
    { hom := SSetPair.homMk eL₂.hom eR₂.hom he₂_comm
      inv := SSetPair.homMk eL₂.inv eR₂.inv (by
        rw [Iso.inv_comp_eq, ← Category.assoc, he₂_comm, Category.assoc, eR₂.hom_inv_id]
        exact (Category.comp_id _).symm)
      hom_inv_id := by
        ext m σ
        · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) eL₂.hom_inv_id)
        · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) eR₂.hom_inv_id)
      inv_hom_id := by
        ext m σ
        · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) eL₂.inv_hom_id)
        · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) eR₂.inv_hom_id) }
  have hcomm :
      topSSetPairHom
        (A := A \ Z) (B := Set.univ \ Z) (C := A) (D := Set.univ)
        (Set.sdiff_subset_sdiff_left (Set.subset_univ A)) (Set.subset_univ A)
        Set.sdiff_subset (Set.subset_univ _) ≫ e₂.hom =
      e₁.hom ≫ φ₁₂ ≫ φ₂₃ := by
    ext m σ
    · apply Subtype.ext; rfl
    · rfl
  have hfac :
      topSSetPairHom
        (A := A \ Z) (B := Set.univ \ Z) (C := A) (D := Set.univ)
        (Set.sdiff_subset_sdiff_left (Set.subset_univ A)) (Set.subset_univ A)
        Set.sdiff_subset (Set.subset_univ _) =
      e₁.hom ≫ φ₁₂ ≫ φ₂₃ ≫ e₂.inv := by
    calc topSSetPairHom
            (A := A \ Z) (B := Set.univ \ Z) (C := A) (D := Set.univ)
            (Set.sdiff_subset_sdiff_left (Set.subset_univ A)) (Set.subset_univ A)
            Set.sdiff_subset (Set.subset_univ _)
        = (topSSetPairHom
            (A := A \ Z) (B := Set.univ \ Z) (C := A) (D := Set.univ)
            (Set.sdiff_subset_sdiff_left (Set.subset_univ A)) (Set.subset_univ A)
            Set.sdiff_subset (Set.subset_univ _) ≫ e₂.hom) ≫ e₂.inv := by
          rw [Category.assoc, e₂.hom_inv_id, Category.comp_id]
      _ = (e₁.hom ≫ φ₁₂ ≫ φ₂₃) ≫ e₂.inv := by rw [hcomm]
      _ = e₁.hom ≫ φ₁₂ ≫ φ₂₃ ≫ e₂.inv := by simp only [Category.assoc]
  rw [hfac, SSetPair.homologyMap_comp, SSetPair.homologyMap_comp, SSetPair.homologyMap_comp]
  have : IsIso (SSetPair.homologyMap e₁.hom ZAb₀ n) :=
    inferInstanceAs (IsIso (((SSetPair.homologyFunctor ZAb₀ n).mapIso e₁).hom))
  have : IsIso (SSetPair.homologyMap e₂.inv ZAb₀ n) :=
    inferInstanceAs (IsIso (((SSetPair.homologyFunctor ZAb₀ n).mapIso e₂.symm).hom))
  infer_instance

/-- **THEOREM (GENUINE SINGULAR EXCISION — GENERAL SUBSPACE PAIR VERSION)**:
For ANY `Z ⊆ A ⊆ B` such that `closure {b : B | b.1 ∈ Z} ⊆ interior {b : B | b.1 ∈ A}`
in the subspace topology on `B`, `(B \ Z, A \ Z) ↪ (B, A)` induces an **ISOMORPHISM** in singular homology! -/
theorem singularHomology_excision_subspace_isIso {X : Type} [TopologicalSpace X]
    {Z A B : Set X} (hZA : Z ⊆ A) (hAB : A ⊆ B)
    (hclos : closure ((Subtype.val : B → X) ⁻¹' Z) ⊆ interior ((Subtype.val : B → X) ⁻¹' A))
    (n : ℕ) :
    IsIso (SSetPair.homologyMap
      (topSSetPairHom
        (A := A \ Z) (B := B \ Z) (C := A) (D := B)
        (Set.sdiff_subset_sdiff_left hAB) hAB Set.sdiff_subset Set.sdiff_subset) ZAb₀ n) := by
  let Z' : Set B := Subtype.val ⁻¹' Z
  let A' : Set B := Subtype.val ⁻¹' A
  have hZA' : Z' ⊆ A' := fun _ hx => hZA hx
  have hisoB := singularHomology_excision_isIso hZA' hclos n
  -- Homeomorphisms `A \ Z ≃ₜ A' \ Z'`, `B \ Z ≃ₜ univ \ Z'`, `A ≃ₜ A'`, `B ≃ₜ (univ : Set B)`!
  let hAZ : TopCat.of (A \ Z : Set X) ≅ TopCat.of (A' \ Z' : Set B) :=
    TopCat.isoOfHomeo
      { toFun := fun x => ⟨⟨x.1, hAB x.2.1⟩, x.2.1, x.2.2⟩
        invFun := fun y => ⟨y.1.1, y.2.1, y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  let hBZ : TopCat.of (B \ Z : Set X) ≅ TopCat.of ((Set.univ : Set B) \ Z' : Set B) :=
    TopCat.isoOfHomeo
      { toFun := fun x => ⟨⟨x.1, x.2.1⟩, trivial, x.2.2⟩
        invFun := fun y => ⟨y.1.1, y.1.2, y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  let hA : TopCat.of A ≅ TopCat.of A' :=
    TopCat.isoOfHomeo
      { toFun := fun x => ⟨⟨x.1, hAB x.2⟩, x.2⟩
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  let hB : TopCat.of B ≅ TopCat.of (Set.univ : Set B) :=
    TopCat.isoOfHomeo
      { toFun := fun x => ⟨x, trivial⟩
        invFun := fun y => y.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  let P₁ := topSSetPair (Set.sdiff_subset_sdiff_left (t := Z) hAB)
  let P₂ := topSSetPair hAB
  let Q₁ := topSSetPair (Set.sdiff_subset_sdiff_left (t := Z') (Set.subset_univ A'))
  let Q₂ := topSSetPair (Set.subset_univ A')
  let e₁ : P₁ ≅ Q₁ :=
    { hom := SSetPair.homMk (TopCat.toSSet.map hAZ.hom) (TopCat.toSSet.map hBZ.hom) (by
        change TopCat.toSSet.map hAZ.hom ≫ TopCat.toSSet.map _ =
          TopCat.toSSet.map _ ≫ TopCat.toSSet.map hBZ.hom
        rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp]; congr 1)
      inv := SSetPair.homMk (TopCat.toSSet.map hAZ.inv) (TopCat.toSSet.map hBZ.inv) (by
        change TopCat.toSSet.map hAZ.inv ≫ TopCat.toSSet.map _ =
          TopCat.toSSet.map _ ≫ TopCat.toSSet.map hBZ.inv
        rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp]; congr 1)
      hom_inv_id := by
        ext m σ
        · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) (TopCat.toSSet.mapIso hAZ).hom_inv_id)
        · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) (TopCat.toSSet.mapIso hBZ).hom_inv_id)
      inv_hom_id := by
        ext m σ
        · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) (TopCat.toSSet.mapIso hAZ).inv_hom_id)
        · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) (TopCat.toSSet.mapIso hBZ).inv_hom_id) }
  let e₂ : P₂ ≅ Q₂ :=
    { hom := SSetPair.homMk (TopCat.toSSet.map hA.hom) (TopCat.toSSet.map hB.hom) (by
        change TopCat.toSSet.map hA.hom ≫ TopCat.toSSet.map _ =
          TopCat.toSSet.map _ ≫ TopCat.toSSet.map hB.hom
        rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp]; congr 1)
      inv := SSetPair.homMk (TopCat.toSSet.map hA.inv) (TopCat.toSSet.map hB.inv) (by
        change TopCat.toSSet.map hA.inv ≫ TopCat.toSSet.map _ =
          TopCat.toSSet.map _ ≫ TopCat.toSSet.map hB.inv
        rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp]; congr 1)
      hom_inv_id := by
        ext m σ
        · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) (TopCat.toSSet.mapIso hA).hom_inv_id)
        · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) (TopCat.toSSet.mapIso hB).hom_inv_id)
      inv_hom_id := by
        ext m σ
        · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) (TopCat.toSSet.mapIso hA).inv_hom_id)
        · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) (TopCat.toSSet.mapIso hB).inv_hom_id) }
  have hcomm :
      topSSetPairHom
        (A := A \ Z) (B := B \ Z) (C := A) (D := B)
        (Set.sdiff_subset_sdiff_left hAB) hAB Set.sdiff_subset Set.sdiff_subset ≫ e₂.hom =
      e₁.hom ≫ topSSetPairHom
        (A := A' \ Z') (B := Set.univ \ Z') (C := A') (D := Set.univ)
        (Set.sdiff_subset_sdiff_left (Set.subset_univ A')) (Set.subset_univ A')
        Set.sdiff_subset (Set.subset_univ _) := by
    ext m σ
    · change (TopCat.toSSet.map (topSubIncl Set.sdiff_subset ≫ hA.hom)).app m σ =
        (TopCat.toSSet.map (hAZ.hom ≫ topSubIncl Set.sdiff_subset)).app m σ
      congr 2
    · change (TopCat.toSSet.map (topSubIncl Set.sdiff_subset ≫ hB.hom)).app m σ =
        (TopCat.toSSet.map (hBZ.hom ≫ topSubIncl (Set.subset_univ _))).app m σ
      congr 2
  have hfac :
      topSSetPairHom
        (A := A \ Z) (B := B \ Z) (C := A) (D := B)
        (Set.sdiff_subset_sdiff_left hAB) hAB Set.sdiff_subset Set.sdiff_subset =
      e₁.hom ≫ topSSetPairHom
        (A := A' \ Z') (B := Set.univ \ Z') (C := A') (D := Set.univ)
        (Set.sdiff_subset_sdiff_left (Set.subset_univ A')) (Set.subset_univ A')
        Set.sdiff_subset (Set.subset_univ _) ≫ e₂.inv := by
    rw [← Category.assoc, ← hcomm, Category.assoc, e₂.hom_inv_id, Category.comp_id]
  rw [hfac, SSetPair.homologyMap_comp, SSetPair.homologyMap_comp]
  have : IsIso (SSetPair.homologyMap e₁.hom ZAb₀ n) :=
    inferInstanceAs (IsIso (((SSetPair.homologyFunctor ZAb₀ n).mapIso e₁).hom))
  have : IsIso (SSetPair.homologyMap e₂.inv ZAb₀ n) :=
    inferInstanceAs (IsIso (((SSetPair.homologyFunctor ZAb₀ n).mapIso e₂.symm).hom))
  infer_instance

/-! ### Mayer–Vietoris Short Exact Sequence of Chain Complexes -/

/-- **Mayer–Vietoris Short Complex** for any two subcomplexes `S₁ S₂ : Y.Subcomplex`:
`0 → C_*(S₁ ⊓ S₂) → C_*(S₁) ⊞ C_*(S₂) → C_*(S₁ ⊔ S₂) → 0`
with `f = (i₁, -i₂)` and `g = j₁ + j₂`! -/
def mayerVietorisShortComplex {Y : SSet.{0}} (S₁ S₂ : Y.Subcomplex) :
    ShortComplex (ChainComplex AddCommGrpCat.{0} ℕ) :=
  ShortComplex.mk
    (biprod.lift
      (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_left : S₁ ⊓ S₂ ≤ S₁)) ZAb₀)
      (- SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_right : S₁ ⊓ S₂ ≤ S₂)) ZAb₀))
    (biprod.desc
      (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_left : S₁ ≤ S₁ ⊔ S₂)) ZAb₀)
      (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_right : S₂ ≤ S₁ ⊔ S₂)) ZAb₀))
    (by
      rw [biprod.lift_desc, Preadditive.neg_comp]
      have hcomm :
          SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_left : S₁ ⊓ S₂ ≤ S₁)) ZAb₀ ≫
            SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_left : S₁ ≤ S₁ ⊔ S₂)) ZAb₀ =
          SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_right : S₁ ⊓ S₂ ≤ S₂)) ZAb₀ ≫
            SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_right : S₂ ≤ S₁ ⊔ S₂)) ZAb₀ := by
        rw [← ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map_comp,
          ← ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map_comp]
        rfl
      rw [hcomm, add_neg_cancel])

/-- Degree-`n` explicit splitting of `mayerVietorisShortComplex S₁ S₂`! -/
def mayerVietorisDegreeSplitting {Y : SSet.{0}} (S₁ S₂ : Y.Subcomplex) (n : ℕ) :
    ((mayerVietorisShortComplex S₁ S₂).map (HomologicalComplex.eval AddCommGrpCat.{0} _ n)).Splitting := by
  let S := mayerVietorisShortComplex S₁ S₂
  let S_inf : Y.Subcomplex := S₁ ⊓ S₂
  let S_sup : Y.Subcomplex := S₁ ⊔ S₂
  let K₁ := (S₁ : SSet.{0}).chainComplex ZAb₀
  let K₂ := (S₂ : SSet.{0}).chainComplex ZAb₀
  let inlN : K₁.X n ⟶ S.X₂.X n := (biprod.inl : K₁ ⟶ K₁ ⊞ K₂).f n
  let inrN : K₂.X n ⟶ S.X₂.X n := (biprod.inr : K₂ ⟶ K₁ ⊞ K₂).f n
  let fstN : S.X₂.X n ⟶ K₁.X n := (biprod.fst : K₁ ⊞ K₂ ⟶ K₁).f n
  let sndN : S.X₂.X n ⟶ K₂.X n := (biprod.snd : K₁ ⊞ K₂ ⟶ K₂).f n
  have hinl_fst : inlN ≫ fstN = 𝟙 (K₁.X n) := congrArg (fun m => m.f n) (biprod.inl_fst (X := K₁) (Y := K₂))
  have hinl_snd : inlN ≫ sndN = 0 := congrArg (fun m => m.f n) (biprod.inl_snd (X := K₁) (Y := K₂))
  have hinr_fst : inrN ≫ fstN = 0 := congrArg (fun m => m.f n) (biprod.inr_fst (X := K₁) (Y := K₂))
  have hinr_snd : inrN ≫ sndN = 𝟙 (K₂.X n) := congrArg (fun m => m.f n) (biprod.inr_snd (X := K₁) (Y := K₂))
  have htot : fstN ≫ inlN + sndN ≫ inrN = 𝟙 (S.X₂.X n) :=
    congrArg (fun m => m.f n) (biprod.total (X := K₁) (Y := K₂))
  have hf_fst : S.f.f n ≫ fstN =
      (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_left : S₁ ⊓ S₂ ≤ S₁)) ZAb₀).f n :=
    congrArg (fun m : S.X₁ ⟶ K₁ => m.f n)
      (biprod.lift_fst
        (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_left : S₁ ⊓ S₂ ≤ S₁)) ZAb₀)
        (- SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_right : S₁ ⊓ S₂ ≤ S₂)) ZAb₀))
  have hf_snd : S.f.f n ≫ sndN =
      - (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_right : S₁ ⊓ S₂ ≤ S₂)) ZAb₀).f n :=
    congrArg (fun m : S.X₁ ⟶ K₂ => m.f n)
      (biprod.lift_snd
        (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_left : S₁ ⊓ S₂ ≤ S₁)) ZAb₀)
        (- SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_right : S₁ ⊓ S₂ ≤ S₂)) ZAb₀))
  have hinl_g : inlN ≫ S.g.f n =
      (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_left : S₁ ≤ S₁ ⊔ S₂)) ZAb₀).f n :=
    congrArg (fun m : K₁ ⟶ S.X₃ => m.f n)
      (biprod.inl_desc
        (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_left : S₁ ≤ S₁ ⊔ S₂)) ZAb₀)
        (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_right : S₂ ≤ S₁ ⊔ S₂)) ZAb₀))
  have hinr_g : inrN ≫ S.g.f n =
      (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_right : S₂ ≤ S₁ ⊔ S₂)) ZAb₀).f n :=
    congrArg (fun m : K₂ ⟶ S.X₃ => m.f n)
      (biprod.inr_desc
        (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_left : S₁ ≤ S₁ ⊔ S₂)) ZAb₀)
        (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_right : S₂ ≤ S₁ ⊔ S₂)) ZAb₀))
  let r₂ : K₂.X n ⟶ S.X₁.X n :=
    Sigma.desc fun σ =>
      if h₁ : σ.1 ∈ S₁.obj (op (SimplexCategory.mk n)) then
        - ((S_inf : SSet.{0}).ιChainComplex ⟨σ.1, ⟨h₁, σ.2⟩⟩)
      else 0
  let r : S.X₂.X n ⟶ S.X₁.X n := sndN ≫ r₂
  let s : S.X₃.X n ⟶ S.X₂.X n :=
    Sigma.desc fun σ =>
      if h₁ : σ.1 ∈ S₁.obj (op (SimplexCategory.mk n)) then
        ((S₁ : SSet.{0}).ιChainComplex ⟨σ.1, h₁⟩) ≫ inlN
      else
        ((S₂ : SSet.{0}).ιChainComplex ⟨σ.1, Or.resolve_left σ.2 h₁⟩) ≫ inrN
  refine
    { r := r
      s := s
      f_r := ?_
      s_g := ?_
      id := ?_ }
  · apply SSet.chainComplex_hom_ext
    intro σ
    have hf_snd' : ((S_inf : SSet.{0}).ιChainComplex σ ≫ (S.f.f n ≫ sndN)) =
        - (S₂ : SSet.{0}).ιChainComplex ⟨σ.1, σ.2.2⟩ := by
      exact (congrArg ((S_inf : SSet.{0}).ιChainComplex σ ≫ ·) hf_snd).trans
        ((Preadditive.comp_neg _ _).trans
          (congrArg (- ·) (SSet.ι_chainComplexMap_f (X := (S_inf : SSet.{0})) (Y := (S₂ : SSet.{0}))
            (f := SSet.Subcomplex.homOfLE (inf_le_right : S₁ ⊓ S₂ ≤ S₂)) (R := ZAb₀) σ)))
    change ((S_inf : SSet.{0}).ιChainComplex σ ≫ (S.f.f n ≫ sndN)) ≫ r₂ =
      (S_inf : SSet.{0}).ιChainComplex σ ≫ 𝟙 _
    rw [Category.comp_id, hf_snd', Preadditive.neg_comp]
    change - (Sigma.ι (fun _ : (S₂ : SSet.{0}).obj (op (SimplexCategory.mk n)) => ZAb₀) _ ≫
      Sigma.desc _) = _
    rw [Sigma.ι_comp_desc]
    simp only [σ.2.1, ↓reduceDIte]
    exact (neg_neg _).trans rfl
  · apply SSet.chainComplex_hom_ext
    intro σ
    change ((S_sup : SSet.{0}).ιChainComplex σ ≫ s) ≫ S.g.f n =
      (S_sup : SSet.{0}).ιChainComplex σ ≫ 𝟙 _
    rw [Category.comp_id]
    have hs : (S_sup : SSet.{0}).ιChainComplex σ ≫ s =
        if h₁ : σ.1 ∈ S₁.obj (op (SimplexCategory.mk n)) then
          ((S₁ : SSet.{0}).ιChainComplex ⟨σ.1, h₁⟩) ≫ inlN
        else
          ((S₂ : SSet.{0}).ιChainComplex ⟨σ.1, Or.resolve_left σ.2 h₁⟩) ≫ inrN := by
      change Sigma.ι (fun _ : (S_sup : SSet.{0}).obj (op (SimplexCategory.mk n)) => ZAb₀) σ ≫
        Sigma.desc _ = _
      exact Sigma.ι_comp_desc _ _
    rw [hs]
    by_cases h₁ : σ.1 ∈ S₁.obj (op (SimplexCategory.mk n))
    · simp only [h₁, ↓reduceDIte, Category.assoc, hinl_g]
      exact SSet.ι_chainComplexMap_f (X := (S₁ : SSet.{0})) (Y := (S_sup : SSet.{0}))
        (f := SSet.Subcomplex.homOfLE (le_sup_left : S₁ ≤ S₁ ⊔ S₂)) (R := ZAb₀) ⟨σ.1, h₁⟩
    · simp only [h₁, ↓reduceDIte, Category.assoc, hinr_g]
      exact SSet.ι_chainComplexMap_f (X := (S₂ : SSet.{0})) (Y := (S_sup : SSet.{0}))
        (f := SSet.Subcomplex.homOfLE (le_sup_right : S₂ ≤ S₁ ⊔ S₂)) (R := ZAb₀)
        ⟨σ.1, Or.resolve_left σ.2 h₁⟩
  · let M : S.X₂.X n ⟶ S.X₂.X n := r ≫ S.f.f n + S.g.f n ≫ s
    have hM_inl : inlN ≫ M = inlN := by
      change inlN ≫ (sndN ≫ r₂ ≫ S.f.f n + S.g.f n ≫ s) = inlN
      rw [Preadditive.comp_add, ← Category.assoc inlN sndN, hinl_snd, Limits.zero_comp, zero_add]
      apply SSet.chainComplex_hom_ext
      intro σ
      have h1 : (S₁ : SSet.{0}).ιChainComplex σ ≫ (inlN ≫ S.g.f n) =
          (S_sup : SSet.{0}).ιChainComplex ⟨σ.1, Or.inl σ.2⟩ := by
        rw [hinl_g]
        exact SSet.ι_chainComplexMap_f (X := (S₁ : SSet.{0})) (Y := (S_sup : SSet.{0}))
          (f := SSet.Subcomplex.homOfLE (le_sup_left : S₁ ≤ S₁ ⊔ S₂)) (R := ZAb₀) σ
      change ((S₁ : SSet.{0}).ιChainComplex σ ≫ (inlN ≫ S.g.f n)) ≫ s =
        (S₁ : SSet.{0}).ιChainComplex σ ≫ inlN
      rw [h1]
      change Sigma.ι (fun _ : (S_sup : SSet.{0}).obj (op (SimplexCategory.mk n)) => ZAb₀) _ ≫
        Sigma.desc _ = _
      rw [Sigma.ι_comp_desc]
      simp only [σ.2, ↓reduceDIte]
      rfl
    have hM_inr : inrN ≫ M = inrN := by
      change inrN ≫ (sndN ≫ r₂ ≫ S.f.f n + S.g.f n ≫ s) = inrN
      rw [Preadditive.comp_add, ← Category.assoc inrN sndN, hinr_snd, Category.id_comp]
      apply SSet.chainComplex_hom_ext
      intro σ
      have h2 : (S₂ : SSet.{0}).ιChainComplex σ ≫ (inrN ≫ S.g.f n) =
          (S_sup : SSet.{0}).ιChainComplex ⟨σ.1, Or.inr σ.2⟩ := by
        rw [hinr_g]
        exact SSet.ι_chainComplexMap_f (X := (S₂ : SSet.{0})) (Y := (S_sup : SSet.{0}))
          (f := SSet.Subcomplex.homOfLE (le_sup_right : S₂ ≤ S₁ ⊔ S₂)) (R := ZAb₀) σ
      change ((S₂ : SSet.{0}).ιChainComplex σ ≫ r₂) ≫ S.f.f n +
          ((S₂ : SSet.{0}).ιChainComplex σ ≫ (inrN ≫ S.g.f n)) ≫ s =
        (S₂ : SSet.{0}).ιChainComplex σ ≫ inrN
      rw [h2]
      have hr2 : (S₂ : SSet.{0}).ιChainComplex σ ≫ r₂ =
          if h₁ : σ.1 ∈ S₁.obj (op (SimplexCategory.mk n)) then
            - ((S_inf : SSet.{0}).ιChainComplex ⟨σ.1, ⟨h₁, σ.2⟩⟩)
          else 0 := by
        change Sigma.ι (fun _ : (S₂ : SSet.{0}).obj (op (SimplexCategory.mk n)) => ZAb₀) σ ≫
          Sigma.desc _ = _
        exact Sigma.ι_comp_desc _ _
      have hs2 : (S_sup : SSet.{0}).ιChainComplex ⟨σ.1, Or.inr σ.2⟩ ≫ s =
          if h₁ : σ.1 ∈ S₁.obj (op (SimplexCategory.mk n)) then
            ((S₁ : SSet.{0}).ιChainComplex ⟨σ.1, h₁⟩) ≫ inlN
          else
            ((S₂ : SSet.{0}).ιChainComplex ⟨σ.1, σ.2⟩) ≫ inrN := by
        change Sigma.ι (fun _ : (S_sup : SSet.{0}).obj (op (SimplexCategory.mk n)) => ZAb₀) _ ≫
          Sigma.desc _ = _
        exact Sigma.ι_comp_desc _ _
      have hsub_add : ((S₂ : SSet.{0}).ιChainComplex σ ≫ r₂) ≫ S.f.f n +
          (S_sup : SSet.{0}).ιChainComplex ⟨σ.1, Or.inr σ.2⟩ ≫ s =
          (if h₁ : σ.1 ∈ S₁.obj (op (SimplexCategory.mk n)) then
            - ((S_inf : SSet.{0}).ιChainComplex ⟨σ.1, ⟨h₁, σ.2⟩⟩)
          else 0) ≫ S.f.f n +
          (if h₁ : σ.1 ∈ S₁.obj (op (SimplexCategory.mk n)) then
            ((S₁ : SSet.{0}).ιChainComplex ⟨σ.1, h₁⟩) ≫ inlN
          else
            ((S₂ : SSet.{0}).ιChainComplex ⟨σ.1, σ.2⟩) ≫ inrN) :=
        congrArg₂ (· + ·) (congrArg (· ≫ S.f.f n) hr2) hs2
      refine hsub_add.trans ?_
      by_cases h₁ : σ.1 ∈ S₁.obj (op (SimplexCategory.mk n))
      · simp only [h₁, ↓reduceDIte]
        let L : ZAb₀ ⟶ S.X₂.X n :=
          (- ((S_inf : SSet.{0}).ιChainComplex ⟨σ.1, ⟨h₁, σ.2⟩⟩)) ≫ S.f.f n +
            (S₁ : SSet.{0}).ιChainComplex ⟨σ.1, h₁⟩ ≫ inlN
        let R : ZAb₀ ⟶ S.X₂.X n := (S₂ : SSet.{0}).ιChainComplex σ ≫ inrN
        change L = R
        have hEq_fst : L ≫ fstN = R ≫ fstN := by
          have h1 : ((- ((S_inf : SSet.{0}).ιChainComplex ⟨σ.1, ⟨h₁, σ.2⟩⟩)) ≫ S.f.f n) ≫ fstN =
              - ((S₁ : SSet.{0}).ιChainComplex ⟨σ.1, h₁⟩) := by
            refine (Category.assoc _ (S.f.f n) fstN).trans ?_
            refine (Preadditive.neg_comp _ _).trans ?_
            exact congrArg (- ·)
              ((congrArg ((S_inf : SSet.{0}).ιChainComplex ⟨σ.1, ⟨h₁, σ.2⟩⟩ ≫ ·) hf_fst).trans
                (SSet.ι_chainComplexMap_f (X := (S_inf : SSet.{0})) (Y := (S₁ : SSet.{0}))
                  (f := SSet.Subcomplex.homOfLE (inf_le_left : S₁ ⊓ S₂ ≤ S₁)) (R := ZAb₀)
                  ⟨σ.1, ⟨h₁, σ.2⟩⟩))
          dsimp only [L, R]
          rw [Preadditive.add_comp, h1, Category.assoc, hinl_fst, Category.comp_id,
            Category.assoc, hinr_fst, Limits.comp_zero, neg_add_cancel]
        have hEq_snd : L ≫ sndN = R ≫ sndN := by
          have h2 : ((- ((S_inf : SSet.{0}).ιChainComplex ⟨σ.1, ⟨h₁, σ.2⟩⟩)) ≫ S.f.f n) ≫ sndN =
              (S₂ : SSet.{0}).ιChainComplex σ := by
            refine (Category.assoc _ (S.f.f n) sndN).trans ?_
            refine (Preadditive.neg_comp _ _).trans ?_
            have hf' : (S_inf : SSet.{0}).ιChainComplex ⟨σ.1, ⟨h₁, σ.2⟩⟩ ≫ S.f.f n ≫ sndN =
                - ((S₂ : SSet.{0}).ιChainComplex σ) :=
              (congrArg ((S_inf : SSet.{0}).ιChainComplex ⟨σ.1, ⟨h₁, σ.2⟩⟩ ≫ ·) hf_snd).trans
                ((Preadditive.comp_neg _ _).trans
                  (congrArg (- ·)
                    (SSet.ι_chainComplexMap_f (X := (S_inf : SSet.{0})) (Y := (S₂ : SSet.{0}))
                      (f := SSet.Subcomplex.homOfLE (inf_le_right : S₁ ⊓ S₂ ≤ S₂)) (R := ZAb₀)
                      ⟨σ.1, ⟨h₁, σ.2⟩⟩)))
            exact (congrArg (- ·) hf').trans (neg_neg _)
          dsimp only [L, R]
          rw [Preadditive.add_comp, h2, Category.assoc, hinl_snd, Limits.comp_zero,
            add_zero, Category.assoc, hinr_snd, Category.comp_id]
        calc L = L ≫ 𝟙 _ := (Category.comp_id L).symm
          _ = L ≫ (fstN ≫ inlN + sndN ≫ inrN) := by rw [htot]
          _ = (L ≫ fstN) ≫ inlN + (L ≫ sndN) ≫ inrN := by
              rw [Preadditive.comp_add, Category.assoc L fstN inlN, Category.assoc L sndN inrN]
          _ = (R ≫ fstN) ≫ inlN + (R ≫ sndN) ≫ inrN := by rw [hEq_fst, hEq_snd]
          _ = R ≫ (fstN ≫ inlN + sndN ≫ inrN) := by
              rw [Preadditive.comp_add, Category.assoc R fstN inlN, Category.assoc R sndN inrN]
          _ = R := by rw [htot, Category.comp_id]
      · simp only [h₁, ↓reduceDIte]
        exact (congrArg (· + _) (Limits.zero_comp (f := S.f.f n))).trans (zero_add _)
    change M = 𝟙 (S.X₂.X n)
    calc M = 𝟙 _ ≫ M := (Category.id_comp M).symm
      _ = (fstN ≫ inlN + sndN ≫ inrN) ≫ M := by rw [htot]
      _ = fstN ≫ (inlN ≫ M) + sndN ≫ (inrN ≫ M) := by
          rw [Preadditive.add_comp, Category.assoc, Category.assoc]
      _ = fstN ≫ inlN + sndN ≫ inrN := by rw [hM_inl, hM_inr]
      _ = 𝟙 _ := htot

/-- **Mayer–Vietoris Short Exactness Theorem**:
For ANY two subcomplexes `S₁ S₂ : Y.Subcomplex`, `mayerVietorisShortComplex S₁ S₂` is
**SHORT EXACT** in `ChainComplex AddCommGrpCat.{0} ℕ`! -/
theorem mayerVietorisShortComplex_shortExact {Y : SSet.{0}} (S₁ S₂ : Y.Subcomplex) :
    (mayerVietorisShortComplex S₁ S₂).ShortExact := by
  let S := mayerVietorisShortComplex S₁ S₂
  let sp := fun n => mayerVietorisDegreeSplitting S₁ S₂ n
  have hmono_f : ∀ n, Mono (S.f.f n) := fun n => (sp n).mono_f
  have hepi_g : ∀ n, Epi (S.g.f n) := fun n => (sp n).epi_g
  have : Mono S.f := HomologicalComplex.mono_of_mono_f _ hmono_f
  have : Epi S.g := HomologicalComplex.epi_of_epi_f _ hepi_g
  let rN : ∀ n, S.X₂.X n ⟶ S.X₁.X n := fun n => (sp n).r
  let sN : ∀ n, S.X₃.X n ⟶ S.X₂.X n := fun n => (sp n).s
  have hgs : ∀ n, S.g.f n ≫ sN n = 𝟙 (S.X₂.X n) - rN n ≫ S.f.f n := fun n => (sp n).g_s
  have hcok : IsColimit (CokernelCofork.ofπ S.g S.zero) := by
    refine CokernelCofork.IsColimit.ofπ S.g S.zero
      (fun {T} h hh =>
        { f := fun n => sN n ≫ h.f n
          comm' := fun i j _ => by
            rw [← cancel_epi (S.g.f i)]
            have hhi : S.f.f i ≫ h.f i = 0 := congrArg (fun m => m.f i) hh
            have hhj : S.f.f j ≫ h.f j = 0 := congrArg (fun m => m.f j) hh
            have hgs_i : S.g.f i ≫ sN i ≫ h.f i = h.f i := by
              rw [← Category.assoc, hgs i, Preadditive.sub_comp, Category.id_comp,
                Category.assoc, hhi, Limits.comp_zero, sub_zero]
            have hgs_j : S.g.f j ≫ sN j ≫ h.f j = h.f j := by
              rw [← Category.assoc, hgs j, Preadditive.sub_comp, Category.id_comp,
                Category.assoc, hhj, Limits.comp_zero, sub_zero]
            calc S.g.f i ≫ (sN i ≫ h.f i) ≫ T.d i j
                = (S.g.f i ≫ sN i ≫ h.f i) ≫ T.d i j := by simp only [Category.assoc]
              _ = h.f i ≫ T.d i j := by rw [hgs_i]
              _ = S.X₂.d i j ≫ h.f j := (h.comm i j)
              _ = S.X₂.d i j ≫ S.g.f j ≫ sN j ≫ h.f j := by rw [hgs_j]
              _ = S.g.f i ≫ S.X₃.d i j ≫ sN j ≫ h.f j := by
                  rw [← Category.assoc, ← S.g.comm i j, Category.assoc] })
      (fun {T} h hh => by
        apply HomologicalComplex.hom_ext
        intro n
        have hhn : S.f.f n ≫ h.f n = 0 := congrArg (fun m => m.f n) hh
        change S.g.f n ≫ sN n ≫ h.f n = h.f n
        rw [← Category.assoc, hgs n, Preadditive.sub_comp, Category.id_comp,
          Category.assoc, hhn, Limits.comp_zero, sub_zero])
      (fun {T} h _ m hm => by
        rw [← cancel_epi S.g, hm]
        apply HomologicalComplex.hom_ext
        intro n
        have hhn : S.f.f n ≫ h.f n = 0 := by
          have hz : (S.f ≫ S.g ≫ m).f n = 0 := by rw [← Category.assoc, S.zero, Limits.zero_comp]; rfl
          rw [hm] at hz; exact hz
        symm
        change S.g.f n ≫ sN n ≫ h.f n = h.f n
        rw [← Category.assoc, hgs n, Preadditive.sub_comp, Category.id_comp,
          Category.assoc, hhn, Limits.comp_zero, sub_zero])
  exact
    { mono_f := inferInstance
      epi_g := inferInstance
      exact := ShortComplex.exact_of_g_is_cokernel _ hcok }

end ExcisionAndMayerVietoris

end Poincare4DModern.DiffTop
