import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.DiffTop.SingularSubdivisionExcision
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.FDeriv.Basic

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Sphere Homology, Disk-Pair Homology, Topological Mayer–Vietoris, Disjoint Clopen
# Splitting, Handle-Attachment Excision & Smooth Regular-Value Degree Formula

Built directly on Mathlib 4.35.0's genuine singular homology (`SingularHomology`, `SSetPair.homology`)
and `Poincare4DModern.DiffTop.SingularSubdivisionExcision` (barycentric subdivision, excision, and
Mayer–Vietoris short exactness), with ZERO `sorry` and ONLY standard axioms:

1. **Part 1 — Homotopy Invariance, Contractible Spaces & Relative Pair LES**:
   - `singH_isZero_of_contractible`: `H_n(X; ℤ) = 0` for `ContractibleSpace X` and `n ≠ 0`.
   - `singH_zero_iso_Z_of_pathConnected`: `H_0(X; ℤ) ≅ ℤ` for `PathConnectedSpace X`, naturally.
   - `relH_iso_of_pairMap_isIso`: 5-lemma for relative singular homology of pairs (homotopy invariance
     for maps of pairs!).
   - `relH_δ_iso_of_contractible`: `H_{m+1}(B, A; ℤ) ≅ H_m(A; ℤ)` when `B` is contractible and `m ≥ 1`.
   - `relH_one_iso_Z_of_twoComponents_contractible`: `H_1(B, A; ℤ) ≅ ℤ` when `B` is contractible and
     `A` has 2 path components (`A ≃ₕ Bool`).
2. **Part 2 — Topological Mayer–Vietoris LES & Finite Disjoint Clopen Splitting**:
   - `mayerVietoris_iso_of_contractible_ge_one`: for `interior A ∪ interior B = univ` with `A, B`
     contractible, `H_{m+1}(X; ℤ) ≅ H_m(A ∩ B; ℤ)` for `m ≥ 1`, `H_1(X; ℤ) = 0` when `A ∩ B` is
     path-connected, and `H_1(X; ℤ) ≅ ℤ` when `A ∩ B ≃ₕ Bool`.
   - `relH_disjointClopen_addEquiv`: for any finite clopen partition `{U_i}_{i : ι}` of `B`,
     `H_n(B, A; ℤ) ≃+ (∀ i : ι, H_n(U_i, A ∩ U_i; ℤ))` canonically and functorially!
3. **Part 3 — Sphere & Disk-Pair Homology (`∀ k : ℕ`)**:
   - `sphereHomology_iso_Z`, `sphereHomology_isZero_of_ne`: full homology of `S^k` for every `k : ℕ`.
   - `diskPairHomology_iso_Z`, `diskPairHomology_isZero_of_ne`: `H_j(D^k, S^{k-1}; ℤ) ≅ ℤ` for
     `j = k` and `0` for `j ≠ k`, for every `k : ℕ`.
4. **Part 4 — Abstract Milnor Thm. 3.1/3.2 Handle-Attachment Excision & Degree Theory**:
   - `relH_handleAttachment_addEquiv` & `relH_handleAttachment_isZero_of_ne`: general Milnor handle
     attachment relative homology concentration & canonical identification with `ι →₀ ℤ`.
   - `sphereDegree`, `sphereDegree_id`, `sphereDegree_comp`, `sphereDegree_of_homotopy`,
     `sphereDegree_homeo_sq_eq_one`, `sphereDegree_coordRefl`, `sphereDegree_localExcision_sum`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.DiffTop

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open Set Topology Function Convexity

/-! ## Part 1 — Singular Homology Helpers, Contractible Spaces & Pair LES -/

section SingularHomologyCore

/-- Integral singular homology `H_n(X; ℤ)` of a topological space `X : Type`. -/
abbrev singH (X : Type) [TopologicalSpace X] (n : ℕ) : AddCommGrpCat.{0} :=
  ((singularHomologyFunctor AddCommGrpCat.{0} n).obj ZAb₀).obj (TopCat.of X)

/-- Induced morphism `H_n(f) : H_n(X; ℤ) ⟶ H_n(Y; ℤ)` for a continuous map `f : C(X, Y)`. -/
abbrev singHMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) : singH X n ⟶ singH Y n :=
  ((singularHomologyFunctor AddCommGrpCat.{0} n).obj ZAb₀).map (TopCat.ofHom f)

/-- Integral relative singular homology `H_n(B, A; ℤ)` of a subspace pair `A ⊆ B` in `X`. -/
abbrev relH {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B) (n : ℕ) :
    AddCommGrpCat.{0} :=
  (topSSetPair hAB).homology ZAb₀ n

/-- Morphism of `SSetPair`s induced by a continuous map of pairs `f : C(B, D)` carrying `A` into `C`. -/
def pairMapToSSetPairHom {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} {C D : Set Y} (hAB : A ⊆ B) (hCD : C ⊆ D)
    (f : C(B, D)) (hfA : ∀ a : A, (f ⟨a.1, hAB a.2⟩).1 ∈ C) :
    topSSetPair hAB ⟶ topSSetPair hCD :=
  let fA : C(A, C) :=
    ⟨fun a => ⟨(f ⟨a.1, hAB a.2⟩).1, hfA a⟩,
     Continuous.subtype_mk
       (continuous_subtype_val.comp (f.continuous.comp (continuous_inclusion hAB))) _⟩
  SSetPair.homMk (TopCat.toSSet.map (TopCat.ofHom fA)) (TopCat.toSSet.map (TopCat.ofHom f)) (by
    change TopCat.toSSet.map (TopCat.ofHom fA) ≫ TopCat.toSSet.map (topSubIncl hCD) =
      TopCat.toSSet.map (topSubIncl hAB) ≫ TopCat.toSSet.map (TopCat.ofHom f)
    rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp]
    congr 1)

/-- Induced morphism `H_n(f) : H_n(B, A; ℤ) ⟶ H_n(D, C; ℤ)` for a continuous map of pairs. -/
def relHMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} {C D : Set Y} (hAB : A ⊆ B) (hCD : C ⊆ D)
    (f : C(B, D)) (hfA : ∀ a : A, (f ⟨a.1, hAB a.2⟩).1 ∈ C) (n : ℕ) :
    relH hAB n ⟶ relH hCD n :=
  SSetPair.homologyMap (pairMapToSSetPairHom hAB hCD f hfA) ZAb₀ n

lemma singHMap_id {X : Type} [TopologicalSpace X] (n : ℕ) :
    singHMap (ContinuousMap.id X) n = 𝟙 (singH X n) := by
  exact ((singularHomologyFunctor AddCommGrpCat.{0} n).obj ZAb₀).map_id (TopCat.of X)

lemma singHMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) :
    singHMap (g.comp f) n = singHMap f n ≫ singHMap g n := by
  exact ((singularHomologyFunctor AddCommGrpCat.{0} n).obj ZAb₀).map_comp
    (TopCat.ofHom f) (TopCat.ofHom g)

/-- Convert a `ContinuousMap.Homotopy` into a `TopCat.Homotopy`. -/
def continuousMapHomotopyToTopCat {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : f.Homotopy g) :
    TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) where
  toFun := H.toContinuousMap
  map_zero_left := H.map_zero_left
  map_one_left := H.map_one_left

/-- Homotopy invariance of singular homology (`ContinuousMap.Homotopy` form). -/
lemma singHMap_eq_of_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : f.Homotopy g) (n : ℕ) :
    singHMap f n = singHMap g n :=
  TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (C := AddCommGrpCat.{0})
    (continuousMapHomotopyToTopCat H) ZAb₀ n

/-- A homotopy equivalence `X ≃ₕ Y` induces an isomorphism `H_n(X; ℤ) ≅ H_n(Y; ℤ)`. -/
def singHIsoOfHomotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    singH X n ≅ singH Y n where
  hom := singHMap e.toFun n
  inv := singHMap e.invFun n
  hom_inv_id := by
    rw [← singHMap_comp]
    exact (singHMap_eq_of_homotopy e.left_inv.some n).trans (singHMap_id n)
  inv_hom_id := by
    rw [← singHMap_comp]
    exact (singHMap_eq_of_homotopy e.right_inv.some n).trans (singHMap_id n)

/-- A homeomorphism `X ≃ₜ Y` induces an isomorphism `H_n(X; ℤ) ≅ H_n(Y; ℤ)`. -/
def singHIsoOfHomeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (n : ℕ) : singH X n ≅ singH Y n :=
  ((singularHomologyFunctor AddCommGrpCat.{0} n).obj ZAb₀).mapIso (TopCat.isoOfHomeo e)

/-- Every element of a zero object in `AddCommGrpCat.{0}` is `0`. -/
lemma eq_zero_of_isZero {A : AddCommGrpCat.{0}} (hZ : IsZero A) (x : A) : x = 0 := by
  have h := ConcreteCategory.congr_hom (hZ.eq_of_tgt (𝟙 A) 0) x
  simpa using h

/-- **Contractible spaces have vanishing singular homology in all positive degrees `n ≠ 0`!** -/
theorem singH_isZero_of_contractible {X : Type} [TopologicalSpace X]
    [ContractibleSpace X] {n : ℕ} (hn : n ≠ 0) :
    IsZero (singH X n) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  have hIso : singH X n ≅ singH PUnit.{1} n := singHIsoOfHomotopyEquiv e n
  have hZero : IsZero (singH PUnit.{1} n) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat.{0} n ZAb₀
      (TopCat.of PUnit.{1}) hn
  exact hZero.of_iso hIso

/-- Augmentation morphism `ε_X : H_0(X; ℤ) ⟶ ℤ`. -/
abbrev singH₀ε (X : Type) [TopologicalSpace X] : singH X 0 ⟶ ZAb₀ :=
  (TopCat.of X).singularHomology₀ε ZAb₀

/-- Naturality of the degree-0 augmentation morphism `H_0(f) ≫ ε_Y = ε_X`! -/
lemma singHMap_comp_ε {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    singHMap f 0 ≫ singH₀ε Y = singH₀ε X := by
  let S_X := TopCat.toSSet.obj (TopCat.of X)
  let S_Y := TopCat.toSSet.obj (TopCat.of Y)
  let sf : S_X ⟶ S_Y := TopCat.toSSet.map (TopCat.ofHom f)
  change SSet.homologyMap sf ZAb₀ 0 ≫ S_Y.homology₀ε ZAb₀ = S_X.homology₀ε ZAb₀
  let L0 : (S_X.chainComplex ZAb₀).X 0 ⟶ (S_X.chainComplex ZAb₀).cycles 0 :=
    (S_X.chainComplex ZAb₀).liftCycles (𝟙 _) 0 (by simp) (by simp)
  have hL0_epi : Epi L0 := by
    have hinv : (S_X.chainComplex ZAb₀).iCycles 0 ≫ L0 = 𝟙 _ := by
      rw [← cancel_mono ((S_X.chainComplex ZAb₀).iCycles 0), Category.assoc,
        HomologicalComplex.liftCycles_i, Category.comp_id, Category.id_comp]
    have : IsSplitEpi L0 := ⟨⟨(S_X.chainComplex ZAb₀).iCycles 0, hinv⟩⟩
    infer_instance
  have hπ : L0 ≫ (S_X.chainComplex ZAb₀).homologyπ 0 ≫ (SSet.homologyMap sf ZAb₀ 0 ≫ S_Y.homology₀ε ZAb₀) =
      L0 ≫ (S_X.chainComplex ZAb₀).homologyπ 0 ≫ S_X.homology₀ε ZAb₀ := by
    apply SSet.chainComplex_hom_ext
    intro x
    have hl : S_X.ιChainComplex x ≫ L0 =
        (S_X.chainComplex ZAb₀).liftCycles (S_X.ιChainComplex x) 0 (by simp) (by simp) := by
      rw [← cancel_mono ((S_X.chainComplex ZAb₀).iCycles 0), Category.assoc,
        HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i, Category.comp_id]
    have hL : (S_X.chainComplex ZAb₀).liftCycles (S_X.ιChainComplex x) 0 (by simp) (by simp) ≫
        (S_X.chainComplex ZAb₀).homologyπ 0 ≫ SSet.homologyMap sf ZAb₀ 0 ≫ S_Y.homology₀ε ZAb₀ =
        𝟙 ZAb₀ := by
      rw [← Category.assoc ((S_X.chainComplex ZAb₀).homologyπ 0),
        HomologicalComplex.homologyπ_naturality, ← Category.assoc, ← Category.assoc,
        HomologicalComplex.liftCycles_comp_cyclesMap]
      have hmap : S_X.ιChainComplex x ≫ (SSet.chainComplexMap sf ZAb₀).f 0 =
          S_Y.ιChainComplex (sf.app (op (SimplexCategory.mk 0)) x) :=
        SSet.ι_chainComplexMap_f (X := S_X) (Y := S_Y) (f := sf) (R := ZAb₀) x
      have hlift_eq : (S_Y.chainComplex ZAb₀).liftCycles
          (S_X.ιChainComplex x ≫ (SSet.chainComplexMap sf ZAb₀).f 0) 0 (by simp) (by simp) =
          (S_Y.chainComplex ZAb₀).liftCycles
            (S_Y.ιChainComplex (sf.app (op (SimplexCategory.mk 0)) x)) 0 (by simp) (by simp) := by
        rw [← cancel_mono ((S_Y.chainComplex ZAb₀).iCycles 0),
          HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i, hmap]
      rw [hlift_eq, Category.assoc]
      exact S_Y.liftCycles_ιChainComplex_homologyπ_homology₀ε ZAb₀
        (sf.app (op (SimplexCategory.mk 0)) x)
    have hR : (S_X.chainComplex ZAb₀).liftCycles (S_X.ιChainComplex x) 0 (by simp) (by simp) ≫
        (S_X.chainComplex ZAb₀).homologyπ 0 ≫ S_X.homology₀ε ZAb₀ = 𝟙 ZAb₀ :=
      S_X.liftCycles_ιChainComplex_homologyπ_homology₀ε ZAb₀ x
    calc S_X.ιChainComplex x ≫ L0 ≫ (S_X.chainComplex ZAb₀).homologyπ 0 ≫
          (SSet.homologyMap sf ZAb₀ 0 ≫ S_Y.homology₀ε ZAb₀)
        = (S_X.ιChainComplex x ≫ L0) ≫
          (S_X.chainComplex ZAb₀).homologyπ 0 ≫ SSet.homologyMap sf ZAb₀ 0 ≫ S_Y.homology₀ε ZAb₀ := by
            simp only [Category.assoc]
      _ = 𝟙 ZAb₀ := by rw [hl]; exact hL
      _ = (S_X.ιChainComplex x ≫ L0) ≫
          (S_X.chainComplex ZAb₀).homologyπ 0 ≫ S_X.homology₀ε ZAb₀ := by rw [hl]; exact hR.symm
      _ = S_X.ιChainComplex x ≫ L0 ≫ (S_X.chainComplex ZAb₀).homologyπ 0 ≫
          S_X.homology₀ε ZAb₀ := by simp only [Category.assoc]
  exact (cancel_epi ((S_X.chainComplex ZAb₀).homologyπ 0)).mp ((cancel_epi L0).mp hπ)

/-- For any path-connected space `X`, `ε_X : H_0(X; ℤ) ≅ ℤ` is an isomorphism! -/
def singH₀IsoZ {X : Type} [TopologicalSpace X] [PathConnectedSpace X] :
    singH X 0 ≅ ZAb₀ :=
  asIso (singH₀ε X)

/-- Any continuous map between path-connected spaces induces an isomorphism on `H_0(-; ℤ)`. -/
lemma isIso_singHMap_zero_of_pathConnected {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : C(X, Y)) :
    IsIso (singHMap f 0) := by
  have h : singHMap f 0 = singH₀ε X ≫ inv (singH₀ε Y) := by
    rw [← singHMap_comp_ε f, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [h]
  infer_instance

/-- Any continuous map from a nonempty space to a path-connected space induces an epimorphism on `H_0`. -/
lemma epi_singHMap_zero_of_nonempty_pathConnected {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty X] [PathConnectedSpace Y] (f : C(X, Y)) :
    Epi (singHMap f 0) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let c : C(Y, X) := ContinuousMap.const Y x₀
  have hcomp : singHMap c 0 ≫ singHMap f 0 = singHMap (f.comp c) 0 := (singHMap_comp c f 0).symm
  have hiso : IsIso (singHMap (f.comp c) 0) := isIso_singHMap_zero_of_pathConnected (f.comp c)
  have hepi : Epi (singHMap c 0 ≫ singHMap f 0) := by rw [hcomp]; infer_instance
  exact epi_of_epi (singHMap c 0) (singHMap f 0)

/-- Relative homology of `(B, ∅)` identifies with `H_n(B; ℤ)`. -/
def relHEmptyIso {X : Type} [TopologicalSpace X] (B : Set X) (n : ℕ) :
    singH B n ≅ relH (Set.empty_subset B) n := by
  let P := topSSetPair (Set.empty_subset B)
  have : P.left.HasDimensionLT 0 := by
    constructor
    intro k _
    ext σ
    simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
    have hpt := (TopCat.toSSetObjEquiv (TopCat.of (∅ : Set X)) (op (SimplexCategory.mk k)) σ)
      (StdSimplex.single (R := ℝ) (0 : Fin (k + 1)))
    exact False.elim hpt.2
  have hiso : IsIso (P.chainComplexπ ZAb₀) := SSetPair.isIso_chainComplexπ P ZAb₀
  exact (HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ) n).mapIso
    (@asIso _ _ _ _ (P.chainComplexπ ZAb₀) hiso)

/-- Relative homology of `(B, B)` vanishes in every degree. -/
lemma relH_refl_isZero {X : Type} [TopologicalSpace X] (B : Set X) (n : ℕ) :
    IsZero (relH (Set.Subset.rfl : B ⊆ B) n) := by
  have hiso : IsIso (topSSetPair (Set.Subset.rfl : B ⊆ B)).hom := by
    change IsIso (TopCat.toSSet.map (topSubIncl (Set.Subset.rfl : B ⊆ B)))
    have hid : topSubIncl (Set.Subset.rfl : B ⊆ B) = 𝟙 (TopCat.of B) := by ext x; rfl
    rw [hid, TopCat.toSSet.map_id]
    infer_instance
  have hZ : IsZero ((topSSetPair (Set.Subset.rfl : B ⊆ B)).chainComplex ZAb₀) :=
    SSetPair.isZero_chainComplex (topSSetPair (Set.Subset.rfl : B ⊆ B)) ZAb₀
  exact ((HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ) n).map_isZero hZ)

/-- **Five-Lemma for Relative Singular Homology of Pairs**:
If a continuous map of pairs `f : (B, A) → (D, C)` induces isomorphisms on `H_n(A) → H_n(C)` and
`H_n(B) → H_n(D)` in ALL degrees `n`, then `relHMap` is an isomorphism in ALL degrees `n`! -/
theorem isIso_relHMap_of_isIso_left_right {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} {C D : Set Y} (hAB : A ⊆ B) (hCD : C ⊆ D)
    (f : C(B, D)) (hfA : ∀ a : A, (f ⟨a.1, hAB a.2⟩).1 ∈ C)
    (hL : ∀ n, IsIso (SSet.homologyMap (pairMapToSSetPairHom hAB hCD f hfA).left ZAb₀ n))
    (hR : ∀ n, IsIso (SSet.homologyMap (pairMapToSSetPairHom hAB hCD f hfA).right ZAb₀ n))
    (n : ℕ) :
    IsIso (relHMap hAB hCD f hfA n) := by
  let φ := pairMapToSSetPairHom hAB hCD f hfA
  let P₁ := topSSetPair hAB
  let P₂ := topSSetPair hCD
  let ψ : P₁.chainComplexShortComplex ZAb₀ ⟶ P₂.chainComplexShortComplex ZAb₀ :=
    { τ₁ := SSet.chainComplexMap φ.left ZAb₀
      τ₂ := SSet.chainComplexMap φ.right ZAb₀
      τ₃ := SSetPair.chainComplexMap φ ZAb₀
      comm₁₂ := by
        change SSet.chainComplexMap φ.left ZAb₀ ≫ SSet.chainComplexMap P₂.hom ZAb₀ =
          SSet.chainComplexMap P₁.hom ZAb₀ ≫ SSet.chainComplexMap φ.right ZAb₀
        rw [← ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map_comp,
          ← ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map_comp]
        exact congrArg (((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map) φ.w
      comm₂₃ := (((SSetPair.chainComplexFunctorπ.{0} AddCommGrpCat.{0}).app ZAb₀).naturality φ) }
  have hq₁ : QuasiIso ψ.τ₁ := by
    rw [quasiIso_iff]
    intro k
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact hL k
  have hq₂ : QuasiIso ψ.τ₂ := by
    rw [quasiIso_iff]
    intro k
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact hR k
  have hq₃ : QuasiIso ψ.τ₃ :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃ ψ
      (P₁.shortExact_chainComplexShortComplex ZAb₀)
      (P₂.shortExact_chainComplexShortComplex ZAb₀) hq₁ hq₂
  exact (quasiIsoAt_iff_isIso_homologyMap ψ.τ₃ n).mp inferInstance

/-- **Homotopy Invariance for Pairs**:
If `f : (B, A) → (D, C)` restricts to homotopy equivalences `A ≃ₕ C` and `B ≃ₕ D`, then
`relHMap` is an isomorphism `H_n(B, A; ℤ) ≅ H_n(D, C; ℤ)` in EVERY degree `n`! -/
theorem isIso_relHMap_of_homotopyEquivs {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} {C D : Set Y} (hAB : A ⊆ B) (hCD : C ⊆ D)
    (f : C(B, D)) (hfA : ∀ a : A, (f ⟨a.1, hAB a.2⟩).1 ∈ C)
    (eA : ContinuousMap.HomotopyEquiv A C)
    (heA : eA.toFun = ⟨fun a => ⟨(f ⟨a.1, hAB a.2⟩).1, hfA a⟩,
      Continuous.subtype_mk (continuous_subtype_val.comp (f.continuous.comp (continuous_inclusion hAB))) _⟩)
    (eB : ContinuousMap.HomotopyEquiv B D) (heB : eB.toFun = f) (n : ℕ) :
    IsIso (relHMap hAB hCD f hfA n) := by
  refine isIso_relHMap_of_isIso_left_right hAB hCD f hfA (fun k => ?_) (fun k => ?_) n
  · change IsIso (singHMap _ k)
    rw [← heA]
    exact inferInstanceAs (IsIso (singHIsoOfHomotopyEquiv eA k).hom)
  · change IsIso (singHMap f k)
    rw [← heB]
    exact inferInstanceAs (IsIso (singHIsoOfHomotopyEquiv eB k).hom)

/-- Helper: in an exact sequence `A → B → C → D` in `AddCommGrpCat.{0}`, if `A` and `D` are zero,
then `B → C` is an isomorphism! -/
lemma isIso_of_exact_of_isZero {A B C D : AddCommGrpCat.{0}}
    (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    (hfg : f ≫ g = 0) (hgh : g ≫ h = 0)
    (hex₁ : (ShortComplex.mk f g hfg).Exact) (hex₂ : (ShortComplex.mk g h hgh).Exact)
    (hA : IsZero A) (hD : IsZero D) :
    IsIso g := by
  have hmono : Mono g := by
    rw [AddCommGrpCat.mono_iff_injective]
    intro x y hxy
    have hsub : g (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    rw [ShortComplex.ab_exact_iff] at hex₁
    obtain ⟨a, ha⟩ := hex₁ (x - y) hsub
    have ha0 : a = 0 := eq_zero_of_isZero hA a
    rw [ha0, map_zero] at ha
    exact sub_eq_zero.mp ha.symm
  have hepi : Epi g := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro c
    have hc : h c = 0 := eq_zero_of_isZero hD (h c)
    rw [ShortComplex.ab_exact_iff] at hex₂
    exact hex₂ c hc
  exact isIso_of_mono_of_epi g

/-- Helper: in an exact sequence `A → B → C` in `AddCommGrpCat.{0}`, if `A` and `C` are zero,
then `B` is zero! -/
lemma isZero_of_exact_of_isZero {A B C : AddCommGrpCat.{0}}
    (f : A ⟶ B) (g : B ⟶ C) (hfg : f ≫ g = 0)
    (hex : (ShortComplex.mk f g hfg).Exact)
    (hA : IsZero A) (hC : IsZero C) :
    IsZero B := by
  rw [IsZero.iff_id_eq_zero]
  ext b
  have hgb : g b = 0 := eq_zero_of_isZero hC (g b)
  rw [ShortComplex.ab_exact_iff] at hex
  obtain ⟨a, ha⟩ := hex b hgb
  have ha0 : a = 0 := eq_zero_of_isZero hA a
  rw [ha0, map_zero] at ha
  simpa using ha.symm

/-- **Contractible Base Connecting Isomorphism**:
If `A ⊆ B` with `ContractibleSpace B` and `m ≥ 1`, then the connecting homomorphism
`δ : H_{m+1}(B, A; ℤ) ⟶ H_m(A; ℤ)` is an **ISOMORPHISM**! -/
theorem isIso_relH_δ_of_contractible {X : Type} [TopologicalSpace X]
    {A B : Set X} (hAB : A ⊆ B) [ContractibleSpace B] {m : ℕ} (hm : m ≠ 0) :
    IsIso ((topSSetPair hAB).homologyδ ZAb₀ (m + 1) m rfl) := by
  let P := topSSetPair hAB
  exact isIso_of_exact_of_isZero
    (P.homologyπ ZAb₀ (m + 1)) (P.homologyδ ZAb₀ (m + 1) m rfl)
    (SSet.homologyMap P.hom ZAb₀ m)
    (P.comp_homologyδ ZAb₀ (m + 1) m rfl) (P.homologyδ_comp ZAb₀ (m + 1) m rfl)
    (P.homology_exact₃ ZAb₀ (m + 1) m rfl) (P.homology_exact₁ ZAb₀ (m + 1) m rfl)
    (singH_isZero_of_contractible (X := B) (Nat.succ_ne_zero m))
    (singH_isZero_of_contractible (X := B) hm)

/-- If `A` is nonempty and `B` is path-connected, then `H_0(B, A; ℤ) = 0`. -/
theorem relH_zero_isZero_of_nonempty_pathConnected {X : Type} [TopologicalSpace X]
    {A B : Set X} (hAB : A ⊆ B) [Nonempty A] [PathConnectedSpace B] :
    IsZero (relH hAB 0) := by
  let P := topSSetPair hAB
  have hepi_incl : Epi (SSet.homologyMap P.hom ZAb₀ 0) :=
    epi_singHMap_zero_of_nonempty_pathConnected ⟨Set.inclusion hAB, continuous_inclusion hAB⟩
  have hepi_π : Epi (P.homologyπ ZAb₀ 0) := inferInstance
  have hcomp : SSet.homologyMap P.hom ZAb₀ 0 ≫ P.homologyπ ZAb₀ 0 = 0 :=
    P.homologyMap_hom_homologyπ ZAb₀ 0
  have hπ0 : P.homologyπ ZAb₀ 0 = 0 := by
    rw [← cancel_epi (SSet.homologyMap P.hom ZAb₀ 0), hcomp, Limits.comp_zero]
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (P.homologyπ ZAb₀ 0), Category.comp_id,
    Limits.comp_zero, hπ0]

/-- If `A` is path-connected and `B` is contractible, then `H_1(B, A; ℤ) = 0`! -/
theorem relH_one_isZero_of_pathConnected_contractible {X : Type} [TopologicalSpace X]
    {A B : Set X} (hAB : A ⊆ B) [PathConnectedSpace A] [ContractibleSpace B] :
    IsZero (relH hAB 1) := by
  let P := topSSetPair hAB
  have hB1 : IsZero (singH B 1) := singH_isZero_of_contractible (X := B) one_ne_zero
  have hiso0 : IsIso (SSet.homologyMap P.hom ZAb₀ 0) :=
    isIso_singHMap_zero_of_pathConnected ⟨Set.inclusion hAB, continuous_inclusion hAB⟩
  have hmono0 : Mono (SSet.homologyMap P.hom ZAb₀ 0) := inferInstance
  have hδ0 : P.homologyδ ZAb₀ 1 0 rfl = 0 := by
    rw [← cancel_mono (SSet.homologyMap P.hom ZAb₀ 0), Limits.zero_comp]
    exact P.homologyδ_comp ZAb₀ 1 0 rfl
  have hex := P.homology_exact₃ ZAb₀ 1 0 rfl
  rw [ShortComplex.ab_exact_iff] at hex
  rw [IsZero.iff_id_eq_zero]
  ext x
  have hdx : P.homologyδ ZAb₀ 1 0 rfl x = 0 := by rw [hδ0]; rfl
  obtain ⟨y, hy⟩ := hex x hdx
  have hy0 : y = 0 := eq_zero_of_isZero hB1 y
  rw [hy0, map_zero] at hy
  simpa using hy.symm

/-- Equivalence `ZerothHomotopy (TopCat.of Bool) ≃ Bool`. -/
def boolZerothHomotopyEquiv : ZerothHomotopy (TopCat.of Bool) ≃ Bool where
  toFun := Quot.lift id fun a b h => by
    obtain ⟨γ⟩ := h
    have hconst : ∀ t : unitInterval, γ t = γ 0 := fun t => by
      have hconn : _root_.IsPreconnected (Set.range γ) := isPreconnected_range γ.continuous
      have hsub := isTotallyDisconnected_of_totallyDisconnectedSpace (Set.range γ)
        (Set.range γ) Subset.rfl hconn
      exact hsub ⟨t, rfl⟩ ⟨0, rfl⟩
    exact (γ.source.symm.trans (hconst 1).symm).trans γ.target
  invFun := fun b => Quot.mk _ b
  left_inv := fun q => Quot.inductionOn q fun _ => rfl
  right_inv := fun _ => rfl

/-- **Two-Point `H_0` Decomposition (`Bool`)**:
`singH Bool 0 ≅ ZAb₀ ⊞ ZAb₀` intertwining the augmentation `singH₀ε Bool` with
`biprod.desc (𝟙 ZAb₀) (𝟙 ZAb₀)` (`(a, b) ↦ a + b`)! -/
def singH₀IsoBoolBiprod :
    singH Bool 0 ≅ ZAb₀ ⊞ ZAb₀ := by
  let e0 : singH Bool 0 ≅ ∐ (fun _ : ZerothHomotopy (TopCat.of Bool) => ZAb₀) :=
    (TopCat.of Bool).singularHomology₀Iso ZAb₀
  let e1 : (∐ (fun _ : ZerothHomotopy (TopCat.of Bool) => ZAb₀)) ≅ ∐ (fun _ : Bool => ZAb₀) :=
    (sigmaConst.obj ZAb₀).mapIso (Equiv.toIso boolZerothHomotopyEquiv)
  let e2 : (∐ (fun _ : Bool => ZAb₀)) ≅ ZAb₀ ⊞ ZAb₀ :=
    { hom := Sigma.desc fun b => if b then biprod.inl else biprod.inr
      inv := biprod.desc (Sigma.ι (fun _ : Bool => ZAb₀) true) (Sigma.ι (fun _ : Bool => ZAb₀) false)
      hom_inv_id := by
        apply Limits.Sigma.hom_ext
        intro b
        cases b <;> simp
      inv_hom_id := by
        apply biprod.hom_ext' <;> simp }
  exact e0.trans (e1.trans e2)

lemma singH₀IsoBoolBiprod_comp_add :
    singH₀IsoBoolBiprod.hom ≫ biprod.desc (𝟙 ZAb₀) (𝟙 ZAb₀) = singH₀ε Bool := by
  dsimp only [singH₀IsoBoolBiprod]
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc]
  have h1 : (Sigma.desc fun b : Bool => if b then (biprod.inl : ZAb₀ ⟶ ZAb₀ ⊞ ZAb₀) else biprod.inr) ≫
      biprod.desc (𝟙 ZAb₀) (𝟙 ZAb₀) = Sigma.desc (fun _ : Bool => 𝟙 ZAb₀) := by
    apply Limits.Sigma.hom_ext
    intro b
    cases b <;> simp
  rw [h1]
  have h2 : ((sigmaConst.obj ZAb₀).mapIso (Equiv.toIso boolZerothHomotopyEquiv)).hom ≫
      Sigma.desc (fun _ : Bool => 𝟙 ZAb₀) =
      Sigma.desc (fun _ : ZerothHomotopy (TopCat.of Bool) => 𝟙 ZAb₀) := by
    apply Limits.Sigma.hom_ext
    intro q
    simp [sigmaConst]
  rw [h2]
  exact TopCat.singularHomology₀Iso_sigma_desc_id (TopCat.of Bool) ZAb₀

/-- Canonical short exact sequence `0 → ℤ —k→ H_0(Bool; ℤ) —ε→ ℤ → 0`. -/
def singH₀BoolKernel : ZAb₀ ⟶ singH Bool 0 :=
  biprod.lift (𝟙 ZAb₀) (- 𝟙 ZAb₀) ≫ singH₀IsoBoolBiprod.inv

lemma singH₀BoolKernel_comp_ε : singH₀BoolKernel ≫ singH₀ε Bool = 0 := by
  rw [singH₀BoolKernel, ← singH₀IsoBoolBiprod_comp_add, Category.assoc,
    ← Category.assoc singH₀IsoBoolBiprod.inv, singH₀IsoBoolBiprod.inv_hom_id, Category.id_comp,
    biprod.lift_desc, Preadditive.neg_comp, Category.comp_id, add_neg_cancel]

lemma singH₀Bool_shortExact :
    (ShortComplex.mk singH₀BoolKernel (singH₀ε Bool) singH₀BoolKernel_comp_ε).ShortExact := by
  let S := ShortComplex.mk singH₀BoolKernel (singH₀ε Bool) singH₀BoolKernel_comp_ε
  let sp : S.Splitting :=
    { r := singH₀IsoBoolBiprod.hom ≫ biprod.fst
      s := biprod.inr ≫ singH₀IsoBoolBiprod.inv
      f_r := by
        change (biprod.lift (𝟙 ZAb₀) (- 𝟙 ZAb₀) ≫ singH₀IsoBoolBiprod.inv) ≫
          (singH₀IsoBoolBiprod.hom ≫ biprod.fst) = 𝟙 ZAb₀
        rw [Category.assoc, ← Category.assoc singH₀IsoBoolBiprod.inv,
          singH₀IsoBoolBiprod.inv_hom_id, Category.id_comp, biprod.lift_fst]
      s_g := by
        change (biprod.inr ≫ singH₀IsoBoolBiprod.inv) ≫ singH₀ε Bool = 𝟙 ZAb₀
        rw [← singH₀IsoBoolBiprod_comp_add, Category.assoc,
          ← Category.assoc singH₀IsoBoolBiprod.inv, singH₀IsoBoolBiprod.inv_hom_id,
          Category.id_comp, biprod.inr_desc]
      id := by
        change (singH₀IsoBoolBiprod.hom ≫ biprod.fst) ≫
            (biprod.lift (𝟙 ZAb₀) (- 𝟙 ZAb₀) ≫ singH₀IsoBoolBiprod.inv) +
            singH₀ε Bool ≫ (biprod.inr ≫ singH₀IsoBoolBiprod.inv) = 𝟙 (singH Bool 0)
        rw [← singH₀IsoBoolBiprod_comp_add]
        have hmid : biprod.fst ≫ biprod.lift (𝟙 ZAb₀) (- 𝟙 ZAb₀) +
            biprod.desc (𝟙 ZAb₀) (𝟙 ZAb₀) ≫ biprod.inr = 𝟙 (ZAb₀ ⊞ ZAb₀) := by
          apply biprod.hom_ext'
          · apply biprod.hom_ext <;> simp
          · apply biprod.hom_ext <;> simp
        calc (singH₀IsoBoolBiprod.hom ≫ biprod.fst) ≫
              (biprod.lift (𝟙 ZAb₀) (- 𝟙 ZAb₀) ≫ singH₀IsoBoolBiprod.inv) +
              (singH₀IsoBoolBiprod.hom ≫ biprod.desc (𝟙 ZAb₀) (𝟙 ZAb₀)) ≫
              (biprod.inr ≫ singH₀IsoBoolBiprod.inv)
            = singH₀IsoBoolBiprod.hom ≫
              (biprod.fst ≫ biprod.lift (𝟙 ZAb₀) (- 𝟙 ZAb₀) +
                biprod.desc (𝟙 ZAb₀) (𝟙 ZAb₀) ≫ biprod.inr) ≫
              singH₀IsoBoolBiprod.inv := by
                simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
          _ = singH₀IsoBoolBiprod.hom ≫ 𝟙 _ ≫ singH₀IsoBoolBiprod.inv := by rw [hmid]
          _ = 𝟙 _ := by rw [Category.id_comp, singH₀IsoBoolBiprod.hom_inv_id] }
  exact sp.shortExact

/-- **Two-Point Relative `H_1` Theorem**:
If `A ⊆ B` with `ContractibleSpace B` and `A ≃ₕ Bool`, then `H_1(B, A; ℤ) ≅ ℤ`! -/
def relH₁IsoZOfBoolContractible {X : Type} [TopologicalSpace X]
    {A B : Set X} (hAB : A ⊆ B) [ContractibleSpace B] (e : ContinuousMap.HomotopyEquiv A Bool) :
    relH hAB 1 ≅ ZAb₀ := by
  let P := topSSetPair hAB
  have hB1 : IsZero (singH B 1) := singH_isZero_of_contractible (X := B) one_ne_zero
  let eA : singH A 0 ≅ singH Bool 0 := singHIsoOfHomotopyEquiv e 0
  have hεA : singH₀ε A = eA.hom ≫ singH₀ε Bool := (singHMap_comp_ε e.toFun).symm
  have hincl : SSet.homologyMap P.hom ZAb₀ 0 =
      eA.hom ≫ singH₀ε Bool ≫ (singH₀IsoZ (X := B)).inv := by
    change singHMap ⟨Set.inclusion hAB, continuous_inclusion hAB⟩ 0 = _
    rw [← Category.assoc, ← hεA, ← singHMap_comp_ε ⟨Set.inclusion hAB, continuous_inclusion hAB⟩]
    change singHMap _ 0 = (singHMap _ 0 ≫ singH₀ε B) ≫ inv (singH₀ε B)
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  -- `δ : H_1(B, A) ⟶ H_0(A)` is a monomorphism whose image is `ker(H_0(A) → H_0(B)) = ker(ε_A) ≅ ℤ`!
  have hδ_mono : Mono (P.homologyδ ZAb₀ 1 0 rfl) := by
    rw [AddCommGrpCat.mono_iff_injective]
    intro x y hxy
    have hsub : P.homologyδ ZAb₀ 1 0 rfl (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hex := P.homology_exact₃ ZAb₀ 1 0 rfl
    rw [ShortComplex.ab_exact_iff] at hex
    obtain ⟨b, hb⟩ := hex (x - y) hsub
    have hb0 : b = 0 := eq_zero_of_isZero hB1 b
    rw [hb0, map_zero] at hb
    exact sub_eq_zero.mp hb.symm
  -- Compose `δ` with `eA.hom ≫ singH₀IsoBoolBiprod.hom ≫ biprod.fst`!
  let φ : relH hAB 1 ⟶ ZAb₀ :=
    P.homologyδ ZAb₀ 1 0 rfl ≫ eA.hom ≫ singH₀IsoBoolBiprod.hom ≫ biprod.fst
  have hφ_iso : IsIso φ := by
    have hmono : Mono φ := by
      rw [AddCommGrpCat.mono_iff_injective]
      intro x y hxy
      have hsub : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hε0 : singH₀ε Bool (eA.hom (P.homologyδ ZAb₀ 1 0 rfl (x - y))) = 0 := by
        have hcomp0 := ConcreteCategory.congr_hom (P.homologyδ_comp ZAb₀ 1 0 rfl) (x - y)
        rw [hincl] at hcomp0
        have hcomp1 : (singH₀IsoZ (X := B)).inv (singH₀ε Bool (eA.hom (P.homologyδ ZAb₀ 1 0 rfl (x - y)))) = 0 := by
          exact hcomp0
        have hinj := (AddCommGrpCat.mono_iff_injective (singH₀IsoZ (X := B)).inv).mp inferInstance
        exact hinj (hcomp1.trans (map_zero _).symm)
      have hex := singH₀Bool_shortExact.exact
      rw [ShortComplex.ab_exact_iff] at hex
      obtain ⟨z, hz⟩ := hex (eA.hom (P.homologyδ ZAb₀ 1 0 rfl (x - y))) hε0
      -- Applying `singH₀IsoBoolBiprod.hom ≫ biprod.fst` to `hz` gives `z = φ (x - y) = 0`!
      have hz0 : z = 0 := by
        have hrec := congrArg (singH₀IsoBoolBiprod.hom ≫ biprod.fst) hz
        have hlhs : (singH₀IsoBoolBiprod.hom ≫ biprod.fst) (singH₀BoolKernel z) = z := by
          have := ConcreteCategory.congr_hom
            (show singH₀BoolKernel ≫ (singH₀IsoBoolBiprod.hom ≫ biprod.fst) = 𝟙 ZAb₀ by
              rw [singH₀BoolKernel, Category.assoc, ← Category.assoc singH₀IsoBoolBiprod.inv,
                singH₀IsoBoolBiprod.inv_hom_id, Category.id_comp, biprod.lift_fst]) z
          simpa using this
        rw [hlhs] at hrec
        exact hrec.trans hsub
      rw [hz0, map_zero] at hz
      have hinj1 := (AddCommGrpCat.mono_iff_injective eA.hom).mp inferInstance
      have hδ0 : P.homologyδ ZAb₀ 1 0 rfl (x - y) = 0 := hinj1 (hz.symm.trans (map_zero _).symm)
      have hinj2 := (AddCommGrpCat.mono_iff_injective (P.homologyδ ZAb₀ 1 0 rfl)).mp hδ_mono
      exact sub_eq_zero.mp (hinj2 (hδ0.trans (map_zero _).symm))
    have hepi : Epi φ := by
      rw [AddCommGrpCat.epi_iff_surjective]
      intro z
      let a : singH A 0 := eA.inv (singH₀BoolKernel z)
      have ha_zero : SSet.homologyMap P.hom ZAb₀ 0 a = 0 := by
        rw [hincl]
        have h1 : eA.hom a = singH₀BoolKernel z := by
          have := ConcreteCategory.congr_hom eA.inv_hom_id (singH₀BoolKernel z)
          exact this
        have h2 : singH₀ε Bool (singH₀BoolKernel z) = 0 := by
          have := ConcreteCategory.congr_hom singH₀BoolKernel_comp_ε z
          simpa using this
        change (singH₀IsoZ (X := B)).inv (singH₀ε Bool (eA.hom a)) = 0
        rw [h1, h2, map_zero]
      have hex := P.homology_exact₁ ZAb₀ 1 0 rfl
      rw [ShortComplex.ab_exact_iff] at hex
      obtain ⟨w, hw⟩ := hex a ha_zero
      refine ⟨w, ?_⟩
      change (singH₀IsoBoolBiprod.hom ≫ biprod.fst) (eA.hom (P.homologyδ ZAb₀ 1 0 rfl w)) = z
      rw [hw]
      have h1 : eA.hom a = singH₀BoolKernel z := ConcreteCategory.congr_hom eA.inv_hom_id (singH₀BoolKernel z)
      rw [h1]
      have := ConcreteCategory.congr_hom
        (show singH₀BoolKernel ≫ (singH₀IsoBoolBiprod.hom ≫ biprod.fst) = 𝟙 ZAb₀ by
          rw [singH₀BoolKernel, Category.assoc, ← Category.assoc singH₀IsoBoolBiprod.inv,
            singH₀IsoBoolBiprod.inv_hom_id, Category.id_comp, biprod.lift_fst]) z
      simpa using this
    exact isIso_of_mono_of_epi φ
  exact asIso φ

end SingularHomologyCore

/-! ## Part 2 — Topological Mayer–Vietoris LES & Finite Disjoint Clopen Splitting -/

section MayerVietorisAndClopen

open scoped Classical

/-- **Topological Mayer–Vietoris Short Exact Sequence**:
Given `A, B : Set X` with `interior A ∪ interior B = Set.univ`, the inclusion of
`subsetSubcomplex A ⊔ subsetSubcomplex B` into `TopCat.toSSet.obj (TopCat.of X)` is a
quasi-isomorphism, giving the topological Mayer–Vietoris exact sequence:
`⋯ → H_{n+1}(X) —δ→ H_n(A ∩ B) → H_n(A) ⊞ H_n(B) → H_n(X) —δ→ H_{n-1}(A ∩ B) → ⋯`! -/
lemma quasiIso_subsetSubcomplex_sup_ι {X : Type} [TopologicalSpace X]
    {A B : Set X} (hcov : interior A ∪ interior B = Set.univ) :
    QuasiIso (SSet.chainComplexMap
      (subsetSubcomplex (X := TopCat.of X) A ⊔ subsetSubcomplex (X := TopCat.of X) B).ι ZAb₀) := by
  let XT : TopCat.{0} := TopCat.of X
  let S₁ := subsetSubcomplex (X := XT) A
  let S₂ := subsetSubcomplex (X := XT) B
  let U : Bool → Set XT := fun b => if b then A else B
  have hU : (⋃ b : Bool, interior (U b)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ interior A ∪ interior B := by rw [hcov]; trivial
    rcases hx with hA | hB
    · exact ⟨true, hA⟩
    · exact ⟨false, hB⟩
  have hSU : smallSubcomplex U = S₁ ⊔ S₂ := by
    ext m σ
    change (∃ b : Bool, Set.range (TopCat.toSSetObjEquiv XT m σ) ⊆ U b) ↔
      (Set.range (TopCat.toSSetObjEquiv XT m σ) ⊆ A ∨
       Set.range (TopCat.toSSetObjEquiv XT m σ) ⊆ B)
    constructor
    · rintro ⟨b, hb⟩; cases b <;> [exact Or.inr hb; exact Or.inl hb]
    · rintro (h | h); exact ⟨true, h⟩; exact ⟨false, h⟩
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

/-- `subsetSubcomplex (A ∩ B) = subsetSubcomplex A ⊓ subsetSubcomplex B`. -/
lemma subsetSubcomplex_inter {X : Type} [TopologicalSpace X] (A B : Set X) :
    subsetSubcomplex (X := TopCat.of X) (A ∩ B) =
      subsetSubcomplex (X := TopCat.of X) A ⊓ subsetSubcomplex (X := TopCat.of X) B := by
  ext m σ
  change Set.range (TopCat.toSSetObjEquiv (TopCat.of X) m σ) ⊆ A ∩ B ↔
    Set.range (TopCat.toSSetObjEquiv (TopCat.of X) m σ) ⊆ A ∧
    Set.range (TopCat.toSSetObjEquiv (TopCat.of X) m σ) ⊆ B
  exact Set.subset_inter_iff

/-- Helper: if two chain complexes have vanishing `H_k`, then their biproduct has vanishing `H_k`! -/
lemma isZero_homology_biprod {K₁ K₂ : ChainComplex AddCommGrpCat.{0} ℕ} (k : ℕ)
    (hZ₁ : IsZero (K₁.homology k)) (hZ₂ : IsZero (K₂.homology k)) :
    IsZero ((K₁ ⊞ K₂).homology k) := by
  let F := HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ) k
  rw [IsZero.iff_id_eq_zero]
  have htot : F.map (biprod.fst : K₁ ⊞ K₂ ⟶ K₁) ≫ F.map (biprod.inl : K₁ ⟶ K₁ ⊞ K₂) +
      F.map (biprod.snd : K₁ ⊞ K₂ ⟶ K₂) ≫ F.map (biprod.inr : K₂ ⟶ K₁ ⊞ K₂) =
      𝟙 ((K₁ ⊞ K₂).homology k) := by
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]; rfl
  have h1 : F.map (biprod.inl : K₁ ⟶ K₁ ⊞ K₂) = 0 := hZ₁.eq_of_src _ _
  have h2 : F.map (biprod.inr : K₂ ⟶ K₁ ⊞ K₂) = 0 := hZ₂.eq_of_src _ _
  rw [← htot, h1, h2, Limits.comp_zero, Limits.comp_zero, add_zero]
  rfl

/-- Helper: functorial homology isomorphism induced by an `SSet.{0}` isomorphism. -/
def ssetHomologyIsoOfIso {S₁ S₂ : SSet.{0}} (e : S₁ ≅ S₂) (k : ℕ) :
    (S₁.chainComplex ZAb₀).homology k ≅ (S₂.chainComplex ZAb₀).homology k :=
  (HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ) k).mapIso
    (((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).mapIso e)

/-- Helper: quasi-iso `C_*(S₁ ⊔ S₂) → C_*(X)` induces an isomorphism on `H_k`. -/
def mayerVietorisSupIso {X : Type} [TopologicalSpace X] {A B : Set X}
    (hcov : interior A ∪ interior B = Set.univ) (k : ℕ) :
    (mayerVietorisShortComplex (subsetSubcomplex (X := TopCat.of X) A)
      (subsetSubcomplex (X := TopCat.of X) B)).X₃.homology k ≅ singH X k := by
  have hq := quasiIso_subsetSubcomplex_sup_ι hcov
  have hiso : IsIso (HomologicalComplex.homologyMap
      (SSet.chainComplexMap
        (subsetSubcomplex (X := TopCat.of X) A ⊔ subsetSubcomplex (X := TopCat.of X) B).ι ZAb₀) k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ k).mp (hq.quasiIsoAt k)
  exact @asIso _ _ _ _
    (HomologicalComplex.homologyMap
      (SSet.chainComplexMap
        (subsetSubcomplex (X := TopCat.of X) A ⊔ subsetSubcomplex (X := TopCat.of X) B).ι ZAb₀) k)
    hiso

/-- **Mayer–Vietoris Contractible-Cover Suspension Isomorphism (`m ≥ 1`)**:
If `A, B : Set X` satisfy `interior A ∪ interior B = Set.univ` and BOTH `A` and `B` are
contractible, then `H_{m+1}(X; ℤ) ≅ H_m(A ∩ B; ℤ)` for EVERY `m ≥ 1`! -/
def mayerVietorisIsoOfContractibleGeOne {X : Type} [TopologicalSpace X]
    {A B : Set X} (hcov : interior A ∪ interior B = Set.univ)
    [ContractibleSpace A] [ContractibleSpace B] {m : ℕ} (hm : m ≠ 0) :
    singH X (m + 1) ≅ singH (A ∩ B : Set X) m := by
  let XT : TopCat.{0} := TopCat.of X
  let S₁ := subsetSubcomplex (X := XT) A
  let S₂ := subsetSubcomplex (X := XT) B
  let M := mayerVietorisShortComplex S₁ S₂
  have hM : M.ShortExact := mayerVietorisShortComplex_shortExact S₁ S₂
  have hIsoSup : M.X₃.homology (m + 1) ≅ singH X (m + 1) :=
    mayerVietorisSupIso hcov (m + 1)
  have hIsoInf : singH (A ∩ B : Set X) m ≅ M.X₁.homology m :=
    ssetHomologyIsoOfIso
      ((toSSetSubsetIso (X := XT) (A ∩ B)).trans (SSet.Subcomplex.eqToIso (subsetSubcomplex_inter A B))) m
  have hIsoA : ∀ k, singH A k ≅ ((S₁ : SSet.{0}).chainComplex ZAb₀).homology k := fun k =>
    ssetHomologyIsoOfIso (toSSetSubsetIso (X := XT) A) k
  have hIsoB : ∀ k, singH B k ≅ ((S₂ : SSet.{0}).chainComplex ZAb₀).homology k := fun k =>
    ssetHomologyIsoOfIso (toSSetSubsetIso (X := XT) B) k
  have hMidZero : ∀ k, k ≠ 0 → IsZero (M.X₂.homology k) := fun k hk =>
    isZero_homology_biprod k
      ((singH_isZero_of_contractible (X := A) hk).of_iso (hIsoA k).symm)
      ((singH_isZero_of_contractible (X := B) hk).of_iso (hIsoB k).symm)
  have hδ_iso : IsIso (hM.δ (m + 1) m rfl) :=
    isIso_of_exact_of_isZero
      (HomologicalComplex.homologyMap M.g (m + 1)) (hM.δ (m + 1) m rfl)
      (HomologicalComplex.homologyMap M.f m)
      (hM.comp_δ (m + 1) m rfl) (hM.δ_comp (m + 1) m rfl)
      (hM.homology_exact₃ (m + 1) m rfl) (hM.homology_exact₁ (m + 1) m rfl)
      (hMidZero (m + 1) (Nat.succ_ne_zero m)) (hMidZero m hm)
  exact hIsoSup.symm.trans ((asIso (hM.δ (m + 1) m rfl)).trans hIsoInf.symm)

/-- **Mayer–Vietoris `H_1 = 0` for Contractible Cover with Path-Connected Intersection**:
If `interior A ∪ interior B = Set.univ`, `A` and `B` are contractible, and `A ∩ B` is
path-connected, then `H_1(X; ℤ) = 0`! -/
theorem mayerVietoris_H1_isZero_of_contractible_pathConnected {X : Type} [TopologicalSpace X]
    {A B : Set X} (hcov : interior A ∪ interior B = Set.univ)
    [ContractibleSpace A] [ContractibleSpace B] [PathConnectedSpace (A ∩ B : Set X)] :
    IsZero (singH X 1) := by
  let XT : TopCat.{0} := TopCat.of X
  let S₁ := subsetSubcomplex (X := XT) A
  let S₂ := subsetSubcomplex (X := XT) B
  let M := mayerVietorisShortComplex S₁ S₂
  have hM : M.ShortExact := mayerVietorisShortComplex_shortExact S₁ S₂
  let hIsoSup : M.X₃.homology 1 ≅ singH X 1 := mayerVietorisSupIso hcov 1
  let hIsoInf : singH (A ∩ B : Set X) 0 ≅ M.X₁.homology 0 :=
    ssetHomologyIsoOfIso
      ((toSSetSubsetIso (X := XT) (A ∩ B)).trans (SSet.Subcomplex.eqToIso (subsetSubcomplex_inter A B))) 0
  let hIsoA : ∀ k, singH A k ≅ ((S₁ : SSet.{0}).chainComplex ZAb₀).homology k := fun k =>
    ssetHomologyIsoOfIso (toSSetSubsetIso (X := XT) A) k
  let hIsoB : ∀ k, singH B k ≅ ((S₂ : SSet.{0}).chainComplex ZAb₀).homology k := fun k =>
    ssetHomologyIsoOfIso (toSSetSubsetIso (X := XT) B) k
  have hMid1Zero : IsZero (M.X₂.homology 1) :=
    isZero_homology_biprod 1
      ((singH_isZero_of_contractible (X := A) one_ne_zero).of_iso (hIsoA 1).symm)
      ((singH_isZero_of_contractible (X := B) one_ne_zero).of_iso (hIsoB 1).symm)
  -- Show `H_0(M.f)` is monic because its first component is `H_0(A ∩ B → A)`, an iso!
  have hMono_f0 : Mono (HomologicalComplex.homologyMap M.f 0) := by
    let p₁ : M.X₂ ⟶ ((S₁ : SSet.{0}).chainComplex ZAb₀) :=
      biprod.fst
    have hcomp_fst : HomologicalComplex.homologyMap M.f 0 ≫ HomologicalComplex.homologyMap p₁ 0 =
        HomologicalComplex.homologyMap
          (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_left : S₁ ⊓ S₂ ≤ S₁)) ZAb₀) 0 := by
      rw [← HomologicalComplex.homologyMap_comp]
      exact congrArg (fun φ => HomologicalComplex.homologyMap φ 0) (biprod.lift_fst _ _)
    have hleft_iso : IsIso (HomologicalComplex.homologyMap
        (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_left : S₁ ⊓ S₂ ≤ S₁)) ZAb₀) 0) := by
      let C₀ := (SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀
      let F₀ := HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ) 0
      let iL : C((A ∩ B : Set X), A) :=
        ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩
      have hcomm : hIsoInf.hom ≫ HomologicalComplex.homologyMap
            (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_left : S₁ ⊓ S₂ ≤ S₁)) ZAb₀) 0 =
          singHMap iL 0 ≫ (hIsoA 0).hom := by
        change F₀.map (C₀.map _) ≫ F₀.map (C₀.map _) = F₀.map (C₀.map _) ≫ F₀.map (C₀.map _)
        rw [← F₀.map_comp, ← F₀.map_comp, ← C₀.map_comp, ← C₀.map_comp]
        congr 2
      have h1 : IsIso (singHMap iL 0) := isIso_singHMap_zero_of_pathConnected iL
      have hfac : HomologicalComplex.homologyMap
            (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_left : S₁ ⊓ S₂ ≤ S₁)) ZAb₀) 0 =
          hIsoInf.inv ≫ singHMap iL 0 ≫ (hIsoA 0).hom :=
        (Category.id_comp _).symm.trans
          ((congrArg (· ≫ _) hIsoInf.inv_hom_id.symm).trans
            ((Category.assoc _ _ _).trans (congrArg (hIsoInf.inv ≫ ·) hcomm)))
      rw [hfac]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_inv hIsoInf)
        (@IsIso.comp_isIso _ _ _ _ _ _ _ h1 (Iso.isIso_hom (hIsoA 0)))
    have : Mono (HomologicalComplex.homologyMap M.f 0 ≫ HomologicalComplex.homologyMap p₁ 0) := by
      rw [hcomp_fst]; exact @IsIso.mono_of_iso _ _ _ _ _ hleft_iso
    exact mono_of_mono (HomologicalComplex.homologyMap M.f 0) (HomologicalComplex.homologyMap p₁ 0)
  have hδ0 : hM.δ 1 0 rfl = 0 := by
    rw [← cancel_mono (HomologicalComplex.homologyMap M.f 0), Limits.zero_comp]
    exact hM.δ_comp 1 0 rfl
  have hX3Zero : IsZero (M.X₃.homology 1) := by
    have hex := hM.homology_exact₃ 1 0 rfl
    rw [ShortComplex.ab_exact_iff] at hex
    rw [IsZero.iff_id_eq_zero]
    ext x
    have hdx : hM.δ 1 0 rfl x = 0 := by rw [hδ0]; rfl
    obtain ⟨y, hy⟩ := hex x hdx
    have hy0 : y = 0 := eq_zero_of_isZero hMid1Zero y
    rw [hy0, map_zero] at hy
    simpa using hy.symm
  exact hX3Zero.of_iso hIsoSup.symm

/-- **Mayer–Vietoris `H_1 ≅ ℤ` for Contractible Cover with Two-Point Intersection (`A ∩ B ≃ₕ Bool`)**:
This immediately computes `H_1(S^1; ℤ) ≅ ℤ`! -/
def mayerVietorisH1IsoZOfBool {X : Type} [TopologicalSpace X]
    {A B : Set X} (hcov : interior A ∪ interior B = Set.univ)
    [ContractibleSpace A] [ContractibleSpace B]
    (e : ContinuousMap.HomotopyEquiv (A ∩ B : Set X) Bool) :
    singH X 1 ≅ ZAb₀ := by
  let XT : TopCat.{0} := TopCat.of X
  let S₁ := subsetSubcomplex (X := XT) A
  let S₂ := subsetSubcomplex (X := XT) B
  let M := mayerVietorisShortComplex S₁ S₂
  have hM : M.ShortExact := mayerVietorisShortComplex_shortExact S₁ S₂
  let hIsoSup : M.X₃.homology 1 ≅ singH X 1 := mayerVietorisSupIso hcov 1
  let hIsoInf : singH (A ∩ B : Set X) 0 ≅ M.X₁.homology 0 :=
    ssetHomologyIsoOfIso
      ((toSSetSubsetIso (X := XT) (A ∩ B)).trans (SSet.Subcomplex.eqToIso (subsetSubcomplex_inter A B))) 0
  let hIsoA : ∀ k, singH A k ≅ ((S₁ : SSet.{0}).chainComplex ZAb₀).homology k := fun k =>
    ssetHomologyIsoOfIso (toSSetSubsetIso (X := XT) A) k
  let hIsoB : ∀ k, singH B k ≅ ((S₂ : SSet.{0}).chainComplex ZAb₀).homology k := fun k =>
    ssetHomologyIsoOfIso (toSSetSubsetIso (X := XT) B) k
  let p₁ : M.X₂ ⟶ ((S₁ : SSet.{0}).chainComplex ZAb₀) := biprod.fst
  let p₂ : M.X₂ ⟶ ((S₂ : SSet.{0}).chainComplex ZAb₀) := biprod.snd
  let i₁ : ((S₁ : SSet.{0}).chainComplex ZAb₀) ⟶ M.X₂ := biprod.inl
  let i₂ : ((S₂ : SSet.{0}).chainComplex ZAb₀) ⟶ M.X₂ := biprod.inr
  let eAB : singH (A ∩ B : Set X) 0 ≅ singH Bool 0 := singHIsoOfHomotopyEquiv e 0
  have hεAB : singH₀ε (A ∩ B : Set X) = eAB.hom ≫ singH₀ε Bool := (singHMap_comp_ε e.toFun).symm
  have hMid1Zero : IsZero (M.X₂.homology 1) :=
    isZero_homology_biprod 1
      ((singH_isZero_of_contractible (X := A) one_ne_zero).of_iso (hIsoA 1).symm)
      ((singH_isZero_of_contractible (X := B) one_ne_zero).of_iso (hIsoB 1).symm)
  -- Identify `M.f` in degree 0 via `p₁`, `p₂`!
  have hFst : HomologicalComplex.homologyMap M.f 0 ≫ HomologicalComplex.homologyMap p₁ 0 =
      hIsoInf.inv ≫ singHMap ⟨Set.inclusion Set.inter_subset_left,
        continuous_inclusion Set.inter_subset_left⟩ 0 ≫ (hIsoA 0).hom := by
    let C₀ := (SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀
    let F₀ := HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ) 0
    have h1 : HomologicalComplex.homologyMap M.f 0 ≫ HomologicalComplex.homologyMap p₁ 0 =
        HomologicalComplex.homologyMap
          (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_left : S₁ ⊓ S₂ ≤ S₁)) ZAb₀) 0 := by
      rw [← HomologicalComplex.homologyMap_comp]
      exact congrArg (fun φ => HomologicalComplex.homologyMap φ 0) (biprod.lift_fst _ _)
    rw [h1]
    have hcomm : hIsoInf.hom ≫ HomologicalComplex.homologyMap
          (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_left : S₁ ⊓ S₂ ≤ S₁)) ZAb₀) 0 =
        singHMap ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩ 0 ≫
          (hIsoA 0).hom := by
      change F₀.map (C₀.map _) ≫ F₀.map (C₀.map _) = F₀.map (C₀.map _) ≫ F₀.map (C₀.map _)
      rw [← F₀.map_comp, ← F₀.map_comp, ← C₀.map_comp, ← C₀.map_comp]
      congr 2
    exact (Category.id_comp _).symm.trans
      ((congrArg (· ≫ _) hIsoInf.inv_hom_id.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (hIsoInf.inv ≫ ·) hcomm)))
  have hSnd : HomologicalComplex.homologyMap M.f 0 ≫ HomologicalComplex.homologyMap p₂ 0 =
      - (hIsoInf.inv ≫ singHMap ⟨Set.inclusion Set.inter_subset_right,
        continuous_inclusion Set.inter_subset_right⟩ 0 ≫ (hIsoB 0).hom) := by
    let C₀ := (SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀
    let F₀ := HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ) 0
    have h1 : HomologicalComplex.homologyMap M.f 0 ≫ HomologicalComplex.homologyMap p₂ 0 =
        - HomologicalComplex.homologyMap
          (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_right : S₁ ⊓ S₂ ≤ S₂)) ZAb₀) 0 := by
      rw [← HomologicalComplex.homologyMap_comp]
      have hlift : M.f ≫ p₂ =
          - SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_right : S₁ ⊓ S₂ ≤ S₂)) ZAb₀ :=
        biprod.lift_snd _ _
      rw [hlift]
      exact HomologicalComplex.homologyMap_neg _ 0
    rw [h1]
    have hcomm : hIsoInf.hom ≫ HomologicalComplex.homologyMap
          (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_right : S₁ ⊓ S₂ ≤ S₂)) ZAb₀) 0 =
        singHMap ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion Set.inter_subset_right⟩ 0 ≫
          (hIsoB 0).hom := by
      change F₀.map (C₀.map _) ≫ F₀.map (C₀.map _) = F₀.map (C₀.map _) ≫ F₀.map (C₀.map _)
      rw [← F₀.map_comp, ← F₀.map_comp, ← C₀.map_comp, ← C₀.map_comp]
      congr 2
    exact congrArg (- ·) ((Category.id_comp _).symm.trans
      ((congrArg (· ≫ _) hIsoInf.inv_hom_id.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (hIsoInf.inv ≫ ·) hcomm))))
  -- Check `H_0(M.f) x = 0 ↔ singH₀ε Bool (eAB.hom (hIsoInf.inv x)) = 0`!
  have hker_iff : ∀ x : M.X₁.homology 0,
      HomologicalComplex.homologyMap M.f 0 x = 0 ↔
        singH₀ε Bool (eAB.hom (hIsoInf.inv x)) = 0 := by
    intro x
    let iL : C((A ∩ B : Set X), A) :=
      ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩
    let iR : C((A ∩ B : Set X), B) :=
      ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion Set.inter_subset_right⟩
    have hA_eq : (singH₀IsoZ (X := A)).hom ((hIsoA 0).inv
        (HomologicalComplex.homologyMap p₁ 0 (HomologicalComplex.homologyMap M.f 0 x))) =
        singH₀ε Bool (eAB.hom (hIsoInf.inv x)) := by
      have h1 := ConcreteCategory.congr_hom hFst x
      change (singH₀IsoZ (X := A)).hom ((hIsoA 0).inv
        ((HomologicalComplex.homologyMap M.f 0 ≫ HomologicalComplex.homologyMap p₁ 0) x)) = _
      rw [h1]
      change singH₀ε A ((hIsoA 0).inv ((hIsoA 0).hom (singHMap iL 0 (hIsoInf.inv x)))) = _
      have hinv : (hIsoA 0).inv ((hIsoA 0).hom (singHMap iL 0 (hIsoInf.inv x))) =
          singHMap iL 0 (hIsoInf.inv x) :=
        ConcreteCategory.congr_hom (hIsoA 0).hom_inv_id (singHMap iL 0 (hIsoInf.inv x))
      rw [hinv]
      have hε1 := ConcreteCategory.congr_hom (singHMap_comp_ε iL) (hIsoInf.inv x)
      have hε2 := ConcreteCategory.congr_hom hεAB (hIsoInf.inv x)
      exact hε1.trans hε2
    constructor
    · intro hx
      rw [hx, map_zero, map_zero, map_zero] at hA_eq
      exact hA_eq.symm
    · intro hε
      have h1 : HomologicalComplex.homologyMap p₁ 0 (HomologicalComplex.homologyMap M.f 0 x) = 0 := by
        have hinj1 := (AddCommGrpCat.mono_iff_injective (singH₀IsoZ (X := A)).hom).mp inferInstance
        have hinj2 := (AddCommGrpCat.mono_iff_injective (hIsoA 0).inv).mp inferInstance
        exact hinj2 ((hinj1 ((hA_eq.trans hε).trans (map_zero _).symm)).trans (map_zero _).symm)
      have h2 : HomologicalComplex.homologyMap p₂ 0 (HomologicalComplex.homologyMap M.f 0 x) = 0 := by
        have hB_eq : (singH₀IsoZ (X := B)).hom ((hIsoB 0).inv
            (HomologicalComplex.homologyMap p₂ 0 (HomologicalComplex.homologyMap M.f 0 x))) =
            - singH₀ε Bool (eAB.hom (hIsoInf.inv x)) := by
          have hs := ConcreteCategory.congr_hom hSnd x
          change (singH₀IsoZ (X := B)).hom ((hIsoB 0).inv
            ((HomologicalComplex.homologyMap M.f 0 ≫ HomologicalComplex.homologyMap p₂ 0) x)) = _
          rw [hs]
          change (singH₀IsoZ (X := B)).hom ((hIsoB 0).inv
            (- (hIsoB 0).hom (singHMap iR 0 (hIsoInf.inv x)))) = _
          rw [map_neg, map_neg]
          have hinv : (hIsoB 0).inv ((hIsoB 0).hom (singHMap iR 0 (hIsoInf.inv x))) =
              singHMap iR 0 (hIsoInf.inv x) :=
            ConcreteCategory.congr_hom (hIsoB 0).hom_inv_id (singHMap iR 0 (hIsoInf.inv x))
          rw [hinv]
          have hε1 := ConcreteCategory.congr_hom (singHMap_comp_ε iR) (hIsoInf.inv x)
          have hε2 := ConcreteCategory.congr_hom hεAB (hIsoInf.inv x)
          exact congrArg (- ·) (hε1.trans hε2)
        have hinj1 := (AddCommGrpCat.mono_iff_injective (singH₀IsoZ (X := B)).hom).mp inferInstance
        have hinj2 := (AddCommGrpCat.mono_iff_injective (hIsoB 0).inv).mp inferInstance
        exact hinj2 ((hinj1 ((hB_eq.trans (by rw [hε, neg_zero])).trans (map_zero _).symm)).trans (map_zero _).symm)
      -- Use `biprod.total` pushed forward by `homologyMap`: `H(p₁) ≫ H(i₁) + H(p₂) ≫ H(i₂) = 𝟙`!
      have htot : HomologicalComplex.homologyMap p₁ 0 ≫ HomologicalComplex.homologyMap i₁ 0 +
          HomologicalComplex.homologyMap p₂ 0 ≫ HomologicalComplex.homologyMap i₂ 0 =
          𝟙 (M.X₂.homology 0) := by
        rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
          ← HomologicalComplex.homologyMap_add]
        have hbt : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 M.X₂ := biprod.total
        rw [hbt, HomologicalComplex.homologyMap_id]
      have hxid := ConcreteCategory.congr_hom htot (HomologicalComplex.homologyMap M.f 0 x)
      have hsum : HomologicalComplex.homologyMap i₁ 0
            (HomologicalComplex.homologyMap p₁ 0 (HomologicalComplex.homologyMap M.f 0 x)) +
          HomologicalComplex.homologyMap i₂ 0
            (HomologicalComplex.homologyMap p₂ 0 (HomologicalComplex.homologyMap M.f 0 x)) =
          HomologicalComplex.homologyMap M.f 0 x := hxid
      rw [h1, h2, map_zero, map_zero, add_zero] at hsum
      exact hsum.symm
  -- Now `δ : M.X₃.homology 1 ⟶ M.X₁.homology 0` is mono onto `ker(H_0(M.f)) ≅ ker(ε_Bool) ≅ ℤ`!
  have hδ_mono : Mono (hM.δ 1 0 rfl) := by
    rw [AddCommGrpCat.mono_iff_injective]
    intro x y hxy
    have hsub : hM.δ 1 0 rfl (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hex := hM.homology_exact₃ 1 0 rfl
    rw [ShortComplex.ab_exact_iff] at hex
    obtain ⟨b, hb⟩ := hex (x - y) hsub
    have hb0 : b = 0 := eq_zero_of_isZero hMid1Zero b
    rw [hb0, map_zero] at hb
    exact sub_eq_zero.mp hb.symm
  let φ : M.X₃.homology 1 ⟶ ZAb₀ :=
    hM.δ 1 0 rfl ≫ hIsoInf.inv ≫ eAB.hom ≫ singH₀IsoBoolBiprod.hom ≫ biprod.fst
  have hφ_iso : IsIso φ := by
    have hmono : Mono φ := by
      rw [AddCommGrpCat.mono_iff_injective]
      intro x y hxy
      have hsub : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hε0 : singH₀ε Bool (eAB.hom (hIsoInf.inv (hM.δ 1 0 rfl (x - y)))) = 0 := by
        rw [← hker_iff]
        exact ConcreteCategory.congr_hom (hM.δ_comp 1 0 rfl) (x - y)
      have hex := singH₀Bool_shortExact.exact
      rw [ShortComplex.ab_exact_iff] at hex
      obtain ⟨z, hz⟩ := hex (eAB.hom (hIsoInf.inv (hM.δ 1 0 rfl (x - y)))) hε0
      have hz0 : z = 0 := by
        have hrec := congrArg (singH₀IsoBoolBiprod.hom ≫ biprod.fst) hz
        have hlhs : (singH₀IsoBoolBiprod.hom ≫ biprod.fst) (singH₀BoolKernel z) = z := by
          have := ConcreteCategory.congr_hom
            (show singH₀BoolKernel ≫ (singH₀IsoBoolBiprod.hom ≫ biprod.fst) = 𝟙 ZAb₀ by
              rw [singH₀BoolKernel, Category.assoc, ← Category.assoc singH₀IsoBoolBiprod.inv,
                singH₀IsoBoolBiprod.inv_hom_id, Category.id_comp, biprod.lift_fst]) z
          simpa using this
        rw [hlhs] at hrec
        exact hrec.trans hsub
      rw [hz0, map_zero] at hz
      have hinj1 := (AddCommGrpCat.mono_iff_injective eAB.hom).mp inferInstance
      have hinj2 := (AddCommGrpCat.mono_iff_injective hIsoInf.inv).mp inferInstance
      have hinj3 := (AddCommGrpCat.mono_iff_injective (hM.δ 1 0 rfl)).mp hδ_mono
      have h1 : hIsoInf.inv (hM.δ 1 0 rfl (x - y)) = 0 := hinj1 (hz.symm.trans (map_zero _).symm)
      have h2 : hM.δ 1 0 rfl (x - y) = 0 := hinj2 (h1.trans (map_zero _).symm)
      exact sub_eq_zero.mp (hinj3 (h2.trans (map_zero _).symm))
    have hepi : Epi φ := by
      rw [AddCommGrpCat.epi_iff_surjective]
      intro z
      let x1 : M.X₁.homology 0 := hIsoInf.hom (eAB.inv (singH₀BoolKernel z))
      have hx1_ker : HomologicalComplex.homologyMap M.f 0 x1 = 0 := by
        rw [hker_iff]
        have h1 : hIsoInf.inv x1 = eAB.inv (singH₀BoolKernel z) :=
          ConcreteCategory.congr_hom hIsoInf.hom_inv_id (eAB.inv (singH₀BoolKernel z))
        have h2 : eAB.hom (eAB.inv (singH₀BoolKernel z)) = singH₀BoolKernel z :=
          ConcreteCategory.congr_hom eAB.inv_hom_id (singH₀BoolKernel z)
        rw [h1, h2]
        exact ConcreteCategory.congr_hom singH₀BoolKernel_comp_ε z
      have hex := hM.homology_exact₁ 1 0 rfl
      rw [ShortComplex.ab_exact_iff] at hex
      obtain ⟨w, hw⟩ := hex x1 hx1_ker
      refine ⟨w, ?_⟩
      change (singH₀IsoBoolBiprod.hom ≫ biprod.fst) (eAB.hom (hIsoInf.inv (hM.δ 1 0 rfl w))) = z
      rw [hw]
      have h1 : hIsoInf.inv x1 = eAB.inv (singH₀BoolKernel z) :=
        ConcreteCategory.congr_hom hIsoInf.hom_inv_id (eAB.inv (singH₀BoolKernel z))
      have h2 : eAB.hom (eAB.inv (singH₀BoolKernel z)) = singH₀BoolKernel z :=
        ConcreteCategory.congr_hom eAB.inv_hom_id (singH₀BoolKernel z)
      rw [h1, h2]
      have := ConcreteCategory.congr_hom
        (show singH₀BoolKernel ≫ (singH₀IsoBoolBiprod.hom ≫ biprod.fst) = 𝟙 ZAb₀ by
          rw [singH₀BoolKernel, Category.assoc, ← Category.assoc singH₀IsoBoolBiprod.inv,
            singH₀IsoBoolBiprod.inv_hom_id, Category.id_comp, biprod.lift_fst]) z
      simpa using this
    exact isIso_of_mono_of_epi φ
  exact hIsoSup.symm.trans (asIso φ)

/-! ### Finite Disjoint Clopen Decomposition of Relative Singular Homology -/

/-- Every singular `n`-simplex in a topological space `B` has connected image, hence if `B` is
covered by pairwise disjoint open sets `{U_i}_{i : ι}`, every simplex lands in a UNIQUE `U_i`! -/
lemma existsUnique_clopen_of_simplex {X : Type} [TopologicalSpace X] {B : Set X}
    {ι : Type} (U : ι → Set X)
    (_hsub : ∀ i, U i ⊆ B)
    (hcov : ∀ b : B, ∃ i, b.1 ∈ U i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hopen : ∀ i, IsOpen ((Subtype.val : B → X) ⁻¹' U i))
    {m : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj (TopCat.of B)).obj m) :
    ∃! i : ι, Set.range (TopCat.toSSetObjEquiv (TopCat.of B) m σ) ⊆ (Subtype.val : B → X) ⁻¹' U i := by
  let f := TopCat.toSSetObjEquiv (TopCat.of B) m σ
  let v0 : StdSimplex ℝ (Fin (m.unop.len + 1)) := StdSimplex.single (R := ℝ) (0 : Fin (m.unop.len + 1))
  obtain ⟨i, hi⟩ := hcov (f v0)
  refine ⟨i, ?_, fun j hj => ?_⟩
  · -- Connectedness of `StdSimplex` forces `range f ⊆ val ⁻¹' U i`!
    have hclopen : IsClopen ((Subtype.val : B → X) ⁻¹' U i) := by
      refine ⟨?_, hopen i⟩
      rw [← isOpen_compl_iff]
      have hcompl : ((Subtype.val : B → X) ⁻¹' U i)ᶜ =
          ⋃ (j : ι) (_ : j ≠ i), (Subtype.val : B → X) ⁻¹' U j := by
        ext b
        simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion]
        constructor
        · intro hbi
          obtain ⟨j, hbj⟩ := hcov b
          exact ⟨j, fun hji => hbi (hji ▸ hbj), hbj⟩
        · rintro ⟨j, hji, hbj⟩ hbi
          exact (hdisj j i hji).le_bot ⟨hbj, hbi⟩
      rw [hcompl]
      exact isOpen_iUnion fun j => isOpen_iUnion fun _ => hopen j
    have hpre_clopen : IsClopen (f ⁻¹' ((Subtype.val : B → X) ⁻¹' U i)) :=
      hclopen.preimage f.continuous
    have hne : (f ⁻¹' ((Subtype.val : B → X) ⁻¹' U i)).Nonempty := ⟨v0, hi⟩
    have huniv : f ⁻¹' ((Subtype.val : B → X) ⁻¹' U i) = Set.univ :=
      hpre_clopen.eq_univ hne
    rintro _ ⟨x, rfl⟩
    have : x ∈ f ⁻¹' ((Subtype.val : B → X) ⁻¹' U i) := by rw [huniv]; trivial
    exact this
  · by_contra hji
    have hvj : (f v0).1 ∈ U j := hj ⟨v0, rfl⟩
    exact (hdisj j i hji).le_bot ⟨hvj, hi⟩

/-- Base chain map `C_*(B) ⟶ C_*(U_i)` projecting onto simplices landing in `U_i`. -/
def relHDisjointClopenProjBase {X : Type} [TopologicalSpace X] {B : Set X}
    {ι : Type} (U : ι → Set X)
    (hsub : ∀ i, U i ⊆ B)
    (hcov : ∀ b : B, ∃ i, b.1 ∈ U i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hopen : ∀ i, IsOpen ((Subtype.val : B → X) ⁻¹' U i))
    (i : ι) :
    ((TopCat.toSSet.obj (TopCat.of B)).chainComplex ZAb₀) ⟶
      ((TopCat.toSSet.obj (TopCat.of (U i))).chainComplex ZAb₀) :=
  let liftB : ∀ {k : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of B)).obj (op (SimplexCategory.mk k))),
      Set.range (TopCat.toSSetObjEquiv (TopCat.of B) (op (SimplexCategory.mk k)) σ) ⊆
        (Subtype.val : B → X) ⁻¹' U i →
      (TopCat.toSSet.obj (TopCat.of (U i))).obj (op (SimplexCategory.mk k)) := fun σ hσ =>
    (TopCat.toSSetObjEquiv (TopCat.of (U i)) _).symm
      ⟨fun x => ⟨(TopCat.toSSetObjEquiv (TopCat.of B) _ σ x).1, hσ ⟨x, rfl⟩⟩,
       Continuous.subtype_mk
         (continuous_subtype_val.comp (TopCat.toSSetObjEquiv (TopCat.of B) _ σ).continuous) _⟩
  have hliftB_face : ∀ {k : ℕ} (j : Fin (k + 2))
      (σ : (TopCat.toSSet.obj (TopCat.of B)).obj (op (SimplexCategory.mk (k + 1))))
      (hσ : Set.range (TopCat.toSSetObjEquiv (TopCat.of B) (op (SimplexCategory.mk (k + 1))) σ) ⊆
        (Subtype.val : B → X) ⁻¹' U i)
      (hδ : Set.range (TopCat.toSSetObjEquiv (TopCat.of B) (op (SimplexCategory.mk k))
          ((TopCat.toSSet.obj (TopCat.of B)).δ j σ)) ⊆ (Subtype.val : B → X) ⁻¹' U i),
      (TopCat.toSSet.obj (TopCat.of (U i))).δ j (liftB σ hσ) =
        liftB ((TopCat.toSSet.obj (TopCat.of B)).δ j σ) hδ := by
    intro k j σ hσ hδ
    apply (TopCat.toSSetObjEquiv (TopCat.of (U i)) (op (SimplexCategory.mk k))).injective
    ext x
    rfl
  { f := fun n => Sigma.desc fun σ =>
      if hσ : Set.range (TopCat.toSSetObjEquiv (TopCat.of B) (op (SimplexCategory.mk n)) σ) ⊆
          (Subtype.val : B → X) ⁻¹' U i then
        (TopCat.toSSet.obj (TopCat.of (U i))).ιChainComplex (liftB σ hσ)
      else (0 : ZAb₀ ⟶ ((TopCat.toSSet.obj (TopCat.of (U i))).chainComplex ZAb₀).X n)
    comm' := fun m n hmn => by
      have hm : n + 1 = m := hmn
      subst hm
      apply SSet.chainComplex_hom_ext
      intro σ
      have hev : (TopCat.toSSet.obj (TopCat.of B)).ιChainComplex σ ≫
          (Sigma.desc fun τ =>
            if hτ : Set.range (TopCat.toSSetObjEquiv (TopCat.of B) (op (SimplexCategory.mk (n + 1))) τ) ⊆
                (Subtype.val : B → X) ⁻¹' U i then
              (TopCat.toSSet.obj (TopCat.of (U i))).ιChainComplex (liftB τ hτ)
            else (0 : ZAb₀ ⟶ ((TopCat.toSSet.obj (TopCat.of (U i))).chainComplex ZAb₀).X (n + 1))) =
          if hσ : Set.range (TopCat.toSSetObjEquiv (TopCat.of B) (op (SimplexCategory.mk (n + 1))) σ) ⊆
              (Subtype.val : B → X) ⁻¹' U i then
            (TopCat.toSSet.obj (TopCat.of (U i))).ιChainComplex (liftB σ hσ)
          else 0 := by
        change Sigma.ι (fun _ => ZAb₀) σ ≫ Sigma.desc _ = _
        exact Sigma.ι_comp_desc _ _
      change ((TopCat.toSSet.obj (TopCat.of B)).ιChainComplex σ ≫ Sigma.desc _) ≫
          ((TopCat.toSSet.obj (TopCat.of (U i))).chainComplex ZAb₀).d (n + 1) n =
        ((TopCat.toSSet.obj (TopCat.of B)).ιChainComplex σ ≫
          ((TopCat.toSSet.obj (TopCat.of B)).chainComplex ZAb₀).d (n + 1) n) ≫ Sigma.desc _
      rw [hev, SSet.ιChainComplex_d, Preadditive.sum_comp]
      by_cases hσ : Set.range (TopCat.toSSetObjEquiv (TopCat.of B) (op (SimplexCategory.mk (n + 1))) σ) ⊆
          (Subtype.val : B → X) ⁻¹' U i
      · simp only [hσ, ↓reduceDIte]
        rw [SSet.ιChainComplex_d]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Preadditive.zsmul_comp]
        congr 1
        have hδ : Set.range (TopCat.toSSetObjEquiv (TopCat.of B) (op (SimplexCategory.mk n))
            ((TopCat.toSSet.obj (TopCat.of B)).δ j σ)) ⊆ (Subtype.val : B → X) ⁻¹' U i := by
          rintro _ ⟨x, rfl⟩
          exact hσ ⟨_, rfl⟩
        have hev' : (TopCat.toSSet.obj (TopCat.of B)).ιChainComplex
            ((TopCat.toSSet.obj (TopCat.of B)).δ j σ) ≫ Sigma.desc (fun τ =>
              if hτ : Set.range (TopCat.toSSetObjEquiv (TopCat.of B) (op (SimplexCategory.mk n)) τ) ⊆
                  (Subtype.val : B → X) ⁻¹' U i then
                (TopCat.toSSet.obj (TopCat.of (U i))).ιChainComplex (liftB τ hτ)
              else (0 : ZAb₀ ⟶ ((TopCat.toSSet.obj (TopCat.of (U i))).chainComplex ZAb₀).X n)) =
            (TopCat.toSSet.obj (TopCat.of (U i))).ιChainComplex
              (liftB ((TopCat.toSSet.obj (TopCat.of B)).δ j σ) hδ) := by
          change Sigma.ι (fun _ => ZAb₀) _ ≫ Sigma.desc _ = _
          rw [Sigma.ι_comp_desc]
          simp only [hδ, ↓reduceDIte]
        rw [hev', hliftB_face j σ hσ hδ]
      · simp only [hσ, ↓reduceDIte, Limits.zero_comp]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Preadditive.zsmul_comp]
        have hδ : ¬ Set.range (TopCat.toSSetObjEquiv (TopCat.of B) (op (SimplexCategory.mk n))
            ((TopCat.toSSet.obj (TopCat.of B)).δ j σ)) ⊆ (Subtype.val : B → X) ⁻¹' U i := by
          intro hsub_δ
          obtain ⟨i', hi', _⟩ := existsUnique_clopen_of_simplex U hsub hcov hdisj hopen σ
          have hne : i' ≠ i := fun h => hσ (h ▸ hi')
          have hv0_in_i : (TopCat.toSSetObjEquiv (TopCat.of B) (op (SimplexCategory.mk n))
              ((TopCat.toSSet.obj (TopCat.of B)).δ j σ)
              (StdSimplex.single (R := ℝ) (0 : Fin (n + 1)))).1 ∈ U i :=
            hsub_δ ⟨StdSimplex.single (R := ℝ) (0 : Fin (n + 1)), rfl⟩
          have hv0_in_i' : (TopCat.toSSetObjEquiv (TopCat.of B) (op (SimplexCategory.mk n))
              ((TopCat.toSSet.obj (TopCat.of B)).δ j σ)
              (StdSimplex.single (R := ℝ) (0 : Fin (n + 1)))).1 ∈ U i' :=
            hi' ⟨_, rfl⟩
          exact (hdisj i' i hne).le_bot ⟨hv0_in_i', hv0_in_i⟩
        have hev' : (TopCat.toSSet.obj (TopCat.of B)).ιChainComplex
            ((TopCat.toSSet.obj (TopCat.of B)).δ j σ) ≫ Sigma.desc (fun τ =>
              if hτ : Set.range (TopCat.toSSetObjEquiv (TopCat.of B) (op (SimplexCategory.mk n)) τ) ⊆
                  (Subtype.val : B → X) ⁻¹' U i then
                (TopCat.toSSet.obj (TopCat.of (U i))).ιChainComplex (liftB τ hτ)
              else (0 : ZAb₀ ⟶ ((TopCat.toSSet.obj (TopCat.of (U i))).chainComplex ZAb₀).X n)) = 0 := by
          change Sigma.ι (fun _ => ZAb₀) _ ≫ Sigma.desc _ = 0
          rw [Sigma.ι_comp_desc]
          simp only [hδ, ↓reduceDIte]
        rw [hev', smul_zero] }

/-- **Finite Disjoint Clopen Splitting Projection**: `C_*(B, A) ⟶ C_*(U_i, A ∩ U_i)`. -/
def relHDisjointClopenProj {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B)
    {ι : Type} (U : ι → Set X)
    (hsub : ∀ i, U i ⊆ B)
    (hcov : ∀ b : B, ∃ i, b.1 ∈ U i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hopen : ∀ i, IsOpen ((Subtype.val : B → X) ⁻¹' U i))
    (i : ι) :
    (topSSetPair hAB).chainComplex ZAb₀ ⟶
      (topSSetPair (Set.inter_subset_right : A ∩ U i ⊆ U i)).chainComplex ZAb₀ := by
  let P := topSSetPair hAB
  let Pi := topSSetPair (Set.inter_subset_right : A ∩ U i ⊆ U i)
  let pB := relHDisjointClopenProjBase U hsub hcov hdisj hopen i
  have hcond : SSet.chainComplexMap P.hom ZAb₀ ≫ (pB ≫ Pi.chainComplexπ ZAb₀) = 0 := by
    apply HomologicalComplex.hom_ext
    intro n
    apply SSet.chainComplex_hom_ext
    intro σ
    let σA : (TopCat.toSSet.obj (TopCat.of A)).obj (op (SimplexCategory.mk n)) := σ
    let σB : (TopCat.toSSet.obj (TopCat.of B)).obj (op (SimplexCategory.mk n)) :=
      (TopCat.toSSet.map (topSubIncl hAB)).app (op (SimplexCategory.mk n)) σA
    have him : (TopCat.toSSet.obj (TopCat.of A)).ιChainComplex σA ≫
        (SSet.chainComplexMap P.hom ZAb₀).f n =
        (TopCat.toSSet.obj (TopCat.of B)).ιChainComplex σB :=
      SSet.ι_chainComplexMap_f (X := TopCat.toSSet.obj (TopCat.of A))
        (Y := TopCat.toSSet.obj (TopCat.of B)) (f := P.hom) (R := ZAb₀) σA
    have hstep1 : ((TopCat.toSSet.obj (TopCat.of A)).ιChainComplex σA ≫
        (SSet.chainComplexMap P.hom ZAb₀).f n) ≫ (pB.f n ≫ (Pi.chainComplexπ ZAb₀).f n) =
        ((TopCat.toSSet.obj (TopCat.of B)).ιChainComplex σB ≫ pB.f n) ≫
          (Pi.chainComplexπ ZAb₀).f n :=
      (congrArg (· ≫ (pB.f n ≫ (Pi.chainComplexπ ZAb₀).f n)) him).trans (Category.assoc _ _ _).symm
    have hrhs0 : ((TopCat.toSSet.obj (TopCat.of A)).ιChainComplex σA ≫
        (0 : P.left.chainComplex ZAb₀ ⟶ Pi.chainComplex ZAb₀).f n) = 0 := Limits.comp_zero
    refine hstep1.trans (Eq.trans ?_ hrhs0.symm)
    have hev : (TopCat.toSSet.obj (TopCat.of B)).ιChainComplex σB ≫ pB.f n =
        if hσ : Set.range (TopCat.toSSetObjEquiv (TopCat.of B) (op (SimplexCategory.mk n)) σB) ⊆
            (Subtype.val : B → X) ⁻¹' U i then
          (TopCat.toSSet.obj (TopCat.of (U i))).ιChainComplex
            ((TopCat.toSSetObjEquiv (TopCat.of (U i)) _).symm
              ⟨fun x => ⟨(TopCat.toSSetObjEquiv (TopCat.of B) _ σB x).1, hσ ⟨x, rfl⟩⟩,
               Continuous.subtype_mk
                 (continuous_subtype_val.comp (TopCat.toSSetObjEquiv (TopCat.of B) _ σB).continuous) _⟩)
        else 0 := by
      change Sigma.ι (fun _ => ZAb₀) σB ≫ Sigma.desc _ = _
      exact Sigma.ι_comp_desc _ _
    rw [hev]
    by_cases hσ : Set.range (TopCat.toSSetObjEquiv (TopCat.of B) (op (SimplexCategory.mk n)) σB) ⊆
        (Subtype.val : B → X) ⁻¹' U i
    · simp only [hσ, ↓reduceDIte]
      let σAU : (TopCat.toSSet.obj (TopCat.of (A ∩ U i : Set X))).obj (op (SimplexCategory.mk n)) :=
        (TopCat.toSSetObjEquiv (TopCat.of (A ∩ U i : Set X)) _).symm
          ⟨fun x => ⟨(TopCat.toSSetObjEquiv (TopCat.of A) _ σA x).1,
              (TopCat.toSSetObjEquiv (TopCat.of A) _ σA x).2, hσ ⟨x, rfl⟩⟩,
           Continuous.subtype_mk
             (continuous_subtype_val.comp (TopCat.toSSetObjEquiv (TopCat.of A) _ σA).continuous) _⟩
      have hlift_eq :
          ((TopCat.toSSetObjEquiv (TopCat.of (U i)) _).symm
            ⟨fun x => ⟨(TopCat.toSSetObjEquiv (TopCat.of B) _ σB x).1, hσ ⟨x, rfl⟩⟩,
             Continuous.subtype_mk
               (continuous_subtype_val.comp (TopCat.toSSetObjEquiv (TopCat.of B) _ σB).continuous) _⟩) =
          (Pi.hom.app (op (SimplexCategory.mk n))) σAU := by
        apply (TopCat.toSSetObjEquiv (TopCat.of (U i)) (op (SimplexCategory.mk n))).injective
        ext x; rfl
      have hι : (TopCat.toSSet.obj (TopCat.of (A ∩ U i : Set X))).ιChainComplex σAU ≫
          (SSet.chainComplexMap Pi.hom ZAb₀).f n =
          (TopCat.toSSet.obj (TopCat.of (U i))).ιChainComplex (Pi.hom.app (op (SimplexCategory.mk n)) σAU) :=
        SSet.ι_chainComplexMap_f (X := TopCat.toSSet.obj (TopCat.of (A ∩ U i : Set X)))
          (Y := TopCat.toSSet.obj (TopCat.of (U i))) (f := Pi.hom) (R := ZAb₀) σAU
      have hcond_i : (SSet.chainComplexMap Pi.hom ZAb₀).f n ≫ (Pi.chainComplexπ ZAb₀).f n = 0 :=
        SSetPair.chainComplex_condition_f Pi ZAb₀ n
      rw [hlift_eq]
      exact (congrArg (· ≫ (Pi.chainComplexπ ZAb₀).f n) hι.symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hcond_i).trans Limits.comp_zero))
    · simp only [hσ, ↓reduceDIte]
      exact Limits.zero_comp
  exact (P.isColimitCokernelCoforkChainComplex ZAb₀).desc (CokernelCofork.ofπ _ hcond)

lemma chainComplexπ_comp_relHDisjointClopenProj {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B)
    {ι : Type} (U : ι → Set X)
    (hsub : ∀ i, U i ⊆ B)
    (hcov : ∀ b : B, ∃ i, b.1 ∈ U i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hopen : ∀ i, IsOpen ((Subtype.val : B → X) ⁻¹' U i))
    (i : ι) :
    (topSSetPair hAB).chainComplexπ ZAb₀ ≫
      relHDisjointClopenProj hAB U hsub hcov hdisj hopen i =
    relHDisjointClopenProjBase U hsub hcov hdisj hopen i ≫
      (topSSetPair (Set.inter_subset_right : A ∩ U i ⊆ U i)).chainComplexπ ZAb₀ :=
  ((topSSetPair hAB).isColimitCokernelCoforkChainComplex ZAb₀).fac _ WalkingParallelPair.one

/-- Inclusion chain map `C_*(U_i, A ∩ U_i) ⟶ C_*(B, A)`. -/
def relHDisjointClopenIncl {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B)
    {ι : Type} (U : ι → Set X) (hsub : ∀ i, U i ⊆ B) (i : ι) :
    (topSSetPair (Set.inter_subset_right : A ∩ U i ⊆ U i)).chainComplex ZAb₀ ⟶
      (topSSetPair hAB).chainComplex ZAb₀ :=
  SSetPair.chainComplexMap
    (topSSetPairHom (Set.inter_subset_right : A ∩ U i ⊆ U i) hAB Set.inter_subset_left (hsub i)) ZAb₀

/-- Orthogonal idempotents on `C_*(B, A)`: `incl_i ≫ proj_j = if i = j then 𝟙 else 0`! -/
lemma relHDisjointClopen_incl_comp_proj {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B)
    {ι : Type} [DecidableEq ι] (U : ι → Set X)
    (hsub : ∀ i, U i ⊆ B)
    (hcov : ∀ b : B, ∃ i, b.1 ∈ U i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hopen : ∀ i, IsOpen ((Subtype.val : B → X) ⁻¹' U i))
    (i j : ι) :
    relHDisjointClopenIncl hAB U hsub i ≫
      relHDisjointClopenProj hAB U hsub hcov hdisj hopen j =
      if h : i = j then eqToHom (by subst h; rfl) else 0 := by
  let P := topSSetPair hAB
  let Pi := topSSetPair (Set.inter_subset_right : A ∩ U i ⊆ U i)
  let Pj := topSSetPair (Set.inter_subset_right : A ∩ U j ⊆ U j)
  have : Epi (Pi.chainComplexπ ZAb₀) := (Pi.shortExact_chainComplexShortComplex ZAb₀).epi_g
  rw [← cancel_epi (Pi.chainComplexπ ZAb₀)]
  have hnat : Pi.chainComplexπ ZAb₀ ≫ relHDisjointClopenIncl hAB U hsub i =
      SSet.chainComplexMap (TopCat.toSSet.map (topSubIncl (hsub i))) ZAb₀ ≫ P.chainComplexπ ZAb₀ :=
    (((SSetPair.chainComplexFunctorπ.{0} AddCommGrpCat.{0}).app ZAb₀).naturality
      (topSSetPairHom Set.inter_subset_right hAB Set.inter_subset_left (hsub i))).symm
  have hfac := chainComplexπ_comp_relHDisjointClopenProj hAB U hsub hcov hdisj hopen j
  have hlhs : Pi.chainComplexπ ZAb₀ ≫ relHDisjointClopenIncl hAB U hsub i ≫
      relHDisjointClopenProj hAB U hsub hcov hdisj hopen j =
      SSet.chainComplexMap (TopCat.toSSet.map (topSubIncl (hsub i))) ZAb₀ ≫
        (relHDisjointClopenProjBase U hsub hcov hdisj hopen j ≫ Pj.chainComplexπ ZAb₀) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ relHDisjointClopenProj hAB U hsub hcov hdisj hopen j) hnat).trans
        ((Category.assoc _ _ _).trans
          (congrArg (SSet.chainComplexMap (TopCat.toSSet.map (topSubIncl (hsub i))) ZAb₀ ≫ ·) hfac)))
  refine hlhs.trans ?_
  apply HomologicalComplex.hom_ext
  intro n
  apply SSet.chainComplex_hom_ext
  intro σ
  let σU : (TopCat.toSSet.obj (TopCat.of (U i))).obj (op (SimplexCategory.mk n)) := σ
  let σB : (TopCat.toSSet.obj (TopCat.of B)).obj (op (SimplexCategory.mk n)) :=
    (TopCat.toSSet.map (topSubIncl (hsub i))).app (op (SimplexCategory.mk n)) σU
  have him : (TopCat.toSSet.obj (TopCat.of (U i))).ιChainComplex σU ≫
      (SSet.chainComplexMap (TopCat.toSSet.map (topSubIncl (hsub i))) ZAb₀).f n =
      (TopCat.toSSet.obj (TopCat.of B)).ιChainComplex σB :=
    SSet.ι_chainComplexMap_f (X := TopCat.toSSet.obj (TopCat.of (U i)))
      (Y := TopCat.toSSet.obj (TopCat.of B))
      (f := TopCat.toSSet.map (topSubIncl (hsub i))) (R := ZAb₀) σU
  have hstep1 : (TopCat.toSSet.obj (TopCat.of (U i))).ιChainComplex σU ≫
      (SSet.chainComplexMap (TopCat.toSSet.map (topSubIncl (hsub i))) ZAb₀ ≫
        relHDisjointClopenProjBase U hsub hcov hdisj hopen j ≫ Pj.chainComplexπ ZAb₀).f n =
      ((TopCat.toSSet.obj (TopCat.of B)).ιChainComplex σB ≫
        (relHDisjointClopenProjBase U hsub hcov hdisj hopen j).f n) ≫ (Pj.chainComplexπ ZAb₀).f n := by
    change (TopCat.toSSet.obj (TopCat.of (U i))).ιChainComplex σU ≫
      ((SSet.chainComplexMap (TopCat.toSSet.map (topSubIncl (hsub i))) ZAb₀).f n ≫
        ((relHDisjointClopenProjBase U hsub hcov hdisj hopen j).f n ≫ (Pj.chainComplexπ ZAb₀).f n)) = _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) him).trans (Category.assoc _ _ _).symm)
  refine hstep1.trans ?_
  have hev : (TopCat.toSSet.obj (TopCat.of B)).ιChainComplex σB ≫
      (relHDisjointClopenProjBase U hsub hcov hdisj hopen j).f n =
      if hτ : Set.range (TopCat.toSSetObjEquiv (TopCat.of B) (op (SimplexCategory.mk n)) σB) ⊆
          (Subtype.val : B → X) ⁻¹' U j then
        (TopCat.toSSet.obj (TopCat.of (U j))).ιChainComplex
          ((TopCat.toSSetObjEquiv (TopCat.of (U j)) _).symm
            ⟨fun x => ⟨(TopCat.toSSetObjEquiv (TopCat.of B) _ σB x).1, hτ ⟨x, rfl⟩⟩,
             Continuous.subtype_mk
               (continuous_subtype_val.comp (TopCat.toSSetObjEquiv (TopCat.of B) _ σB).continuous) _⟩)
      else 0 := by
    change Sigma.ι (fun _ => ZAb₀) σB ≫ Sigma.desc _ = _
    exact Sigma.ι_comp_desc _ _
  rw [hev]
  by_cases hij : i = j
  · subst hij
    have hmem : Set.range (TopCat.toSSetObjEquiv (TopCat.of B) (op (SimplexCategory.mk n)) σB) ⊆
        (Subtype.val : B → X) ⁻¹' U i := by
      rintro _ ⟨x, rfl⟩
      exact (TopCat.toSSetObjEquiv (TopCat.of (U i)) (op (SimplexCategory.mk n)) σU x).2
    simp only [hmem, ↓reduceDIte, eqToHom_refl]
    congr 2
  · have hnmem : ¬ Set.range (TopCat.toSSetObjEquiv (TopCat.of B) (op (SimplexCategory.mk n)) σB) ⊆
        (Subtype.val : B → X) ⁻¹' U j := by
      intro hmem
      have hi_mem : (TopCat.toSSetObjEquiv (TopCat.of B) (op (SimplexCategory.mk n)) σB
          (StdSimplex.single (R := ℝ) (0 : Fin (n + 1)))).1 ∈ U i :=
        (TopCat.toSSetObjEquiv (TopCat.of (U i)) (op (SimplexCategory.mk n)) σU
          (StdSimplex.single (R := ℝ) (0 : Fin (n + 1)))).2
      have hj_mem : (TopCat.toSSetObjEquiv (TopCat.of B) (op (SimplexCategory.mk n)) σB
          (StdSimplex.single (R := ℝ) (0 : Fin (n + 1)))).1 ∈ U j :=
        hmem ⟨StdSimplex.single (R := ℝ) (0 : Fin (n + 1)), rfl⟩
      exact (hdisj i j hij).le_bot ⟨hi_mem, hj_mem⟩
    simp only [hij, hnmem, ↓reduceDIte]
    exact Limits.zero_comp.trans Limits.comp_zero.symm

/-- Resolution of the identity on `C_*(B, A)`: `∑ i, proj_i ≫ incl_i = 𝟙`! -/
lemma relHDisjointClopen_sum_proj_comp_incl {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B)
    {ι : Type} [Fintype ι] (U : ι → Set X)
    (hsub : ∀ i, U i ⊆ B)
    (hcov : ∀ b : B, ∃ i, b.1 ∈ U i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hopen : ∀ i, IsOpen ((Subtype.val : B → X) ⁻¹' U i)) :
    ∑ i : ι, relHDisjointClopenProj hAB U hsub hcov hdisj hopen i ≫
      relHDisjointClopenIncl hAB U hsub i = 𝟙 ((topSSetPair hAB).chainComplex ZAb₀) := by
  let P := topSSetPair hAB
  have : Epi (P.chainComplexπ ZAb₀) := (P.shortExact_chainComplexShortComplex ZAb₀).epi_g
  rw [← cancel_epi (P.chainComplexπ ZAb₀), Category.comp_id, Preadditive.comp_sum]
  apply HomologicalComplex.hom_ext
  intro n
  apply SSet.chainComplex_hom_ext
  intro σ
  let σB : (TopCat.toSSet.obj (TopCat.of B)).obj (op (SimplexCategory.mk n)) := σ
  obtain ⟨i₀, hi₀, huniq⟩ := existsUnique_clopen_of_simplex U hsub hcov hdisj hopen σB
  have hsum_f : ((∑ i : ι, P.chainComplexπ ZAb₀ ≫
        relHDisjointClopenProj hAB U hsub hcov hdisj hopen i ≫
          relHDisjointClopenIncl hAB U hsub i).f n) =
      ∑ i : ι, (P.chainComplexπ ZAb₀ ≫
        relHDisjointClopenProj hAB U hsub hcov hdisj hopen i ≫
          relHDisjointClopenIncl hAB U hsub i).f n :=
    map_sum (HomologicalComplex.eval AddCommGrpCat.{0} (ComplexShape.down ℕ) n).mapAddHom _ _
  rw [hsum_f, Preadditive.comp_sum]
  rw [Finset.sum_eq_single i₀]
  · have hfac := chainComplexπ_comp_relHDisjointClopenProj hAB U hsub hcov hdisj hopen i₀
    have hnat : (topSSetPair (Set.inter_subset_right : A ∩ U i₀ ⊆ U i₀)).chainComplexπ ZAb₀ ≫
        relHDisjointClopenIncl hAB U hsub i₀ =
        SSet.chainComplexMap (TopCat.toSSet.map (topSubIncl (hsub i₀))) ZAb₀ ≫ P.chainComplexπ ZAb₀ :=
      (((SSetPair.chainComplexFunctorπ.{0} AddCommGrpCat.{0}).app ZAb₀).naturality
        (topSSetPairHom Set.inter_subset_right hAB Set.inter_subset_left (hsub i₀))).symm
    have hcomp_i0 : P.chainComplexπ ZAb₀ ≫ relHDisjointClopenProj hAB U hsub hcov hdisj hopen i₀ ≫
        relHDisjointClopenIncl hAB U hsub i₀ =
        relHDisjointClopenProjBase U hsub hcov hdisj hopen i₀ ≫
          SSet.chainComplexMap (TopCat.toSSet.map (topSubIncl (hsub i₀))) ZAb₀ ≫
            P.chainComplexπ ZAb₀ :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ relHDisjointClopenIncl hAB U hsub i₀) hfac).trans
          ((Category.assoc _ _ _).trans
            (congrArg (relHDisjointClopenProjBase U hsub hcov hdisj hopen i₀ ≫ ·) hnat)))
    rw [hcomp_i0]
    have hstep1 : (TopCat.toSSet.obj (TopCat.of B)).ιChainComplex σB ≫
        (relHDisjointClopenProjBase U hsub hcov hdisj hopen i₀ ≫
          SSet.chainComplexMap (TopCat.toSSet.map (topSubIncl (hsub i₀))) ZAb₀ ≫
            P.chainComplexπ ZAb₀).f n =
        (((TopCat.toSSet.obj (TopCat.of B)).ιChainComplex σB ≫
          (relHDisjointClopenProjBase U hsub hcov hdisj hopen i₀).f n) ≫
            (SSet.chainComplexMap (TopCat.toSSet.map (topSubIncl (hsub i₀))) ZAb₀).f n) ≫
              (P.chainComplexπ ZAb₀).f n := by
      change _ ≫ _ ≫ (_ ≫ _) = _
      exact (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm
    refine hstep1.trans ?_
    have hev : (TopCat.toSSet.obj (TopCat.of B)).ιChainComplex σB ≫
        (relHDisjointClopenProjBase U hsub hcov hdisj hopen i₀).f n =
        (TopCat.toSSet.obj (TopCat.of (U i₀))).ιChainComplex
          ((TopCat.toSSetObjEquiv (TopCat.of (U i₀)) _).symm
            ⟨fun x => ⟨(TopCat.toSSetObjEquiv (TopCat.of B) _ σB x).1, hi₀ ⟨x, rfl⟩⟩,
             Continuous.subtype_mk
               (continuous_subtype_val.comp (TopCat.toSSetObjEquiv (TopCat.of B) _ σB).continuous) _⟩) := by
      change Sigma.ι (fun _ => ZAb₀) σB ≫ Sigma.desc _ = _
      rw [Sigma.ι_comp_desc]
      simp only [hi₀, ↓reduceDIte]
    rw [hev, SSet.ι_chainComplexMap_f (X := TopCat.toSSet.obj (TopCat.of (U i₀)))
      (Y := TopCat.toSSet.obj (TopCat.of B))
      (f := TopCat.toSSet.map (topSubIncl (hsub i₀))) (R := ZAb₀)]
    have hσ_eq : (TopCat.toSSet.map (topSubIncl (hsub i₀))).app (op (SimplexCategory.mk n))
        ((TopCat.toSSetObjEquiv (TopCat.of (U i₀)) _).symm
          ⟨fun x => ⟨(TopCat.toSSetObjEquiv (TopCat.of B) _ σB x).1, hi₀ ⟨x, rfl⟩⟩,
           Continuous.subtype_mk
             (continuous_subtype_val.comp (TopCat.toSSetObjEquiv (TopCat.of B) _ σB).continuous) _⟩) =
        σB := by
      apply (TopCat.toSSetObjEquiv (TopCat.of B) (op (SimplexCategory.mk n))).injective
      ext x; rfl
    rw [hσ_eq]
    rfl
  · intro i _ hne
    have hfac := chainComplexπ_comp_relHDisjointClopenProj hAB U hsub hcov hdisj hopen i
    have hcomp_i : P.chainComplexπ ZAb₀ ≫ relHDisjointClopenProj hAB U hsub hcov hdisj hopen i ≫
        relHDisjointClopenIncl hAB U hsub i =
        relHDisjointClopenProjBase U hsub hcov hdisj hopen i ≫
          ((topSSetPair (Set.inter_subset_right : A ∩ U i ⊆ U i)).chainComplexπ ZAb₀ ≫
            relHDisjointClopenIncl hAB U hsub i) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ relHDisjointClopenIncl hAB U hsub i) hfac).trans (Category.assoc _ _ _))
    rw [hcomp_i]
    have hni : ¬ Set.range (TopCat.toSSetObjEquiv (TopCat.of B) (op (SimplexCategory.mk n)) σB) ⊆
        (Subtype.val : B → X) ⁻¹' U i := fun hi => hne (huniq i hi)
    have hstep1 : (TopCat.toSSet.obj (TopCat.of B)).ιChainComplex σB ≫
        (relHDisjointClopenProjBase U hsub hcov hdisj hopen i ≫
          ((topSSetPair (Set.inter_subset_right : A ∩ U i ⊆ U i)).chainComplexπ ZAb₀ ≫
            relHDisjointClopenIncl hAB U hsub i)).f n =
        ((TopCat.toSSet.obj (TopCat.of B)).ιChainComplex σB ≫
          (relHDisjointClopenProjBase U hsub hcov hdisj hopen i).f n) ≫
          (((topSSetPair (Set.inter_subset_right : A ∩ U i ⊆ U i)).chainComplexπ ZAb₀ ≫
            relHDisjointClopenIncl hAB U hsub i).f n) := by
      exact (Category.assoc _ _ _).symm
    refine hstep1.trans ?_
    have hev : (TopCat.toSSet.obj (TopCat.of B)).ιChainComplex σB ≫
        (relHDisjointClopenProjBase U hsub hcov hdisj hopen i).f n = 0 := by
      change Sigma.ι (fun _ => ZAb₀) σB ≫ Sigma.desc _ = 0
      rw [Sigma.ι_comp_desc]
      simp only [hni, ↓reduceDIte]
    exact (congrArg (· ≫ _) hev).trans Limits.zero_comp
  · intro h; exact absurd (Finset.mem_univ i₀) h

/-- **CANONICAL FINITE DISJOINT CLOPEN ADDITIVE EQUIVALENCE**:
For ANY finite pairwise-disjoint open partition `{U_i}_{i : ι}` of `B` and ANY `A ⊆ B`,
`H_n(B, A; ℤ) ≃+ (∀ i : ι, H_n(U_i, A ∩ U_i; ℤ))` with inverse
`f ↦ ∑ i, H_n(incl_i) (f i)`! -/
def relHDisjointClopenAddEquiv {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B)
    {ι : Type} [Fintype ι] [DecidableEq ι] (U : ι → Set X)
    (hsub : ∀ i, U i ⊆ B)
    (hcov : ∀ b : B, ∃ i, b.1 ∈ U i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hopen : ∀ i, IsOpen ((Subtype.val : B → X) ⁻¹' U i))
    (n : ℕ) :
    relH hAB n ≃+ (∀ i : ι, relH (Set.inter_subset_right : A ∩ U i ⊆ U i) n) := by
  let p : ∀ i : ι, relH hAB n ⟶ relH (Set.inter_subset_right : A ∩ U i ⊆ U i) n :=
    fun i => HomologicalComplex.homologyMap (relHDisjointClopenProj hAB U hsub hcov hdisj hopen i) n
  let ι_map : ∀ i : ι, relH (Set.inter_subset_right : A ∩ U i ⊆ U i) n ⟶ relH hAB n :=
    fun i => HomologicalComplex.homologyMap (relHDisjointClopenIncl hAB U hsub i) n
  refine
    { toFun := fun x i => (p i).hom x
      invFun := fun f => ∑ i : ι, (ι_map i).hom (f i)
      map_add' := fun x y => by ext i; exact map_add (p i).hom x y
      left_inv := fun x => by
        let F := HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ) n
        have htot : ∑ i : ι, p i ≫ ι_map i = 𝟙 (relH hAB n) := by
          have h1 : ∑ i : ι, HomologicalComplex.homologyMap
              (relHDisjointClopenProj hAB U hsub hcov hdisj hopen i ≫
                relHDisjointClopenIncl hAB U hsub i) n =
              HomologicalComplex.homologyMap
                (∑ i : ι, relHDisjointClopenProj hAB U hsub hcov hdisj hopen i ≫
                  relHDisjointClopenIncl hAB U hsub i) n := by
            symm; exact map_sum F.mapAddHom _ _
          have h2 : ∑ i : ι, p i ≫ ι_map i =
              ∑ i : ι, HomologicalComplex.homologyMap
                (relHDisjointClopenProj hAB U hsub hcov hdisj hopen i ≫
                  relHDisjointClopenIncl hAB U hsub i) n :=
            Finset.sum_congr rfl fun i _ => (HomologicalComplex.homologyMap_comp _ _ n).symm
          rw [h2, h1, relHDisjointClopen_sum_proj_comp_incl hAB U hsub hcov hdisj hopen,
            HomologicalComplex.homologyMap_id]
        have hx := ConcreteCategory.congr_hom htot x
        have hsum_app : ∀ (s : Finset ι),
            (∑ i ∈ s, p i ≫ ι_map i).hom x = ∑ i ∈ s, (ι_map i).hom ((p i).hom x) := fun s => by
          induction s using Finset.cons_induction with
          | empty => rfl
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            exact congrArg₂ (· + ·) rfl ih
        exact (hsum_app Finset.univ).symm.trans hx
      right_inv := fun f => by
        ext j
        change (p j).hom (∑ i : ι, (ι_map i).hom (f i)) = f j
        rw [map_sum]
        rw [Finset.sum_eq_single j]
        · have hjj : ι_map j ≫ p j = 𝟙 (relH (Set.inter_subset_right : A ∩ U j ⊆ U j) n) := by
            dsimp only [ι_map, p]
            rw [← HomologicalComplex.homologyMap_comp,
              relHDisjointClopen_incl_comp_proj hAB U hsub hcov hdisj hopen j j]
            simp only [↓reduceDIte, eqToHom_refl, HomologicalComplex.homologyMap_id]
          exact ConcreteCategory.congr_hom hjj (f j)
        · intro i _ hne
          have hij : ι_map i ≫ p j = 0 := by
            dsimp only [ι_map, p]
            rw [← HomologicalComplex.homologyMap_comp,
              relHDisjointClopen_incl_comp_proj hAB U hsub hcov hdisj hopen i j]
            simp only [hne, ↓reduceDIte, HomologicalComplex.homologyMap_zero]
          exact ConcreteCategory.congr_hom hij (f i)
        · intro h; exact absurd (Finset.mem_univ j) h }

/-- If every piece `(U_i, A ∩ U_i)` has vanishing `H_n`, then `(B, A)` has vanishing `H_n`! -/
lemma relH_isZero_of_disjointClopen {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B)
    {ι : Type} [Fintype ι] [DecidableEq ι] (U : ι → Set X)
    (hsub : ∀ i, U i ⊆ B)
    (hcov : ∀ b : B, ∃ i, b.1 ∈ U i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hopen : ∀ i, IsOpen ((Subtype.val : B → X) ⁻¹' U i))
    (n : ℕ)
    (hzero : ∀ i, IsZero (relH (Set.inter_subset_right : A ∩ U i ⊆ U i) n)) :
    IsZero (relH hAB n) := by
  let e := relHDisjointClopenAddEquiv hAB U hsub hcov hdisj hopen n
  rw [IsZero.iff_id_eq_zero]
  ext x
  have hx : e x = 0 := by
    ext i
    exact eq_zero_of_isZero (hzero i) (e x i)
  have hx0 : x = 0 := e.injective (hx.trans (map_zero e).symm)
  simpa using hx0

end MayerVietorisAndClopen

/-! ## Part 3 — Sphere Homology & Disk-Pair Homology (`∀ k : ℕ`) -/

section SphereAndDiskHomology

/-- Standard Euclidean `n`-space. -/
abbrev EucN (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Standard unit `k`-sphere `S^k ⊆ ℝ^{k+1}`. -/
abbrev stdSphere (k : ℕ) : Set (EucN (k + 1)) := Metric.sphere (0 : EucN (k + 1)) 1

/-- Standard unit `k`-disk `D^k ⊆ ℝ^k`. -/
abbrev stdDisk (k : ℕ) : Set (EucN k) := Metric.closedBall (0 : EucN k) 1

/-- Boundary of `D^k`: `S^{k-1}` for `k ≥ 1`, and `∅` for `k = 0`. -/
abbrev stdDiskBdry (k : ℕ) : Set (EucN k) := Metric.sphere (0 : EucN k) 1

lemma stdDiskBdry_subset (k : ℕ) : stdDiskBdry k ⊆ stdDisk k :=
  Metric.sphere_subset_closedBall

/-- Every standard unit disk `D^k` is contractible (`Convex.contractibleSpace`). -/
instance contractibleSpace_stdDisk (k : ℕ) : ContractibleSpace (stdDisk k) :=
  (convex_closedBall (0 : EucN k) 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- Unit basis vector `e_i` in `EucN n`. -/
def eucBasisVec {n : ℕ} (i : Fin n) : EucN n :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (Pi.single i 1)

lemma eucBasisVec_apply {n : ℕ} (i j : Fin n) :
    eucBasisVec i j = if j = i then 1 else 0 := by
  simp [eucBasisVec]

lemma norm_eucBasisVec {n : ℕ} (i : Fin n) : ‖eucBasisVec i‖ = 1 := by
  have hsq : ‖eucBasisVec i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [eucBasisVec_apply]
  have hnn : 0 ≤ ‖eucBasisVec i‖ := norm_nonneg _
  nlinarith

lemma inner_eucBasisVec_right {n : ℕ} (x : EucN n) (i : Fin n) :
    @inner ℝ (EucN n) _ x (eucBasisVec i) = x i := by
  rw [PiLp.inner_apply]
  simp [eucBasisVec_apply]

/-- `S^0 ≃ₜ Bool` (the two points `±e_0` in `ℝ^1`). -/
def stdSphereZeroHomeoBool : stdSphere 0 ≃ₜ Bool where
  toFun x := decide (0 ≤ x.1 0)
  invFun b :=
    if b then ⟨eucBasisVec 0, by simp [stdSphere, norm_eucBasisVec]⟩
    else ⟨-eucBasisVec 0, by simp [stdSphere, norm_eucBasisVec]⟩
  left_inv x := by
    apply Subtype.ext
    ext i
    fin_cases i
    have hnorm : ‖x.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2
    have hsq : (x.1 0) ^ 2 = 1 := by
      have := congrArg (· ^ 2) hnorm
      rw [EuclideanSpace.norm_sq_eq] at this
      simpa using this
    have hcases : x.1 0 = 1 ∨ x.1 0 = -1 := sq_eq_one_iff.mp hsq
    rcases hcases with h1 | hm1
    · simp [h1, eucBasisVec_apply]
    · have hnot : ¬ (0 : ℝ) ≤ -1 := by norm_num
      simp [hm1, hnot, eucBasisVec_apply]
  right_inv b := by
    cases b
    · simp [eucBasisVec_apply]
    · simp [eucBasisVec_apply]
  continuous_toFun := by
    rw [continuous_discrete_rng]
    intro b
    have hne0 : ∀ x : stdSphere 0, x.1 0 ≠ 0 := fun x hx => by
      have hnorm : ‖x.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2
      have hsq : (x.1 0) ^ 2 = 1 := by
        have := congrArg (· ^ 2) hnorm
        rw [EuclideanSpace.norm_sq_eq] at this
        simpa using this
      rw [hx] at hsq
      norm_num at hsq
    have hcont0 : Continuous (fun x : stdSphere 0 => x.1 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp continuous_subtype_val
    cases b
    · have heq : (fun x : stdSphere 0 => decide (0 ≤ x.1 0)) ⁻¹' {false} =
          {x : stdSphere 0 | x.1 0 < 0} := by
        ext x; simp
      rw [heq]
      exact isOpen_lt hcont0 continuous_const
    · have heq : (fun x : stdSphere 0 => decide (0 ≤ x.1 0)) ⁻¹' {true} =
          {x : stdSphere 0 | 0 < x.1 0} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_ofPred_eq]
        exact ⟨fun h => lt_of_le_of_ne h (hne0 x).symm, fun h => le_of_lt h⟩
      rw [heq]
      exact isOpen_lt continuous_const hcont0
  continuous_invFun := continuous_of_discreteTopology

/-- Upper open hemisphere cap `{x ∈ S^{k+1} | x_{last} > -1/2}`. -/
def upperCap (k : ℕ) : Set (stdSphere (k + 1)) :=
  {x | -(1 / 2 : ℝ) < x.1 (Fin.last (k + 1))}

/-- Lower open hemisphere cap `{x ∈ S^{k+1} | x_{last} < 1/2}`. -/
def lowerCap (k : ℕ) : Set (stdSphere (k + 1)) :=
  {x | x.1 (Fin.last (k + 1)) < (1 / 2 : ℝ)}

lemma isOpen_upperCap (k : ℕ) : IsOpen (upperCap k) :=
  isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin (k + 2) => ℝ) (Fin.last (k + 1))).comp continuous_subtype_val)

lemma isOpen_lowerCap (k : ℕ) : IsOpen (lowerCap k) :=
  isOpen_lt
    ((PiLp.continuous_apply 2 (fun _ : Fin (k + 2) => ℝ) (Fin.last (k + 1))).comp continuous_subtype_val)
    continuous_const

lemma upperCap_union_lowerCap_interior (k : ℕ) :
    interior (upperCap k) ∪ interior (lowerCap k) = Set.univ := by
  rw [(isOpen_upperCap k).interior_eq, (isOpen_lowerCap k).interior_eq]
  ext x
  simp only [Set.mem_union, Set.mem_univ, iff_true, upperCap, lowerCap, Set.mem_ofPred_eq]
  by_cases h : x.1 (Fin.last (k + 1)) < 1 / 2
  · exact Or.inr h
  · exact Or.inl (by linarith)

/-- Core algebraic inequality: convex combination `(1 - t) • x + t • p` between a unit vector `x`
with `x_last > -1/2` and the north pole `p = e_{last}` is ALWAYS nonzero and its radial projection
onto `S^{k+1}` stays in `upperCap k`! -/
lemma upperCap_radial_homotopy_aux {k : ℕ} (x : stdSphere (k + 1))
    (hx : -(1 / 2 : ℝ) < x.1 (Fin.last (k + 1))) (t : unitInterval) :
    let v : EucN (k + 2) := (1 - (t : ℝ)) • x.1 + (t : ℝ) • eucBasisVec (Fin.last (k + 1))
    v ≠ 0 ∧ -(1 / 2 : ℝ) < (‖v‖⁻¹ • v) (Fin.last (k + 1)) := by
  intro v
  have hxnorm : ‖x.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2
  have hpnorm : ‖eucBasisVec (Fin.last (k + 1))‖ = 1 := norm_eucBasisVec _
  have ha : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have hb : 0 ≤ (t : ℝ) := t.2.1
  set a : ℝ := 1 - (t : ℝ)
  set b : ℝ := (t : ℝ)
  set c : ℝ := x.1 (Fin.last (k + 1))
  have hc_le : c ≤ 1 := by
    have hsq : c ^ 2 ≤ ‖x.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsingle := Finset.single_le_sum (f := fun i : Fin (k + 2) => ‖x.1 i‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (Fin.last (k + 1)))
      simpa [c, Real.norm_eq_abs, sq_abs] using hsingle
    rw [hxnorm, one_pow] at hsq
    nlinarith
  have hv_sq : ‖v‖ ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * c := by
    have h1 : ‖v‖ ^ 2 = ‖a • x.1‖ ^ 2 + 2 * @inner ℝ (EucN (k + 2)) _ (a • x.1) (b • eucBasisVec (Fin.last (k + 1))) +
        ‖b • eucBasisVec (Fin.last (k + 1))‖ ^ 2 := norm_add_sq_real _ _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      hxnorm, hpnorm, mul_one, mul_one, inner_smul_left, inner_smul_right,
      inner_eucBasisVec_right] at h1
    simp only [conj_trivial] at h1
    linarith
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := by
    have hab : a + b = 1 := by simp [a, b]
    have hge : a ^ 2 + b ^ 2 + 2 * a * b * c = (a - b) ^ 2 + 2 * a * b * (1 + c) := by ring
    rw [hv_sq, hge]
    by_cases h0 : a = b
    · have ha_half : a = 1 / 2 := by linarith
      have hb_half : b = 1 / 2 := by linarith
      rw [ha_half, hb_half]
      nlinarith
    · have hsq_pos : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h0)
      have hprod_nn : 0 ≤ 2 * a * b * (1 + c) := by
        have h1c : 0 < 1 + c := by linarith
        positivity
      linarith
  have hv_pos : 0 < ‖v‖ := by
    by_contra h
    have hle : ‖v‖ ≤ 0 := not_lt.mp h
    have h0 : ‖v‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0] at hv_sq_pos
    norm_num at hv_sq_pos
  have hv_ne : v ≠ 0 := norm_pos_iff.mp hv_pos
  refine ⟨hv_ne, ?_⟩
  have hv_last : v (Fin.last (k + 1)) = a * c + b := by
    simp [v, a, b, c, eucBasisVec_apply]
  have hcoord : (‖v‖⁻¹ • v) (Fin.last (k + 1)) = (a * c + b) / ‖v‖ := by
    simp [hv_last, div_eq_inv_mul]
  rw [hcoord, lt_div_iff₀ hv_pos]
  by_cases hvc : 0 ≤ a * c + b
  · linarith
  · push Not at hvc
    have hc_neg : c < 0 := by
      by_contra h
      have hcn : 0 ≤ c := not_lt.mp h
      have h1 : 0 ≤ a * c + b := add_nonneg (mul_nonneg ha hcn) hb
      exact not_lt_of_ge h1 hvc
    have hdiff : (a * c + b) ^ 2 - c ^ 2 * ‖v‖ ^ 2 =
        b * (1 - c ^ 2) * ((a * c + b) + a * c) := by
      rw [hv_sq]; ring
    have h1c2 : 0 ≤ 1 - c ^ 2 := by nlinarith
    have hterm : (a * c + b) + a * c ≤ 0 := by
      have hac : a * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (le_of_lt hc_neg)
      linarith
    have hprod : b * (1 - c ^ 2) * ((a * c + b) + a * c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb h1c2) hterm
    have hle_sq : (a * c + b) ^ 2 ≤ (c * ‖v‖) ^ 2 := by
      have : c ^ 2 * ‖v‖ ^ 2 = (c * ‖v‖) ^ 2 := by ring
      linarith
    have hcv_neg : c * ‖v‖ < 0 := mul_neg_of_neg_of_pos hc_neg hv_pos
    have hge_c : c * ‖v‖ ≤ a * c + b := by
      by_contra hlt
      push Not at hlt
      have h1 : 0 < c * ‖v‖ - (a * c + b) := sub_pos.mpr hlt
      have h2 : c * ‖v‖ + (a * c + b) < 0 := add_neg hcv_neg hvc
      have h3 : (c * ‖v‖ - (a * c + b)) * (c * ‖v‖ + (a * c + b)) < 0 :=
        mul_neg_of_pos_of_neg h1 h2
      have h4 : (c * ‖v‖) ^ 2 - (a * c + b) ^ 2 =
          (c * ‖v‖ - (a * c + b)) * (c * ‖v‖ + (a * c + b)) := by ring
      linarith
    have hstep : -(1 / 2 : ℝ) * ‖v‖ < c * ‖v‖ := mul_lt_mul_of_pos_right hx hv_pos
    linarith

/-- `upperCap k` is contractible (`ContractibleSpace (upperCap k)`). -/
instance contractibleSpace_upperCap (k : ℕ) : ContractibleSpace (upperCap k) := by
  let p : upperCap k :=
    ⟨⟨eucBasisVec (Fin.last (k + 1)), by simp [stdSphere, norm_eucBasisVec]⟩, by
      simp [upperCap, eucBasisVec_apply]; norm_num⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨p, ⟨{
    toFun := fun tx =>
      let v : EucN (k + 2) := (1 - (tx.1 : ℝ)) • tx.2.1.1 + (tx.1 : ℝ) • eucBasisVec (Fin.last (k + 1))
      have hv := upperCap_radial_homotopy_aux tx.2.1 tx.2.2 tx.1
      ⟨⟨‖v‖⁻¹ • v, by
        simp only [stdSphere, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv.1)⟩, hv.2⟩
    continuous_toFun := by
      have hv_cont : Continuous (fun tx : unitInterval × upperCap k =>
          (1 - (tx.1 : ℝ)) • tx.2.1.1 + (tx.1 : ℝ) • eucBasisVec (Fin.last (k + 1))) := by
        fun_prop
      have hv_ne : ∀ tx : unitInterval × upperCap k,
          ‖(1 - (tx.1 : ℝ)) • tx.2.1.1 + (tx.1 : ℝ) • eucBasisVec (Fin.last (k + 1))‖ ≠ 0 :=
        fun tx => norm_ne_zero_iff.mpr (upperCap_radial_homotopy_aux tx.2.1 tx.2.2 tx.1).1
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact (hv_cont.norm.inv₀ hv_ne).smul hv_cont
    map_zero_left := fun x => by
      apply Subtype.ext; apply Subtype.ext
      have hxnorm : ‖x.1.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.1.2
      simp [hxnorm]
    map_one_left := fun _ => by
      apply Subtype.ext; apply Subtype.ext
      simp [p, norm_eucBasisVec] }⟩⟩

/-- Antipodal reflection on the last coordinate induces `upperCap k ≃ₜ lowerCap k`. -/
def upperCapHomeoLowerCap (k : ℕ) : upperCap k ≃ₜ lowerCap k where
  toFun x :=
    ⟨⟨-x.1.1, by simp [stdSphere]⟩, by
      have hx : -(1 / 2 : ℝ) < x.1.1 (Fin.last (k + 1)) := x.2
      change (-x.1.1) (Fin.last (k + 1)) < 1 / 2
      simp only [PiLp.neg_apply]
      linarith⟩
  invFun y :=
    ⟨⟨-y.1.1, by simp [stdSphere]⟩, by
      have hy : y.1.1 (Fin.last (k + 1)) < 1 / 2 := y.2
      change -(1 / 2 : ℝ) < (-y.1.1) (Fin.last (k + 1))
      simp only [PiLp.neg_apply]
      linarith⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; exact neg_neg _
  right_inv y := by apply Subtype.ext; apply Subtype.ext; exact neg_neg _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- `lowerCap k` is contractible (`ContractibleSpace (lowerCap k)`). -/
instance contractibleSpace_lowerCap (k : ℕ) : ContractibleSpace (lowerCap k) :=
  (upperCapHomeoLowerCap k).symm.contractibleSpace

/-- Horizontal projection `ℝ^{k+2} → ℝ^{k+1}` dropping the last coordinate. -/
def dropLastEuc (k : ℕ) (x : EucN (k + 2)) : EucN (k + 1) :=
  (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm (fun j => x (Fin.castSucc j))

/-- Equatorial inclusion `ℝ^{k+1} → ℝ^{k+2}` appending `0` in the last coordinate. -/
def appendZeroEuc (k : ℕ) (y : EucN (k + 1)) : EucN (k + 2) :=
  (WithLp.equiv 2 (Fin (k + 2) → ℝ)).symm (Fin.snoc (fun j => y j) 0)

lemma continuous_dropLastEuc (k : ℕ) : Continuous (dropLastEuc k) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin (k + 1) => ℝ)).comp
    (continuous_pi fun j => PiLp.continuous_apply 2 (fun _ : Fin (k + 2) => ℝ) (Fin.castSucc j))

lemma continuous_appendZeroEuc (k : ℕ) : Continuous (appendZeroEuc k) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin (k + 2) => ℝ)).comp
    (continuous_pi fun j => Fin.lastCases
      (by simp only [Fin.snoc_last]; exact continuous_const)
      (fun i => by simp only [Fin.snoc_castSucc]; exact PiLp.continuous_apply 2 (fun _ : Fin (k + 1) => ℝ) i) j)

lemma norm_sq_eq_dropLast_add_last (k : ℕ) (x : EucN (k + 2)) :
    ‖x‖ ^ 2 = ‖dropLastEuc k x‖ ^ 2 + (x (Fin.last (k + 1))) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [dropLastEuc]

lemma norm_appendZeroEuc (k : ℕ) (y : EucN (k + 1)) :
    ‖appendZeroEuc k y‖ = ‖y‖ := by
  have hsq : ‖appendZeroEuc k y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_eq_dropLast_add_last]
    have hdrop : dropLastEuc k (appendZeroEuc k y) = y := by
      ext j; simp [dropLastEuc, appendZeroEuc]
    have hlast : appendZeroEuc k y (Fin.last (k + 1)) = 0 := by
      simp [appendZeroEuc]
    rw [hdrop, hlast]
    ring
  have h1 := norm_nonneg (appendZeroEuc k y)
  have h2 := norm_nonneg y
  nlinarith

/-- **Equatorial Band Homotopy Equivalence**: `(upperCap k ∩ lowerCap k) ≃ₕ stdSphere k`! -/
def equatorialBandHomotopyEquiv (k : ℕ) :
    ContinuousMap.HomotopyEquiv ((upperCap k ∩ lowerCap k : Set (stdSphere (k + 1)))) (stdSphere k) := by
  have hhoriz_pos : ∀ x : (upperCap k ∩ lowerCap k : Set (stdSphere (k + 1))),
      0 < ‖dropLastEuc k x.1.1‖ := fun x => by
    have hxnorm : ‖x.1.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.1.2
    have hsq := norm_sq_eq_dropLast_add_last k x.1.1
    rw [hxnorm, one_pow] at hsq
    have hlo : -(1 / 2 : ℝ) < x.1.1 (Fin.last (k + 1)) := x.2.1
    have hhi : x.1.1 (Fin.last (k + 1)) < 1 / 2 := x.2.2
    have hsq_pos : 0 < ‖dropLastEuc k x.1.1‖ ^ 2 := by nlinarith
    by_contra h
    have h0 : ‖dropLastEuc k x.1.1‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
    rw [h0] at hsq_pos
    norm_num at hsq_pos
  let π : C((upperCap k ∩ lowerCap k : Set (stdSphere (k + 1))), stdSphere k) :=
    ⟨fun x => ⟨‖dropLastEuc k x.1.1‖⁻¹ • dropLastEuc k x.1.1, by
      simp only [stdSphere, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (ne_of_gt (hhoriz_pos x))⟩, by
      refine Continuous.subtype_mk ?_ _
      have hd : Continuous (fun x : (upperCap k ∩ lowerCap k : Set (stdSphere (k + 1))) =>
          dropLastEuc k x.1.1) :=
        (continuous_dropLastEuc k).comp (continuous_subtype_val.comp continuous_subtype_val)
      exact (hd.norm.inv₀ fun x => ne_of_gt (hhoriz_pos x)).smul hd⟩
  let ι : C(stdSphere k, (upperCap k ∩ lowerCap k : Set (stdSphere (k + 1)))) :=
    ⟨fun y => ⟨⟨appendZeroEuc k y.1, by
        simp only [stdSphere, Metric.mem_sphere, dist_zero_right, norm_appendZeroEuc]
        simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using y.2⟩, by
        constructor
        · change -(1 / 2 : ℝ) < appendZeroEuc k y.1 (Fin.last (k + 1))
          simp [appendZeroEuc]
        · change appendZeroEuc k y.1 (Fin.last (k + 1)) < 1 / 2
          simp [appendZeroEuc]⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact (continuous_appendZeroEuc k).comp continuous_subtype_val⟩
  refine
    { toFun := π
      invFun := ι
      left_inv := ⟨{
        toFun := fun tx =>
          let t : ℝ := tx.1
          let x := tx.2
          let s : ℝ := t * x.1.1 (Fin.last (k + 1))
          let r : ℝ := Real.sqrt (1 - s ^ 2)
          let z : EucN (k + 2) :=
            r • appendZeroEuc k (π x).1 + s • eucBasisVec (Fin.last (k + 1))
          have hs_bd : -(1 / 2 : ℝ) < s ∧ s < 1 / 2 := by
            have hlo : -(1 / 2 : ℝ) < x.1.1 (Fin.last (k + 1)) := x.2.1
            have hhi : x.1.1 (Fin.last (k + 1)) < 1 / 2 := x.2.2
            have ht0 : 0 ≤ t := tx.1.2.1
            have ht1 : t ≤ 1 := tx.1.2.2
            constructor <;> nlinarith
          have hz_norm : ‖z‖ = 1 := by
            have hsq : ‖z‖ ^ 2 = 1 := by
              rw [norm_sq_eq_dropLast_add_last]
              have hdrop : dropLastEuc k z = r • (π x).1 := by
                ext j
                simp [z, dropLastEuc, appendZeroEuc, eucBasisVec_apply, Fin.castSucc_ne_last]
              have hlast : z (Fin.last (k + 1)) = s := by
                simp [z, appendZeroEuc, eucBasisVec_apply]
              have hπnorm : ‖(π x).1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using (π x).2
              have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith
              rw [hdrop, hlast, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
                hπnorm, mul_one, Real.sq_sqrt h1s]
              ring
            have hnn := norm_nonneg z
            nlinarith
          ⟨⟨z, by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using hz_norm⟩, by
            have hlast : z (Fin.last (k + 1)) = s := by simp [z, appendZeroEuc, eucBasisVec_apply]
            exact ⟨by change -(1 / 2 : ℝ) < z (Fin.last (k + 1)); rw [hlast]; exact hs_bd.1,
                   by change z (Fin.last (k + 1)) < 1 / 2; rw [hlast]; exact hs_bd.2⟩⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
          have hs_cont : Continuous (fun tx : unitInterval × (upperCap k ∩ lowerCap k : Set (stdSphere (k + 1))) =>
              (tx.1 : ℝ) * tx.2.1.1 (Fin.last (k + 1))) :=
            (continuous_subtype_val.comp continuous_fst).mul
              ((PiLp.continuous_apply 2 (fun _ : Fin (k + 2) => ℝ) (Fin.last (k + 1))).comp
                (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
          have hr_cont : Continuous (fun tx : unitInterval × (upperCap k ∩ lowerCap k : Set (stdSphere (k + 1))) =>
              Real.sqrt (1 - ((tx.1 : ℝ) * tx.2.1.1 (Fin.last (k + 1))) ^ 2)) :=
            Real.continuous_sqrt.comp (continuous_const.sub (hs_cont.pow 2))
          have happ_cont : Continuous (fun tx : unitInterval × (upperCap k ∩ lowerCap k : Set (stdSphere (k + 1))) =>
              appendZeroEuc k (π tx.2).1) :=
            (continuous_appendZeroEuc k).comp (continuous_subtype_val.comp (π.continuous.comp continuous_snd))
          exact (hr_cont.smul happ_cont).add (hs_cont.smul continuous_const)
        map_zero_left := fun x => by
          apply Subtype.ext; apply Subtype.ext
          simp [ι, π]
        map_one_left := fun x => by
          apply Subtype.ext; apply Subtype.ext
          ext j
          have hxnorm : ‖x.1.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.1.2
          have hsq := norm_sq_eq_dropLast_add_last k x.1.1
          rw [hxnorm, one_pow] at hsq
          have hr_eq : Real.sqrt (1 - (x.1.1 (Fin.last (k + 1))) ^ 2) = ‖dropLastEuc k x.1.1‖ := by
            have h1 : 1 - (x.1.1 (Fin.last (k + 1))) ^ 2 = ‖dropLastEuc k x.1.1‖ ^ 2 := by linarith
            rw [h1, Real.sqrt_sq (norm_nonneg _)]
          refine Fin.lastCases ?_ (fun i => ?_) j
          · simp [appendZeroEuc, eucBasisVec_apply]
          · simp only [Set.Icc.coe_one, one_mul, hr_eq, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul, appendZeroEuc, WithLp.equiv_symm_apply, Fin.snoc_castSucc,
              eucBasisVec_apply, Fin.castSucc_ne_last, ↓reduceIte, mul_zero, add_zero, π,
              ContinuousMap.coe_mk]
            rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (hhoriz_pos x)), one_mul]
            rfl }⟩
      right_inv := ⟨{
        toFun := fun ty => ty.2
        continuous_toFun := continuous_snd
        map_zero_left := fun y => by
          apply Subtype.ext; ext j
          have hynorm : ‖y.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using y.2
          have hdrop : dropLastEuc k (appendZeroEuc k y.1) = y.1 := by
            ext i; simp [dropLastEuc, appendZeroEuc]
          simp [π, ι, hdrop, hynorm]
        map_one_left := fun _ => rfl }⟩ }

/-- `stdSphere (k + 1)` is path-connected for every `k : ℕ` (`S^1, S^2, S^3, ...`)! -/
instance pathConnectedSpace_stdSphere_succ (k : ℕ) :
    PathConnectedSpace (stdSphere (k + 1)) := by
  let x₀ : (upperCap k ∩ lowerCap k : Set (stdSphere (k + 1))) :=
    (equatorialBandHomotopyEquiv k).invFun ⟨eucBasisVec 0, by simp [stdSphere, norm_eucBasisVec]⟩
  have hU_pc : PathConnectedSpace (upperCap k) := inferInstance
  have hL_pc : PathConnectedSpace (lowerCap k) := inferInstance
  have hjoin : ∀ y : stdSphere (k + 1), Joined x₀.1 y := fun y => by
    by_cases hy : y ∈ upperCap k
    · obtain ⟨γ⟩ := hU_pc.joined ⟨x₀.1, x₀.2.1⟩ ⟨y, hy⟩
      exact ⟨γ.map continuous_subtype_val⟩
    · have hyL : y ∈ lowerCap k := by
        have hcov := upperCap_union_lowerCap_interior k
        rw [(isOpen_upperCap k).interior_eq, (isOpen_lowerCap k).interior_eq] at hcov
        have hmem : y ∈ upperCap k ∪ lowerCap k := by rw [hcov]; trivial
        exact Or.resolve_left hmem hy
      obtain ⟨γ⟩ := hL_pc.joined ⟨x₀.1, x₀.2.2⟩ ⟨y, hyL⟩
      exact ⟨γ.map continuous_subtype_val⟩
  exact ⟨⟨x₀.1⟩, fun a b => (hjoin a).symm.trans (hjoin b)⟩

/-- **THEOREM (SINGULAR HOMOLOGY OF SPHERES `S^k` FOR ALL `k : ℕ`)**:
- `H_k(S^k; ℤ) ≅ ℤ` for all `k ≥ 1`,
- `H_j(S^k; ℤ) = 0` for all `j ≠ 0` and `j ≠ k`! -/
theorem sphereHomology_top_nonempty_iso (k : ℕ) (hk : k ≠ 0) :
    Nonempty (singH (stdSphere k) k ≅ ZAb₀) := by
  induction k with
  | zero => exact absurd rfl hk
  | succ m ih =>
    cases m with
    | zero =>
      let e : ContinuousMap.HomotopyEquiv (upperCap 0 ∩ lowerCap 0 : Set (stdSphere 1)) Bool :=
        (equatorialBandHomotopyEquiv 0).trans stdSphereZeroHomeoBool.toHomotopyEquiv
      exact ⟨mayerVietorisH1IsoZOfBool (upperCap_union_lowerCap_interior 0) e⟩
    | succ r =>
      obtain ⟨eIH⟩ := ih (Nat.succ_ne_zero r)
      let eMV : singH (stdSphere (r + 2)) (r + 2) ≅
          singH (upperCap (r + 1) ∩ lowerCap (r + 1) : Set (stdSphere (r + 2))) (r + 1) :=
        mayerVietorisIsoOfContractibleGeOne (upperCap_union_lowerCap_interior (r + 1))
          (Nat.succ_ne_zero r)
      let eEq : singH (upperCap (r + 1) ∩ lowerCap (r + 1) : Set (stdSphere (r + 2))) (r + 1) ≅
          singH (stdSphere (r + 1)) (r + 1) :=
        singHIsoOfHomotopyEquiv (equatorialBandHomotopyEquiv (r + 1)) (r + 1)
      exact ⟨eMV.trans (eEq.trans eIH)⟩

/-- Chosen canonical isomorphism `H_k(S^k; ℤ) ≅ ℤ` for `k ≥ 1`! -/
def sphereHomologyTopIsoZ (k : ℕ) (hk : k ≠ 0) :
    singH (stdSphere k) k ≅ ZAb₀ :=
  (sphereHomology_top_nonempty_iso k hk).some

/-- **Vanishing of Sphere Homology outside degrees `0` and `k`** (`∀ k j`, `j ≠ 0 → j ≠ k → H_j(S^k; ℤ) = 0`)! -/
theorem sphereHomology_isZero_of_ne (k : ℕ) :
    ∀ j : ℕ, j ≠ 0 → j ≠ k → IsZero (singH (stdSphere k) j) := by
  induction k with
  | zero =>
    intro j hj0 _
    have hIso : singH (stdSphere 0) j ≅ singH Bool j :=
      singHIsoOfHomeo stdSphereZeroHomeoBool j
    have hZ : IsZero (singH Bool j) :=
      isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat.{0} j ZAb₀
        (TopCat.of Bool) hj0
    exact hZ.of_iso hIso
  | succ m ih =>
    intro j hj0 hjm
    cases j with
    | zero => exact absurd rfl hj0
    | succ r =>
      cases r with
      | zero =>
        -- `j = 1`, `m + 1 ≠ 1` so `m ≥ 1`, hence `S^m` is path-connected, hence `upperCap m ∩ lowerCap m` is path-connected!
        have hm0 : m ≠ 0 := fun h => hjm (by omega)
        cases m with
        | zero => exact absurd rfl hm0
        | succ m' =>
          have hpc_inter : PathConnectedSpace (upperCap (m' + 1) ∩ lowerCap (m' + 1) : Set (stdSphere (m' + 2))) := by
            let e := equatorialBandHomotopyEquiv (m' + 1)
            have hpcS : PathConnectedSpace (stdSphere (m' + 1)) := inferInstance
            obtain ⟨y₀⟩ := hpcS.nonempty
            have hjoin : ∀ x : (upperCap (m' + 1) ∩ lowerCap (m' + 1) : Set (stdSphere (m' + 2))),
                Joined (e.invFun y₀) x := fun x => by
              obtain ⟨γ⟩ := hpcS.joined y₀ (e.toFun x)
              have h1 : Joined (e.invFun y₀) (e.invFun (e.toFun x)) :=
                ⟨γ.map e.invFun.continuous⟩
              have h2 : Joined (e.invFun (e.toFun x)) x :=
                ⟨{ toFun := fun t => e.left_inv.some (t, x)
                   continuous_toFun := e.left_inv.some.continuous.comp (continuous_id.prodMk continuous_const)
                   source' := e.left_inv.some.map_zero_left x
                   target' := e.left_inv.some.map_one_left x }⟩
              exact h1.trans h2
            exact ⟨⟨e.invFun y₀⟩, fun a b => (hjoin a).symm.trans (hjoin b)⟩
          exact mayerVietoris_H1_isZero_of_contractible_pathConnected
            (upperCap_union_lowerCap_interior (m' + 1))
      | succ r' =>
        -- `j = r' + 2 ≥ 2`: Mayer–Vietoris reduces to `H_{r'+1}(S^m) = 0`!
        let eMV : singH (stdSphere (m + 1)) (r' + 2) ≅
            singH (upperCap m ∩ lowerCap m : Set (stdSphere (m + 1))) (r' + 1) :=
          mayerVietorisIsoOfContractibleGeOne (upperCap_union_lowerCap_interior m)
            (Nat.succ_ne_zero r')
        let eEq : singH (upperCap m ∩ lowerCap m : Set (stdSphere (m + 1))) (r' + 1) ≅
            singH (stdSphere m) (r' + 1) :=
          singHIsoOfHomotopyEquiv (equatorialBandHomotopyEquiv m) (r' + 1)
        have hZ : IsZero (singH (stdSphere m) (r' + 1)) :=
          ih (r' + 1) (Nat.succ_ne_zero r') (by omega)
        exact hZ.of_iso (eMV.trans eEq)

/-- Helper: `stdDiskBdry 0` is empty. -/
lemma not_mem_stdDiskBdry_zero (x : EucN 0) : x ∉ stdDiskBdry 0 := by
  intro hx
  simp only [stdDiskBdry, Metric.mem_sphere, dist_zero_right] at hx
  rw [Subsingleton.elim x 0, norm_zero] at hx
  norm_num at hx

/-- Helper: `(D^0, ∂D^0) ≅ (D^0, ∅)` as `SSetPair`s. -/
def diskZeroPairIsoEmpty :
    topSSetPair (stdDiskBdry_subset 0) ≅ topSSetPair (Set.empty_subset (stdDisk 0)) := by
  let eSub : TopCat.of (stdDiskBdry 0) ≅ TopCat.of (∅ : Set (EucN 0)) :=
    TopCat.isoOfHomeo
      { toFun := fun x => False.elim (not_mem_stdDiskBdry_zero x.1 x.2)
        invFun := fun y => False.elim y.2
        left_inv := fun x => False.elim (not_mem_stdDiskBdry_zero x.1 x.2)
        right_inv := fun y => False.elim y.2
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }
  refine
    { hom := SSetPair.homMk (TopCat.toSSet.map eSub.hom) (𝟙 _) (by
        ext m σ
        have hpt := (TopCat.toSSetObjEquiv (TopCat.of (stdDiskBdry 0)) m σ)
          (StdSimplex.single (R := ℝ) (0 : Fin (m.unop.len + 1)))
        exact False.elim (not_mem_stdDiskBdry_zero hpt.1 hpt.2))
      inv := SSetPair.homMk (TopCat.toSSet.map eSub.inv) (𝟙 _) (by
        ext m σ
        have hpt := (TopCat.toSSetObjEquiv (TopCat.of (∅ : Set (EucN 0))) m σ)
          (StdSimplex.single (R := ℝ) (0 : Fin (m.unop.len + 1)))
        exact False.elim hpt.2)
      hom_inv_id := by
        ext m σ
        · have hpt := (TopCat.toSSetObjEquiv (TopCat.of (stdDiskBdry 0)) m σ)
            (StdSimplex.single (R := ℝ) (0 : Fin (m.unop.len + 1)))
          exact False.elim (not_mem_stdDiskBdry_zero hpt.1 hpt.2)
        · rfl
      inv_hom_id := by
        ext m σ
        · have hpt := (TopCat.toSSetObjEquiv (TopCat.of (∅ : Set (EucN 0))) m σ)
            (StdSimplex.single (R := ℝ) (0 : Fin (m.unop.len + 1)))
          exact False.elim hpt.2
        · rfl }

/-- **THEOREM (DISK-PAIR HOMOLOGY `H_k(D^k, S^{k-1}; ℤ) ≅ ℤ` FOR ALL `k : ℕ`)**! -/
def diskPairHomologyIsoZ (k : ℕ) :
    relH (stdDiskBdry_subset k) k ≅ ZAb₀ := by
  cases k with
  | zero =>
    have : PathConnectedSpace (stdDisk 0) := inferInstance
    exact ((SSetPair.homologyFunctor ZAb₀ 0).mapIso diskZeroPairIsoEmpty).trans
      ((relHEmptyIso (stdDisk 0) 0).symm.trans (singH₀IsoZ (X := stdDisk 0)))
  | succ m =>
    cases m with
    | zero =>
      exact relH₁IsoZOfBoolContractible (stdDiskBdry_subset 1) stdSphereZeroHomeoBool.toHomotopyEquiv
    | succ r =>
      have hiso : IsIso ((topSSetPair (stdDiskBdry_subset (r + 2))).homologyδ ZAb₀ (r + 2) (r + 1) rfl) :=
        isIso_relH_δ_of_contractible (stdDiskBdry_subset (r + 2)) (Nat.succ_ne_zero r)
      exact (@asIso _ _ _ _ ((topSSetPair (stdDiskBdry_subset (r + 2))).homologyδ ZAb₀ (r + 2) (r + 1) rfl) hiso).trans
        (sphereHomologyTopIsoZ (r + 1) (Nat.succ_ne_zero r))

/-- **THEOREM (VANISHING OF DISK-PAIR HOMOLOGY `H_j(D^k, S^{k-1}; ℤ) = 0` FOR `j ≠ k`)**! -/
theorem diskPairHomology_isZero_of_ne (k j : ℕ) (hjk : j ≠ k) :
    IsZero (relH (stdDiskBdry_subset k) j) := by
  cases k with
  | zero =>
    have hj0 : j ≠ 0 := hjk
    have hZ : IsZero (singH (stdDisk 0) j) := singH_isZero_of_contractible (X := stdDisk 0) hj0
    exact hZ.of_iso (((SSetPair.homologyFunctor ZAb₀ j).mapIso diskZeroPairIsoEmpty).trans
      (relHEmptyIso (stdDisk 0) j).symm)
  | succ m =>
    have hne : Nonempty (stdDiskBdry (m + 1)) :=
      ⟨⟨eucBasisVec 0, by simp [stdDiskBdry, norm_eucBasisVec]⟩⟩
    cases j with
    | zero =>
      exact relH_zero_isZero_of_nonempty_pathConnected (stdDiskBdry_subset (m + 1))
    | succ r =>
      cases r with
      | zero =>
        -- `j = 1`, `m + 1 ≠ 1` so `m ≥ 1`, hence `stdDiskBdry (m + 1) = S^m` is path-connected!
        cases m with
        | zero => exact absurd rfl hjk
        | succ m' =>
          have : PathConnectedSpace (stdDiskBdry (m' + 2)) := pathConnectedSpace_stdSphere_succ m'
          exact relH_one_isZero_of_pathConnected_contractible (stdDiskBdry_subset (m' + 2))
      | succ r' =>
        -- `j = r' + 2 ≥ 2`: connecting map `δ : H_{r'+2}(D^{m+1}, S^m) ≅ H_{r'+1}(S^m) = 0`!
        have hiso : IsIso ((topSSetPair (stdDiskBdry_subset (m + 1))).homologyδ ZAb₀ (r' + 2) (r' + 1) rfl) :=
          isIso_relH_δ_of_contractible (stdDiskBdry_subset (m + 1)) (Nat.succ_ne_zero r')
        have hZ : IsZero (singH (stdSphere m) (r' + 1)) :=
          sphereHomology_isZero_of_ne m (r' + 1) (Nat.succ_ne_zero r') (by omega)
        exact hZ.of_iso (@asIso _ _ _ _
          ((topSSetPair (stdDiskBdry_subset (m + 1))).homologyδ ZAb₀ (r' + 2) (r' + 1) rfl) hiso)

end SphereAndDiskHomology

/-! ## Part 4 — Milnor Handle-Attachment Excision & Degree of Sphere Maps -/

section HandleExcisionAndDegree

open scoped Classical

/-! ### Part 4A — Thickened Handle `(D^k × D^m, (D^k \ B_r) × D^m)` & Handle-Attachment Excision -/

/-- Thickened handle total space `D^k × D^m ⊆ ℝ^k × ℝ^m`. -/
abbrev handleBox (k m : ℕ) : Set (EucN k × EucN m) :=
  stdDisk k ×ˢ stdDisk m

/-- Thickened attaching collar `(D^k \ B(0, r)) × D^m ⊆ D^k × D^m`. -/
abbrev handleBoxCollar (k m : ℕ) (r : ℝ) : Set (EucN k × EucN m) :=
  (stdDisk k \ Metric.ball (0 : EucN k) r) ×ˢ stdDisk m

lemma handleBoxCollar_subset (k m : ℕ) (r : ℝ) :
    handleBoxCollar k m r ⊆ handleBox k m :=
  Set.prod_mono Set.sdiff_subset Set.Subset.rfl

/-- **Thickened Handle Homotopy-Invariance Isomorphism**:
For ANY `k m : ℕ` and `0 < r < 1`, the core inclusion `(D^k, S^{k-1}) ↪ (D^k × D^m, (D^k \ B_r) × D^m)`
induces an **ISOMORPHISM** in relative singular homology in EVERY degree `j : ℕ`! -/
theorem isIso_diskCoreIntoHandleBox (k m : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (j : ℕ) :
    let ι : C(stdDisk k, handleBox k m) :=
      ⟨fun x => ⟨(x.1, 0), x.2, Metric.mem_closedBall_self zero_le_one⟩, by fun_prop⟩
    have hιA : ∀ a : stdDiskBdry k, (ι ⟨a.1, stdDiskBdry_subset k a.2⟩).1 ∈ handleBoxCollar k m r :=
      fun a => by
        refine ⟨⟨stdDiskBdry_subset k a.2, ?_⟩, Metric.mem_closedBall_self zero_le_one⟩
        change a.1 ∉ Metric.ball (0 : EucN k) r
        simp only [Metric.mem_ball, dist_zero_right, not_lt]
        have hnorm : ‖a.1‖ = 1 := by simpa only [stdDiskBdry, Metric.mem_sphere, dist_zero_right] using a.2
        linarith
    IsIso (relHMap (stdDiskBdry_subset k) (handleBoxCollar_subset k m r) ι hιA j) := by
  intro ι hιA
  let eB : ContinuousMap.HomotopyEquiv (stdDisk k) (handleBox k m) :=
    { toFun := ι
      invFun := ⟨fun p => ⟨p.1.1, p.2.1⟩, by fun_prop⟩
      left_inv := ⟨ContinuousMap.Homotopy.refl _⟩
      right_inv := ⟨{
        toFun := fun tp =>
          ⟨(tp.2.1.1, (tp.1 : ℝ) • tp.2.1.2), tp.2.2.1, by
            simp only [stdDisk, Metric.mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_of_nonneg tp.1.2.1]
            have hy : ‖tp.2.1.2‖ ≤ 1 := by
              simpa only [stdDisk, Metric.mem_closedBall, dist_zero_right] using tp.2.2.2
            have ht1 : (tp.1 : ℝ) ≤ 1 := tp.1.2.2
            nlinarith [norm_nonneg tp.2.1.2]⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun p => by apply Subtype.ext; simp [ι]
        map_one_left := fun p => by apply Subtype.ext; simp }⟩ }
  let ιA : C(stdDiskBdry k, handleBoxCollar k m r) :=
    ⟨fun a => ⟨(ι ⟨a.1, stdDiskBdry_subset k a.2⟩).1, hιA a⟩,
     Continuous.subtype_mk
       (continuous_subtype_val.comp (ι.continuous.comp (continuous_inclusion (stdDiskBdry_subset k)))) _⟩
  let eA : ContinuousMap.HomotopyEquiv (stdDiskBdry k) (handleBoxCollar k m r) := by
    cases k with
    | zero =>
      have hne_col : ∀ p : handleBoxCollar 0 m r, False := fun p => by
        have hnb : p.1.1 ∉ Metric.ball (0 : EucN 0) r := p.2.1.2
        apply hnb
        simp only [Metric.mem_ball, dist_zero_right]
        rw [Subsingleton.elim p.1.1 0, norm_zero]
        exact hr0
      exact
        { toFun := ιA
          invFun := ⟨fun p => False.elim (hne_col p),
            continuous_iff_continuousAt.mpr fun p => False.elim (hne_col p)⟩
          left_inv := ⟨{
            toFun := fun ta => False.elim (not_mem_stdDiskBdry_zero ta.2.1 ta.2.2)
            continuous_toFun := continuous_iff_continuousAt.mpr
              fun ta => False.elim (not_mem_stdDiskBdry_zero ta.2.1 ta.2.2)
            map_zero_left := fun a => False.elim (not_mem_stdDiskBdry_zero a.1 a.2)
            map_one_left := fun a => False.elim (not_mem_stdDiskBdry_zero a.1 a.2) }⟩
          right_inv := ⟨{
            toFun := fun tp => False.elim (hne_col tp.2)
            continuous_toFun := continuous_iff_continuousAt.mpr fun tp => False.elim (hne_col tp.2)
            map_zero_left := fun p => False.elim (hne_col p)
            map_one_left := fun p => False.elim (hne_col p) }⟩ }
    | succ k' =>
      have hpos : ∀ p : handleBoxCollar (k' + 1) m r, 0 < ‖p.1.1‖ := fun p => by
        have hnb : ¬ ‖p.1.1‖ < r := by
          simpa only [Metric.mem_ball, dist_zero_right] using p.2.1.2
        linarith
      let projA : C(handleBoxCollar (k' + 1) m r, stdDiskBdry (k' + 1)) :=
        ⟨fun p => ⟨‖p.1.1‖⁻¹ • p.1.1, by
          simp only [stdDiskBdry, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ (ne_of_gt (hpos p))⟩, by
          refine Continuous.subtype_mk ?_ _
          have h1 : Continuous (fun p : handleBoxCollar (k' + 1) m r => p.1.1) :=
            continuous_fst.comp continuous_subtype_val
          exact (h1.norm.inv₀ fun p => ne_of_gt (hpos p)).smul h1⟩
      exact
        { toFun := ιA
          invFun := projA
          left_inv := ⟨{
            toFun := fun ta => ta.2
            continuous_toFun := continuous_snd
            map_zero_left := fun a => by
              apply Subtype.ext
              have hnorm : ‖a.1‖ = 1 := by
                simpa only [stdDiskBdry, Metric.mem_sphere, dist_zero_right] using a.2
              simp [projA, ιA, ι, hnorm]
            map_one_left := fun _ => rfl }⟩
          right_inv := ⟨{
            toFun := fun tp =>
              let t : ℝ := tp.1
              let p := tp.2
              let s : ℝ := (1 - t) * ‖p.1.1‖⁻¹ + t
              have hp_le : ‖p.1.1‖ ≤ 1 := by
                simpa only [stdDisk, Metric.mem_closedBall, dist_zero_right] using p.2.1.1
              have hp_ge : r ≤ ‖p.1.1‖ := by
                have hnb : ¬ ‖p.1.1‖ < r := by
                  simpa only [Metric.mem_ball, dist_zero_right] using p.2.1.2
                linarith
              have hs_nn : 0 ≤ s := add_nonneg (mul_nonneg (sub_nonneg.mpr tp.1.2.2) (inv_nonneg.mpr (norm_nonneg _))) tp.1.2.1
              have hsnorm : ‖s • p.1.1‖ = (1 - t) + t * ‖p.1.1‖ := by
                rw [norm_smul, Real.norm_of_nonneg hs_nn]
                dsimp only [s]
                rw [add_mul, mul_assoc, inv_mul_cancel₀ (ne_of_gt (hpos p)), mul_one]
              ⟨(s • p.1.1, t • p.1.2), ⟨⟨by
                simp only [stdDisk, Metric.mem_closedBall, dist_zero_right, hsnorm]
                have ht0 : 0 ≤ t := tp.1.2.1
                nlinarith, by
                simp only [Metric.mem_ball, dist_zero_right, hsnorm, not_lt]
                have ht0 : 0 ≤ t := tp.1.2.1
                have ht1 : t ≤ 1 := tp.1.2.2
                nlinarith⟩, by
                have ht0 : 0 ≤ t := tp.1.2.1
                simp only [stdDisk, Metric.mem_closedBall, dist_zero_right, norm_smul,
                  Real.norm_of_nonneg ht0]
                have hy : ‖p.1.2‖ ≤ 1 := by
                  simpa only [stdDisk, Metric.mem_closedBall, dist_zero_right] using p.2.2
                have ht1 : t ≤ 1 := tp.1.2.2
                nlinarith [norm_nonneg p.1.2]⟩⟩
            continuous_toFun := by
              refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
              · have h1 : Continuous (fun tp : unitInterval × handleBoxCollar (k' + 1) m r => tp.2.1.1) :=
                  continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
                have ht : Continuous (fun tp : unitInterval × handleBoxCollar (k' + 1) m r => (tp.1 : ℝ)) :=
                  continuous_subtype_val.comp continuous_fst
                have hs : Continuous (fun tp : unitInterval × handleBoxCollar (k' + 1) m r =>
                    (1 - (tp.1 : ℝ)) * ‖tp.2.1.1‖⁻¹ + (tp.1 : ℝ)) :=
                  ((continuous_const.sub ht).mul (h1.norm.inv₀ fun tp => ne_of_gt (hpos tp.2))).add ht
                exact hs.smul h1
              · fun_prop
            map_zero_left := fun p => by
              apply Subtype.ext; ext <;> simp [ιA, projA, ι]
            map_one_left := fun p => by
              apply Subtype.ext; ext <;> simp }⟩ }
  have heA : eA.toFun = ιA := by cases k <;> rfl
  exact isIso_relHMap_of_homotopyEquivs (stdDiskBdry_subset k) (handleBoxCollar_subset k m r)
    ι hιA eA heA eB rfl j

/-- **Thickened Handle `H_k ≅ ℤ`**! -/
def handleBoxRelHIsoZ (k m : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    relH (handleBoxCollar_subset k m r) k ≅ ZAb₀ := by
  let ι : C(stdDisk k, handleBox k m) :=
    ⟨fun x => ⟨(x.1, 0), x.2, Metric.mem_closedBall_self zero_le_one⟩, by fun_prop⟩
  have hιA : ∀ a : stdDiskBdry k, (ι ⟨a.1, stdDiskBdry_subset k a.2⟩).1 ∈ handleBoxCollar k m r :=
    fun a => by
      refine ⟨⟨stdDiskBdry_subset k a.2, ?_⟩, Metric.mem_closedBall_self zero_le_one⟩
      change a.1 ∉ Metric.ball (0 : EucN k) r
      simp only [Metric.mem_ball, dist_zero_right, not_lt]
      have hnorm : ‖a.1‖ = 1 := by simpa only [stdDiskBdry, Metric.mem_sphere, dist_zero_right] using a.2
      linarith
  have hiso := isIso_diskCoreIntoHandleBox k m hr0 hr1 k
  exact (@asIso _ _ _ _ (relHMap (stdDiskBdry_subset k) (handleBoxCollar_subset k m r) ι hιA k) hiso).symm.trans
    (diskPairHomologyIsoZ k)

/-- **Thickened Handle Vanishing `H_j = 0` for `j ≠ k`**! -/
theorem handleBoxRelH_isZero_of_ne (k m : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {j : ℕ} (hjk : j ≠ k) :
    IsZero (relH (handleBoxCollar_subset k m r) j) := by
  let ι : C(stdDisk k, handleBox k m) :=
    ⟨fun x => ⟨(x.1, 0), x.2, Metric.mem_closedBall_self zero_le_one⟩, by fun_prop⟩
  have hιA : ∀ a : stdDiskBdry k, (ι ⟨a.1, stdDiskBdry_subset k a.2⟩).1 ∈ handleBoxCollar k m r :=
    fun a => by
      refine ⟨⟨stdDiskBdry_subset k a.2, ?_⟩, Metric.mem_closedBall_self zero_le_one⟩
      change a.1 ∉ Metric.ball (0 : EucN k) r
      simp only [Metric.mem_ball, dist_zero_right, not_lt]
      have hnorm : ‖a.1‖ = 1 := by simpa only [stdDiskBdry, Metric.mem_sphere, dist_zero_right] using a.2
      linarith
  have hiso := isIso_diskCoreIntoHandleBox k m hr0 hr1 j
  exact (diskPairHomology_isZero_of_ne k j hjk).of_iso
    (@asIso _ _ _ _ (relHMap (stdDiskBdry_subset k) (handleBoxCollar_subset k m r) ι hιA j) hiso).symm

/-- **Abstract Milnor Thm. 3.1/3.2 Handle-Attachment Excision Package**:
For ANY topological space `X`, subspace `A ⊆ X`, collar neighborhood `A ⊆ U ⊆ X` with
`A ↪ U` a homotopy equivalence, closed excised subset `Z ⊆ A` with `closure Z ⊆ interior U`,
and finite pairwise-disjoint open decomposition `{H_i}_{i : ι}` of `X \ Z` where each
`(H_i, (U \ Z) ∩ H_i)` is pair-homotopy-equivalent to `(D^k, S^{k-1})`:
1. `IsZero (H_j(X, A; ℤ))` for ALL `j ≠ k`, AND
2. `H_k(X, A; ℤ) ≃+ (ι →₀ ℤ)` canonically! -/
theorem handleAttachment_isZero_of_ne {X : Type} [TopologicalSpace X]
    {A U Z : Set X} (hAU : A ⊆ U) (hZA : Z ⊆ A) (hclos : closure Z ⊆ interior U)
    (eAU : ContinuousMap.HomotopyEquiv A U)
    (heAU : eAU.toFun = ⟨Set.inclusion hAU, continuous_inclusion hAU⟩)
    {ι : Type} [Fintype ι] [DecidableEq ι] (H : ι → Set X)
    (hsub : ∀ i, H i ⊆ Set.univ \ Z)
    (hcov : ∀ b : (Set.univ \ Z : Set X), ∃ i, b.1 ∈ H i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (H i) (H j))
    (hopen : ∀ i, IsOpen ((Subtype.val : (Set.univ \ Z : Set X) → X) ⁻¹' H i))
    (k : ℕ)
    (hpiece : ∀ i j, j ≠ k →
      IsZero (relH (Set.inter_subset_right : (U \ Z) ∩ H i ⊆ H i) j))
    {j : ℕ} (hjk : j ≠ k) :
    IsZero (relH (Set.subset_univ A) j) := by
  have hiso_collar : IsIso (relHMap (Set.subset_univ A) (Set.subset_univ U)
      (ContinuousMap.id (Set.univ : Set X)) (fun a => hAU a.2) j) :=
    isIso_relHMap_of_homotopyEquivs (Set.subset_univ A) (Set.subset_univ U)
      (ContinuousMap.id _) (fun a => hAU a.2) eAU heAU (ContinuousMap.HomotopyEquiv.refl _) rfl j
  have hiso_exc : IsIso (SSetPair.homologyMap
      (topSSetPairHom
        (A := U \ Z) (B := Set.univ \ Z) (C := U) (D := Set.univ)
        (Set.sdiff_subset_sdiff_left (Set.subset_univ U)) (Set.subset_univ U)
        Set.sdiff_subset (Set.subset_univ _)) ZAb₀ j) :=
    singularHomology_excision_isIso (hZA.trans hAU) hclos j
  have hZ_diff : IsZero (relH (Set.sdiff_subset_sdiff_left (t := Z) (Set.subset_univ U)) j) :=
    relH_isZero_of_disjointClopen (Set.sdiff_subset_sdiff_left (t := Z) (Set.subset_univ U))
      H hsub hcov hdisj hopen j fun i => hpiece i j hjk
  have hIsoU : relH (Set.subset_univ A) j ≅ relH (Set.subset_univ U) j :=
    @asIso _ _ _ _ _ hiso_collar
  have hIsoExc : relH (Set.sdiff_subset_sdiff_left (t := Z) (Set.subset_univ U)) j ≅
      relH (Set.subset_univ U) j :=
    @asIso _ _ _ _ _ hiso_exc
  exact hZ_diff.of_iso (hIsoU.trans hIsoExc.symm)

/-- **Abstract Milnor Thm. 3.1/3.2 Free-Abelian Identification `H_k(X, A; ℤ) ≃+ (ι →₀ ℤ)`**! -/
def handleAttachmentAddEquivFinsupp {X : Type} [TopologicalSpace X]
    {A U Z : Set X} (hAU : A ⊆ U) (hZA : Z ⊆ A) (hclos : closure Z ⊆ interior U)
    (eAU : ContinuousMap.HomotopyEquiv A U)
    (heAU : eAU.toFun = ⟨Set.inclusion hAU, continuous_inclusion hAU⟩)
    {ι : Type} [Fintype ι] [DecidableEq ι] (H : ι → Set X)
    (hsub : ∀ i, H i ⊆ Set.univ \ Z)
    (hcov : ∀ b : (Set.univ \ Z : Set X), ∃ i, b.1 ∈ H i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (H i) (H j))
    (hopen : ∀ i, IsOpen ((Subtype.val : (Set.univ \ Z : Set X) → X) ⁻¹' H i))
    (k : ℕ)
    (hpieceIso : ∀ i, relH (Set.inter_subset_right : (U \ Z) ∩ H i ⊆ H i) k ≅ ZAb₀) :
    relH (Set.subset_univ A) k ≃+ (ι →₀ ℤ) := by
  have hiso_collar : IsIso (relHMap (Set.subset_univ A) (Set.subset_univ U)
      (ContinuousMap.id (Set.univ : Set X)) (fun a => hAU a.2) k) :=
    isIso_relHMap_of_homotopyEquivs (Set.subset_univ A) (Set.subset_univ U)
      (ContinuousMap.id _) (fun a => hAU a.2) eAU heAU (ContinuousMap.HomotopyEquiv.refl _) rfl k
  have hiso_exc : IsIso (SSetPair.homologyMap
      (topSSetPairHom
        (A := U \ Z) (B := Set.univ \ Z) (C := U) (D := Set.univ)
        (Set.sdiff_subset_sdiff_left (Set.subset_univ U)) (Set.subset_univ U)
        Set.sdiff_subset (Set.subset_univ _)) ZAb₀ k) :=
    singularHomology_excision_isIso (hZA.trans hAU) hclos k
  let e1 : relH (Set.subset_univ A) k ≅ relH (Set.sdiff_subset_sdiff_left (t := Z) (Set.subset_univ U)) k :=
    (@asIso _ _ _ _ _ hiso_collar).trans (@asIso _ _ _ _ _ hiso_exc).symm
  let e1Add : relH (Set.subset_univ A) k ≃+
      relH (Set.sdiff_subset_sdiff_left (t := Z) (Set.subset_univ U)) k :=
    e1.addCommGroupIsoToAddEquiv
  let e2Add := relHDisjointClopenAddEquiv (Set.sdiff_subset_sdiff_left (t := Z) (Set.subset_univ U))
    H hsub hcov hdisj hopen k
  let e3Add : (∀ i : ι, relH (Set.inter_subset_right : (U \ Z) ∩ H i ⊆ H i) k) ≃+ (ι → ℤ) :=
    AddEquiv.piCongrRight fun i => (hpieceIso i).addCommGroupIsoToAddEquiv
  let e4Add : (ι → ℤ) ≃+ (ι →₀ ℤ) :=
    { toFun := Finsupp.equivFunOnFinite.symm
      invFun := Finsupp.equivFunOnFinite
      left_inv := Finsupp.equivFunOnFinite.right_inv
      right_inv := Finsupp.equivFunOnFinite.left_inv
      map_add' := fun f g => by ext i; rfl }
  exact e1Add.trans (e2Add.trans (e3Add.trans e4Add))

/-! ### Part 4B — Brouwer Degree of Sphere Maps & Local Excision Sum Theorem -/

/-- **Degree of a continuous self-map `f : S^k → S^k`** (`k ≥ 1`), defined via the canonical
isomorphism `H_k(S^k; ℤ) ≅ ℤ` as the image of `1 ∈ ℤ`! -/
def sphereDegree (k : ℕ) (hk : k ≠ 0) (f : C(stdSphere k, stdSphere k)) : ℤ :=
  (((sphereHomologyTopIsoZ k hk).inv ≫ singHMap f k ≫ (sphereHomologyTopIsoZ k hk).hom).hom) (1 : ℤ)

/-- Every `AddMonoidHom ℤ ℤ` acts by multiplication by its value at `1`. -/
lemma addMonoidHom_int_apply (φ : ℤ →+ ℤ) (n : ℤ) : φ n = n * φ 1 := by
  have h : φ (n • (1 : ℤ)) = n • φ 1 := map_zsmul φ n 1
  simpa [zsmul_eq_mul] using h

lemma sphereDegree_id (k : ℕ) (hk : k ≠ 0) :
    sphereDegree k hk (ContinuousMap.id (stdSphere k)) = 1 := by
  unfold sphereDegree
  rw [singHMap_id, Category.id_comp, (sphereHomologyTopIsoZ k hk).inv_hom_id]
  rfl

lemma sphereDegree_comp (k : ℕ) (hk : k ≠ 0)
    (f g : C(stdSphere k, stdSphere k)) :
    sphereDegree k hk (g.comp f) = sphereDegree k hk g * sphereDegree k hk f := by
  unfold sphereDegree
  rw [singHMap_comp]
  let e := sphereHomologyTopIsoZ k hk
  let φf : ZAb₀ ⟶ ZAb₀ := e.inv ≫ singHMap f k ≫ e.hom
  let φg : ZAb₀ ⟶ ZAb₀ := e.inv ≫ singHMap g k ≫ e.hom
  have hcomp : e.inv ≫ (singHMap f k ≫ singHMap g k) ≫ e.hom = φf ≫ φg := by
    dsimp only [φf, φg]
    simp only [Category.assoc]
    rw [← Category.assoc e.hom e.inv, e.hom_inv_id, Category.id_comp]
  rw [hcomp]
  change φg.hom (φf.hom 1) = φg.hom 1 * φf.hom 1
  rw [addMonoidHom_int_apply φg.hom (φf.hom 1), mul_comm]

lemma sphereDegree_eq_of_homotopy (k : ℕ) (hk : k ≠ 0)
    {f g : C(stdSphere k, stdSphere k)} (H : f.Homotopy g) :
    sphereDegree k hk f = sphereDegree k hk g := by
  unfold sphereDegree
  rw [singHMap_eq_of_homotopy H k]

lemma sphereDegree_const (k : ℕ) (hk : k ≠ 0) (p : stdSphere k) :
    sphereDegree k hk (ContinuousMap.const (stdSphere k) p) = 0 := by
  unfold sphereDegree
  have hfac : ContinuousMap.const (stdSphere k) p =
      (ContinuousMap.const PUnit.{1} p).comp (ContinuousMap.const (stdSphere k) PUnit.unit) := rfl
  rw [hfac, singHMap_comp]
  have hZ : IsZero (singH PUnit.{1} k) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat.{0} k ZAb₀
      (TopCat.of PUnit.{1}) hk
  have h0 : singHMap (ContinuousMap.const (stdSphere k) PUnit.unit) k = 0 := hZ.eq_of_tgt _ _
  rw [h0, Limits.zero_comp, Limits.zero_comp, Limits.comp_zero]
  rfl

lemma sphereDegree_homeo_sq_eq_one (k : ℕ) (hk : k ≠ 0) (e : stdSphere k ≃ₜ stdSphere k) :
    (sphereDegree k hk (⟨e, e.continuous⟩ : C(stdSphere k, stdSphere k))) ^ 2 = 1 := by
  let fe : C(stdSphere k, stdSphere k) := ⟨e, e.continuous⟩
  let ge : C(stdSphere k, stdSphere k) := ⟨e.symm, e.symm.continuous⟩
  have hmul : sphereDegree k hk ge * sphereDegree k hk fe = 1 := by
    rw [← sphereDegree_comp]
    have hid : ge.comp fe = ContinuousMap.id (stdSphere k) := by
      ext x; simp [fe, ge]
    rw [hid, sphereDegree_id]
  have hdvd : sphereDegree k hk fe ∣ 1 := ⟨sphereDegree k hk ge, by linarith⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with h1 | hm1
  · simp [fe, h1]
  · simp [fe, hm1]

/-- **Punctured Sphere Contractibility**: For EVERY `k : ℕ` and `p : stdSphere (k + 1)`,
`S^{k+1} \ {p}` is **contractible** (explicit straight-line radial contraction to `-p`)! -/
instance contractibleSpace_sphere_compl_singleton (k : ℕ) (p : stdSphere (k + 1)) :
    ContractibleSpace (({p}ᶜ : Set (stdSphere (k + 1)))) := by
  have hv_ne : ∀ (x : ({p}ᶜ : Set (stdSphere (k + 1)))) (t : unitInterval),
      (1 - (t : ℝ)) • x.1.1 + (t : ℝ) • (-p.1) ≠ 0 := fun x t hv => by
    have hxnorm : ‖x.1.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.1.2
    have hpnorm : ‖p.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using p.2
    have ha : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have hb : 0 ≤ (t : ℝ) := t.2.1
    have hEq : (1 - (t : ℝ)) • x.1.1 = (t : ℝ) • p.1 := by
      have h1 : (1 - (t : ℝ)) • x.1.1 = -((t : ℝ) • (-p.1)) := eq_neg_of_add_eq_zero_left hv
      simpa [smul_neg, neg_neg] using h1
    have hnorm_eq : 1 - (t : ℝ) = (t : ℝ) := by
      have h1 := congrArg norm hEq
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        hxnorm, hpnorm, mul_one, mul_one] at h1
      exact h1
    have ht_half : (t : ℝ) = 1 / 2 := by linarith
    have hxp : x.1.1 = p.1 := by
      rw [ht_half] at hEq
      norm_num at hEq
      exact hEq
    exact x.2 (Subtype.ext hxp)
  have hv_ne_p : ∀ (x : ({p}ᶜ : Set (stdSphere (k + 1)))) (t : unitInterval),
      let v := (1 - (t : ℝ)) • x.1.1 + (t : ℝ) • (-p.1)
      ‖v‖⁻¹ • v ≠ p.1 := fun x t heq => by
    let v := (1 - (t : ℝ)) • x.1.1 + (t : ℝ) • (-p.1)
    have hne0 : v ≠ 0 := hv_ne x t
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hne0
    have hv_eq : v = ‖v‖ • p.1 := by
      have := congrArg (‖v‖ • ·) heq
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hv_pos), one_smul] at this
      exact this
    have hlin : (1 - (t : ℝ)) • x.1.1 = (‖v‖ + (t : ℝ)) • p.1 := by
      have h1 : (1 - (t : ℝ)) • x.1.1 = v + (t : ℝ) • p.1 := by
        dsimp only [v]; rw [smul_neg, sub_eq_add_neg]; abel
      rw [add_smul, ← hv_eq]
      exact h1
    have hxnorm : ‖x.1.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.1.2
    have hpnorm : ‖p.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using p.2
    have ha : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have hsum_pos : 0 < ‖v‖ + (t : ℝ) := add_pos_of_pos_of_nonneg hv_pos t.2.1
    have hnorm_eq : 1 - (t : ℝ) = ‖v‖ + (t : ℝ) := by
      have h1 := congrArg norm hlin
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg (le_of_lt hsum_pos),
        hxnorm, hpnorm, mul_one, mul_one] at h1
      exact h1
    rw [hnorm_eq] at hlin
    have hxp : x.1.1 = p.1 := smul_right_injective (EucN (k + 2)) (ne_of_gt hsum_pos) hlin
    exact x.2 (Subtype.ext hxp)
  let q : ({p}ᶜ : Set (stdSphere (k + 1))) :=
    ⟨⟨-p.1, by simp [stdSphere]⟩, fun h => by
      have hneg : -p.1 = p.1 := congrArg Subtype.val h
      have hp0 : p.1 = 0 := by
        have : (2 : ℝ) • p.1 = 0 := by
          rw [two_smul]
          calc p.1 + p.1 = -p.1 + p.1 := by rw [hneg]
            _ = 0 := neg_add_cancel _
        exact (smul_eq_zero.mp this).resolve_left (by norm_num)
      have hpnorm : ‖p.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using p.2
      rw [hp0, norm_zero] at hpnorm
      norm_num at hpnorm⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨q, ⟨{
    toFun := fun tx =>
      let v := (1 - (tx.1 : ℝ)) • tx.2.1.1 + (tx.1 : ℝ) • (-p.1)
      ⟨⟨‖v‖⁻¹ • v, by
        simp only [stdSphere, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne tx.2 tx.1))⟩,
       fun h => hv_ne_p tx.2 tx.1 (congrArg Subtype.val h)⟩
    continuous_toFun := by
      have hv_cont : Continuous (fun tx : unitInterval × ({p}ᶜ : Set (stdSphere (k + 1))) =>
          (1 - (tx.1 : ℝ)) • tx.2.1.1 + (tx.1 : ℝ) • (-p.1)) := by
        fun_prop
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact (hv_cont.norm.inv₀ fun tx => norm_ne_zero_iff.mpr (hv_ne tx.2 tx.1)).smul hv_cont
    map_zero_left := fun x => by
      apply Subtype.ext; apply Subtype.ext
      have hxnorm : ‖x.1.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.1.2
      simp [hxnorm]
    map_one_left := fun _ => by
      apply Subtype.ext; apply Subtype.ext
      have hpnorm : ‖p.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using p.2
      simp [q, hpnorm] }⟩⟩

/-- **Point-Pair Isomorphism on `S^k`**: For `k ≥ 1` and any `p ∈ S^k`, the canonical map
`π : H_k(S^k) ⟶ H_k(S^k, S^k \ {p})` is an **ISOMORPHISM**! -/
theorem isIso_sphereToPointRelH (k : ℕ) (hk : k ≠ 0) (p : stdSphere k) :
    IsIso ((topSSetPair (Set.subset_univ ({p}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k) := by
  cases k with
  | zero => exact absurd rfl hk
  | succ m =>
    let P := topSSetPair (Set.subset_univ ({p}ᶜ : Set (stdSphere (m + 1))))
    have hZ_top : IsZero (singH ({p}ᶜ : Set (stdSphere (m + 1))) (m + 1)) :=
      singH_isZero_of_contractible (X := ({p}ᶜ : Set (stdSphere (m + 1)))) (Nat.succ_ne_zero m)
    have hmono : Mono (P.homologyπ ZAb₀ (m + 1)) := by
      rw [AddCommGrpCat.mono_iff_injective]
      intro x y hxy
      have hsub : P.homologyπ ZAb₀ (m + 1) (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hex := P.homology_exact₂ ZAb₀ (m + 1)
      rw [ShortComplex.ab_exact_iff] at hex
      obtain ⟨a, ha⟩ := hex (x - y) hsub
      have ha0 : a = 0 := eq_zero_of_isZero hZ_top a
      rw [ha0, map_zero] at ha
      exact sub_eq_zero.mp ha.symm
    have hepi : Epi (P.homologyπ ZAb₀ (m + 1)) := by
      rw [AddCommGrpCat.epi_iff_surjective]
      intro z
      have hδ0 : P.homologyδ ZAb₀ (m + 1) m rfl z = 0 := by
        cases m with
        | zero =>
          -- `H_0(S^1 \ {p}) → H_0(S^1)` is an isomorphism (both path-connected!), hence mono!
          have hpc_compl : PathConnectedSpace ({p}ᶜ : Set (stdSphere 1)) := inferInstance
          have hpc_univ : PathConnectedSpace (Set.univ : Set (stdSphere 1)) :=
            (Homeomorph.Set.univ (stdSphere 1)).symm.pathConnectedSpace
          have hiso0 : IsIso (SSet.homologyMap P.hom ZAb₀ 0) :=
            isIso_singHMap_zero_of_pathConnected
              (⟨Set.inclusion (Set.subset_univ ({p}ᶜ : Set (stdSphere 1))),
                continuous_inclusion _⟩ : C(({p}ᶜ : Set (stdSphere 1)), (Set.univ : Set (stdSphere 1))))
          have hinj := (AddCommGrpCat.mono_iff_injective (SSet.homologyMap P.hom ZAb₀ 0)).mp
            (@IsIso.mono_of_iso _ _ _ _ _ hiso0)
          have hcomp := ConcreteCategory.congr_hom (P.homologyδ_comp ZAb₀ 1 0 rfl) z
          exact hinj (hcomp.trans (map_zero _).symm)
        | succ m' =>
          have hZ_m : IsZero (singH ({p}ᶜ : Set (stdSphere (m' + 2))) (m' + 1)) :=
            singH_isZero_of_contractible (X := ({p}ᶜ : Set (stdSphere (m' + 2)))) (Nat.succ_ne_zero m')
          exact eq_zero_of_isZero hZ_m _
      have hex := P.homology_exact₃ ZAb₀ (m + 1) m rfl
      rw [ShortComplex.ab_exact_iff] at hex
      exact hex z hδ0
    exact isIso_of_mono_of_epi (P.homologyπ ZAb₀ (m + 1))

/-- Canonical isomorphism `H_k(S^k; ℤ) ≅ H_k(S^k, S^k \ {p}; ℤ)` (`k ≥ 1`). -/
def sphereToPointRelHIso (k : ℕ) (hk : k ≠ 0) (p : stdSphere k) :
    singH (stdSphere k) k ≅ relH (Set.subset_univ ({p}ᶜ : Set (stdSphere k))) k := by
  have hiso := isIso_sphereToPointRelH k hk p
  exact (singHIsoOfHomeo (Homeomorph.Set.univ (stdSphere k)).symm k).trans
    (@asIso _ _ _ _ ((topSSetPair (Set.subset_univ ({p}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k) hiso)

/-- **Local Neighborhood Excision Isomorphism on `S^k`**:
For any open neighborhood `U` of `p` in `S^k`, `(U, U \ {p}) ↪ (S^k, S^k \ {p})` induces an
**ISOMORPHISM** `H_k(U, U \ {p}; ℤ) ≅ H_k(S^k, S^k \ {p}; ℤ)`! -/
theorem isIso_sphereLocalExcision (k : ℕ) (p : stdSphere k)
    (U : Set (stdSphere k)) (hU : IsOpen U) (hpU : p ∈ U) (j : ℕ) :
    IsIso (SSetPair.homologyMap
      (topSSetPairHom
        (A := {p}ᶜ \ Uᶜ) (B := Set.univ \ Uᶜ) (C := {p}ᶜ) (D := Set.univ)
        (Set.sdiff_subset_sdiff_left (Set.subset_univ _)) (Set.subset_univ _)
        Set.sdiff_subset (Set.subset_univ _)) ZAb₀ j) := by
  have hZA : Uᶜ ⊆ ({p}ᶜ : Set (stdSphere k)) := fun x hx hxp => hx (hxp ▸ hpU)
  have hclos : closure (Uᶜ) ⊆ interior ({p}ᶜ : Set (stdSphere k)) := by
    rw [hU.isClosed_compl.closure_eq, isClosed_singleton.isOpen_compl.interior_eq]
    exact hZA
  exact singularHomology_excision_isIso hZA hclos j

/-- **Local Degree** of `f : S^k → S^k` at an isolated preimage `x ∈ U` of `p` (`f⁻¹({p}) ∩ U = {x}`),
computed by excising `Uᶜ` from `(S^k, S^k \ {x})` and mapping `(U, U \ {x}) → (S^k, S^k \ {p})`! -/
def localSphereDegree (k : ℕ) (hk : k ≠ 0) (f : C(stdSphere k, stdSphere k))
    (U : Set (stdSphere k)) (hU : IsOpen U) (x : stdSphere k) (hxU : x ∈ U)
    (p : stdSphere k) (hpre : ∀ y ∈ U, f y = p → y = x) : ℤ := by
  let eGen : ZAb₀ ≅ relH (Set.subset_univ ({x}ᶜ : Set (stdSphere k))) k :=
    (sphereHomologyTopIsoZ k hk).symm.trans (sphereToPointRelHIso k hk x)
  have hisoExc := isIso_sphereLocalExcision k x U hU hxU k
  let eExc : relH (Set.sdiff_subset_sdiff_left (t := Uᶜ) (Set.subset_univ ({x}ᶜ : Set (stdSphere k)))) k ≅
      relH (Set.subset_univ ({x}ᶜ : Set (stdSphere k))) k :=
    @asIso _ _ _ _ _ hisoExc
  let fLoc : C((Set.univ \ Uᶜ : Set (stdSphere k)), (Set.univ : Set (stdSphere k))) :=
    ⟨fun y => ⟨f y.1, trivial⟩, Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _⟩
  have hfLocA : ∀ a : ({x}ᶜ \ Uᶜ : Set (stdSphere k)),
      (fLoc ⟨a.1, Set.sdiff_subset_sdiff_left (Set.subset_univ _) a.2⟩).1 ∈ ({p}ᶜ : Set (stdSphere k)) :=
    fun a hfp => a.2.1 (hpre a.1 (by simpa using a.2.2) hfp)
  let hMap : relH (Set.sdiff_subset_sdiff_left (t := Uᶜ) (Set.subset_univ ({x}ᶜ : Set (stdSphere k)))) k ⟶
      relH (Set.subset_univ ({p}ᶜ : Set (stdSphere k))) k :=
    relHMap (Set.sdiff_subset_sdiff_left (Set.subset_univ _)) (Set.subset_univ _) fLoc hfLocA k
  let eTgt : relH (Set.subset_univ ({p}ᶜ : Set (stdSphere k))) k ≅ ZAb₀ :=
    (sphereToPointRelHIso k hk p).symm.trans (sphereHomologyTopIsoZ k hk)
  exact ((eGen.hom ≫ eExc.inv ≫ hMap ≫ eTgt.hom).hom) (1 : ℤ)

/-- **THEOREM (LOCAL EXCISION DEGREE SUM FORMULA)**:
For ANY `k ≥ 1`, continuous `f : S^k → S^k`, target point `p : S^k`, and finite preimage
`f ⁻¹' {p} = Set.range x` (`x : ι → S^k`, `Fintype ι`) with pairwise disjoint open neighborhoods
`U : ι → Set (S^k)` (`x i ∈ U i`):
**`sphereDegree k hk f = ∑ i : ι, localSphereDegree k hk f (U i) (hopen i) (x i) (hxU i) p (hpre i)`**! -/
theorem sphereDegree_eq_sum_localDegrees (k : ℕ) (hk : k ≠ 0)
    (f : C(stdSphere k, stdSphere k)) (p : stdSphere k)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : ι → stdSphere k) (U : ι → Set (stdSphere k))
    (hopen : ∀ i, IsOpen (U i))
    (hxU : ∀ i, x i ∈ U i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hf_pre : f ⁻¹' {p} = Set.range x) :
    sphereDegree k hk f =
      ∑ i : ι, localSphereDegree k hk f (U i) (hopen i) (x i) (hxU i) p
        (fun y hyU hfy => by
          have hy_mem : y ∈ Set.range x := by rw [← hf_pre]; exact hfy
          obtain ⟨j, rfl⟩ := hy_mem
          by_cases hji : j = i
          · rw [hji]
          · exact False.elim ((hdisj j i hji).le_bot ⟨hxU j, hyU⟩)) := by
  let Uall : Set (stdSphere k) := ⋃ i : ι, U i
  have hUall_open : IsOpen Uall := isOpen_iUnion hopen
  let S_pre : Set (stdSphere k) := (f ⁻¹' {p})ᶜ
  have hS_open : IsOpen S_pre := (isClosed_singleton.preimage f.continuous).isOpen_compl
  have hZ_sub : Uallᶜ ⊆ S_pre := fun y hy hfy => by
    rw [hf_pre] at hfy
    obtain ⟨i, rfl⟩ := hfy
    exact hy (Set.mem_iUnion.mpr ⟨i, hxU i⟩)
  have hclos : closure (Uallᶜ) ⊆ interior S_pre := by
    rw [hUall_open.isClosed_compl.closure_eq, hS_open.interior_eq]
    exact hZ_sub
  have hisoExcAll := singularHomology_excision_isIso hZ_sub hclos k
  let eExcAll : relH (Set.sdiff_subset_sdiff_left (t := Uallᶜ) (Set.subset_univ S_pre)) k ≅
      relH (Set.subset_univ S_pre) k := @asIso _ _ _ _ _ hisoExcAll
  -- Partition `Set.univ \ Uallᶜ` by the pairwise-disjoint open sets `U i`!
  have hU_sub : ∀ i, U i ⊆ Set.univ \ Uallᶜ := fun i y hy =>
    ⟨trivial, fun h => h (Set.mem_iUnion.mpr ⟨i, hy⟩)⟩
  have hU_cov : ∀ b : (Set.univ \ Uallᶜ : Set (stdSphere k)), ∃ i, b.1 ∈ U i := fun b => by
    have hb : b.1 ∈ Uall := by simpa using b.2.2
    exact Set.mem_iUnion.mp hb
  have hU_open_sub : ∀ i, IsOpen ((Subtype.val : (Set.univ \ Uallᶜ : Set (stdSphere k)) → stdSphere k) ⁻¹' U i) :=
    fun i => (hopen i).preimage continuous_subtype_val
  let eSplit := relHDisjointClopenAddEquiv (Set.sdiff_subset_sdiff_left (t := Uallᶜ) (Set.subset_univ S_pre))
    U hU_sub hU_cov hdisj hU_open_sub k
  -- Helper homeomorphisms `U i ≃ₜ Set.univ \ (U i)ᶜ` and `(S_pre \ Uallᶜ) ∩ U i ≃ₜ {x i}ᶜ \ (U i)ᶜ`!
  have hpre_i : ∀ i (y : stdSphere k), y ∈ U i → f y = p → y = x i := fun i y hyU hfy => by
    have hy_mem : y ∈ Set.range x := by rw [← hf_pre]; exact hfy
    obtain ⟨j, rfl⟩ := hy_mem
    by_cases hji : j = i
    · rw [hji]
    · exact False.elim ((hdisj j i hji).le_bot ⟨hxU j, hyU⟩)
  have hpiece_eq : ∀ i, (S_pre \ Uallᶜ) ∩ U i = ({x i}ᶜ \ (U i)ᶜ) := fun i => by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff, not_not, S_pre,
      Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hfy, _⟩, hyU⟩
      have hfx : f (x i) = p := by
        have hx_mem : x i ∈ f ⁻¹' {p} := by rw [hf_pre]; exact ⟨i, rfl⟩
        exact hx_mem
      exact ⟨fun hyx => hfy (hyx ▸ hfx), hyU⟩
    · rintro ⟨hyx, hyU⟩
      exact ⟨⟨fun hfy => hyx (hpre_i i y hyU hfy), Set.mem_iUnion.mpr ⟨i, hyU⟩⟩, hyU⟩
  let ePiece : ∀ i : ι,
      topSSetPair (Set.inter_subset_right : (S_pre \ Uallᶜ) ∩ U i ⊆ U i) ≅
      topSSetPair (Set.sdiff_subset_sdiff_left (t := (U i)ᶜ) (Set.subset_univ ({x i}ᶜ : Set (stdSphere k)))) :=
    fun i =>
      let hL : TopCat.of ((S_pre \ Uallᶜ) ∩ U i : Set (stdSphere k)) ≅
          TopCat.of (({x i}ᶜ \ (U i)ᶜ : Set (stdSphere k))) :=
        TopCat.isoOfHomeo
          { toFun := fun a => ⟨a.1, by rw [← hpiece_eq i]; exact a.2⟩
            invFun := fun a => ⟨a.1, by rw [hpiece_eq i]; exact a.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }
      let hR : TopCat.of (U i) ≅ TopCat.of (Set.univ \ (U i)ᶜ : Set (stdSphere k)) :=
        TopCat.isoOfHomeo
          { toFun := fun a => ⟨a.1, trivial, by simp⟩
            invFun := fun a => ⟨a.1, by simpa using a.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }
      { hom := SSetPair.homMk (TopCat.toSSet.map hL.hom) (TopCat.toSSet.map hR.hom) (by
          change TopCat.toSSet.map hL.hom ≫ TopCat.toSSet.map _ =
            TopCat.toSSet.map _ ≫ TopCat.toSSet.map hR.hom
          rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp]; congr 1)
        inv := SSetPair.homMk (TopCat.toSSet.map hL.inv) (TopCat.toSSet.map hR.inv) (by
          change TopCat.toSSet.map hL.inv ≫ TopCat.toSSet.map _ =
            TopCat.toSSet.map _ ≫ TopCat.toSSet.map hR.inv
          rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp]; congr 1)
        hom_inv_id := by
          ext m σ
          · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) (TopCat.toSSet.mapIso hL).hom_inv_id)
          · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) (TopCat.toSSet.mapIso hR).hom_inv_id)
        inv_hom_id := by
          ext m σ
          · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) (TopCat.toSSet.mapIso hL).inv_hom_id)
          · exact congrArg (fun t => t σ) (congrArg (fun t => t.app m) (TopCat.toSSet.mapIso hR).inv_hom_id) }
  -- Generator `g_0 ∈ H_k(S^k)` corresponding to `1 ∈ ℤ`!
  let g0 : singH (stdSphere k) k := (sphereHomologyTopIsoZ k hk).inv.hom (1 : ℤ)
  let eUniv : singH (stdSphere k) k ≅ singH (Set.univ : Set (stdSphere k)) k :=
    singHIsoOfHomeo (Homeomorph.Set.univ (stdSphere k)).symm k
  let g_all : relH (Set.subset_univ S_pre) k :=
    ((topSSetPair (Set.subset_univ S_pre)).homologyπ ZAb₀ k).hom (eUniv.hom.hom g0)
  let w : relH (Set.sdiff_subset_sdiff_left (t := Uallᶜ) (Set.subset_univ S_pre)) k :=
    eExcAll.inv.hom g_all
  -- Identify each component `eSplit w i` with `eExc_i.inv (π_{x i} (eUniv g0))`!
  have hcomp_i : ∀ i : ι,
      ((SSetPair.homologyFunctor ZAb₀ k).mapIso (ePiece i)).hom.hom (eSplit w i) =
      (@asIso _ _ _ _ _ (isIso_sphereLocalExcision k (x i) (U i) (hopen i) (hxU i) k)).inv.hom
        (((topSSetPair (Set.subset_univ ({x i}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k).hom
          (eUniv.hom.hom g0)) := fun i => by
    let eExc_i := @asIso _ _ _ _ _ (isIso_sphereLocalExcision k (x i) (U i) (hopen i) (hxU i) k)
    have hinj := (AddCommGrpCat.mono_iff_injective eExc_i.hom).mp inferInstance
    apply hinj
    have hrhs : eExc_i.hom.hom (eExc_i.inv.hom
        (((topSSetPair (Set.subset_univ ({x i}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k).hom
          (eUniv.hom.hom g0))) =
        ((topSSetPair (Set.subset_univ ({x i}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k).hom
          (eUniv.hom.hom g0) :=
      ConcreteCategory.congr_hom eExc_i.inv_hom_id _
    rw [hrhs]
    -- Map `w = ∑ j, incl_j (eSplit w j)` via `eExcAll.hom ≫ incl_{S_pre ⊆ {x i}ᶜ}`!
    have hS_sub_i : S_pre ⊆ ({x i}ᶜ : Set (stdSphere k)) := fun y hy hyx => by
      have hx_pre : x i ∈ f ⁻¹' {p} := by rw [hf_pre]; exact ⟨i, rfl⟩
      exact hy (hyx ▸ hx_pre)
    let j_i : relH (Set.subset_univ S_pre) k ⟶ relH (Set.subset_univ ({x i}ᶜ : Set (stdSphere k))) k :=
      SSetPair.homologyMap
        (topSSetPairHom (Set.subset_univ S_pre) (Set.subset_univ ({x i}ᶜ : Set (stdSphere k)))
          hS_sub_i Set.Subset.rfl) ZAb₀ k
    have hj_g_all : j_i.hom g_all =
        ((topSSetPair (Set.subset_univ ({x i}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k).hom
          (eUniv.hom.hom g0) := by
      have hnat : (topSSetPair (Set.subset_univ S_pre)).homologyπ ZAb₀ k ≫ j_i =
          (topSSetPair (Set.subset_univ ({x i}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k := by
        have h1 := (((SSetPair.chainComplexFunctorπ.{0} AddCommGrpCat.{0}).app ZAb₀).naturality
          (topSSetPairHom (Set.subset_univ S_pre) (Set.subset_univ ({x i}ᶜ : Set (stdSphere k)))
            hS_sub_i Set.Subset.rfl)).symm
        have h2 : (topSSetPair (Set.subset_univ S_pre)).homologyπ ZAb₀ k ≫ j_i =
            HomologicalComplex.homologyMap
              (SSet.chainComplexMap
                (topSSetPairHom (Set.subset_univ S_pre) (Set.subset_univ ({x i}ᶜ : Set (stdSphere k)))
                  hS_sub_i Set.Subset.rfl).right ZAb₀) k ≫
              (topSSetPair (Set.subset_univ ({x i}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k := by
          have h2' := congrArg (fun φ => HomologicalComplex.homologyMap φ k) h1
          rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at h2'
          exact h2'
        have hid : SSet.chainComplexMap
            (topSSetPairHom (Set.subset_univ S_pre) (Set.subset_univ ({x i}ᶜ : Set (stdSphere k)))
              hS_sub_i Set.Subset.rfl).right ZAb₀ = 𝟙 _ := by
          change SSet.chainComplexMap (TopCat.toSSet.map (topSubIncl Set.Subset.rfl)) ZAb₀ = 𝟙 _
          have ht : topSubIncl (Set.Subset.rfl : (Set.univ : Set (stdSphere k)) ⊆ Set.univ) = 𝟙 _ := by
            ext y; rfl
          rw [ht, TopCat.toSSet.map_id]
          exact ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map_id _
        have hidH : HomologicalComplex.homologyMap
            (SSet.chainComplexMap
              (topSSetPairHom (Set.subset_univ S_pre) (Set.subset_univ ({x i}ᶜ : Set (stdSphere k)))
                hS_sub_i Set.Subset.rfl).right ZAb₀) k = 𝟙 _ :=
          (congrArg (fun φ => HomologicalComplex.homologyMap φ k) hid).trans
            (HomologicalComplex.homologyMap_id _ k)
        exact h2.trans ((congrArg (· ≫ _) hidH).trans (Category.id_comp _))
      exact ConcreteCategory.congr_hom hnat (eUniv.hom.hom g0)
    rw [← hj_g_all]
    have hw_eq : eExcAll.hom.hom w = g_all := ConcreteCategory.congr_hom eExcAll.inv_hom_id g_all
    rw [← hw_eq]
    have hdecomp : w = ∑ r : ι,
        (HomologicalComplex.homologyMap
          (relHDisjointClopenIncl (Set.sdiff_subset_sdiff_left (t := Uallᶜ) (Set.subset_univ S_pre))
            U hU_sub r) k).hom (eSplit w r) := (eSplit.left_inv w).symm
    conv_rhs => rw [hdecomp, map_sum, map_sum]
    rw [Finset.sum_eq_single i]
    · -- For `r = i`: `incl_i ≫ eExcAll.hom ≫ j_i = (ePiece i).hom ≫ eExc_i.hom`!
      have hsq : HomologicalComplex.homologyMap
            (relHDisjointClopenIncl (Set.sdiff_subset_sdiff_left (t := Uallᶜ) (Set.subset_univ S_pre))
              U hU_sub i) k ≫ eExcAll.hom ≫ j_i =
          ((SSetPair.homologyFunctor ZAb₀ k).mapIso (ePiece i)).hom ≫ eExc_i.hom := by
        change SSetPair.homologyMap _ ZAb₀ k ≫ SSetPair.homologyMap _ ZAb₀ k ≫ SSetPair.homologyMap _ ZAb₀ k =
          SSetPair.homologyMap _ ZAb₀ k ≫ SSetPair.homologyMap _ ZAb₀ k
        rw [← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp]
        congr 1
      exact (ConcreteCategory.congr_hom hsq (eSplit w i)).symm
    · -- For `r ≠ i`: `U r ⊆ {x i}ᶜ`, so `(U r, (S_pre \ Uallᶜ) ∩ U r) → (S^k, {x i}ᶜ)` factors through `({x i}ᶜ, {x i}ᶜ)` (which has 0 homology)!
      intro r _ hrne
      have hUr_sub : U r ⊆ ({x i}ᶜ : Set (stdSphere k)) := fun y hy hyx =>
        (hdisj r i hrne).le_bot ⟨hy, hyx ▸ hxU i⟩
      have hfac0 : HomologicalComplex.homologyMap
            (relHDisjointClopenIncl (Set.sdiff_subset_sdiff_left (t := Uallᶜ) (Set.subset_univ S_pre))
              U hU_sub r) k ≫ eExcAll.hom ≫ j_i = 0 := by
        change SSetPair.homologyMap _ ZAb₀ k ≫ SSetPair.homologyMap _ ZAb₀ k ≫ SSetPair.homologyMap _ ZAb₀ k = 0
        rw [← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp]
        have htr : topSSetPairHom (Set.inter_subset_right : (S_pre \ Uallᶜ) ∩ U r ⊆ U r)
              (Set.sdiff_subset_sdiff_left (t := Uallᶜ) (Set.subset_univ S_pre))
              Set.inter_subset_left (hU_sub r) ≫
            topSSetPairHom (Set.sdiff_subset_sdiff_left (t := Uallᶜ) (Set.subset_univ S_pre))
              (Set.subset_univ S_pre) Set.sdiff_subset (Set.subset_univ _) ≫
            topSSetPairHom (Set.subset_univ S_pre) (Set.subset_univ ({x i}ᶜ : Set (stdSphere k)))
              hS_sub_i Set.Subset.rfl =
            topSSetPairHom (Set.inter_subset_right : (S_pre \ Uallᶜ) ∩ U r ⊆ U r)
              (Set.Subset.rfl : ({x i}ᶜ : Set (stdSphere k)) ⊆ {x i}ᶜ)
              (fun y hy => hUr_sub hy.2) hUr_sub ≫
            topSSetPairHom (Set.Subset.rfl : ({x i}ᶜ : Set (stdSphere k)) ⊆ {x i}ᶜ)
              (Set.subset_univ ({x i}ᶜ : Set (stdSphere k))) Set.Subset.rfl (Set.subset_univ _) := by
          ext m σ <;> rfl
        rw [htr, SSetPair.homologyMap_comp]
        have hZ : IsZero (relH (Set.Subset.rfl : ({x i}ᶜ : Set (stdSphere k)) ⊆ {x i}ᶜ) k) :=
          relH_refl_isZero _ k
        exact (congrArg (· ≫ _) (hZ.eq_of_tgt _ _)).trans Limits.zero_comp
      exact ConcreteCategory.congr_hom hfac0 (eSplit w r)
    · intro h; exact absurd (Finset.mem_univ i) h
  -- Now map `g_all = eExcAll.hom (∑ i, incl_i (eSplit w i))` by `f : (S^k, S_pre) → (S^k, {p}ᶜ)`!
  let fUniv : C((Set.univ : Set (stdSphere k)), (Set.univ : Set (stdSphere k))) :=
    ⟨fun y => ⟨f y.1, trivial⟩, Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _⟩
  have hfUniv_pre : ∀ a : S_pre, (fUniv ⟨a.1, trivial⟩).1 ∈ ({p}ᶜ : Set (stdSphere k)) :=
    fun a hfp => a.2 hfp
  let hMapAll : relH (Set.subset_univ S_pre) k ⟶ relH (Set.subset_univ ({p}ᶜ : Set (stdSphere k))) k :=
    relHMap (Set.subset_univ S_pre) (Set.subset_univ ({p}ᶜ : Set (stdSphere k))) fUniv hfUniv_pre k
  let eTgt : relH (Set.subset_univ ({p}ᶜ : Set (stdSphere k))) k ≅ ZAb₀ :=
    (sphereToPointRelHIso k hk p).symm.trans (sphereHomologyTopIsoZ k hk)
  -- Check LHS: `eTgt.hom (hMapAll g_all) = sphereDegree k hk f`!
  have hlhs : eTgt.hom.hom (hMapAll.hom g_all) = sphereDegree k hk f := by
    have hnat : eUniv.hom ≫ (topSSetPair (Set.subset_univ S_pre)).homologyπ ZAb₀ k ≫ hMapAll =
        singHMap f k ≫ (sphereToPointRelHIso k hk p).hom := by
      have h1 := (((SSetPair.chainComplexFunctorπ.{0} AddCommGrpCat.{0}).app ZAb₀).naturality
        (pairMapToSSetPairHom (Set.subset_univ S_pre) (Set.subset_univ ({p}ᶜ : Set (stdSphere k)))
          fUniv hfUniv_pre)).symm
      have h2 : (topSSetPair (Set.subset_univ S_pre)).homologyπ ZAb₀ k ≫ hMapAll =
          singHMap fUniv k ≫ (topSSetPair (Set.subset_univ ({p}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k := by
        have h2' := congrArg (fun φ => HomologicalComplex.homologyMap φ k) h1
        rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at h2'
        exact h2'
      have htop : eUniv.hom ≫ singHMap fUniv k = singHMap f k ≫ eUniv.hom := by
        change singHMap _ k ≫ singHMap fUniv k = singHMap f k ≫ singHMap _ k
        rw [← singHMap_comp, ← singHMap_comp]; congr 1
      change eUniv.hom ≫ (topSSetPair (Set.subset_univ S_pre)).homologyπ ZAb₀ k ≫ hMapAll =
        singHMap f k ≫ (eUniv.hom ≫
          (topSSetPair (Set.subset_univ ({p}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k)
      exact (congrArg (eUniv.hom ≫ ·) h2).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) htop).trans (Category.assoc _ _ _)))
    have h3 : eTgt.hom.hom (hMapAll.hom g_all) =
        (sphereHomologyTopIsoZ k hk).hom.hom ((singHMap f k).hom g0) := by
      have h4 := ConcreteCategory.congr_hom hnat g0
      change ((sphereHomologyTopIsoZ k hk).hom).hom
        (((sphereToPointRelHIso k hk p).inv).hom (hMapAll.hom g_all)) = _
      have h5 : hMapAll.hom g_all =
          (sphereToPointRelHIso k hk p).hom.hom ((singHMap f k).hom g0) := h4
      rw [h5]
      have h6 : (sphereToPointRelHIso k hk p).inv.hom
          ((sphereToPointRelHIso k hk p).hom.hom ((singHMap f k).hom g0)) = (singHMap f k).hom g0 :=
        ConcreteCategory.congr_hom (sphereToPointRelHIso k hk p).hom_inv_id _
      rw [h6]
    exact h3
  rw [← hlhs]
  have hw_eq : eExcAll.hom.hom w = g_all := ConcreteCategory.congr_hom eExcAll.inv_hom_id g_all
  rw [← hw_eq]
  have hdecomp : w = ∑ i : ι,
      (HomologicalComplex.homologyMap
        (relHDisjointClopenIncl (Set.sdiff_subset_sdiff_left (t := Uallᶜ) (Set.subset_univ S_pre))
          U hU_sub i) k).hom (eSplit w i) := (eSplit.left_inv w).symm
  rw [hdecomp, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- Each summand matches `localSphereDegree k hk f (U i) ...`!
  let fLoc_i : C((Set.univ \ (U i)ᶜ : Set (stdSphere k)), (Set.univ : Set (stdSphere k))) :=
    ⟨fun y => ⟨f y.1, trivial⟩, Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _⟩
  have hfLoc_i : ∀ a : ({x i}ᶜ \ (U i)ᶜ : Set (stdSphere k)),
      (fLoc_i ⟨a.1, Set.sdiff_subset_sdiff_left (Set.subset_univ _) a.2⟩).1 ∈ ({p}ᶜ : Set (stdSphere k)) :=
    fun a hfp => a.2.1 (hpre_i i a.1 (by simpa using a.2.2) hfp)
  let hMap_i : relH (Set.sdiff_subset_sdiff_left (t := (U i)ᶜ) (Set.subset_univ ({x i}ᶜ : Set (stdSphere k)))) k ⟶
      relH (Set.subset_univ ({p}ᶜ : Set (stdSphere k))) k :=
    relHMap (Set.sdiff_subset_sdiff_left (Set.subset_univ _)) (Set.subset_univ _) fLoc_i hfLoc_i k
  have htri : HomologicalComplex.homologyMap
        (relHDisjointClopenIncl (Set.sdiff_subset_sdiff_left (t := Uallᶜ) (Set.subset_univ S_pre))
          U hU_sub i) k ≫ eExcAll.hom ≫ hMapAll =
      ((SSetPair.homologyFunctor ZAb₀ k).mapIso (ePiece i)).hom ≫ hMap_i := by
    change SSetPair.homologyMap _ ZAb₀ k ≫ SSetPair.homologyMap _ ZAb₀ k ≫ SSetPair.homologyMap _ ZAb₀ k =
      SSetPair.homologyMap _ ZAb₀ k ≫ SSetPair.homologyMap _ ZAb₀ k
    rw [← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp]
    congr 1
  have hstep := congrArg eTgt.hom.hom (ConcreteCategory.congr_hom htri (eSplit w i))
  refine hstep.trans ?_
  change eTgt.hom.hom (hMap_i.hom (((SSetPair.homologyFunctor ZAb₀ k).mapIso (ePiece i)).hom.hom (eSplit w i))) = _
  rw [hcomp_i i]
  rfl

end HandleExcisionAndDegree

/-! ## Part 5 — Pair Homotopy Invariance, Reflection Degree `-1`, Linear Determinant Degree & Local Linearization -/

section PairHomotopyAndDeterminantDegree

open scoped Classical

/-! ### Part 5A — Pair Homotopy Invariance (`relHMap_eq_of_pairHomotopy`) -/

lemma relHMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A B : Set X} {C D : Set Y} {E F : Set Z}
    (hAB : A ⊆ B) (hCD : C ⊆ D) (hEF : E ⊆ F)
    (f : C(B, D)) (hfA : ∀ a : A, (f ⟨a.1, hAB a.2⟩).1 ∈ C)
    (g : C(D, F)) (hgC : ∀ c : C, (g ⟨c.1, hCD c.2⟩).1 ∈ E)
    (n : ℕ) :
    relHMap hAB hEF (g.comp f) (fun a => hgC ⟨(f ⟨a.1, hAB a.2⟩).1, hfA a⟩) n =
      relHMap hAB hCD f hfA n ≫ relHMap hCD hEF g hgC n := by
  unfold relHMap
  rw [← SSetPair.homologyMap_comp]
  congr 1

lemma pairMapToSSetPairHom_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} {C D : Set Y} (hAB : A ⊆ B) (hCD : C ⊆ D)
    {f g : C(B, D)} (hfg : f = g)
    (hfA : ∀ a : A, (f ⟨a.1, hAB a.2⟩).1 ∈ C)
    (hgA : ∀ a : A, (g ⟨a.1, hAB a.2⟩).1 ∈ C) :
    pairMapToSSetPairHom hAB hCD f hfA = pairMapToSSetPairHom hAB hCD g hgA := by
  subst hfg; rfl

/-- **THEOREM (GENUINE PAIR HOMOTOPY INVARIANCE FOR RELATIVE SINGULAR HOMOLOGY)**:
If `H : C(unitInterval × B, D)` is a homotopy of maps of pairs from `(f, hfA)` to `(g, hgA)`
(carrying `I × A` into `C`), then `relHMap hAB hCD f hfA n = relHMap hAB hCD g hgA n` in EVERY
degree `n : ℕ`! -/
theorem relHMap_eq_of_pairHomotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} {C D : Set Y} (hAB : A ⊆ B) (hCD : C ⊆ D)
    {f g : C(B, D)}
    (hfA : ∀ a : A, (f ⟨a.1, hAB a.2⟩).1 ∈ C)
    (hgA : ∀ a : A, (g ⟨a.1, hAB a.2⟩).1 ∈ C)
    (H : C(unitInterval × B, D))
    (hH0 : ∀ b : B, H (0, b) = f b)
    (hH1 : ∀ b : B, H (1, b) = g b)
    (hHA : ∀ (t : unitInterval) (a : A), (H (t, ⟨a.1, hAB a.2⟩)).1 ∈ C)
    (n : ℕ) :
    relHMap hAB hCD f hfA n = relHMap hAB hCD g hgA n := by
  let IA : Set (unitInterval × X) := Set.univ ×ˢ A
  let IB : Set (unitInterval × X) := Set.univ ×ˢ B
  have hIAB : IA ⊆ IB := Set.prod_mono Set.Subset.rfl hAB
  let i0 : C(B, IB) := ⟨fun b => ⟨(0, b.1), trivial, b.2⟩, by fun_prop⟩
  let i1 : C(B, IB) := ⟨fun b => ⟨(1, b.1), trivial, b.2⟩, by fun_prop⟩
  let pr : C(IB, B) := ⟨fun p => ⟨p.1.2, p.2.2⟩, by fun_prop⟩
  have hi0A : ∀ a : A, (i0 ⟨a.1, hAB a.2⟩).1 ∈ IA := fun a => ⟨trivial, a.2⟩
  have hi1A : ∀ a : A, (i1 ⟨a.1, hAB a.2⟩).1 ∈ IA := fun a => ⟨trivial, a.2⟩
  have hprA : ∀ a : IA, (pr ⟨a.1, hIAB a.2⟩).1 ∈ A := fun a => a.2.2
  -- Show `relHMap pr n` is an isomorphism (using `isIso_relHMap_of_homotopyEquivs`)!
  let eB : ContinuousMap.HomotopyEquiv IB B :=
    { toFun := pr
      invFun := i0
      left_inv := ⟨{
        toFun := fun tp =>
          ⟨(⟨(tp.1 : ℝ) * (tp.2.1.1 : ℝ),
              mul_nonneg tp.1.2.1 tp.2.1.1.2.1,
              (mul_le_of_le_one_left tp.2.1.1.2.1 tp.1.2.2).trans tp.2.1.1.2.2⟩,
            tp.2.1.2), trivial, tp.2.2.2⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
          · refine Continuous.subtype_mk
              ((continuous_subtype_val.comp continuous_fst).mul
                (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))) _
          · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
        map_zero_left := fun p => by
          apply Subtype.ext; ext
          · change (0 : ℝ) * (p.1.1 : ℝ) = (0 : ℝ); ring
          · rfl
        map_one_left := fun p => by
          apply Subtype.ext; ext
          · change (1 : ℝ) * (p.1.1 : ℝ) = (p.1.1 : ℝ); ring
          · rfl }⟩
      right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }
  let prA : C(IA, A) := ⟨fun a => ⟨a.1.2, a.2.2⟩, by fun_prop⟩
  let i0A' : C(A, IA) := ⟨fun a => ⟨(0, a.1), trivial, a.2⟩, by fun_prop⟩
  let eA : ContinuousMap.HomotopyEquiv IA A :=
    { toFun := prA
      invFun := i0A'
      left_inv := ⟨{
        toFun := fun tp =>
          ⟨(⟨(tp.1 : ℝ) * (tp.2.1.1 : ℝ),
              mul_nonneg tp.1.2.1 tp.2.1.1.2.1,
              (mul_le_of_le_one_left tp.2.1.1.2.1 tp.1.2.2).trans tp.2.1.1.2.2⟩,
            tp.2.1.2), trivial, tp.2.2.2⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
          · refine Continuous.subtype_mk
              ((continuous_subtype_val.comp continuous_fst).mul
                (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))) _
          · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
        map_zero_left := fun p => by
          apply Subtype.ext; ext
          · change (0 : ℝ) * (p.1.1 : ℝ) = (0 : ℝ); ring
          · rfl
        map_one_left := fun p => by
          apply Subtype.ext; ext
          · change (1 : ℝ) * (p.1.1 : ℝ) = (p.1.1 : ℝ); ring
          · rfl }⟩
      right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }
  have hiso_pr : IsIso (relHMap hIAB hAB pr hprA n) :=
    isIso_relHMap_of_homotopyEquivs hIAB hAB pr hprA eA rfl eB rfl n
  have h01 : relHMap hAB hIAB i0 hi0A n = relHMap hAB hIAB i1 hi1A n := by
    have hcomp0 : relHMap hAB hIAB i0 hi0A n ≫ relHMap hIAB hAB pr hprA n =
        relHMap hAB hAB (pr.comp i0) (fun a => hprA ⟨(i0 ⟨a.1, hAB a.2⟩).1, hi0A a⟩) n :=
      (relHMap_comp hAB hIAB hAB i0 hi0A pr hprA n).symm
    have hcomp1 : relHMap hAB hIAB i1 hi1A n ≫ relHMap hIAB hAB pr hprA n =
        relHMap hAB hAB (pr.comp i1) (fun a => hprA ⟨(i1 ⟨a.1, hAB a.2⟩).1, hi1A a⟩) n :=
      (relHMap_comp hAB hIAB hAB i1 hi1A pr hprA n).symm
    have hpr_eq : pr.comp i0 = pr.comp i1 := by ext b; rfl
    have hmono_pr : Mono (relHMap hIAB hAB pr hprA n) := @IsIso.mono_of_iso _ _ _ _ _ hiso_pr
    apply (cancel_mono (relHMap hIAB hAB pr hprA n)).mp
    rw [hcomp0, hcomp1]
    unfold relHMap
    rw [pairMapToSSetPairHom_congr hAB hAB hpr_eq]
  let H' : C(IB, D) := ⟨fun p => H (p.1.1, ⟨p.1.2, p.2.2⟩), by
    exact H.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _))⟩
  have hH'A : ∀ a : IA, (H' ⟨a.1, hIAB a.2⟩).1 ∈ C := fun a => hHA a.1.1 ⟨a.1.2, a.2.2⟩
  have hf_eq : H'.comp i0 = f := by ext b; exact congrArg Subtype.val (hH0 b)
  have hg_eq : H'.comp i1 = g := by ext b; exact congrArg Subtype.val (hH1 b)
  have hL : relHMap hAB hCD f hfA n =
      relHMap hAB hIAB i0 hi0A n ≫ relHMap hIAB hCD H' hH'A n := by
    rw [← relHMap_comp hAB hIAB hCD i0 hi0A H' hH'A n]
    unfold relHMap
    rw [pairMapToSSetPairHom_congr hAB hCD hf_eq.symm]
  have hR : relHMap hAB hCD g hgA n =
      relHMap hAB hIAB i1 hi1A n ≫ relHMap hIAB hCD H' hH'A n := by
    rw [← relHMap_comp hAB hIAB hCD i1 hi1A H' hH'A n]
    unfold relHMap
    rw [pairMapToSSetPairHom_congr hAB hCD hg_eq.symm]
  rw [hL, hR, h01]

/-- **Local Homotopy Invariance of `localSphereDegree`**:
If `f` and `g` are homotopic on an open neighborhood `U ∋ x` via `H : I × U → S^k` with
`H(t, y) ≠ p` for all `y ∈ U \ {x}`, then `localSphereDegree f = localSphereDegree g`! -/
theorem localSphereDegree_eq_of_localHomotopy (k : ℕ) (hk : k ≠ 0)
    {f g : C(stdSphere k, stdSphere k)}
    (U : Set (stdSphere k)) (hU : IsOpen U) (x : stdSphere k) (hxU : x ∈ U) (p : stdSphere k)
    (hf_pre : ∀ y ∈ U, f y = p → y = x)
    (hg_pre : ∀ y ∈ U, g y = p → y = x)
    (H : C(unitInterval × (Set.univ \ Uᶜ : Set (stdSphere k)), stdSphere k))
    (hH0 : ∀ y : (Set.univ \ Uᶜ : Set (stdSphere k)), H (0, y) = f y.1)
    (hH1 : ∀ y : (Set.univ \ Uᶜ : Set (stdSphere k)), H (1, y) = g y.1)
    (hH_ne : ∀ (t : unitInterval) (y : (Set.univ \ Uᶜ : Set (stdSphere k))), y.1 ≠ x → H (t, y) ≠ p) :
    localSphereDegree k hk f U hU x hxU p hf_pre =
      localSphereDegree k hk g U hU x hxU p hg_pre := by
  let fLoc : C((Set.univ \ Uᶜ : Set (stdSphere k)), (Set.univ : Set (stdSphere k))) :=
    ⟨fun y => ⟨f y.1, trivial⟩, Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _⟩
  let gLoc : C((Set.univ \ Uᶜ : Set (stdSphere k)), (Set.univ : Set (stdSphere k))) :=
    ⟨fun y => ⟨g y.1, trivial⟩, Continuous.subtype_mk (g.continuous.comp continuous_subtype_val) _⟩
  have hfLocA : ∀ a : ({x}ᶜ \ Uᶜ : Set (stdSphere k)),
      (fLoc ⟨a.1, Set.sdiff_subset_sdiff_left (Set.subset_univ _) a.2⟩).1 ∈ ({p}ᶜ : Set (stdSphere k)) :=
    fun a hfp => a.2.1 (hf_pre a.1 (by simpa using a.2.2) hfp)
  have hgLocA : ∀ a : ({x}ᶜ \ Uᶜ : Set (stdSphere k)),
      (gLoc ⟨a.1, Set.sdiff_subset_sdiff_left (Set.subset_univ _) a.2⟩).1 ∈ ({p}ᶜ : Set (stdSphere k)) :=
    fun a hgp => a.2.1 (hg_pre a.1 (by simpa using a.2.2) hgp)
  let H_univ : C(unitInterval × (Set.univ \ Uᶜ : Set (stdSphere k)), (Set.univ : Set (stdSphere k))) :=
    ⟨fun ty => ⟨H ty, trivial⟩, Continuous.subtype_mk H.continuous _⟩
  have hmap_eq : relHMap (Set.sdiff_subset_sdiff_left (Set.subset_univ ({x}ᶜ : Set (stdSphere k))))
        (Set.subset_univ ({p}ᶜ : Set (stdSphere k))) fLoc hfLocA k =
      relHMap (Set.sdiff_subset_sdiff_left (Set.subset_univ ({x}ᶜ : Set (stdSphere k))))
        (Set.subset_univ ({p}ᶜ : Set (stdSphere k))) gLoc hgLocA k :=
    relHMap_eq_of_pairHomotopy
      (Set.sdiff_subset_sdiff_left (Set.subset_univ ({x}ᶜ : Set (stdSphere k))))
      (Set.subset_univ ({p}ᶜ : Set (stdSphere k))) hfLocA hgLocA H_univ
      (fun y => Subtype.ext (hH0 y)) (fun y => Subtype.ext (hH1 y))
      (fun t a => hH_ne t ⟨a.1, Set.sdiff_subset_sdiff_left (Set.subset_univ _) a.2⟩ a.2.1) k
  unfold localSphereDegree
  dsimp only
  change (((((sphereHomologyTopIsoZ k hk).symm.trans (sphereToPointRelHIso k hk x)).hom ≫
      (@asIso _ _ _ _ _ (isIso_sphereLocalExcision k x U hU hxU k)).inv ≫
      relHMap (Set.sdiff_subset_sdiff_left (Set.subset_univ ({x}ᶜ : Set (stdSphere k))))
        (Set.subset_univ ({p}ᶜ : Set (stdSphere k))) fLoc hfLocA k ≫
      ((sphereToPointRelHIso k hk p).symm.trans (sphereHomologyTopIsoZ k hk)).hom).hom) (1 : ℤ)) =
    (((((sphereHomologyTopIsoZ k hk).symm.trans (sphereToPointRelHIso k hk x)).hom ≫
      (@asIso _ _ _ _ _ (isIso_sphereLocalExcision k x U hU hxU k)).inv ≫
      relHMap (Set.sdiff_subset_sdiff_left (Set.subset_univ ({x}ᶜ : Set (stdSphere k))))
        (Set.subset_univ ({p}ᶜ : Set (stdSphere k))) gLoc hgLocA k ≫
      ((sphereToPointRelHIso k hk p).symm.trans (sphereHomologyTopIsoZ k hk)).hom).hom) (1 : ℤ))
  rw [hmap_eq]

/-! ### Part 5B — Coordinate Reflection `coordReflSphere k` Has `H_k = -𝟙` & `deg = -1` -/

/-- Reflection of coordinate `0` in `EucN (k + 1)`: `(x_0, x_1, ..., x_k) ↦ (-x_0, x_1, ..., x_k)`. -/
def coordReflEuc (k : ℕ) : EucN (k + 1) → EucN (k + 1) :=
  fun x => (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm (fun i => if i = 0 then -(x i) else x i)

lemma continuous_coordReflEuc (k : ℕ) : Continuous (coordReflEuc k) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin (k + 1) => ℝ)).comp
    (continuous_pi fun i => by
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        exact (PiLp.continuous_apply 2 (fun _ : Fin (k + 1) => ℝ) 0).neg
      · simp only [hi, ↓reduceIte]
        exact PiLp.continuous_apply 2 (fun _ : Fin (k + 1) => ℝ) i)

lemma norm_coordReflEuc (k : ℕ) (x : EucN (k + 1)) : ‖coordReflEuc k x‖ = ‖x‖ := by
  have hsq : ‖coordReflEuc k x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = 0 <;> simp [coordReflEuc, hi]
  have h1 := norm_nonneg (coordReflEuc k x)
  have h2 := norm_nonneg x
  nlinarith

/-- Reflection of coordinate `0` restricted to `S^k`. -/
def coordReflSphere (k : ℕ) : C(stdSphere k, stdSphere k) :=
  ⟨fun x => ⟨coordReflEuc k x.1, by
    simp only [stdSphere, Metric.mem_sphere, dist_zero_right, norm_coordReflEuc]
    simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2⟩,
   Continuous.subtype_mk ((continuous_coordReflEuc k).comp continuous_subtype_val) _⟩

/-- `Bool.not` acts as `-𝟙` on `singH₀BoolKernel`! -/
lemma singH₀BoolKernel_comp_not :
    singH₀BoolKernel ≫ singHMap (⟨Bool.not, continuous_of_discreteTopology⟩ : C(Bool, Bool)) 0 =
      - singH₀BoolKernel := by
  let fNot : C(Bool, Bool) := ⟨Bool.not, continuous_of_discreteTopology⟩
  let swap : ZAb₀ ⊞ ZAb₀ ⟶ ZAb₀ ⊞ ZAb₀ := biprod.desc biprod.inr biprod.inl
  -- First show `singHMap fNot 0 ≫ singH₀IsoBoolBiprod.hom = singH₀IsoBoolBiprod.hom ≫ swap`!
  have hswap : singHMap fNot 0 ≫ singH₀IsoBoolBiprod.hom = singH₀IsoBoolBiprod.hom ≫ swap := by
    let S := TopCat.toSSet.obj (TopCat.of Bool)
    let sf : S ⟶ S := TopCat.toSSet.map (TopCat.ofHom fNot)
    let L0 : (S.chainComplex ZAb₀).X 0 ⟶ (S.chainComplex ZAb₀).cycles 0 :=
      (S.chainComplex ZAb₀).liftCycles (𝟙 _) 0 (by simp) (by simp)
    have hL0_epi : Epi L0 := by
      have hinv : (S.chainComplex ZAb₀).iCycles 0 ≫ L0 = 𝟙 _ := by
        rw [← cancel_mono ((S.chainComplex ZAb₀).iCycles 0), Category.assoc,
          HomologicalComplex.liftCycles_i, Category.comp_id, Category.id_comp]
      have : IsSplitEpi L0 := ⟨⟨(S.chainComplex ZAb₀).iCycles 0, hinv⟩⟩
      infer_instance
    apply (cancel_epi ((S.chainComplex ZAb₀).homologyπ 0)).mp
    apply (cancel_epi L0).mp
    apply SSet.chainComplex_hom_ext
    intro x
    have hl : S.ιChainComplex x ≫ L0 =
        (S.chainComplex ZAb₀).liftCycles (S.ιChainComplex x) 0 (by simp) (by simp) := by
      rw [← cancel_mono ((S.chainComplex ZAb₀).iCycles 0), Category.assoc,
        HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i, Category.comp_id]
    have hval : ∀ y : S.obj (op (SimplexCategory.mk 0)),
        (S.chainComplex ZAb₀).liftCycles (S.ιChainComplex y) 0 (by simp) (by simp) ≫
          (S.chainComplex ZAb₀).homologyπ 0 ≫ singH₀IsoBoolBiprod.hom =
        if (TopCat.toSSetObjEquiv (TopCat.of Bool) (op (SimplexCategory.mk 0)) y
            (StdSimplex.single (R := ℝ) (0 : Fin 1))) then biprod.inl else biprod.inr := fun y => by
      have h1 := S.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom ZAb₀ y
      let φ₁ : (sigmaConst.obj ZAb₀).obj S.π₀ ⟶ (sigmaConst.obj ZAb₀).obj (ZerothHomotopy (TopCat.of Bool)) :=
        ((sigmaConst.obj ZAb₀).mapIso TopCat.zerothHomotopyEquiv.toIso.symm).hom
      let φ₂ : (sigmaConst.obj ZAb₀).obj (ZerothHomotopy (TopCat.of Bool)) ⟶ (sigmaConst.obj ZAb₀).obj Bool :=
        ((sigmaConst.obj ZAb₀).mapIso (Equiv.toIso boolZerothHomotopyEquiv)).hom
      let φ₃ : (sigmaConst.obj ZAb₀).obj Bool ⟶ ZAb₀ ⊞ ZAb₀ :=
        Sigma.desc (fun b : Bool => if b then (biprod.inl : ZAb₀ ⟶ ZAb₀ ⊞ ZAb₀) else biprod.inr)
      have hdecomp : singH₀IsoBoolBiprod.hom =
          (S.homology₀Iso ZAb₀).hom ≫ φ₁ ≫ φ₂ ≫ φ₃ :=
        Category.assoc ((S.homology₀Iso ZAb₀).hom) φ₁ (φ₂ ≫ φ₃)
      rw [hdecomp]
      have hstep : (S.chainComplex ZAb₀).liftCycles (S.ιChainComplex y) 0 (by simp) (by simp) ≫
            (S.chainComplex ZAb₀).homologyπ 0 ≫ (S.homology₀Iso ZAb₀).hom ≫ φ₁ ≫ φ₂ ≫ φ₃ =
          Sigma.ι (fun _ : S.π₀ => ZAb₀) (SSet.π₀.mk y) ≫ φ₁ ≫ φ₂ ≫ φ₃ := by
        rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
          Category.assoc ((S.chainComplex ZAb₀).liftCycles _ _ _ _), h1]
        simp only [Category.assoc]
      refine hstep.trans ?_
      have hstep1 : Sigma.ι (fun _ : S.π₀ => ZAb₀) (SSet.π₀.mk y) ≫ φ₁ =
          Sigma.ι (fun _ : ZerothHomotopy (TopCat.of Bool) => ZAb₀)
            (TopCat.zerothHomotopyEquiv.symm (SSet.π₀.mk y)) := by
        dsimp only [φ₁]; simp [sigmaConst]
      have hstep2 : Sigma.ι (fun _ : ZerothHomotopy (TopCat.of Bool) => ZAb₀)
            (TopCat.zerothHomotopyEquiv.symm (SSet.π₀.mk y)) ≫ φ₂ =
          Sigma.ι (fun _ : Bool => ZAb₀)
            (boolZerothHomotopyEquiv (TopCat.zerothHomotopyEquiv.symm (SSet.π₀.mk y))) := by
        dsimp only [φ₂]; simp [sigmaConst]
      rw [← Category.assoc, hstep1, ← Category.assoc, hstep2]
      dsimp only [φ₃]
      rw [Sigma.ι_comp_desc]
      rfl
    have hL : (S.chainComplex ZAb₀).liftCycles (S.ιChainComplex x) 0 (by simp) (by simp) ≫
        (S.chainComplex ZAb₀).homologyπ 0 ≫ singHMap fNot 0 ≫ singH₀IsoBoolBiprod.hom =
        if !(TopCat.toSSetObjEquiv (TopCat.of Bool) (op (SimplexCategory.mk 0)) x
            (StdSimplex.single (R := ℝ) (0 : Fin 1))) then biprod.inl else biprod.inr := by
      have hnatπ : (S.chainComplex ZAb₀).homologyπ 0 ≫ SSet.homologyMap sf ZAb₀ 0 =
          HomologicalComplex.cyclesMap (SSet.chainComplexMap sf ZAb₀) 0 ≫
            (S.chainComplex ZAb₀).homologyπ 0 :=
        HomologicalComplex.homologyπ_naturality (SSet.chainComplexMap sf ZAb₀) 0
      have hmap : S.ιChainComplex x ≫ (SSet.chainComplexMap sf ZAb₀).f 0 =
          S.ιChainComplex (sf.app (op (SimplexCategory.mk 0)) x) :=
        SSet.ι_chainComplexMap_f (X := S) (Y := S) (f := sf) (R := ZAb₀) x
      have hlift_eq : (S.chainComplex ZAb₀).liftCycles
          (S.ιChainComplex x ≫ (SSet.chainComplexMap sf ZAb₀).f 0) 0 (by simp) (by simp) =
          (S.chainComplex ZAb₀).liftCycles
            (S.ιChainComplex (sf.app (op (SimplexCategory.mk 0)) x)) 0 (by simp) (by simp) := by
        rw [← cancel_mono ((S.chainComplex ZAb₀).iCycles 0),
          HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i, hmap]
      have h1 : (S.chainComplex ZAb₀).liftCycles (S.ιChainComplex x) 0 (by simp) (by simp) ≫
            (S.chainComplex ZAb₀).homologyπ 0 ≫ SSet.homologyMap sf ZAb₀ 0 ≫ singH₀IsoBoolBiprod.hom =
          (S.chainComplex ZAb₀).liftCycles (S.ιChainComplex x) 0 (by simp) (by simp) ≫
            ((S.chainComplex ZAb₀).homologyπ 0 ≫ SSet.homologyMap sf ZAb₀ 0) ≫ singH₀IsoBoolBiprod.hom :=
        congrArg ((S.chainComplex ZAb₀).liftCycles (S.ιChainComplex x) 0 (by simp) (by simp) ≫ ·)
          (Category.assoc _ _ _).symm
      have h2 : (S.chainComplex ZAb₀).liftCycles (S.ιChainComplex x) 0 (by simp) (by simp) ≫
            (HomologicalComplex.cyclesMap (SSet.chainComplexMap sf ZAb₀) 0 ≫
              (S.chainComplex ZAb₀).homologyπ 0) ≫ singH₀IsoBoolBiprod.hom =
          ((S.chainComplex ZAb₀).liftCycles (S.ιChainComplex x) 0 (by simp) (by simp) ≫
            HomologicalComplex.cyclesMap (SSet.chainComplexMap sf ZAb₀) 0) ≫
            (S.chainComplex ZAb₀).homologyπ 0 ≫ singH₀IsoBoolBiprod.hom :=
        (congrArg ((S.chainComplex ZAb₀).liftCycles (S.ιChainComplex x) 0 (by simp) (by simp) ≫ ·)
          (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
      have h3 : ((S.chainComplex ZAb₀).liftCycles (S.ιChainComplex x) 0 (by simp) (by simp) ≫
            HomologicalComplex.cyclesMap (SSet.chainComplexMap sf ZAb₀) 0) ≫
            (S.chainComplex ZAb₀).homologyπ 0 ≫ singH₀IsoBoolBiprod.hom =
          (S.chainComplex ZAb₀).liftCycles
            (S.ιChainComplex (sf.app (op (SimplexCategory.mk 0)) x)) 0 (by simp) (by simp) ≫
            (S.chainComplex ZAb₀).homologyπ 0 ≫ singH₀IsoBoolBiprod.hom := by
        rw [HomologicalComplex.liftCycles_comp_cyclesMap, hlift_eq]
      exact h1.trans ((congrArg (fun φ => (S.chainComplex ZAb₀).liftCycles (S.ιChainComplex x) 0 (by simp) (by simp) ≫
        φ ≫ singH₀IsoBoolBiprod.hom) hnatπ).trans (h2.trans (h3.trans (hval (sf.app (op (SimplexCategory.mk 0)) x)))))
    have hR : (S.chainComplex ZAb₀).liftCycles (S.ιChainComplex x) 0 (by simp) (by simp) ≫
        (S.chainComplex ZAb₀).homologyπ 0 ≫ singH₀IsoBoolBiprod.hom ≫ swap =
        if !(TopCat.toSSetObjEquiv (TopCat.of Bool) (op (SimplexCategory.mk 0)) x
            (StdSimplex.single (R := ℝ) (0 : Fin 1))) then biprod.inl else biprod.inr := by
      have hass : (S.chainComplex ZAb₀).liftCycles (S.ιChainComplex x) 0 (by simp) (by simp) ≫
            (S.chainComplex ZAb₀).homologyπ 0 ≫ singH₀IsoBoolBiprod.hom ≫ swap =
          ((S.chainComplex ZAb₀).liftCycles (S.ιChainComplex x) 0 (by simp) (by simp) ≫
            (S.chainComplex ZAb₀).homologyπ 0 ≫ singH₀IsoBoolBiprod.hom) ≫ swap :=
        (congrArg ((S.chainComplex ZAb₀).liftCycles (S.ιChainComplex x) 0 (by simp) (by simp) ≫ ·)
          (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
      rw [hass, hval x]
      cases TopCat.toSSetObjEquiv (TopCat.of Bool) (op (SimplexCategory.mk 0)) x
          (StdSimplex.single (R := ℝ) (0 : Fin 1)) <;> simp [swap]
    calc S.ιChainComplex x ≫ L0 ≫ (S.chainComplex ZAb₀).homologyπ 0 ≫
          singHMap fNot 0 ≫ singH₀IsoBoolBiprod.hom
        = (S.ιChainComplex x ≫ L0) ≫ (S.chainComplex ZAb₀).homologyπ 0 ≫
          singHMap fNot 0 ≫ singH₀IsoBoolBiprod.hom := by simp only [Category.assoc]
      _ = (if !(TopCat.toSSetObjEquiv (TopCat.of Bool) (op (SimplexCategory.mk 0)) x
            (StdSimplex.single (R := ℝ) (0 : Fin 1))) then biprod.inl else biprod.inr) := by
          rw [hl]; exact hL
      _ = (S.ιChainComplex x ≫ L0) ≫ (S.chainComplex ZAb₀).homologyπ 0 ≫
          singH₀IsoBoolBiprod.hom ≫ swap := by rw [hl]; exact hR.symm
      _ = S.ιChainComplex x ≫ L0 ≫ (S.chainComplex ZAb₀).homologyπ 0 ≫
          singH₀IsoBoolBiprod.hom ≫ swap := by simp only [Category.assoc]
  -- Now conjugate `singH₀BoolKernel` by `singH₀IsoBoolBiprod`!
  rw [← cancel_mono singH₀IsoBoolBiprod.hom, Category.assoc, hswap, Preadditive.neg_comp]
  unfold singH₀BoolKernel
  rw [Category.assoc, ← Category.assoc singH₀IsoBoolBiprod.inv, singH₀IsoBoolBiprod.inv_hom_id,
    Category.id_comp, Category.assoc, singH₀IsoBoolBiprod.inv_hom_id, Category.comp_id]
  apply biprod.hom_ext
  · simp [swap]
  · simp [swap]

/-- **Naturality of Mayer–Vietoris `δ` under any self-map preserving `A` and `B`!** -/
lemma mayerVietoris_δ_naturality_self {X : Type} [TopologicalSpace X]
    {A B : Set X} (hcov : interior A ∪ interior B = Set.univ)
    (f : C(X, X)) (hfA : ∀ a ∈ A, f a ∈ A) (hfB : ∀ b ∈ B, f b ∈ B) (m : ℕ) :
    singHMap f (m + 1) ≫
      (mayerVietorisSupIso hcov (m + 1)).inv ≫
      (mayerVietorisShortComplex_shortExact
        (subsetSubcomplex (X := TopCat.of X) A)
        (subsetSubcomplex (X := TopCat.of X) B)).δ (m + 1) m rfl ≫
      (ssetHomologyIsoOfIso
        ((toSSetSubsetIso (X := TopCat.of X) (A ∩ B)).trans
          (SSet.Subcomplex.eqToIso (subsetSubcomplex_inter A B))) m).inv =
    (mayerVietorisSupIso hcov (m + 1)).inv ≫
      (mayerVietorisShortComplex_shortExact
        (subsetSubcomplex (X := TopCat.of X) A)
        (subsetSubcomplex (X := TopCat.of X) B)).δ (m + 1) m rfl ≫
      (ssetHomologyIsoOfIso
        ((toSSetSubsetIso (X := TopCat.of X) (A ∩ B)).trans
          (SSet.Subcomplex.eqToIso (subsetSubcomplex_inter A B))) m).inv ≫
      singHMap (⟨fun x => ⟨f x.1, hfA x.1 x.2.1, hfB x.1 x.2.2⟩,
        Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _⟩ :
          C((A ∩ B : Set X), (A ∩ B : Set X))) m := by
  let XT : TopCat.{0} := TopCat.of X
  let S₁ := subsetSubcomplex (X := XT) A
  let S₂ := subsetSubcomplex (X := XT) B
  let M := mayerVietorisShortComplex S₁ S₂
  let hM := mayerVietorisShortComplex_shortExact S₁ S₂
  let hIsoSup := mayerVietorisSupIso hcov (m + 1)
  let hIsoInf := ssetHomologyIsoOfIso
    ((toSSetSubsetIso (X := XT) (A ∩ B)).trans (SSet.Subcomplex.eqToIso (subsetSubcomplex_inter A B))) m
  let fAB : C((A ∩ B : Set X), (A ∩ B : Set X)) :=
    ⟨fun x => ⟨f x.1, hfA x.1 x.2.1, hfB x.1 x.2.2⟩,
     Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _⟩
  let sf : TopCat.toSSet.obj XT ⟶ TopCat.toSSet.obj XT := TopCat.toSSet.map (TopCat.ofHom f)
  -- Restrict `sf` to `S₁`, `S₂`, `S₁ ⊓ S₂`, `S₁ ⊔ S₂`!
  have hS₁ : ∀ {k} (σ : (TopCat.toSSet.obj XT).obj k), σ ∈ S₁.obj k → sf.app k σ ∈ S₁.obj k :=
    fun σ hσ _ ⟨y, hy⟩ => by
      have h1 : TopCat.toSSetObjEquiv XT _ (sf.app _ σ) y = f (TopCat.toSSetObjEquiv XT _ σ y) := rfl
      rw [← hy, h1]; exact hfA _ (hσ ⟨y, rfl⟩)
  have hS₂ : ∀ {k} (σ : (TopCat.toSSet.obj XT).obj k), σ ∈ S₂.obj k → sf.app k σ ∈ S₂.obj k :=
    fun σ hσ _ ⟨y, hy⟩ => by
      have h1 : TopCat.toSSetObjEquiv XT _ (sf.app _ σ) y = f (TopCat.toSSetObjEquiv XT _ σ y) := rfl
      rw [← hy, h1]; exact hfB _ (hσ ⟨y, rfl⟩)
  let sf₁ : (S₁ : SSet.{0}) ⟶ (S₁ : SSet.{0}) :=
    { app := fun k => TypeCat.ofHom fun σ => ⟨sf.app k σ.1, hS₁ σ.1 σ.2⟩
      naturality := fun _ _ u => by ext σ; apply Subtype.ext; exact congrArg (fun t => t σ.1) (sf.naturality u) }
  let sf₂ : (S₂ : SSet.{0}) ⟶ (S₂ : SSet.{0}) :=
    { app := fun k => TypeCat.ofHom fun σ => ⟨sf.app k σ.1, hS₂ σ.1 σ.2⟩
      naturality := fun _ _ u => by ext σ; apply Subtype.ext; exact congrArg (fun t => t σ.1) (sf.naturality u) }
  let sf_inf : ((S₁ ⊓ S₂ : (TopCat.toSSet.obj XT).Subcomplex) : SSet.{0}) ⟶
      ((S₁ ⊓ S₂ : (TopCat.toSSet.obj XT).Subcomplex) : SSet.{0}) :=
    { app := fun k => TypeCat.ofHom fun σ => ⟨sf.app k σ.1, hS₁ σ.1 σ.2.1, hS₂ σ.1 σ.2.2⟩
      naturality := fun _ _ u => by ext σ; apply Subtype.ext; exact congrArg (fun t => t σ.1) (sf.naturality u) }
  let sf_sup : ((S₁ ⊔ S₂ : (TopCat.toSSet.obj XT).Subcomplex) : SSet.{0}) ⟶
      ((S₁ ⊔ S₂ : (TopCat.toSSet.obj XT).Subcomplex) : SSet.{0}) :=
    { app := fun k => TypeCat.ofHom fun σ =>
        ⟨sf.app k σ.1, σ.2.elim (fun h => Or.inl (hS₁ σ.1 h)) (fun h => Or.inr (hS₂ σ.1 h))⟩
      naturality := fun _ _ u => by ext σ; apply Subtype.ext; exact congrArg (fun t => t σ.1) (sf.naturality u) }
  let ψ : M ⟶ M :=
    { τ₁ := SSet.chainComplexMap sf_inf ZAb₀
      τ₂ := biprod.map (SSet.chainComplexMap sf₁ ZAb₀) (SSet.chainComplexMap sf₂ ZAb₀)
      τ₃ := SSet.chainComplexMap sf_sup ZAb₀
      comm₁₂ := by
        apply biprod.hom_ext
        · simp only [M, mayerVietorisShortComplex, Category.assoc, biprod.map_fst,
            biprod.lift_fst_assoc, biprod.lift_fst]
          rw [← ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map_comp,
            ← ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map_comp]
          congr 1
        · simp only [M, mayerVietorisShortComplex, Category.assoc, biprod.map_snd,
            biprod.lift_snd_assoc, biprod.lift_snd, Preadditive.neg_comp, Preadditive.comp_neg]
          congr 1
          rw [← ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map_comp,
            ← ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map_comp]
          congr 1
      comm₂₃ := by
        apply biprod.hom_ext'
        · simp only [M, mayerVietorisShortComplex, biprod.inl_map_assoc,
            biprod.inl_desc_assoc, biprod.inl_desc]
          rw [← ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map_comp,
            ← ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map_comp]
          congr 1
        · simp only [M, mayerVietorisShortComplex, biprod.inr_map_assoc,
            biprod.inr_desc_assoc, biprod.inr_desc]
          rw [← ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map_comp,
            ← ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀).map_comp]
          congr 1 }
  have hnat_δ : hM.δ (m + 1) m rfl ≫ HomologicalComplex.homologyMap ψ.τ₁ m =
      HomologicalComplex.homologyMap ψ.τ₃ (m + 1) ≫ hM.δ (m + 1) m rfl :=
    HomologicalComplex.HomologySequence.δ_naturality ψ hM hM (m + 1) m rfl
  have hsup_comm : HomologicalComplex.homologyMap ψ.τ₃ (m + 1) ≫ hIsoSup.hom =
      hIsoSup.hom ≫ singHMap f (m + 1) := by
    let C₀ := (SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀
    let F₁ := HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ) (m + 1)
    change F₁.map (C₀.map _) ≫ F₁.map (C₀.map _) = F₁.map (C₀.map _) ≫ F₁.map (C₀.map _)
    rw [← F₁.map_comp, ← F₁.map_comp, ← C₀.map_comp, ← C₀.map_comp]
    congr 2
  have hsup_inv : singHMap f (m + 1) ≫ hIsoSup.inv =
      hIsoSup.inv ≫ HomologicalComplex.homologyMap ψ.τ₃ (m + 1) := by
    rw [Iso.comp_inv_eq, Category.assoc, hsup_comm, ← Category.assoc, hIsoSup.inv_hom_id, Category.id_comp]
  have hinf_comm : hIsoInf.hom ≫ HomologicalComplex.homologyMap ψ.τ₁ m =
      singHMap fAB m ≫ hIsoInf.hom := by
    let C₀ := (SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀
    let F₀ := HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ) m
    change F₀.map (C₀.map _) ≫ F₀.map (C₀.map _) = F₀.map (C₀.map _) ≫ F₀.map (C₀.map _)
    rw [← F₀.map_comp, ← F₀.map_comp, ← C₀.map_comp, ← C₀.map_comp]
    congr 2
  have hinf_inv : HomologicalComplex.homologyMap ψ.τ₁ m ≫ hIsoInf.inv =
      hIsoInf.inv ≫ singHMap fAB m := by
    have h1 : HomologicalComplex.homologyMap ψ.τ₁ m ≫ hIsoInf.inv =
        (hIsoInf.inv ≫ hIsoInf.hom) ≫ HomologicalComplex.homologyMap ψ.τ₁ m ≫ hIsoInf.inv :=
      (Category.id_comp _).symm.trans (congrArg (· ≫ _) hIsoInf.inv_hom_id.symm)
    have h2 : (hIsoInf.inv ≫ hIsoInf.hom) ≫ HomologicalComplex.homologyMap ψ.τ₁ m ≫ hIsoInf.inv =
        hIsoInf.inv ≫ (hIsoInf.hom ≫ HomologicalComplex.homologyMap ψ.τ₁ m) ≫ hIsoInf.inv :=
      (Category.assoc _ _ _).trans (congrArg (hIsoInf.inv ≫ ·) (Category.assoc _ _ _).symm)
    have h3 : hIsoInf.inv ≫ (singHMap fAB m ≫ hIsoInf.hom) ≫ hIsoInf.inv =
        hIsoInf.inv ≫ singHMap fAB m :=
      congrArg (hIsoInf.inv ≫ ·)
        ((Category.assoc _ _ _).trans ((congrArg (singHMap fAB m ≫ ·) hIsoInf.hom_inv_id).trans (Category.comp_id _)))
    exact h1.trans (h2.trans ((congrArg (fun φ => hIsoInf.inv ≫ φ ≫ hIsoInf.inv) hinf_comm).trans h3))
  have hstep1 : singHMap f (m + 1) ≫ hIsoSup.inv ≫ hM.δ (m + 1) m rfl ≫ hIsoInf.inv =
      (singHMap f (m + 1) ≫ hIsoSup.inv) ≫ hM.δ (m + 1) m rfl ≫ hIsoInf.inv :=
    (Category.assoc _ _ _).symm
  have hstep2 : (singHMap f (m + 1) ≫ hIsoSup.inv) ≫ hM.δ (m + 1) m rfl ≫ hIsoInf.inv =
      hIsoSup.inv ≫ (HomologicalComplex.homologyMap ψ.τ₃ (m + 1) ≫ hM.δ (m + 1) m rfl) ≫ hIsoInf.inv := by
    rw [hsup_inv]; exact (Category.assoc _ _ _).trans (congrArg (hIsoSup.inv ≫ ·) (Category.assoc _ _ _).symm)
  have hstep3 : hIsoSup.inv ≫ (HomologicalComplex.homologyMap ψ.τ₃ (m + 1) ≫ hM.δ (m + 1) m rfl) ≫ hIsoInf.inv =
      hIsoSup.inv ≫ (hM.δ (m + 1) m rfl ≫ HomologicalComplex.homologyMap ψ.τ₁ m) ≫ hIsoInf.inv := by
    rw [hnat_δ]
  have hstep4 : hIsoSup.inv ≫ (hM.δ (m + 1) m rfl ≫ HomologicalComplex.homologyMap ψ.τ₁ m) ≫ hIsoInf.inv =
      hIsoSup.inv ≫ hM.δ (m + 1) m rfl ≫ (HomologicalComplex.homologyMap ψ.τ₁ m ≫ hIsoInf.inv) :=
    congrArg (hIsoSup.inv ≫ ·) (Category.assoc _ _ _)
  have hstep5 : hIsoSup.inv ≫ hM.δ (m + 1) m rfl ≫ (HomologicalComplex.homologyMap ψ.τ₁ m ≫ hIsoInf.inv) =
      hIsoSup.inv ≫ hM.δ (m + 1) m rfl ≫ hIsoInf.inv ≫ singHMap fAB m :=
    congrArg (hIsoSup.inv ≫ hM.δ (m + 1) m rfl ≫ ·) hinf_inv
  exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans hstep5)))

/-- **COORDINATE REFLECTION ACTS AS `-𝟙` ON `H_k(S^k; ℤ)` FOR ALL `k ≥ 1`**! -/
theorem singHMap_coordReflSphere_eq_neg_id (k : ℕ) (hk : k ≠ 0) :
    singHMap (coordReflSphere k) k = - 𝟙 (singH (stdSphere k) k) := by
  induction k with
  | zero => exact absurd rfl hk
  | succ m ih =>
    have hlast_ne0 : Fin.last (m + 1) ≠ (0 : Fin (m + 2)) := by
      intro h; have := congrArg Fin.val h; simp at this
    have hpres_last : ∀ x : stdSphere (m + 1),
        (coordReflSphere (m + 1) x).1 (Fin.last (m + 1)) = x.1 (Fin.last (m + 1)) := fun x => by
      simp [coordReflSphere, coordReflEuc, hlast_ne0]
    have hfU : ∀ x ∈ upperCap m, coordReflSphere (m + 1) x ∈ upperCap m := fun x hx => by
      change -(1 / 2 : ℝ) < (coordReflSphere (m + 1) x).1 (Fin.last (m + 1))
      rw [hpres_last]; exact hx
    have hfL : ∀ x ∈ lowerCap m, coordReflSphere (m + 1) x ∈ lowerCap m := fun x hx => by
      change (coordReflSphere (m + 1) x).1 (Fin.last (m + 1)) < 1 / 2
      rw [hpres_last]; exact hx
    let fAB : C((upperCap m ∩ lowerCap m : Set (stdSphere (m + 1))),
        (upperCap m ∩ lowerCap m : Set (stdSphere (m + 1)))) :=
      ⟨fun x => ⟨coordReflSphere (m + 1) x.1, hfU x.1 x.2.1, hfL x.1 x.2.2⟩,
       Continuous.subtype_mk ((coordReflSphere (m + 1)).continuous.comp continuous_subtype_val) _⟩
    -- Commutation of `fAB` with `equatorialBandHomotopyEquiv m`!
    have hband_comm : (equatorialBandHomotopyEquiv m).toFun.comp fAB =
        (coordReflSphere m).comp (equatorialBandHomotopyEquiv m).toFun := by
      ext x j
      have hdrop : dropLastEuc m (coordReflEuc (m + 1) x.1.1) = coordReflEuc m (dropLastEuc m x.1.1) := by
        ext i
        by_cases hi : i = 0
        · subst hi
          have h0 : (Fin.castSucc (0 : Fin (m + 1))) = (0 : Fin (m + 2)) := rfl
          simp [dropLastEuc, coordReflEuc, h0]
        · have hne : (Fin.castSucc i) ≠ (0 : Fin (m + 2)) := fun h =>
            hi (Fin.ext (by simpa using congrArg Fin.val h))
          simp [dropLastEuc, coordReflEuc, hi]
      have hnorm : ‖dropLastEuc m (coordReflEuc (m + 1) x.1.1)‖ = ‖dropLastEuc m x.1.1‖ := by
        rw [hdrop, norm_coordReflEuc]
      have hsmul : ∀ (c : ℝ) (v : EucN (m + 1)), coordReflEuc m (c • v) = c • coordReflEuc m v := fun c v => by
        ext i; by_cases hi : i = 0 <;> simp [coordReflEuc, hi]
      change (‖dropLastEuc m (coordReflEuc (m + 1) x.1.1)‖⁻¹ • dropLastEuc m (coordReflEuc (m + 1) x.1.1)) j =
        coordReflEuc m (‖dropLastEuc m x.1.1‖⁻¹ • dropLastEuc m x.1.1) j
      rw [hdrop, norm_coordReflEuc, hsmul]
    have hnat := mayerVietoris_δ_naturality_self (upperCap_union_lowerCap_interior m)
      (coordReflSphere (m + 1)) hfU hfL m
    cases m with
    | zero =>
      -- Base case `k = 1`: `fAB` conjugates via `e = equatorialBandHomotopyEquiv 0 ≫ stdSphereZeroHomeoBool` to `Bool.not`!
      let eEq := equatorialBandHomotopyEquiv 0
      let eB := stdSphereZeroHomeoBool
      let fNot : C(Bool, Bool) := ⟨Bool.not, continuous_of_discreteTopology⟩
      have hbool_comm : (⟨eB, eB.continuous⟩ : C(stdSphere 0, Bool)).comp (coordReflSphere 0) =
          fNot.comp ⟨eB, eB.continuous⟩ := by
        ext x
        have hnorm : ‖x.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2
        have hsq : (x.1 0) ^ 2 = 1 := by
          have := congrArg (· ^ 2) hnorm
          rw [EuclideanSpace.norm_sq_eq] at this; simpa using this
        rcases sq_eq_one_iff.mp hsq with h1 | hm1
        · have hn : ¬ (0 : ℝ) ≤ -1 := by norm_num
          simp [eB, stdSphereZeroHomeoBool, coordReflSphere, coordReflEuc, fNot, h1, hn]
        · have hn : ¬ (0 : ℝ) ≤ -1 := by norm_num
          simp [eB, stdSphereZeroHomeoBool, coordReflSphere, coordReflEuc, fNot, hm1, hn]
      let eTot : ContinuousMap.HomotopyEquiv (upperCap 0 ∩ lowerCap 0 : Set (stdSphere 1)) Bool :=
        eEq.trans eB.toHomotopyEquiv
      have htot_comm : singHMap fAB 0 ≫ (singHIsoOfHomotopyEquiv eTot 0).hom =
          (singHIsoOfHomotopyEquiv eTot 0).hom ≫ singHMap fNot 0 := by
        change singHMap fAB 0 ≫ singHMap ((⟨eB, eB.continuous⟩ : C(stdSphere 0, Bool)).comp eEq.toFun) 0 =
          singHMap ((⟨eB, eB.continuous⟩ : C(stdSphere 0, Bool)).comp eEq.toFun) 0 ≫ singHMap fNot 0
        rw [← singHMap_comp, ← singHMap_comp]
        congr 1
        ext x
        have h1 := congrArg (fun φ : C(_, stdSphere 0) => eB (φ x)) hband_comm
        have h2 := congrArg (fun φ : C(stdSphere 0, Bool) => φ (eEq.toFun x)) hbool_comm
        exact h1.trans h2
      -- Look at `T := hIsoSup.inv ≫ hM.δ 1 0 rfl ≫ hIsoInf.inv ≫ (singHIsoOfHomotopyEquiv eTot 0).hom`!
      -- It is a MONOMORPHISM `H_1(S^1) ⟶ H_0(Bool)` whose image lies in `ker(singH₀ε Bool) = im(singH₀BoolKernel)`!
      let XT : TopCat.{0} := TopCat.of (stdSphere 1)
      let S₁ := subsetSubcomplex (X := XT) (upperCap 0)
      let S₂ := subsetSubcomplex (X := XT) (lowerCap 0)
      let M := mayerVietorisShortComplex S₁ S₂
      have hM : M.ShortExact := mayerVietorisShortComplex_shortExact S₁ S₂
      let hIsoSup := mayerVietorisSupIso (upperCap_union_lowerCap_interior 0) 1
      let hIsoInf := ssetHomologyIsoOfIso
        ((toSSetSubsetIso (X := XT) (upperCap 0 ∩ lowerCap 0)).trans
          (SSet.Subcomplex.eqToIso (subsetSubcomplex_inter (upperCap 0) (lowerCap 0)))) 0
      let eAB := singHIsoOfHomotopyEquiv eTot 0
      let T : singH (stdSphere 1) 1 ⟶ singH Bool 0 :=
        hIsoSup.inv ≫ hM.δ 1 0 rfl ≫ hIsoInf.inv ≫ eAB.hom
      have hT_comm : singHMap (coordReflSphere 1) 1 ≫ T = T ≫ singHMap fNot 0 := by
        have hnat' : singHMap (coordReflSphere 1) 1 ≫ hIsoSup.inv ≫ hM.δ 1 0 rfl ≫ hIsoInf.inv =
            hIsoSup.inv ≫ hM.δ 1 0 rfl ≫ hIsoInf.inv ≫ singHMap fAB 0 := hnat
        have h1 : singHMap (coordReflSphere 1) 1 ≫ T =
            (singHMap (coordReflSphere 1) 1 ≫ hIsoSup.inv ≫ hM.δ 1 0 rfl ≫ hIsoInf.inv) ≫ eAB.hom := by
          dsimp only [T]
          exact (congrArg (singHMap (coordReflSphere 1) 1 ≫ ·)
            ((congrArg (hIsoSup.inv ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)).trans
            (Category.assoc _ _ _).symm
        have h2 : (hIsoSup.inv ≫ hM.δ 1 0 rfl ≫ hIsoInf.inv ≫ singHMap fAB 0) ≫ eAB.hom =
            hIsoSup.inv ≫ hM.δ 1 0 rfl ≫ hIsoInf.inv ≫ (singHMap fAB 0 ≫ eAB.hom) :=
          (Category.assoc _ _ _).trans
            (congrArg (hIsoSup.inv ≫ ·) ((Category.assoc _ _ _).trans (congrArg (hM.δ 1 0 rfl ≫ ·) (Category.assoc _ _ _))))
        have h3 : hIsoSup.inv ≫ hM.δ 1 0 rfl ≫ hIsoInf.inv ≫ (eAB.hom ≫ singHMap fNot 0) =
            T ≫ singHMap fNot 0 := by
          dsimp only [T]
          exact ((congrArg (hIsoSup.inv ≫ hM.δ 1 0 rfl ≫ ·) (Category.assoc _ _ _).symm).trans
            ((congrArg (hIsoSup.inv ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm))
        exact h1.trans ((congrArg (· ≫ eAB.hom) hnat').trans
          (h2.trans ((congrArg (hIsoSup.inv ≫ hM.δ 1 0 rfl ≫ hIsoInf.inv ≫ ·) htot_comm).trans h3)))
      -- `T` is mono because `hM.δ 1 0 rfl` is mono (since `M.X₂.homology 1 = 0`)!
      have hMid1Zero : IsZero (M.X₂.homology 1) :=
        isZero_homology_biprod 1
          ((singH_isZero_of_contractible (X := upperCap 0) one_ne_zero).of_iso
            (ssetHomologyIsoOfIso (toSSetSubsetIso (X := XT) (upperCap 0)) 1).symm)
          ((singH_isZero_of_contractible (X := lowerCap 0) one_ne_zero).of_iso
            (ssetHomologyIsoOfIso (toSSetSubsetIso (X := XT) (lowerCap 0)) 1).symm)
      have hδ_mono : Mono (hM.δ 1 0 rfl) := by
        rw [AddCommGrpCat.mono_iff_injective]
        intro a b hab
        have hsub : hM.δ 1 0 rfl (a - b) = 0 := by rw [map_sub, hab, sub_self]
        have hex := hM.homology_exact₃ 1 0 rfl
        rw [ShortComplex.ab_exact_iff] at hex
        obtain ⟨y, hy⟩ := hex (a - b) hsub
        rw [eq_zero_of_isZero hMid1Zero y, map_zero] at hy
        exact sub_eq_zero.mp hy.symm
      have hT_mono : Mono T := by
        rw [AddCommGrpCat.mono_iff_injective]
        intro a b hab
        have h1 : eAB.hom (hIsoInf.inv (hM.δ 1 0 rfl (hIsoSup.inv a))) =
            eAB.hom (hIsoInf.inv (hM.δ 1 0 rfl (hIsoSup.inv b))) := hab
        have hinj_eAB : Function.Injective eAB.hom :=
          (AddCommGrpCat.mono_iff_injective eAB.hom).mp (IsIso.mono_of_iso eAB.hom)
        have hinj_inf : Function.Injective hIsoInf.inv :=
          (AddCommGrpCat.mono_iff_injective hIsoInf.inv).mp (IsIso.mono_of_iso hIsoInf.inv)
        have hinj_δ : Function.Injective (hM.δ 1 0 rfl) :=
          (AddCommGrpCat.mono_iff_injective (hM.δ 1 0 rfl)).mp hδ_mono
        have hinj_sup : Function.Injective hIsoSup.inv :=
          (AddCommGrpCat.mono_iff_injective hIsoSup.inv).mp (IsIso.mono_of_iso hIsoSup.inv)
        exact hinj_sup (hinj_δ (hinj_inf (hinj_eAB h1)))
      -- Also `T ≫ singH₀ε Bool = 0` because `hM.δ 1 0 rfl ≫ H_0(M.f) = 0`!
      have hT_ε : T ≫ singH₀ε Bool = 0 := by
        let iL : C((upperCap 0 ∩ lowerCap 0 : Set (stdSphere 1)), upperCap 0) :=
          ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩
        let hIsoA0 := ssetHomologyIsoOfIso (toSSetSubsetIso (X := XT) (upperCap 0)) 0
        let p₁ : M.X₂ ⟶ ((S₁ : SSet.{0}).chainComplex ZAb₀) := biprod.fst
        have hFst : HomologicalComplex.homologyMap M.f 0 ≫ HomologicalComplex.homologyMap p₁ 0 =
            hIsoInf.inv ≫ singHMap iL 0 ≫ hIsoA0.hom := by
          let C₀ := (SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb₀
          let F₀ := HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ) 0
          have h1 : HomologicalComplex.homologyMap M.f 0 ≫ HomologicalComplex.homologyMap p₁ 0 =
              HomologicalComplex.homologyMap
                (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_left : S₁ ⊓ S₂ ≤ S₁)) ZAb₀) 0 := by
            rw [← HomologicalComplex.homologyMap_comp]
            exact congrArg (fun φ => HomologicalComplex.homologyMap φ 0) (biprod.lift_fst _ _)
          rw [h1]
          have hcomm : hIsoInf.hom ≫ HomologicalComplex.homologyMap
                (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_left : S₁ ⊓ S₂ ≤ S₁)) ZAb₀) 0 =
              singHMap iL 0 ≫ hIsoA0.hom := by
            change F₀.map (C₀.map _) ≫ F₀.map (C₀.map _) = F₀.map (C₀.map _) ≫ F₀.map (C₀.map _)
            rw [← F₀.map_comp, ← F₀.map_comp, ← C₀.map_comp, ← C₀.map_comp]
            congr 2
          exact (Category.id_comp _).symm.trans
            ((congrArg (· ≫ _) hIsoInf.inv_hom_id.symm).trans
              ((Category.assoc _ _ _).trans (congrArg (hIsoInf.inv ≫ ·) hcomm)))
        have hε_eq : hIsoInf.inv ≫ eAB.hom ≫ singH₀ε Bool =
            HomologicalComplex.homologyMap M.f 0 ≫ HomologicalComplex.homologyMap p₁ 0 ≫
              hIsoA0.inv ≫ singH₀ε (upperCap 0) := by
          have ha : hIsoInf.inv ≫ eAB.hom ≫ singH₀ε Bool =
              hIsoInf.inv ≫ singH₀ε (upperCap 0 ∩ lowerCap 0 : Set (stdSphere 1)) :=
            congrArg (hIsoInf.inv ≫ ·) (singHMap_comp_ε eTot.toFun)
          have hb : hIsoInf.inv ≫ singH₀ε (upperCap 0 ∩ lowerCap 0 : Set (stdSphere 1)) =
              hIsoInf.inv ≫ singHMap iL 0 ≫ singH₀ε (upperCap 0) :=
            congrArg (hIsoInf.inv ≫ ·) (singHMap_comp_ε iL).symm
          have hc0 := hIsoA0.hom_inv_id_assoc (singH₀ε (upperCap 0))
          have hc : hIsoInf.inv ≫ singHMap iL 0 ≫ singH₀ε (upperCap 0) =
              (hIsoInf.inv ≫ singHMap iL 0 ≫ hIsoA0.hom) ≫ hIsoA0.inv ≫ singH₀ε (upperCap 0) :=
            ((Category.assoc _ _ _).trans
              (congrArg (hIsoInf.inv ≫ ·)
                ((Category.assoc _ _ _).trans (congrArg (singHMap iL 0 ≫ ·) hc0)))).symm
          have hd : (hIsoInf.inv ≫ singHMap iL 0 ≫ hIsoA0.hom) ≫ hIsoA0.inv ≫ singH₀ε (upperCap 0) =
              HomologicalComplex.homologyMap M.f 0 ≫ HomologicalComplex.homologyMap p₁ 0 ≫
                hIsoA0.inv ≫ singH₀ε (upperCap 0) :=
            (congrArg (· ≫ hIsoA0.inv ≫ singH₀ε (upperCap 0)) hFst.symm).trans (Category.assoc _ _ _)
          exact ha.trans (hb.trans (hc.trans hd))
        dsimp only [T]
        have hs1 : (hIsoSup.inv ≫ hM.δ 1 0 rfl ≫ hIsoInf.inv ≫ eAB.hom) ≫ singH₀ε Bool =
            hIsoSup.inv ≫ hM.δ 1 0 rfl ≫ hIsoInf.inv ≫ eAB.hom ≫ singH₀ε Bool :=
          (Category.assoc _ _ _).trans
            (congrArg (hIsoSup.inv ≫ ·)
              ((Category.assoc _ _ _).trans (congrArg (hM.δ 1 0 rfl ≫ ·) (Category.assoc _ _ _))))
        have hs2 : hIsoSup.inv ≫ hM.δ 1 0 rfl ≫
              HomologicalComplex.homologyMap M.f 0 ≫ HomologicalComplex.homologyMap p₁ 0 ≫
                hIsoA0.inv ≫ singH₀ε (upperCap 0) = 0 := by
          have ha := congrArg (hIsoSup.inv ≫ ·)
            (Category.assoc (hM.δ 1 0 rfl) (HomologicalComplex.homologyMap M.f 0)
              (HomologicalComplex.homologyMap p₁ 0 ≫ hIsoA0.inv ≫ singH₀ε (upperCap 0))).symm
          rw [ha, hM.δ_comp 1 0 rfl, Limits.zero_comp, Limits.comp_zero]
        exact hs1.trans ((congrArg (hIsoSup.inv ≫ hM.δ 1 0 rfl ≫ ·) hε_eq).trans hs2)
      -- Now for every `x : singH (stdSphere 1) 1`, `T x ∈ ker(ε) = im(singH₀BoolKernel)`, so `fNot (T x) = -T x`!
      rw [← cancel_mono T, Preadditive.neg_comp, Category.id_comp, hT_comm]
      ext x
      have hTx_ker : singH₀ε Bool (T x) = 0 := ConcreteCategory.congr_hom hT_ε x
      have hex := singH₀Bool_shortExact.exact
      rw [ShortComplex.ab_exact_iff] at hex
      obtain ⟨z, hz⟩ := hex (T x) hTx_ker
      change (singHMap fNot 0).hom (T.hom x) = -(T.hom x)
      rw [← hz]
      exact ConcreteCategory.congr_hom singH₀BoolKernel_comp_not z
    | succ r =>
      -- Inductive step `k = r + 2`: `eMV` is an ISOMORPHISM intertwining `coordReflSphere (r + 2)` and `coordReflSphere (r + 1)`!
      let eEq := singHIsoOfHomotopyEquiv (equatorialBandHomotopyEquiv (r + 1)) (r + 1)
      let XT : TopCat.{0} := TopCat.of (stdSphere (r + 2))
      let S₁ := subsetSubcomplex (X := XT) (upperCap (r + 1))
      let S₂ := subsetSubcomplex (X := XT) (lowerCap (r + 1))
      let M := mayerVietorisShortComplex S₁ S₂
      have hM : M.ShortExact := mayerVietorisShortComplex_shortExact S₁ S₂
      let hIsoSup := mayerVietorisSupIso (upperCap_union_lowerCap_interior (r + 1)) (r + 2)
      let hIsoInf := ssetHomologyIsoOfIso
        ((toSSetSubsetIso (X := XT) (upperCap (r + 1) ∩ lowerCap (r + 1))).trans
          (SSet.Subcomplex.eqToIso (subsetSubcomplex_inter (upperCap (r + 1)) (lowerCap (r + 1))))) (r + 1)
      have hMidZero : ∀ j, j ≠ 0 → IsZero (M.X₂.homology j) := fun j hj =>
        isZero_homology_biprod j
          ((singH_isZero_of_contractible (X := upperCap (r + 1)) hj).of_iso
            (ssetHomologyIsoOfIso (toSSetSubsetIso (X := XT) (upperCap (r + 1))) j).symm)
          ((singH_isZero_of_contractible (X := lowerCap (r + 1)) hj).of_iso
            (ssetHomologyIsoOfIso (toSSetSubsetIso (X := XT) (lowerCap (r + 1))) j).symm)
      have hδ_iso : IsIso (hM.δ (r + 2) (r + 1) rfl) :=
        isIso_of_exact_of_isZero
          (HomologicalComplex.homologyMap M.g (r + 2)) (hM.δ (r + 2) (r + 1) rfl)
          (HomologicalComplex.homologyMap M.f (r + 1))
          (hM.comp_δ (r + 2) (r + 1) rfl) (hM.δ_comp (r + 2) (r + 1) rfl)
          (hM.homology_exact₃ (r + 2) (r + 1) rfl) (hM.homology_exact₁ (r + 2) (r + 1) rfl)
          (hMidZero (r + 2) (Nat.succ_ne_zero _)) (hMidZero (r + 1) (Nat.succ_ne_zero _))
      let E : singH (stdSphere (r + 2)) (r + 2) ≅ singH (stdSphere (r + 1)) (r + 1) :=
        hIsoSup.symm.trans ((@asIso _ _ _ _ (hM.δ (r + 2) (r + 1) rfl) hδ_iso).trans (hIsoInf.symm.trans eEq))
      have hband_H : singHMap fAB (r + 1) ≫ eEq.hom = eEq.hom ≫ singHMap (coordReflSphere (r + 1)) (r + 1) := by
        change singHMap fAB (r + 1) ≫ singHMap (equatorialBandHomotopyEquiv (r + 1)).toFun (r + 1) =
          singHMap (equatorialBandHomotopyEquiv (r + 1)).toFun (r + 1) ≫ singHMap (coordReflSphere (r + 1)) (r + 1)
        rw [← singHMap_comp, ← singHMap_comp, hband_comm]
      have hE_comm : singHMap (coordReflSphere (r + 2)) (r + 2) ≫ E.hom =
          E.hom ≫ singHMap (coordReflSphere (r + 1)) (r + 1) := by
        have hnat' : singHMap (coordReflSphere (r + 2)) (r + 2) ≫ hIsoSup.inv ≫
              hM.δ (r + 2) (r + 1) rfl ≫ hIsoInf.inv =
            hIsoSup.inv ≫ hM.δ (r + 2) (r + 1) rfl ≫ hIsoInf.inv ≫ singHMap fAB (r + 1) := hnat
        have hE_def : E.hom = hIsoSup.inv ≫ hM.δ (r + 2) (r + 1) rfl ≫ hIsoInf.inv ≫ eEq.hom := rfl
        rw [hE_def]
        have h1 : singHMap (coordReflSphere (r + 2)) (r + 2) ≫
              hIsoSup.inv ≫ hM.δ (r + 2) (r + 1) rfl ≫ hIsoInf.inv ≫ eEq.hom =
            (singHMap (coordReflSphere (r + 2)) (r + 2) ≫ hIsoSup.inv ≫
              hM.δ (r + 2) (r + 1) rfl ≫ hIsoInf.inv) ≫ eEq.hom :=
          (congrArg (singHMap (coordReflSphere (r + 2)) (r + 2) ≫ ·)
            ((congrArg (hIsoSup.inv ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)).trans
            (Category.assoc _ _ _).symm
        have h2 : (hIsoSup.inv ≫ hM.δ (r + 2) (r + 1) rfl ≫ hIsoInf.inv ≫ singHMap fAB (r + 1)) ≫ eEq.hom =
            hIsoSup.inv ≫ hM.δ (r + 2) (r + 1) rfl ≫ hIsoInf.inv ≫ (singHMap fAB (r + 1) ≫ eEq.hom) :=
          (Category.assoc _ _ _).trans
            (congrArg (hIsoSup.inv ≫ ·) ((Category.assoc _ _ _).trans
              (congrArg (hM.δ (r + 2) (r + 1) rfl ≫ ·) (Category.assoc _ _ _))))
        have h3 : hIsoSup.inv ≫ hM.δ (r + 2) (r + 1) rfl ≫ hIsoInf.inv ≫
              (eEq.hom ≫ singHMap (coordReflSphere (r + 1)) (r + 1)) =
            (hIsoSup.inv ≫ hM.δ (r + 2) (r + 1) rfl ≫ hIsoInf.inv ≫ eEq.hom) ≫
              singHMap (coordReflSphere (r + 1)) (r + 1) :=
          (congrArg (hIsoSup.inv ≫ hM.δ (r + 2) (r + 1) rfl ≫ ·) (Category.assoc _ _ _).symm).trans
            ((congrArg (hIsoSup.inv ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)
        exact h1.trans ((congrArg (· ≫ eEq.hom) hnat').trans
          (h2.trans ((congrArg (hIsoSup.inv ≫ hM.δ (r + 2) (r + 1) rfl ≫ hIsoInf.inv ≫ ·) hband_H).trans h3)))
      rw [← cancel_mono E.hom, hE_comm, ih (Nat.succ_ne_zero r), Preadditive.comp_neg,
        Preadditive.neg_comp, Category.comp_id, Category.id_comp]

/-- **COROLLARY (DEGREE OF A COORDINATE REFLECTION = `-1`)**:
For EVERY `k ≥ 1`, `sphereDegree k hk (coordReflSphere k) = -1`! -/
theorem sphereDegree_coordRefl_eq_neg_one (k : ℕ) (hk : k ≠ 0) :
    sphereDegree k hk (coordReflSphere k) = -1 := by
  unfold sphereDegree
  rw [singHMap_coordReflSphere_eq_neg_id k hk, Preadditive.neg_comp, Preadditive.comp_neg,
    Category.id_comp, (sphereHomologyTopIsoZ k hk).inv_hom_id]
  rfl

/-! ### Part 5C — Linear Isomorphism Brouwer Degree = `sign(det M)` via `Matrix.diagonal_transvection_induction_of_det_ne_zero` -/

/-- Matrix action on `EucN n` via standard coordinates. -/
def matMulVecEuc {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : EucN n) : EucN n :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (Matrix.mulVec M (fun j => x j))

lemma continuous_matMulVecEuc {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (matMulVecEuc M) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
    (continuous_pi fun i => by
      change Continuous (fun x : EucN n => ∑ j : Fin n, M i j * x j)
      exact continuous_finsetSum _ fun j _ =>
        continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j))

lemma matMulVecEuc_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (x : EucN n) :
    matMulVecEuc (A * B) x = matMulVecEuc A (matMulVecEuc B x) := by
  ext i
  change Matrix.mulVec (A * B) (fun j => x j) i =
    Matrix.mulVec A (Matrix.mulVec B (fun j => x j)) i
  rw [Matrix.mulVec_mulVec]

lemma matMulVecEuc_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x : EucN n) :
    matMulVecEuc M (c • x) = c • matMulVecEuc M x := by
  ext i
  change Matrix.mulVec M (c • fun j => x j) i = c * Matrix.mulVec M (fun j => x j) i
  rw [Matrix.mulVec_smul]; rfl

lemma matMulVecEuc_ne_zero_of_det_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hdet : M.det ≠ 0) {x : EucN n} (hx : x ≠ 0) :
    matMulVecEuc M x ≠ 0 := by
  intro h0
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hmv : Matrix.mulVec M (fun j => x j) = 0 := by
    ext i
    have := congrArg (fun v : EucN n => v i) h0
    simpa [matMulVecEuc] using this
  have h1 : Matrix.mulVec (M⁻¹ * M) (fun j => x j) = 0 := by
    rw [← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_zero]
  rw [Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec] at h1
  apply hx
  ext i
  exact congrFun h1 i

/-- Normalized sphere self-map `x ↦ ‖M x‖⁻¹ • M x` induced by an invertible matrix `M`. -/
def normalizeMatrixSphere {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hdet : M.det ≠ 0) :
    C(stdSphere k, stdSphere k) :=
  have hne : ∀ x : stdSphere k, matMulVecEuc M x.1 ≠ 0 := fun x =>
    matMulVecEuc_ne_zero_of_det_ne_zero hdet (by
      intro h0
      have hn : ‖x.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2
      rw [h0, norm_zero] at hn; norm_num at hn)
  ⟨fun x => ⟨‖matMulVecEuc M x.1‖⁻¹ • matMulVecEuc M x.1, by
    simp only [stdSphere, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne x))⟩, by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous (fun x : stdSphere k => matMulVecEuc M x.1) :=
      (continuous_matMulVecEuc M).comp continuous_subtype_val
    exact (hc.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hne x)).smul hc⟩

lemma normalizeMatrixSphere_comp {k : ℕ}
    (A B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    normalizeMatrixSphere (A * B) (by rw [Matrix.det_mul]; exact mul_ne_zero hA hB) =
      (normalizeMatrixSphere A hA).comp (normalizeMatrixSphere B hB) := by
  ext x j
  have hBx : matMulVecEuc B x.1 ≠ 0 :=
    matMulVecEuc_ne_zero_of_det_ne_zero hB (by
      intro h0
      have hn : ‖x.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2
      rw [h0, norm_zero] at hn; norm_num at hn)
  have hABx : matMulVecEuc A (matMulVecEuc B x.1) ≠ 0 :=
    matMulVecEuc_ne_zero_of_det_ne_zero hA hBx
  have hc_pos : 0 < ‖matMulVecEuc B x.1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hBx)
  change (‖matMulVecEuc (A * B) x.1‖⁻¹ • matMulVecEuc (A * B) x.1) j =
    (‖matMulVecEuc A (‖matMulVecEuc B x.1‖⁻¹ • matMulVecEuc B x.1)‖⁻¹ •
      matMulVecEuc A (‖matMulVecEuc B x.1‖⁻¹ • matMulVecEuc B x.1)) j
  rw [matMulVecEuc_mul, matMulVecEuc_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hc_pos),
    mul_inv, inv_inv, smul_smul]
  have hcancel : ‖matMulVecEuc B x.1‖ * ‖matMulVecEuc A (matMulVecEuc B x.1)‖⁻¹ * ‖matMulVecEuc B x.1‖⁻¹ =
      ‖matMulVecEuc A (matMulVecEuc B x.1)‖⁻¹ := by
    field_simp [norm_ne_zero_iff.mpr hBx, norm_ne_zero_iff.mpr hABx]
  rw [hcancel]

/-- Homotopy of `normalizeMatrixSphere` along any continuous path of invertible matrices! -/
lemma sphereDegree_normalizeMatrix_eq_of_path {k : ℕ} (hk : k ≠ 0)
    (γ : unitInterval → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hcont : ∀ i j, Continuous (fun t => γ t i j))
    (hdet : ∀ t, (γ t).det ≠ 0) :
    sphereDegree k hk (normalizeMatrixSphere (γ 0) (hdet 0)) =
      sphereDegree k hk (normalizeMatrixSphere (γ 1) (hdet 1)) := by
  have hne : ∀ (tx : unitInterval × stdSphere k), matMulVecEuc (γ tx.1) tx.2.1 ≠ 0 := fun tx =>
    matMulVecEuc_ne_zero_of_det_ne_zero (hdet tx.1) (by
      intro h0
      have hn : ‖tx.2.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using tx.2.2
      rw [h0, norm_zero] at hn; norm_num at hn)
  have hmv_cont : Continuous (fun tx : unitInterval × stdSphere k => matMulVecEuc (γ tx.1) tx.2.1) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (k + 1) => ℝ)).comp
      (continuous_pi fun i => by
        change Continuous (fun tx : unitInterval × stdSphere k => ∑ j : Fin (k + 1), γ tx.1 i j * tx.2.1 j)
        exact continuous_finsetSum _ fun j _ =>
          ((hcont i j).comp continuous_fst).mul
            ((PiLp.continuous_apply 2 (fun _ : Fin (k + 1) => ℝ) j).comp
              (continuous_subtype_val.comp continuous_snd)))
  let H : (normalizeMatrixSphere (γ 0) (hdet 0)).Homotopy (normalizeMatrixSphere (γ 1) (hdet 1)) :=
    { toFun := fun tx => ⟨‖matMulVecEuc (γ tx.1) tx.2.1‖⁻¹ • matMulVecEuc (γ tx.1) tx.2.1, by
        simp only [stdSphere, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne tx))⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (hmv_cont.norm.inv₀ fun tx => norm_ne_zero_iff.mpr (hne tx)).smul hmv_cont
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  exact sphereDegree_eq_of_homotopy k hk H

/-- **THEOREM (BROUWER DEGREE OF ANY INVERTIBLE MATRIX = `sign(det M)`)**:
For EVERY `k ≥ 1` and EVERY invertible matrix `M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ`,
`sphereDegree k hk (normalizeMatrixSphere M hdet) = if 0 < M.det then 1 else -1`! -/
theorem sphereDegree_normalizeMatrix_eq_sign_det (k : ℕ) (hk : k ≠ 0)
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hdet : M.det ≠ 0) :
    sphereDegree k hk (normalizeMatrixSphere M hdet) = if 0 < M.det then 1 else -1 := by
  let P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ → Prop := fun N =>
    ∀ hN : N.det ≠ 0, sphereDegree k hk (normalizeMatrixSphere N hN) = if 0 < N.det then 1 else -1
  suffices hP : P M from hP hdet
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero P M hdet ?_ ?_ ?_
  · -- Base case: invertible diagonal matrix `Matrix.diagonal D`!
    intro D hDdet hDdet'
    have hDi_ne : ∀ i : Fin (k + 1), D i ≠ 0 := fun i hi => by
      rw [Matrix.det_diagonal] at hDdet
      exact hDdet (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    -- Step 1: homotope each `D i` linearly to `s i := if 0 < D i then 1 else -1`!
    let s : Fin (k + 1) → ℝ := fun i => if 0 < D i then 1 else -1
    let γ : unitInterval → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      fun t => Matrix.diagonal fun i => (1 - (t : ℝ)) * D i + (t : ℝ) * s i
    have hγ_det : ∀ t : unitInterval, (γ t).det ≠ 0 := fun t => by
      rw [Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      by_cases hpos : 0 < D i
      · simp only [s, hpos, ↓reduceIte]
        have hval : 0 < (1 - (t : ℝ)) * D i + (t : ℝ) * 1 := by
          by_cases ht : (t : ℝ) = 0
          · simp [ht, hpos]
          · have htp : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
            have hnn : 0 ≤ (1 - (t : ℝ)) * D i := mul_nonneg (sub_nonneg.mpr ht1) hpos.le
            linarith
        exact ne_of_gt hval
      · have hneg : D i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hDi_ne i)
        simp only [s, hpos, ↓reduceIte]
        have hval : (1 - (t : ℝ)) * D i + (t : ℝ) * (-1) < 0 := by
          by_cases ht : (t : ℝ) = 0
          · simp [ht, hneg]
          · have htp : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
            have hnp : (1 - (t : ℝ)) * D i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) hneg.le
            linarith
        exact ne_of_lt hval
    have hγ_eq : sphereDegree k hk (normalizeMatrixSphere (Matrix.diagonal D) hDdet') =
        sphereDegree k hk (normalizeMatrixSphere (Matrix.diagonal s) (by simpa [γ] using hγ_det 1)) := by
      have h0 : γ 0 = Matrix.diagonal D := by ext i j; simp [γ]
      have h1 : γ 1 = Matrix.diagonal s := by ext i j; simp [γ]
      have hpath := sphereDegree_normalizeMatrix_eq_of_path hk γ (fun i j => by
        by_cases hij : i = j
        · subst hij; simp only [γ, Matrix.diagonal_apply_eq]; fun_prop
        · simp only [γ, Matrix.diagonal_apply_ne _ hij]; exact continuous_const) hγ_det
      convert hpath using 2 <;> simp [h0, h1]
    rw [hγ_eq]
    -- Step 2: factor `Matrix.diagonal s = ∏ i, Matrix.diagonal (Function.update 1 i (s i))`!
    -- Show degree of single-entry sign flip `Matrix.diagonal (Function.update 1 i (-1))` is `-1`!
    have hsingle : ∀ i : Fin (k + 1),
        sphereDegree k hk (normalizeMatrixSphere (Matrix.diagonal (Function.update (1 : Fin (k + 1) → ℝ) i (s i))) (by
          rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
          simp only [Pi.one_apply, Finset.prod_const_one, mul_one]
          by_cases hpos : 0 < D i <;> simp [s, hpos])) =
        if 0 < D i then 1 else -1 := fun i => by
      by_cases hpos : 0 < D i
      · simp only [s, hpos, ↓reduceIte]
        have h1det : (Matrix.diagonal (Function.update (1 : Fin (k + 1) → ℝ) i 1)).det ≠ 0 := by
          rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
          simp
        have hid : normalizeMatrixSphere (Matrix.diagonal (Function.update (1 : Fin (k + 1) → ℝ) i 1)) h1det =
            ContinuousMap.id (stdSphere k) := by
          ext x j
          have hupd : Function.update (1 : Fin (k + 1) → ℝ) i 1 = 1 := Function.update_eq_self i 1
          have hmv : matMulVecEuc (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) x.1 = x.1 := by
            ext r; simp [matMulVecEuc]
          have hnorm : ‖x.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2
          simp [normalizeMatrixSphere, hupd, hmv, hnorm]
        rw [hid, sphereDegree_id]
      · simp only [s, hpos, ↓reduceIte]
        -- Conjugate `diag(update 1 i (-1))` by coordinate swap `Equiv.swap 0 i` to `coordReflSphere k`!
        let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 i
        let eSwap : stdSphere k ≃ₜ stdSphere k :=
          { toFun := fun x => ⟨(WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm (fun r => x.1 (σ r)), by
              have hsq : ‖(WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm (fun r => x.1 (σ r))‖ ^ 2 = ‖x.1‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
                exact Equiv.sum_comp σ (fun r => ‖x.1 r‖ ^ 2)
              have hnorm : ‖x.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2
              have hnn := norm_nonneg ((WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm (fun r => x.1 (σ r)))
              simp only [stdSphere, Metric.mem_sphere, dist_zero_right]; nlinarith⟩
            invFun := fun x => ⟨(WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm (fun r => x.1 (σ r)), by
              have hsq : ‖(WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm (fun r => x.1 (σ r))‖ ^ 2 = ‖x.1‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
                exact Equiv.sum_comp σ (fun r => ‖x.1 r‖ ^ 2)
              have hnorm : ‖x.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2
              have hnn := norm_nonneg ((WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm (fun r => x.1 (σ r)))
              simp only [stdSphere, Metric.mem_sphere, dist_zero_right]; nlinarith⟩
            left_inv := fun x => by apply Subtype.ext; ext r; simp [σ]
            right_inv := fun x => by apply Subtype.ext; ext r; simp [σ]
            continuous_toFun := by
              refine Continuous.subtype_mk ?_ _
              exact (PiLp.continuous_toLp 2 (fun _ : Fin (k + 1) => ℝ)).comp
                (continuous_pi fun r => (PiLp.continuous_apply 2 (fun _ : Fin (k + 1) => ℝ) (σ r)).comp
                  continuous_subtype_val)
            continuous_invFun := by
              refine Continuous.subtype_mk ?_ _
              exact (PiLp.continuous_toLp 2 (fun _ : Fin (k + 1) => ℝ)).comp
                (continuous_pi fun r => (PiLp.continuous_apply 2 (fun _ : Fin (k + 1) => ℝ) (σ r)).comp
                  continuous_subtype_val) }
        let fSwap : C(stdSphere k, stdSphere k) := ⟨eSwap, eSwap.continuous⟩
        have hneg1det : (Matrix.diagonal (Function.update (1 : Fin (k + 1) → ℝ) i (-1))).det ≠ 0 := by
          rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
          simp
        have hconj : normalizeMatrixSphere (Matrix.diagonal (Function.update (1 : Fin (k + 1) → ℝ) i (-1))) hneg1det =
            (fSwap.comp (coordReflSphere k)).comp fSwap := by
          ext x r
          have hmv_norm : ‖matMulVecEuc (Matrix.diagonal (Function.update (1 : Fin (k + 1) → ℝ) i (-1))) x.1‖ = 1 := by
            have hsq : ‖matMulVecEuc (Matrix.diagonal (Function.update (1 : Fin (k + 1) → ℝ) i (-1))) x.1‖ ^ 2 =
                ‖x.1‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj : j = i <;> simp [matMulVecEuc, Matrix.mulVec_diagonal, hj]
            have hnorm : ‖x.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2
            have hnn := norm_nonneg (matMulVecEuc (Matrix.diagonal (Function.update (1 : Fin (k + 1) → ℝ) i (-1))) x.1)
            nlinarith
          change (‖matMulVecEuc (Matrix.diagonal (Function.update (1 : Fin (k + 1) → ℝ) i (-1))) x.1‖⁻¹ •
            matMulVecEuc (Matrix.diagonal (Function.update (1 : Fin (k + 1) → ℝ) i (-1))) x.1) r = _
          rw [hmv_norm, inv_one, one_smul]
          by_cases hri : r = i
          · rw [hri]
            have hσi : σ i = 0 := Equiv.swap_apply_right 0 i
            have hσ0 : σ 0 = i := Equiv.swap_apply_left 0 i
            simp [matMulVecEuc, Matrix.mulVec_diagonal, fSwap, eSwap,
              coordReflSphere, coordReflEuc, hσi, hσ0]
          · have hσ : σ r ≠ 0 := fun h => hri ((Equiv.swap_apply_eq_iff (x := (0 : Fin (k + 1))) (y := i)).mp
              (by simpa [σ] using h))
            simp [matMulVecEuc, Matrix.mulVec_diagonal, hri, fSwap, eSwap,
              coordReflSphere, coordReflEuc, hσ, σ]
        rw [hconj, sphereDegree_comp, sphereDegree_comp, sphereDegree_coordRefl_eq_neg_one k hk]
        have hsq : sphereDegree k hk fSwap * sphereDegree k hk fSwap = 1 := by
          have := sphereDegree_homeo_sq_eq_one k hk eSwap
          simpa [sq, fSwap] using this
        linarith
    -- Now multiply over `Finset.univ : Finset (Fin (k + 1))` by induction on `S : Finset (Fin (k + 1))`!
    have hind : ∀ (S : Finset (Fin (k + 1))),
        let fS : Fin (k + 1) → ℝ := fun i => if i ∈ S then s i else 1
        have hSdet : (Matrix.diagonal fS).det ≠ 0 := by
          rw [Matrix.det_diagonal]
          refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
          by_cases hi : i ∈ S
          · simp only [fS, hi, ↓reduceIte]; by_cases hpos : 0 < D i <;> simp [s, hpos]
          · simp [fS, hi]
        sphereDegree k hk (normalizeMatrixSphere (Matrix.diagonal fS) hSdet) =
          ∏ i ∈ S, (if 0 < D i then (1 : ℤ) else -1) := fun S => by
      induction S using Finset.cons_induction with
      | empty =>
        have hid : normalizeMatrixSphere (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (by simp) =
            ContinuousMap.id (stdSphere k) := by
          ext x j
          have hmv : matMulVecEuc (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) x.1 = x.1 := by
            ext r; simp [matMulVecEuc]
          have hnorm : ‖x.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2
          simp [normalizeMatrixSphere, hmv, hnorm]
        simpa [hid] using sphereDegree_id k hk
      | cons a T ha ih =>
        let fT : Fin (k + 1) → ℝ := fun i => if i ∈ T then s i else 1
        let fA : Fin (k + 1) → ℝ := Function.update (1 : Fin (k + 1) → ℝ) a (s a)
        let fCons : Fin (k + 1) → ℝ := fun i => if i ∈ Finset.cons a T ha then s i else 1
        have hmul_diag : Matrix.diagonal fCons = Matrix.diagonal fA * Matrix.diagonal fT := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; ext i
          by_cases hia : i = a
          · subst hia; simp [fCons, fA, fT, ha]
          · simp [fCons, fA, fT, hia]
        have hAdet : (Matrix.diagonal fA).det ≠ 0 := by
          rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ a)]
          simp only [Pi.one_apply, Finset.prod_const_one, mul_one]
          by_cases hpos : 0 < D a <;> simp [s, hpos]
        have hTdet : (Matrix.diagonal fT).det ≠ 0 := by
          rw [Matrix.det_diagonal]
          refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
          by_cases hi : i ∈ T
          · simp only [fT, hi, ↓reduceIte]; by_cases hpos : 0 < D i <;> simp [s, hpos]
          · simp [fT, hi]
        have hConsDet : (Matrix.diagonal fCons).det ≠ 0 := by
          rw [hmul_diag, Matrix.det_mul]; exact mul_ne_zero hAdet hTdet
        have hcomp_eq : normalizeMatrixSphere (Matrix.diagonal fCons) hConsDet =
            (normalizeMatrixSphere (Matrix.diagonal fA) hAdet).comp
              (normalizeMatrixSphere (Matrix.diagonal fT) hTdet) := by
          rw [← normalizeMatrixSphere_comp (Matrix.diagonal fA) (Matrix.diagonal fT) hAdet hTdet]
          congr 1
        rw [Finset.prod_cons]
        change sphereDegree k hk (normalizeMatrixSphere (Matrix.diagonal fCons) hConsDet) = _
        rw [hcomp_eq, sphereDegree_comp, hsingle a, ih]
    have hfinal := hind Finset.univ
    simp only [Finset.mem_univ, ↓reduceIte] at hfinal
    rw [hfinal]
    -- Compare `∏ i : Fin (k + 1), (if 0 < D i then (1 : ℤ) else -1)` with `if 0 < (Matrix.diagonal D).det then 1 else -1`!
    rw [Matrix.det_diagonal]
    have hprod_sign : ∀ (S : Finset (Fin (k + 1))),
        (∀ i ∈ S, D i ≠ 0) →
        (∏ i ∈ S, (if 0 < D i then (1 : ℤ) else -1)) = if 0 < ∏ i ∈ S, D i then 1 else -1 := fun S hS => by
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a T ha ih =>
        have hTa : ∀ i ∈ T, D i ≠ 0 := fun i hi => hS i (Finset.mem_cons_of_mem hi)
        have hDa : D a ≠ 0 := hS a (Finset.mem_cons_self a T)
        have hPT : ∏ i ∈ T, D i ≠ 0 := Finset.prod_ne_zero_iff.mpr hTa
        rw [Finset.prod_cons, Finset.prod_cons, ih hTa]
        by_cases ha_pos : 0 < D a <;> by_cases hT_pos : 0 < ∏ i ∈ T, D i
        · have hmul : 0 < D a * ∏ i ∈ T, D i := mul_pos ha_pos hT_pos
          simp [ha_pos, hT_pos, hmul]
        · have hT_neg : ∏ i ∈ T, D i < 0 := lt_of_le_of_ne (not_lt.mp hT_pos) hPT
          have hmul : ¬ 0 < D a * ∏ i ∈ T, D i := not_lt.mpr (le_of_lt (mul_neg_of_pos_of_neg ha_pos hT_neg))
          simp [ha_pos, hT_pos, hmul]
        · have ha_neg : D a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) hDa
          have hmul : ¬ 0 < D a * ∏ i ∈ T, D i := not_lt.mpr (le_of_lt (mul_neg_of_neg_of_pos ha_neg hT_pos))
          simp [ha_pos, hT_pos, hmul]
        · have ha_neg : D a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) hDa
          have hT_neg : ∏ i ∈ T, D i < 0 := lt_of_le_of_ne (not_lt.mp hT_pos) hPT
          have hmul : 0 < D a * ∏ i ∈ T, D i := mul_pos_of_neg_of_neg ha_neg hT_neg
          simp [ha_pos, hT_pos, hmul]
    exact hprod_sign Finset.univ (fun i _ => hDi_ne i)
  · -- Transvection case: straight-line homotopy `t ↦ transvection i j (t * c)` to `1`, det = 1!
    intro tr htr
    let γ : unitInterval → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      fun t => Matrix.transvection tr.i tr.j ((t : ℝ) * tr.c)
    have hγ_det : ∀ t : unitInterval, (γ t).det ≠ 0 := fun t => by
      dsimp only [γ]
      rw [Matrix.det_transvection_of_ne tr.i tr.j tr.hij]
      exact one_ne_zero
    have hpath := sphereDegree_normalizeMatrix_eq_of_path hk γ (fun a b => by
      change Continuous (fun t : unitInterval =>
        (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) a b + Matrix.single tr.i tr.j ((t : ℝ) * tr.c) a b)
      by_cases h2 : tr.i = a ∧ tr.j = b
      · rcases h2 with ⟨rfl, rfl⟩
        simp only [Matrix.single_apply, true_and, ↓reduceIte]
        fun_prop
      · simp only [Matrix.single_apply, h2, ↓reduceIte, add_zero]
        exact continuous_const) hγ_det
    have h0 : γ 0 = 1 := by
      ext a b
      change (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) a b +
        Matrix.single tr.i tr.j ((0 : ℝ) * tr.c) a b = (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) a b
      simp [Matrix.single_apply]
    have h1 : γ 1 = tr.toMatrix := by
      ext a b; simp [γ, Matrix.TransvectionStruct.toMatrix]
    have hdeg0 : sphereDegree k hk (normalizeMatrixSphere (γ 0) (hγ_det 0)) = 1 := by
      have hid : normalizeMatrixSphere (γ 0) (hγ_det 0) = ContinuousMap.id (stdSphere k) := by
        ext x j
        have hmv : matMulVecEuc (γ 0) x.1 = x.1 := by
          rw [h0]; ext r; simp [matMulVecEuc]
        have hnorm : ‖x.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2
        simp [normalizeMatrixSphere, hmv, hnorm]
      rw [hid, sphereDegree_id]
    have hdet1 : (tr.toMatrix).det = 1 := Matrix.TransvectionStruct.det tr
    rw [hdet1]
    simp only [zero_lt_one, ↓reduceIte]
    have heq : normalizeMatrixSphere tr.toMatrix htr = normalizeMatrixSphere (γ 1) (hγ_det 1) := by
      congr 1; exact h1.symm
    rw [heq, ← hpath, hdeg0]
  · -- Product case: `sphereDegree` and `sign(det)` are both multiplicative!
    intro A B hA hB hPA hPB hAB
    rw [normalizeMatrixSphere_comp A B hA hB, sphereDegree_comp, hPA hA, hPB hB, Matrix.det_mul]
    by_cases hAp : 0 < A.det <;> by_cases hBp : 0 < B.det
    · have hABp : 0 < A.det * B.det := mul_pos hAp hBp
      simp [hAp, hBp, hABp]
    · have hBn : B.det < 0 := lt_of_le_of_ne (not_lt.mp hBp) hB
      have hABn : ¬ 0 < A.det * B.det := not_lt.mpr (le_of_lt (mul_neg_of_pos_of_neg hAp hBn))
      simp [hAp, hBp, hABn]
    · have hAn : A.det < 0 := lt_of_le_of_ne (not_lt.mp hAp) hA
      have hABn : ¬ 0 < A.det * B.det := not_lt.mpr (le_of_lt (mul_neg_of_neg_of_pos hAn hBp))
      simp [hAp, hBp, hABn]
    · have hAn : A.det < 0 := lt_of_le_of_ne (not_lt.mp hAp) hA
      have hBn : B.det < 0 := lt_of_le_of_ne (not_lt.mp hBp) hB
      have hABp : 0 < A.det * B.det := mul_pos_of_neg_of_neg hAn hBn
      simp [hAp, hBp, hABp]

/-- **COROLLARY (LINEAR EQUIVALENCE DEGREE = `sign(det L)`)**:
For EVERY `k ≥ 1` and EVERY linear automorphism `L : EucN (k + 1) ≃ₗ[ℝ] EucN (k + 1)`,
the normalized sphere self-map `x ↦ ‖L x‖⁻¹ • L x` has degree
**`if 0 < LinearMap.det L.toLinearMap then 1 else -1`**! -/
theorem sphereDegree_normalizeLinearEquiv_eq_sign_det (k : ℕ) (hk : k ≠ 0)
    (L : EucN (k + 1) ≃ₗ[ℝ] EucN (k + 1)) :
    let fL : C(stdSphere k, stdSphere k) :=
      ⟨fun x => ⟨‖L x.1‖⁻¹ • L x.1, by
        have hne : L x.1 ≠ 0 := fun h => by
          have hx0 : x.1 = 0 := L.injective (h.trans (map_zero L).symm)
          have hnorm : ‖x.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2
          rw [hx0, norm_zero] at hnorm; norm_num at hnorm
        simp only [stdSphere, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)⟩, by
        have hLcont : Continuous (fun x : stdSphere k => L x.1) :=
          L.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val
        refine Continuous.subtype_mk ((hLcont.norm.inv₀ fun x => norm_ne_zero_iff.mpr fun h => by
          have hx0 : x.1 = 0 := L.injective (h.trans (map_zero L).symm)
          have hnorm : ‖x.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2
          rw [hx0, norm_zero] at hnorm; norm_num at hnorm).smul hLcont) _⟩
    sphereDegree k hk fL = if 0 < LinearMap.det L.toLinearMap then 1 else -1 := by
  intro fL
  let b : Module.Basis (Fin (k + 1)) ℝ (EucN (k + 1)) := (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := LinearMap.toMatrix b b L.toLinearMap
  have hdet_eq : M.det = LinearMap.det L.toLinearMap := LinearMap.det_toMatrix b L.toLinearMap
  have hdet_ne : M.det ≠ 0 := by
    rw [hdet_eq]
    exact (LinearEquiv.isUnit_det' L).ne_zero
  have hmat_eq : ∀ x : EucN (k + 1), matMulVecEuc M x = L x := fun x => by
    have h1 := LinearMap.toMatrix_mulVec_repr b b L.toLinearMap x
    have hrepr : ∀ v : EucN (k + 1), ⇑(b.repr v) = fun j => v.ofLp j := fun v => by
      ext j
      change ((EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis.repr v) j = v j
      rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [hrepr x, hrepr (L.toLinearMap x)] at h1
    ext i
    exact congrFun h1 i
  have hf_eq : fL = normalizeMatrixSphere M hdet_ne := by
    ext x j
    simp [fL, normalizeMatrixSphere, hmat_eq]
  rw [hf_eq, sphereDegree_normalizeMatrix_eq_sign_det k hk M hdet_ne, hdet_eq]

/-! ### Part 5D — Local Linearization Lemma (`exists_local_linearization_homotopy`) -/

/-- **Local Linearization of a `HasFDerivAt` Map with Invertible Derivative**:
If `g : EucN n → EucN n` is continuous, satisfies `g 0 = 0`, and has invertible Fréchet
derivative `L : EucN n ≃ₗ[ℝ] EucN n` at `0`, then there exists `δ > 0` such that the
straight-line homotopy `(1 - t) • g(y) + t • L(y)` NEVER vanishes on `Metric.ball 0 δ \ {0}`! -/
theorem exists_local_linearization_homotopy {n : ℕ}
    (g : EucN n → EucN n) (hg0 : g 0 = 0)
    (L : EucN n ≃ₗ[ℝ] EucN n)
    (hderiv : HasFDerivAt g (L.toLinearMap.toContinuousLinearMap) 0) :
    ∃ δ > 0, ∀ (t : unitInterval) (y : EucN n),
      ‖y‖ < δ → y ≠ 0 → (1 - (t : ℝ)) • g y + (t : ℝ) • L y ≠ 0 := by
  let Lc : EucN n ≃L[ℝ] EucN n := L.toContinuousLinearEquiv
  have hL_lb : ∃ c > 0, ∀ y : EucN n, c * ‖y‖ ≤ ‖L y‖ := by
    refine ⟨(‖Lc.symm.toContinuousLinearMap‖ + 1)⁻¹, by positivity, fun y => ?_⟩
    have h1 : ‖y‖ ≤ ‖Lc.symm.toContinuousLinearMap‖ * ‖L y‖ := by
      have hy : Lc.symm (L y) = y := L.symm_apply_apply y
      calc ‖y‖ = ‖Lc.symm (L y)‖ := by rw [hy]
        _ ≤ ‖Lc.symm.toContinuousLinearMap‖ * ‖L y‖ := Lc.symm.toContinuousLinearMap.le_opNorm (L y)
    have h2 : ‖y‖ ≤ (‖Lc.symm.toContinuousLinearMap‖ + 1) * ‖L y‖ := by
      nlinarith [norm_nonneg (L y)]
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  obtain ⟨c, hc_pos, hc_lb⟩ := hL_lb
  have hiso := hderiv.isLittleO
  rw [Asymptotics.isLittleO_iff] at hiso
  have hev := hiso (half_pos hc_pos)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := hev
  refine ⟨δ, hδ_pos, fun t y hyδ hy0 hzero => ?_⟩
  have hdiff : ‖g y - L y‖ ≤ (c / 2) * ‖y‖ := by
    have h1 := hδ_bound (by simpa [dist_zero_right] using hyδ)
    simpa [hg0] using h1
  have hL_norm : c * ‖y‖ ≤ ‖L y‖ := hc_lb y
  -- Triangle inequality: `‖(1-t) g y + t L y‖ = ‖L y + (1-t) (g y - L y)‖ ≥ ‖L y‖ - (1-t) ‖g y - L y‖ ≥ (c/2) ‖y‖ > 0`!
  have hrewrite : (1 - (t : ℝ)) • g y + (t : ℝ) • L y = L y + (1 - (t : ℝ)) • (g y - L y) := by
    rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]
    abel
  rw [hrewrite] at hzero
  have hnorm_eq : ‖L y‖ = ‖(1 - (t : ℝ)) • (g y - L y)‖ := by
    have h1 : L y = -((1 - (t : ℝ)) • (g y - L y)) := eq_neg_of_add_eq_zero_left hzero
    conv_lhs => rw [h1]
    exact norm_neg _
  have h1t_le : 1 - (t : ℝ) ≤ 1 := by linarith [t.2.1]
  have h1t_nn : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  rw [norm_smul, Real.norm_of_nonneg h1t_nn] at hnorm_eq
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  nlinarith [norm_nonneg (g y - L y)]

end PairHomotopyAndDeterminantDegree

/-! ## Part 6 — Stereographic Projection, Canonical Oriented Charts & Smooth Regular-Value Brouwer Degree Formula -/

section SmoothRegularValueDegree

open scoped Classical

/-- First `k` coordinates of a vector in `EucN (k + 1)`. -/
def initEuc (k : ℕ) (x : EucN (k + 1)) : EucN k :=
  (WithLp.equiv 2 (Fin k → ℝ)).symm (fun i => x (Fin.castSucc i))

lemma continuous_initEuc (k : ℕ) : Continuous (initEuc k) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp
    (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Fin (k + 1) => ℝ) (Fin.castSucc i))

lemma norm_sq_eq_init_add_last (k : ℕ) (x : EucN (k + 1)) :
    ‖x‖ ^ 2 = ‖initEuc k x‖ ^ 2 + (x (Fin.last k)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [initEuc, Real.norm_eq_abs, sq_abs]

private lemma eucSingle_apply {n : ℕ} (i j : Fin n) (a : ℝ) :
    (EuclideanSpace.single i a) j = if j = i then a else 0 := by
  simp [EuclideanSpace.single]

private lemma norm_eucSingle {n : ℕ} (i : Fin n) (a : ℝ) :
    ‖EuclideanSpace.single i a‖ = |a| := by
  have hsq : ‖EuclideanSpace.single i a‖ ^ 2 = |a| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  nlinarith [norm_nonneg (EuclideanSpace.single i a), abs_nonneg a]

/-- North pole `(0, ..., 0, 1) ∈ S^k`. -/
def northPole (k : ℕ) : stdSphere k :=
  ⟨EuclideanSpace.single (Fin.last k) (1 : ℝ), by
    simp only [stdSphere, Metric.mem_sphere, dist_zero_right, norm_eucSingle, abs_one]⟩

/-- South pole `(0, ..., 0, -1) ∈ S^k`. -/
def southPole (k : ℕ) : stdSphere k :=
  ⟨EuclideanSpace.single (Fin.last k) (-1 : ℝ), by
    simp only [stdSphere, Metric.mem_sphere, dist_zero_right, norm_eucSingle, abs_neg, abs_one]⟩

lemma northPole_ne_southPole (k : ℕ) : northPole k ≠ southPole k := by
  intro h
  have h1 := congrArg (fun p : stdSphere k => p.1 (Fin.last k)) h
  simp [northPole, southPole] at h1
  norm_num at h1

lemma last_le_one_of_stdSphere {k : ℕ} (x : stdSphere k) : x.1 (Fin.last k) ≤ 1 := by
  have hsq : (x.1 (Fin.last k)) ^ 2 ≤ 1 := by
    have hnorm : ‖x.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2
    have h1 := norm_sq_eq_init_add_last k x.1
    rw [hnorm, one_pow] at h1
    nlinarith [sq_nonneg ‖initEuc k x.1‖]
  nlinarith [sq_nonneg (x.1 (Fin.last k) - 1)]

lemma neg_one_le_last_of_stdSphere {k : ℕ} (x : stdSphere k) : -1 ≤ x.1 (Fin.last k) := by
  have hsq : (x.1 (Fin.last k)) ^ 2 ≤ 1 := by
    have hnorm : ‖x.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2
    have h1 := norm_sq_eq_init_add_last k x.1
    rw [hnorm, one_pow] at h1
    nlinarith [sq_nonneg ‖initEuc k x.1‖]
  nlinarith [sq_nonneg (x.1 (Fin.last k) + 1)]

lemma eq_southPole_iff_last_eq_neg_one {k : ℕ} (x : stdSphere k) :
    x = southPole k ↔ x.1 (Fin.last k) = -1 := by
  constructor
  · intro h; subst h; simp [southPole]
  · intro hlast
    have hnorm : ‖x.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2
    have h1 := norm_sq_eq_init_add_last k x.1
    rw [hnorm, one_pow, hlast] at h1
    have hinit0 : ‖initEuc k x.1‖ = 0 := by nlinarith [norm_nonneg (initEuc k x.1)]
    have hinit : initEuc k x.1 = 0 := norm_eq_zero.mp hinit0
    apply Subtype.ext; ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [hlast]; simp [southPole]
    · have hi := congrArg (fun v : EucN k => v i) hinit
      have hne : (Fin.castSucc i) ≠ Fin.last k := Fin.castSucc_ne_last i
      simpa [initEuc, southPole, eucSingle_apply, hne] using hi

lemma eq_northPole_iff_last_eq_one {k : ℕ} (x : stdSphere k) :
    x = northPole k ↔ x.1 (Fin.last k) = 1 := by
  constructor
  · intro h; subst h; simp [northPole]
  · intro hlast
    have hnorm : ‖x.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2
    have h1 := norm_sq_eq_init_add_last k x.1
    rw [hnorm, one_pow, hlast] at h1
    have hinit0 : ‖initEuc k x.1‖ = 0 := by nlinarith [norm_nonneg (initEuc k x.1)]
    have hinit : initEuc k x.1 = 0 := norm_eq_zero.mp hinit0
    apply Subtype.ext; ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [hlast]; simp [northPole]
    · have hi := congrArg (fun v : EucN k => v i) hinit
      have hne : (Fin.castSucc i) ≠ Fin.last k := Fin.castSucc_ne_last i
      simpa [initEuc, northPole, eucSingle_apply, hne] using hi

lemma one_add_last_pos_of_ne_southPole {k : ℕ} {x : stdSphere k} (hx : x ≠ southPole k) :
    0 < 1 + x.1 (Fin.last k) := by
  have hge := neg_one_le_last_of_stdSphere x
  have hne : x.1 (Fin.last k) ≠ -1 := mt (eq_southPole_iff_last_eq_neg_one x).mpr hx
  linarith [lt_of_le_of_ne hge (Ne.symm hne)]

/-- Forward stereographic projection `S^k \ {southPole k} → EucN k` from the south pole! -/
def stereoFwd (k : ℕ) (x : {x : stdSphere k // x ≠ southPole k}) : EucN k :=
  (1 + x.1.1 (Fin.last k))⁻¹ • initEuc k x.1.1

lemma continuous_stereoFwd (k : ℕ) : Continuous (stereoFwd k) := by
  have hlast : Continuous (fun x : {x : stdSphere k // x ≠ southPole k} => 1 + x.1.1 (Fin.last k)) :=
    continuous_const.add
      ((PiLp.continuous_apply 2 (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).comp
        (continuous_subtype_val.comp continuous_subtype_val))
  have hinv : Continuous (fun x : {x : stdSphere k // x ≠ southPole k} => (1 + x.1.1 (Fin.last k))⁻¹) :=
    hlast.inv₀ fun x => ne_of_gt (one_add_last_pos_of_ne_southPole x.2)
  exact hinv.smul ((continuous_initEuc k).comp (continuous_subtype_val.comp continuous_subtype_val))

/-- Inverse stereographic projection `EucN k → S^k` sending `0 ↦ northPole k`! -/
def stereoInv (k : ℕ) (y : EucN k) : stdSphere k :=
  ⟨(WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm
      (Fin.snoc (fun i : Fin k => (2 / (1 + ‖y‖ ^ 2)) * y i) ((1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2))), by
    have hd : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
    have hsq : ‖(WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm
        (Fin.snoc (fun i : Fin k => (2 / (1 + ‖y‖ ^ 2)) * y i) ((1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2)))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      simp only [WithLp.equiv_symm_apply, WithLp.ofLp_toLp, Fin.snoc_castSucc, Fin.snoc_last,
        Real.norm_eq_abs, sq_abs, mul_pow]
      rw [← Finset.mul_sum]
      have hysq : ∑ i : Fin k, y i ^ 2 = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [hysq]
      field_simp [ne_of_gt hd]
      ring
    have hnn := norm_nonneg ((WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm
      (Fin.snoc (fun i : Fin k => (2 / (1 + ‖y‖ ^ 2)) * y i) ((1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2))))
    simp only [stdSphere, Metric.mem_sphere, dist_zero_right]
    nlinarith⟩

lemma stereoInv_apply_last (k : ℕ) (y : EucN k) :
    (stereoInv k y).1 (Fin.last k) = (1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2) := by
  simp [stereoInv]

lemma stereoInv_apply_castSucc (k : ℕ) (y : EucN k) (i : Fin k) :
    (stereoInv k y).1 (Fin.castSucc i) = (2 / (1 + ‖y‖ ^ 2)) * y i := by
  simp [stereoInv]

lemma continuous_stereoInv (k : ℕ) : Continuous (stereoInv k) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (k + 1) => ℝ)).comp (continuous_pi fun j => ?_)
  have hden : Continuous (fun y : EucN k => 1 + ‖y‖ ^ 2) :=
    continuous_const.add (continuous_norm.pow 2)
  have hne : ∀ y : EucN k, 1 + ‖y‖ ^ 2 ≠ 0 := fun y => ne_of_gt (by positivity)
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.snoc_last]
    exact (continuous_const.sub (continuous_norm.pow 2)).div hden hne
  · simp only [Fin.snoc_castSucc]
    exact (continuous_const.div hden hne).mul (PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) i)

lemma stereoInv_zero (k : ℕ) : stereoInv k 0 = northPole k := by
  apply Subtype.ext; ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [stereoInv_apply_last, northPole]
  · have hne : (Fin.castSucc i) ≠ Fin.last k := Fin.castSucc_ne_last i
    simp [stereoInv_apply_castSucc, northPole, hne]

lemma stereoInv_ne_southPole (k : ℕ) (y : EucN k) : stereoInv k y ≠ southPole k := by
  intro h
  rw [eq_southPole_iff_last_eq_neg_one, stereoInv_apply_last] at h
  have hd : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
  have h1 := (div_eq_iff (ne_of_gt hd)).mp h
  linarith

lemma stereoFwd_northPole (k : ℕ) : stereoFwd k ⟨northPole k, northPole_ne_southPole k⟩ = 0 := by
  ext i
  simp [stereoFwd, initEuc, northPole]

lemma stereoFwd_stereoInv (k : ℕ) (y : EucN k) :
    stereoFwd k ⟨stereoInv k y, stereoInv_ne_southPole k y⟩ = y := by
  have hd : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
  have h1 : 1 + (stereoInv k y).1 (Fin.last k) = 2 / (1 + ‖y‖ ^ 2) := by
    rw [stereoInv_apply_last]
    field_simp [ne_of_gt hd]; ring
  ext i
  have h2 : (stereoFwd k ⟨stereoInv k y, stereoInv_ne_southPole k y⟩) i =
      (1 + (stereoInv k y).1 (Fin.last k))⁻¹ * ((2 / (1 + ‖y‖ ^ 2)) * y i) := by
    simp only [stereoFwd, initEuc, PiLp.smul_apply, smul_eq_mul, WithLp.equiv_symm_apply,
      stereoInv_apply_castSucc]
  rw [h2, h1]
  have h3 : (2 / (1 + ‖y‖ ^ 2)) ≠ 0 := by positivity
  field_simp [h3]

lemma stereoInv_stereoFwd (k : ℕ) (x : {x : stdSphere k // x ≠ southPole k}) :
    stereoInv k (stereoFwd k x) = x.1 := by
  set t : ℝ := x.1.1 (Fin.last k)
  have ht_pos : 0 < 1 + t := one_add_last_pos_of_ne_southPole x.2
  have hnorm : ‖x.1.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.1.2
  have hv_sq : ‖initEuc k x.1.1‖ ^ 2 = 1 - t ^ 2 := by
    have h1 := norm_sq_eq_init_add_last k x.1.1
    rw [hnorm, one_pow] at h1
    linarith
  have hy_sq : ‖stereoFwd k x‖ ^ 2 = (1 - t) / (1 + t) := by
    change ‖(1 + t)⁻¹ • initEuc k x.1.1‖ ^ 2 = (1 - t) / (1 + t)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), mul_pow, inv_pow, hv_sq]
    field_simp [ne_of_gt ht_pos]; ring
  have hden : 1 + ‖stereoFwd k x‖ ^ 2 = 2 / (1 + t) := by
    rw [hy_sq]; field_simp [ne_of_gt ht_pos]; ring
  apply Subtype.ext; ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [stereoInv_apply_last, hden, hy_sq]; field_simp [ne_of_gt ht_pos]; ring
  · rw [stereoInv_apply_castSucc, hden]
    change (2 / (2 / (1 + t))) * ((1 + t)⁻¹ * x.1.1 (Fin.castSucc i)) = x.1.1 (Fin.castSucc i)
    field_simp [ne_of_gt ht_pos]

/-- Stereographic projection homeomorphism `{x : stdSphere k // x ≠ southPole k} ≃ₜ EucN k`. -/
def stereoHomeo (k : ℕ) : {x : stdSphere k // x ≠ southPole k} ≃ₜ EucN k where
  toFun := stereoFwd k
  invFun := fun y => ⟨stereoInv k y, stereoInv_ne_southPole k y⟩
  left_inv := fun x => Subtype.ext (stereoInv_stereoFwd k x)
  right_inv := stereoFwd_stereoInv k
  continuous_toFun := continuous_stereoFwd k
  continuous_invFun := Continuous.subtype_mk (continuous_stereoInv k) _

lemma dist_sq_stereoInv_southPole (k : ℕ) (z : EucN k) :
    ‖(stereoInv k z).1 - (southPole k).1‖ ^ 2 = 4 / (1 + ‖z‖ ^ 2) := by
  have hd : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  have hlast : ((stereoInv k z).1 - (southPole k).1) (Fin.last k) = 2 / (1 + ‖z‖ ^ 2) := by
    simp only [PiLp.sub_apply, stereoInv_apply_last, southPole, eucSingle_apply, ↓reduceIte]
    field_simp [ne_of_gt hd]; ring
  have hinit : ∀ i : Fin k, ((stereoInv k z).1 - (southPole k).1) (Fin.castSucc i) =
      (2 / (1 + ‖z‖ ^ 2)) * z i := fun i => by
    have hne : (Fin.castSucc i) ≠ Fin.last k := Fin.castSucc_ne_last i
    simp [PiLp.sub_apply, stereoInv_apply_castSucc, southPole, hne]
  simp only [hlast, hinit, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [← Finset.mul_sum]
  have hzsq : ∑ i : Fin k, z i ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [hzsq]
  field_simp [ne_of_gt hd]; ring

lemma dist_sq_southPole (k : ℕ) (x : stdSphere k) :
    ‖x.1 - (southPole k).1‖ ^ 2 = 2 * (1 + x.1 (Fin.last k)) := by
  have hnorm : ‖x.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2
  have hv_sq : ‖initEuc k x.1‖ ^ 2 = 1 - (x.1 (Fin.last k)) ^ 2 := by
    have h1 := norm_sq_eq_init_add_last k x.1
    rw [hnorm, one_pow] at h1; linarith
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  have hlast : (x.1 - (southPole k).1) (Fin.last k) = x.1 (Fin.last k) + 1 := by
    simp only [PiLp.sub_apply, southPole, eucSingle_apply, ↓reduceIte]; ring
  have hinit : ∀ i : Fin k, (x.1 - (southPole k).1) (Fin.castSucc i) = x.1 (Fin.castSucc i) := fun i => by
    have hne : (Fin.castSucc i) ≠ Fin.last k := Fin.castSucc_ne_last i
    simp [PiLp.sub_apply, southPole, hne]
  simp only [hlast, hinit, Real.norm_eq_abs, sq_abs]
  have hsum : ∑ i : Fin k, x.1 (Fin.castSucc i) ^ 2 = ‖initEuc k x.1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [initEuc, Real.norm_eq_abs, sq_abs]
  rw [hsum, hv_sq]; ring

/-- Extension of `L : EucN k ≃ₗ[ℝ] EucN k` to `EucN (k + 1) ≃ₗ[ℝ] EucN (k + 1)` acting as `id` on the last coordinate. -/
def extendLinearEquiv (k : ℕ) (L : EucN k ≃ₗ[ℝ] EucN k) :
    EucN (k + 1) ≃ₗ[ℝ] EucN (k + 1) where
  toFun := fun x => (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm
    (Fin.snoc (fun i : Fin k => (L (initEuc k x)) i) (x (Fin.last k)))
  invFun := fun x => (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm
    (Fin.snoc (fun i : Fin k => (L.symm (initEuc k x)) i) (x (Fin.last k)))
  map_add' := fun x y => by
    have hinit : initEuc k (x + y) = initEuc k x + initEuc k y := by ext i; rfl
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp [hinit, map_add]
  map_smul' := fun c x => by
    have hinit : initEuc k (c • x) = c • initEuc k x := by ext i; rfl
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp [hinit, map_smul]
  left_inv := fun x => by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp [initEuc]
  right_inv := fun x => by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp [initEuc]

lemma det_extendLinearEquiv (k : ℕ) (L : EucN k ≃ₗ[ℝ] EucN k) :
    LinearMap.det (extendLinearEquiv k L).toLinearMap = LinearMap.det L.toLinearMap := by
  let b1 : Module.Basis (Fin (k + 1)) ℝ (EucN (k + 1)) := (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis
  let b0 : Module.Basis (Fin k) ℝ (EucN k) := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  let M1 := LinearMap.toMatrix b1 b1 (extendLinearEquiv k L).toLinearMap
  let M0 := LinearMap.toMatrix b0 b0 L.toLinearMap
  rw [← LinearMap.det_toMatrix b1, ← LinearMap.det_toMatrix b0]
  change M1.det = M0.det
  rw [Matrix.det_succ_row M1 (Fin.last k)]
  have hrow : ∀ j : Fin (k + 1), M1 (Fin.last k) j = if j = Fin.last k then 1 else 0 := fun j => by
    simp only [M1, LinearMap.toMatrix_apply, b1, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis]
    have hb1 : (EuclideanSpace.basisFun (Fin (k + 1)) ℝ) j = EuclideanSpace.single j (1 : ℝ) := by
      ext r; simp [EuclideanSpace.basisFun_apply]
    rw [hb1]
    simp only [extendLinearEquiv, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.equiv_symm_apply, WithLp.ofLp_toLp, Fin.snoc_last, eucSingle_apply]
    by_cases hj : j = Fin.last k
    · subst hj; simp
    · have hj' : Fin.last k ≠ j := Ne.symm hj
      simp [hj, hj']
  rw [Finset.sum_eq_single (Fin.last k)]
  · have hsign : (-1 : ℝ) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ)) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hrow (Fin.last k), ite_eq_left rfl, hsign, one_mul, one_mul]
    congr 1
    ext r c
    rw [Matrix.submatrix_apply, Fin.succAbove_last]
    simp only [M1, M0, LinearMap.toMatrix_apply, b1, b0, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis]
    have hb1c : (EuclideanSpace.basisFun (Fin (k + 1)) ℝ) (Fin.castSucc c) =
        EuclideanSpace.single (Fin.castSucc c) (1 : ℝ) := by
      ext i; simp [EuclideanSpace.basisFun_apply]
    have hb0c : (EuclideanSpace.basisFun (Fin k) ℝ) c = EuclideanSpace.single c (1 : ℝ) := by
      ext i; simp [EuclideanSpace.basisFun_apply]
    rw [hb1c, hb0c]
    have hinit : initEuc k (EuclideanSpace.single (Fin.castSucc c) (1 : ℝ)) =
        EuclideanSpace.single c (1 : ℝ) := by
      ext i
      simp only [initEuc, WithLp.equiv_symm_apply, WithLp.ofLp_toLp, eucSingle_apply]
      by_cases hic : i = c
      · subst hic; simp
      · have hne : Fin.castSucc i ≠ Fin.castSucc c := fun h => hic (Fin.castSucc_inj.mp h)
        simp [hic, hne]
    simp only [extendLinearEquiv, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.equiv_symm_apply, WithLp.ofLp_toLp, Fin.snoc_castSucc, hinit]
    rfl
  · intro j _ hj
    rw [hrow j, ite_eq_right hj, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Continuous sphere self-map `stereoLift k L : C(stdSphere k, stdSphere k)` conjugating `L : EucN k ≃ₗ[ℝ] EucN k`
via stereographic projection (and fixing `southPole k`). -/
def stereoLift (k : ℕ) (L : EucN k ≃ₗ[ℝ] EucN k) : C(stdSphere k, stdSphere k) where
  toFun := fun x =>
    if hx : x ≠ southPole k then stereoInv k (L (stereoFwd k ⟨x, hx⟩)) else southPole k
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hx0 : x₀ ≠ southPole k
    · -- On the open set `{x | x ≠ southPole k}`, agrees with `stereoInv ∘ L ∘ stereoFwd`!
      have hopen : IsOpen {x : stdSphere k | x ≠ southPole k} := isClosed_singleton.isOpen_compl
      have hev : (fun x : stdSphere k =>
          if hx : x ≠ southPole k then stereoInv k (L (stereoFwd k ⟨x, hx⟩)) else southPole k) =ᶠ[𝓝 x₀]
          fun x => stereoInv k (L ((1 + x.1 (Fin.last k))⁻¹ • initEuc k x.1)) := by
        filter_upwards [hopen.mem_nhds hx0] with x hx
        exact dite_eq_left hx
      rw [continuousAt_congr hev]
      have hlast : ContinuousAt (fun x : stdSphere k => 1 + x.1 (Fin.last k)) x₀ :=
        (continuous_const.add
          ((PiLp.continuous_apply 2 (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).comp
            continuous_subtype_val)).continuousAt
      have hinv : ContinuousAt (fun x : stdSphere k => (1 + x.1 (Fin.last k))⁻¹) x₀ :=
        hlast.inv₀ (ne_of_gt (one_add_last_pos_of_ne_southPole hx0))
      have hf : ContinuousAt (fun x : stdSphere k => (1 + x.1 (Fin.last k))⁻¹ • initEuc k x.1) x₀ :=
        hinv.smul ((continuous_initEuc k).comp continuous_subtype_val).continuousAt
      exact ((continuous_stereoInv k).comp L.toLinearMap.continuous_of_finiteDimensional).continuousAt.comp hf
    · -- At `x₀ = southPole k`: explicit `ε-δ` estimate via `dist_sq_stereoInv_southPole`!
      push Not at hx0
      subst hx0
      let Lc : EucN k ≃L[ℝ] EucN k := L.toContinuousLinearEquiv
      set c : ℝ := (‖Lc.symm.toContinuousLinearMap‖ + 1)⁻¹
      have hc_pos : 0 < c := by positivity
      have hc_lb : ∀ y : EucN k, c * ‖y‖ ≤ ‖L y‖ := fun y => by
        have h1 : ‖y‖ ≤ ‖Lc.symm.toContinuousLinearMap‖ * ‖L y‖ := by
          have hy : Lc.symm (L y) = y := L.symm_apply_apply y
          calc ‖y‖ = ‖Lc.symm (L y)‖ := by rw [hy]
            _ ≤ ‖Lc.symm.toContinuousLinearMap‖ * ‖L y‖ := Lc.symm.toContinuousLinearMap.le_opNorm (L y)
        have h2 : ‖y‖ ≤ (‖Lc.symm.toContinuousLinearMap‖ + 1) * ‖L y‖ := by
          nlinarith [norm_nonneg (L y)]
        rw [inv_mul_le_iff₀ (by positivity)]
        linarith
      rw [Metric.continuousAt_iff]
      intro ε hε
      let δ : ℝ := min 1 ((c * ε) / 4)
      have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
      refine ⟨δ, hδ_pos, fun x hx => ?_⟩
      simp only [ne_eq, not_true_eq_false]
      by_cases hxs : x ≠ southPole k
      · simp only [hxs, ↓reduceDIte]
        have hxδ : ‖x.1 - (southPole k).1‖ < δ := by simpa [Subtype.dist_eq, dist_eq_norm] using hx
        have hx1 : ‖x.1 - (southPole k).1‖ < 1 := lt_of_lt_of_le hxδ (min_le_left _ _)
        have hx2 : ‖x.1 - (southPole k).1‖ < (c * ε) / 4 := lt_of_lt_of_le hxδ (min_le_right _ _)
        set t : ℝ := x.1 (Fin.last k)
        have ht_pos : 0 < 1 + t := one_add_last_pos_of_ne_southPole hxs
        have hdsq : ‖x.1 - (southPole k).1‖ ^ 2 = 2 * (1 + t) := dist_sq_southPole k x
        have h1t_lt : 1 + t < 1 / 2 := by
          have : ‖x.1 - (southPole k).1‖ ^ 2 < 1 := by nlinarith [norm_nonneg (x.1 - (southPole k).1)]
          linarith
        have h1mt : 1 < 1 - t := by linarith
        have hy_sq : ‖stereoFwd k ⟨x, hxs⟩‖ ^ 2 = (1 - t) / (1 + t) := by
          have hnorm : ‖x.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2
          have hv_sq : ‖initEuc k x.1‖ ^ 2 = 1 - t ^ 2 := by
            have h1 := norm_sq_eq_init_add_last k x.1
            rw [hnorm, one_pow] at h1; linarith
          change ‖(1 + t)⁻¹ • initEuc k x.1‖ ^ 2 = (1 - t) / (1 + t)
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), mul_pow, inv_pow, hv_sq]
          field_simp [ne_of_gt ht_pos]; ring
        set z : EucN k := L (stereoFwd k ⟨x, hxs⟩)
        have hz_lb : c ^ 2 * ((1 - t) / (1 + t)) ≤ ‖z‖ ^ 2 := by
          have h1 : c * ‖stereoFwd k ⟨x, hxs⟩‖ ≤ ‖z‖ := hc_lb _
          have h2 : (c * ‖stereoFwd k ⟨x, hxs⟩‖) ^ 2 ≤ ‖z‖ ^ 2 := by
            nlinarith [mul_nonneg hc_pos.le (norm_nonneg (stereoFwd k ⟨x, hxs⟩)), norm_nonneg z]
          rw [mul_pow, hy_sq] at h2; exact h2
        have hdz_sq : ‖(stereoInv k z).1 - (southPole k).1‖ ^ 2 = 4 / (1 + ‖z‖ ^ 2) :=
          dist_sq_stereoInv_southPole k z
        have hbound_sq : 4 / (1 + ‖z‖ ^ 2) < ε ^ 2 := by
          have hden_ge : c ^ 2 / (1 + t) < 1 + ‖z‖ ^ 2 := by
            have h1 : c ^ 2 / (1 + t) < c ^ 2 * ((1 - t) / (1 + t)) := by
              rw [← mul_div_assoc]
              exact div_lt_div_of_pos_right (by nlinarith [sq_pos_of_pos hc_pos]) ht_pos
            linarith
          have hstep1 : 4 / (1 + ‖z‖ ^ 2) < 4 / (c ^ 2 / (1 + t)) :=
            div_lt_div_of_pos_left (by norm_num) (by positivity) hden_ge
          have hstep2 : 4 / (c ^ 2 / (1 + t)) = 2 * ‖x.1 - (southPole k).1‖ ^ 2 / c ^ 2 := by
            rw [hdsq]; field_simp [ne_of_gt ht_pos, ne_of_gt hc_pos]; ring
          have hstep3 : 2 * ‖x.1 - (southPole k).1‖ ^ 2 / c ^ 2 < ε ^ 2 := by
            rw [div_lt_iff₀ (sq_pos_of_pos hc_pos)]
            have : ‖x.1 - (southPole k).1‖ ^ 2 < (c * ε / 4) ^ 2 := by
              nlinarith [norm_nonneg (x.1 - (southPole k).1)]
            nlinarith
          linarith
        change ‖(stereoInv k z).1 - (southPole k).1‖ < ε
        nlinarith [norm_nonneg ((stereoInv k z).1 - (southPole k).1)]
      · simp only [hxs, ↓reduceDIte, dist_self]; exact hε

/-- **THEOREM (BROUWER DEGREE OF `stereoLift k L` = `sign(det L)`)**:
For EVERY `k ≥ 1` and EVERY `L : EucN k ≃ₗ[ℝ] EucN k`,
`sphereDegree k hk (stereoLift k L) = if 0 < LinearMap.det L.toLinearMap then 1 else -1`! -/
theorem sphereDegree_stereoLift_eq_sign_det (k : ℕ) (hk : k ≠ 0) (L : EucN k ≃ₗ[ℝ] EucN k) :
    sphereDegree k hk (stereoLift k L) = if 0 < LinearMap.det L.toLinearMap then 1 else -1 := by
  let Le : EucN (k + 1) ≃ₗ[ℝ] EucN (k + 1) := extendLinearEquiv k L
  have hLe_ne : ∀ x : stdSphere k, Le x.1 ≠ 0 := fun x h => by
    have hx0 : x.1 = 0 := Le.injective (h.trans (map_zero Le).symm)
    have hnorm : ‖x.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2
    rw [hx0, norm_zero] at hnorm; norm_num at hnorm
  let fLe : C(stdSphere k, stdSphere k) :=
    ⟨fun x => ⟨‖Le x.1‖⁻¹ • Le x.1, by
      simp only [stdSphere, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hLe_ne x))⟩, by
      have hcont : Continuous (fun x : stdSphere k => Le x.1) :=
        Le.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val
      refine Continuous.subtype_mk ?_ _
      exact (hcont.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hLe_ne x)).smul hcont⟩
  -- Straight-line homotopy `(1 - s) • (stereoLift k L x).1 + s • (fLe x).1 ≠ 0`!
  have hcomb_ne : ∀ (s : unitInterval) (x : stdSphere k),
      (1 - (s : ℝ)) • (stereoLift k L x).1 + (s : ℝ) • (fLe x).1 ≠ 0 := fun s x => by
    by_cases hv : initEuc k x.1 = 0
    · -- Either `x = northPole k` or `x = southPole k`, where BOTH maps agree!
      have hnorm : ‖x.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2
      have hsq : (x.1 (Fin.last k)) ^ 2 = 1 := by
        have h1 := norm_sq_eq_init_add_last k x.1
        rw [hnorm, one_pow, hv, norm_zero, zero_pow two_ne_zero, zero_add] at h1
        exact h1.symm
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · have hxn : x = northPole k := (eq_northPole_iff_last_eq_one x).mpr h1
        subst hxn
        have hst : stereoLift k L (northPole k) = northPole k := by
          simp [stereoLift, northPole_ne_southPole, stereoFwd_northPole, map_zero, stereoInv_zero]
        have hfl : fLe (northPole k) = northPole k := by
          apply Subtype.ext
          have hLeN : Le (northPole k).1 = (northPole k).1 := by
            have hin : initEuc k (northPole k).1 = 0 := by
              ext i; simp [initEuc, northPole]
            ext j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simp [Le, extendLinearEquiv, northPole]
            · simp only [Le, extendLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
                WithLp.equiv_symm_apply, WithLp.ofLp_toLp, Fin.snoc_castSucc, hin, map_zero]
              simp [northPole]
          have hnn : ‖(northPole k).1‖ = 1 := by
            simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using (northPole k).2
          change ‖Le (northPole k).1‖⁻¹ • Le (northPole k).1 = (northPole k).1
          rw [hLeN, hnn, inv_one, one_smul]
        rw [hst, hfl, ← add_smul, sub_add_cancel, one_smul]
        intro h0
        have hnn : ‖(northPole k).1‖ = 1 := by
          simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using (northPole k).2
        rw [h0, norm_zero] at hnn; norm_num at hnn
      · have hxs : x = southPole k := (eq_southPole_iff_last_eq_neg_one x).mpr hm1
        subst hxs
        have hst : stereoLift k L (southPole k) = southPole k := by simp [stereoLift]
        have hfl : fLe (southPole k) = southPole k := by
          apply Subtype.ext
          have hLeS : Le (southPole k).1 = (southPole k).1 := by
            have hin : initEuc k (southPole k).1 = 0 := by
              ext i; simp [initEuc, southPole]
            ext j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simp [Le, extendLinearEquiv, southPole]
            · simp only [Le, extendLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
                WithLp.equiv_symm_apply, WithLp.ofLp_toLp, Fin.snoc_castSucc, hin, map_zero]
              simp [southPole]
          have hnn : ‖(southPole k).1‖ = 1 := by
            simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using (southPole k).2
          change ‖Le (southPole k).1‖⁻¹ • Le (southPole k).1 = (southPole k).1
          rw [hLeS, hnn, inv_one, one_smul]
        rw [hst, hfl, ← add_smul, sub_add_cancel, one_smul]
        intro h0
        have hnn : ‖(southPole k).1‖ = 1 := by
          simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using (southPole k).2
        rw [h0, norm_zero] at hnn; norm_num at hnn
    · -- `initEuc k x.1 ≠ 0`: both first-`k` components are POSITIVE scalar multiples of `L (initEuc k x.1) ≠ 0`!
      have hxs : x ≠ southPole k := fun h => by
        subst h; apply hv; ext i; simp [initEuc, southPole]
      have hLv_ne : L (initEuc k x.1) ≠ 0 := fun h => hv (L.injective (h.trans (map_zero L).symm))
      have ht_pos : 0 < 1 + x.1 (Fin.last k) := one_add_last_pos_of_ne_southPole hxs
      set y : EucN k := L (stereoFwd k ⟨x, hxs⟩)
      set α₁ : ℝ := (2 / (1 + ‖y‖ ^ 2)) * (1 + x.1 (Fin.last k))⁻¹
      set α₂ : ℝ := ‖Le x.1‖⁻¹
      have hα₁ : 0 < α₁ := by positivity
      have hα₂ : 0 < α₂ := inv_pos.mpr (norm_pos_iff.mpr (hLe_ne x))
      have hinit1 : initEuc k (stereoLift k L x).1 = α₁ • L (initEuc k x.1) := by
        ext i
        have hyi : y i = (1 + x.1 (Fin.last k))⁻¹ * (L (initEuc k x.1)) i := by
          change (L ((1 + x.1 (Fin.last k))⁻¹ • initEuc k x.1)) i = _
          rw [map_smul]; rfl
        have hstx : stereoLift k L x = stereoInv k y := dite_eq_left hxs
        rw [hstx]
        have hLside : (initEuc k (stereoInv k y).1) i = (2 / (1 + ‖y‖ ^ 2)) * y i :=
          stereoInv_apply_castSucc k y i
        have hRside : (α₁ • L (initEuc k x.1)) i = α₁ * (L (initEuc k x.1)) i := rfl
        rw [hLside, hRside, hyi]
        dsimp only [α₁]; ring
      have hinit2 : initEuc k (fLe x).1 = α₂ • L (initEuc k x.1) := by
        ext i
        simp [fLe, Le, extendLinearEquiv, initEuc, α₂]
      have hinit_comb : initEuc k ((1 - (s : ℝ)) • (stereoLift k L x).1 + (s : ℝ) • (fLe x).1) =
          ((1 - (s : ℝ)) * α₁ + (s : ℝ) * α₂) • L (initEuc k x.1) := by
        have hlin : ∀ (a b : ℝ) (u w : EucN (k + 1)),
            initEuc k (a • u + b • w) = a • initEuc k u + b • initEuc k w := fun a b u w => by
          ext i; rfl
        rw [hlin, hinit1, hinit2, smul_smul, smul_smul, ← add_smul]
      have hcoeff_pos : 0 < (1 - (s : ℝ)) * α₁ + (s : ℝ) * α₂ := by
        by_cases hs : (s : ℝ) = 0
        · simp [hs, hα₁]
        · have hsp : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs)
          have hnn : 0 ≤ (1 - (s : ℝ)) * α₁ := mul_nonneg (sub_nonneg.mpr s.2.2) hα₁.le
          nlinarith
      intro h0
      have hinit0 : initEuc k ((1 - (s : ℝ)) • (stereoLift k L x).1 + (s : ℝ) • (fLe x).1) = 0 := by
        rw [h0]; ext i; rfl
      rw [hinit_comb] at hinit0
      rcases smul_eq_zero.mp hinit0 with hc0 | hL0
      · exact ne_of_gt hcoeff_pos hc0
      · exact hLv_ne hL0
  have hcomb_cont : Continuous (fun sx : unitInterval × stdSphere k =>
      (1 - (sx.1 : ℝ)) • (stereoLift k L sx.2).1 + (sx.1 : ℝ) • (fLe sx.2).1) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp ((stereoLift k L).continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp (fLe.continuous.comp continuous_snd)))
  let H : (stereoLift k L).Homotopy fLe :=
    { toFun := fun sx =>
        ⟨‖(1 - (sx.1 : ℝ)) • (stereoLift k L sx.2).1 + (sx.1 : ℝ) • (fLe sx.2).1‖⁻¹ •
          ((1 - (sx.1 : ℝ)) • (stereoLift k L sx.2).1 + (sx.1 : ℝ) • (fLe sx.2).1), by
          simp only [stdSphere, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hcomb_ne sx.1 sx.2))⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (hcomb_cont.norm.inv₀ fun sx => norm_ne_zero_iff.mpr (hcomb_ne sx.1 sx.2)).smul hcomb_cont
      map_zero_left := fun x => by
        apply Subtype.ext
        have hnorm : ‖(stereoLift k L x).1‖ = 1 := by
          simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using (stereoLift k L x).2
        change ‖(1 - (0 : ℝ)) • (stereoLift k L x).1 + (0 : ℝ) • (fLe x).1‖⁻¹ •
          ((1 - (0 : ℝ)) • (stereoLift k L x).1 + (0 : ℝ) • (fLe x).1) = (stereoLift k L x).1
        simp [hnorm]
      map_one_left := fun x => by
        apply Subtype.ext
        have hnorm : ‖(fLe x).1‖ = 1 := by
          simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using (fLe x).2
        change ‖(1 - (1 : ℝ)) • (stereoLift k L x).1 + (1 : ℝ) • (fLe x).1‖⁻¹ •
          ((1 - (1 : ℝ)) • (stereoLift k L x).1 + (1 : ℝ) • (fLe x).1) = (fLe x).1
        simp [hnorm] }
  rw [sphereDegree_eq_of_homotopy k hk H, sphereDegree_normalizeLinearEquiv_eq_sign_det k hk Le,
    det_extendLinearEquiv k L]

/-! ### Part 6B — Shrinking, Single-Preimage, & Homeomorphism-Conjugation Properties of `localSphereDegree` -/

/-- Excision invariance of `localSphereDegree` under shrinking `U` to an open sub-neighborhood `V ⊆ U`! -/
lemma localSphereDegree_of_subset (k : ℕ) (hk : k ≠ 0) (f : C(stdSphere k, stdSphere k))
    {U V : Set (stdSphere k)} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (x : stdSphere k) (hxV : x ∈ V) (p : stdSphere k)
    (hpre : ∀ y ∈ U, f y = p → y = x) :
    localSphereDegree k hk f U hU x (hVU hxV) p hpre =
      localSphereDegree k hk f V hV x hxV p (fun y hy => hpre y (hVU hy)) := by
  let hIncl : relH (Set.sdiff_subset_sdiff_left (t := Vᶜ) (Set.subset_univ ({x}ᶜ : Set (stdSphere k)))) k ⟶
      relH (Set.sdiff_subset_sdiff_left (t := Uᶜ) (Set.subset_univ ({x}ᶜ : Set (stdSphere k)))) k :=
    SSetPair.homologyMap
      (topSSetPairHom
        (Set.sdiff_subset_sdiff_left (t := Vᶜ) (Set.subset_univ ({x}ᶜ : Set (stdSphere k))))
        (Set.sdiff_subset_sdiff_left (t := Uᶜ) (Set.subset_univ ({x}ᶜ : Set (stdSphere k))))
        (Set.sdiff_subset_sdiff_right (Set.compl_subset_compl.mpr hVU))
        (Set.sdiff_subset_sdiff_right (Set.compl_subset_compl.mpr hVU))) ZAb₀ k
  let eExcU := @asIso _ _ _ _ _ (isIso_sphereLocalExcision k x U hU (hVU hxV) k)
  let eExcV := @asIso _ _ _ _ _ (isIso_sphereLocalExcision k x V hV hxV k)
  have hexc_eq : hIncl ≫ eExcU.hom = eExcV.hom := by
    change SSetPair.homologyMap _ ZAb₀ k ≫ SSetPair.homologyMap _ ZAb₀ k = SSetPair.homologyMap _ ZAb₀ k
    rw [← SSetPair.homologyMap_comp]; congr 1
  have hinv_eq : eExcU.inv = eExcV.inv ≫ hIncl := by
    rw [← cancel_mono eExcU.hom, eExcU.inv_hom_id, Category.assoc, hexc_eq, eExcV.inv_hom_id]
  let fLocU : C((Set.univ \ Uᶜ : Set (stdSphere k)), (Set.univ : Set (stdSphere k))) :=
    ⟨fun y => ⟨f y.1, trivial⟩, Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _⟩
  let fLocV : C((Set.univ \ Vᶜ : Set (stdSphere k)), (Set.univ : Set (stdSphere k))) :=
    ⟨fun y => ⟨f y.1, trivial⟩, Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _⟩
  have hfLocU_sub : ∀ a : ({x}ᶜ \ Uᶜ : Set (stdSphere k)),
      (fLocU ⟨a.1, Set.sdiff_subset_sdiff_left (Set.subset_univ _) a.2⟩).1 ∈ ({p}ᶜ : Set (stdSphere k)) :=
    fun a hfp => a.2.1 (hpre a.1 (by simpa using a.2.2) hfp)
  have hfLocV_sub : ∀ a : ({x}ᶜ \ Vᶜ : Set (stdSphere k)),
      (fLocV ⟨a.1, Set.sdiff_subset_sdiff_left (Set.subset_univ _) a.2⟩).1 ∈ ({p}ᶜ : Set (stdSphere k)) :=
    fun a hfp => a.2.1 (hpre a.1 (hVU (by simpa using a.2.2)) hfp)
  have hmap_eq : hIncl ≫ relHMap (Set.sdiff_subset_sdiff_left (t := Uᶜ) (Set.subset_univ ({x}ᶜ : Set (stdSphere k))))
        (Set.subset_univ ({p}ᶜ : Set (stdSphere k))) fLocU hfLocU_sub k =
      relHMap (Set.sdiff_subset_sdiff_left (t := Vᶜ) (Set.subset_univ ({x}ᶜ : Set (stdSphere k))))
        (Set.subset_univ ({p}ᶜ : Set (stdSphere k))) fLocV hfLocV_sub k := by
    change SSetPair.homologyMap _ ZAb₀ k ≫ SSetPair.homologyMap _ ZAb₀ k = SSetPair.homologyMap _ ZAb₀ k
    rw [← SSetPair.homologyMap_comp]; congr 1
  unfold localSphereDegree
  dsimp only
  change (((((sphereHomologyTopIsoZ k hk).symm.trans (sphereToPointRelHIso k hk x)).hom ≫
      eExcU.inv ≫
      relHMap (Set.sdiff_subset_sdiff_left (t := Uᶜ) (Set.subset_univ ({x}ᶜ : Set (stdSphere k))))
        (Set.subset_univ ({p}ᶜ : Set (stdSphere k))) fLocU hfLocU_sub k ≫
      ((sphereToPointRelHIso k hk p).symm.trans (sphereHomologyTopIsoZ k hk)).hom).hom) (1 : ℤ)) =
    (((((sphereHomologyTopIsoZ k hk).symm.trans (sphereToPointRelHIso k hk x)).hom ≫
      eExcV.inv ≫
      relHMap (Set.sdiff_subset_sdiff_left (t := Vᶜ) (Set.subset_univ ({x}ᶜ : Set (stdSphere k))))
        (Set.subset_univ ({p}ᶜ : Set (stdSphere k))) fLocV hfLocV_sub k ≫
      ((sphereToPointRelHIso k hk p).symm.trans (sphereHomologyTopIsoZ k hk)).hom).hom) (1 : ℤ))
  rw [hinv_eq, Category.assoc eExcV.inv, ← Category.assoc hIncl, hmap_eq]

/-- When `f⁻¹({p}) = {x}` is a singleton, `localSphereDegree` on ANY open `U ∋ x` equals `sphereDegree f`! -/
lemma localSphereDegree_eq_sphereDegree_of_unique_preimage (k : ℕ) (hk : k ≠ 0)
    (f : C(stdSphere k, stdSphere k)) (x p : stdSphere k)
    (hf_pre : f ⁻¹' {p} = {x})
    (U : Set (stdSphere k)) (hU : IsOpen U) (hxU : x ∈ U) :
    localSphereDegree k hk f U hU x hxU p
      (fun y _ hfy => by
        have hy : y ∈ ({x} : Set (stdSphere k)) := by rw [← hf_pre]; exact hfy
        exact hy) = sphereDegree k hk f := by
  have hsum := sphereDegree_eq_sum_localDegrees k hk f p (ι := Unit)
    (fun _ => x) (fun _ => U) (fun _ => hU) (fun _ => hxU)
    (fun a b hab => absurd (Subsingleton.elim a b) hab)
    (by rw [hf_pre]; ext y; simp)
  simpa using hsum.symm

/-- Endomorphism of `H_k(S^k; ℤ)` equals `𝟙` whenever `sphereDegree = 1`! -/
lemma singHMap_eq_id_of_sphereDegree_eq_one (k : ℕ) (hk : k ≠ 0)
    (f : C(stdSphere k, stdSphere k)) (hdeg : sphereDegree k hk f = 1) :
    singHMap f k = 𝟙 (singH (stdSphere k) k) := by
  let e := sphereHomologyTopIsoZ k hk
  rw [← cancel_epi e.inv, ← cancel_mono e.hom, Category.assoc, Category.assoc,
    Category.id_comp, e.inv_hom_id]
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro z
  have h1 : (e.inv ≫ singHMap f k ≫ e.hom).hom (1 : ℤ) = (1 : ℤ) := hdeg
  have hlin : (e.inv ≫ singHMap f k ≫ e.hom).hom z = z := by
    have hz : z = z • (1 : ℤ) := by simp
    conv_lhs => rw [hz]
    rw [map_zsmul, h1]; simp
  exact hlin

/-- Conjugating `f` by degree-`+1` homeomorphisms `e₁, e₂ : S^k ≃ₜ S^k` preserves `localSphereDegree`! -/
theorem localSphereDegree_conj_homeo (k : ℕ) (hk : k ≠ 0)
    (f : C(stdSphere k, stdSphere k))
    (e₁ e₂ : stdSphere k ≃ₜ stdSphere k)
    (he₁ : sphereDegree k hk ⟨e₁, e₁.continuous⟩ = 1)
    (he₂ : sphereDegree k hk ⟨e₂, e₂.continuous⟩ = 1)
    (U : Set (stdSphere k)) (hU : IsOpen U) (x₀ p₀ : stdSphere k)
    (hxU : e₁ x₀ ∈ U)
    (hpre : ∀ y ∈ U, f y = e₂ p₀ → y = e₁ x₀) :
    let f' : C(stdSphere k, stdSphere k) :=
      (⟨e₂.symm, e₂.symm.continuous⟩ : C(stdSphere k, stdSphere k)).comp
        (f.comp ⟨e₁, e₁.continuous⟩)
    let U' : Set (stdSphere k) := e₁ ⁻¹' U
    localSphereDegree k hk f' U' (hU.preimage e₁.continuous) x₀ hxU p₀
      (fun y hy hfy => by
        have h1 : f (e₁ y) = e₂ p₀ := by
          have := congrArg e₂ hfy
          simpa [f'] using this
        exact e₁.injective (hpre (e₁ y) hy h1)) =
      localSphereDegree k hk f U hU (e₁ x₀) hxU (e₂ p₀) hpre := by
  intro f' U'
  have hH₁ : singHMap ⟨e₁, e₁.continuous⟩ k = 𝟙 (singH (stdSphere k) k) :=
    singHMap_eq_id_of_sphereDegree_eq_one k hk ⟨e₁, e₁.continuous⟩ he₁
  have he₂_symm : sphereDegree k hk ⟨e₂.symm, e₂.symm.continuous⟩ = 1 := by
    have hcomp : sphereDegree k hk ((⟨e₂.symm, e₂.symm.continuous⟩ : C(stdSphere k, stdSphere k)).comp
        ⟨e₂, e₂.continuous⟩) = 1 := by
      have hid : (⟨e₂.symm, e₂.symm.continuous⟩ : C(stdSphere k, stdSphere k)).comp ⟨e₂, e₂.continuous⟩ =
          ContinuousMap.id (stdSphere k) := ContinuousMap.ext fun y => e₂.symm_apply_apply y
      rw [hid, sphereDegree_id]
    rw [sphereDegree_comp, he₂, mul_one] at hcomp; exact hcomp
  have hH₂ : singHMap ⟨e₂.symm, e₂.symm.continuous⟩ k = 𝟙 (singH (stdSphere k) k) :=
    singHMap_eq_id_of_sphereDegree_eq_one k hk ⟨e₂.symm, e₂.symm.continuous⟩ he₂_symm
  -- Pair maps induced by `e₁` and `e₂.symm` on `(S^k, S^k \ {pt})` and on the excised neighborhoods!
  let e₁Univ : C((Set.univ : Set (stdSphere k)), (Set.univ : Set (stdSphere k))) :=
    ⟨fun y => ⟨e₁ y.1, trivial⟩, Continuous.subtype_mk (e₁.continuous.comp continuous_subtype_val) _⟩
  let e₂InvUniv : C((Set.univ : Set (stdSphere k)), (Set.univ : Set (stdSphere k))) :=
    ⟨fun y => ⟨e₂.symm y.1, trivial⟩, Continuous.subtype_mk (e₂.symm.continuous.comp continuous_subtype_val) _⟩
  have he₁_sub : ∀ a : ({x₀}ᶜ : Set (stdSphere k)), (e₁Univ ⟨a.1, trivial⟩).1 ∈ ({e₁ x₀}ᶜ : Set (stdSphere k)) :=
    fun a h => a.2 (e₁.injective h)
  have he₂_sub : ∀ a : ({e₂ p₀}ᶜ : Set (stdSphere k)), (e₂InvUniv ⟨a.1, trivial⟩).1 ∈ ({p₀}ᶜ : Set (stdSphere k)) :=
    fun a h => a.2 (by have := congrArg e₂ h; simpa [e₂InvUniv] using this)
  let hRel₁ := relHMap (Set.subset_univ ({x₀}ᶜ : Set (stdSphere k)))
    (Set.subset_univ ({e₁ x₀}ᶜ : Set (stdSphere k))) e₁Univ he₁_sub k
  let hRel₂ := relHMap (Set.subset_univ ({e₂ p₀}ᶜ : Set (stdSphere k)))
    (Set.subset_univ ({p₀}ᶜ : Set (stdSphere k))) e₂InvUniv he₂_sub k
  -- Commutation with `sphereToPointRelHIso`!
  have hComm₁ : (sphereToPointRelHIso k hk x₀).hom ≫ hRel₁ = (sphereToPointRelHIso k hk (e₁ x₀)).hom := by
    have hnatπ : ((topSSetPair (Set.subset_univ ({x₀}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k) ≫ hRel₁ =
        singHMap e₁Univ k ≫ ((topSSetPair (Set.subset_univ ({e₁ x₀}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k) := by
      have hchain := (((SSetPair.chainComplexFunctorπ.{0} AddCommGrpCat.{0}).app ZAb₀).naturality
        (pairMapToSSetPairHom (Set.subset_univ ({x₀}ᶜ : Set (stdSphere k)))
          (Set.subset_univ ({e₁ x₀}ᶜ : Set (stdSphere k))) e₁Univ he₁_sub)).symm
      have hH := congrArg (fun t => HomologicalComplex.homologyMap t k) hchain
      exact (HomologicalComplex.homologyMap_comp _ _ k).symm.trans (hH.trans (HomologicalComplex.homologyMap_comp _ _ k))
    have hUniv : (singHIsoOfHomeo (Homeomorph.Set.univ (stdSphere k)).symm k).hom ≫ singHMap e₁Univ k =
        singHMap ⟨e₁, e₁.continuous⟩ k ≫ (singHIsoOfHomeo (Homeomorph.Set.univ (stdSphere k)).symm k).hom := by
      change singHMap _ k ≫ singHMap _ k = singHMap _ k ≫ singHMap _ k
      rw [← singHMap_comp, ← singHMap_comp]; congr 1
    dsimp only [sphereToPointRelHIso]
    have h1 : ((singHIsoOfHomeo (Homeomorph.Set.univ (stdSphere k)).symm k).hom ≫
          ((topSSetPair (Set.subset_univ ({x₀}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k)) ≫ hRel₁ =
        (singHIsoOfHomeo (Homeomorph.Set.univ (stdSphere k)).symm k).hom ≫
          (((topSSetPair (Set.subset_univ ({x₀}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k) ≫ hRel₁) :=
      Category.assoc _ _ _
    have h2 : (singHIsoOfHomeo (Homeomorph.Set.univ (stdSphere k)).symm k).hom ≫
          (singHMap e₁Univ k ≫ ((topSSetPair (Set.subset_univ ({e₁ x₀}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k)) =
        ((singHIsoOfHomeo (Homeomorph.Set.univ (stdSphere k)).symm k).hom ≫ singHMap e₁Univ k) ≫
          ((topSSetPair (Set.subset_univ ({e₁ x₀}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k) :=
      (Category.assoc _ _ _).symm
    have h3 : (singHMap ⟨e₁, e₁.continuous⟩ k ≫
          (singHIsoOfHomeo (Homeomorph.Set.univ (stdSphere k)).symm k).hom) ≫
          ((topSSetPair (Set.subset_univ ({e₁ x₀}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k) =
        (singHIsoOfHomeo (Homeomorph.Set.univ (stdSphere k)).symm k).hom ≫
          ((topSSetPair (Set.subset_univ ({e₁ x₀}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k) := by
      rw [hH₁, Category.id_comp]
    exact h1.trans ((congrArg ((singHIsoOfHomeo (Homeomorph.Set.univ (stdSphere k)).symm k).hom ≫ ·) hnatπ).trans
      (h2.trans ((congrArg (· ≫ ((topSSetPair (Set.subset_univ ({e₁ x₀}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k)) hUniv).trans h3)))
  have hComm₂ : hRel₂ ≫ (sphereToPointRelHIso k hk p₀).inv = (sphereToPointRelHIso k hk (e₂ p₀)).inv := by
    rw [Iso.comp_inv_eq, ← cancel_epi (sphereToPointRelHIso k hk (e₂ p₀)).hom,
      ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    have hnatπ : ((topSSetPair (Set.subset_univ ({e₂ p₀}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k) ≫ hRel₂ =
        singHMap e₂InvUniv k ≫ ((topSSetPair (Set.subset_univ ({p₀}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k) := by
      have hchain := (((SSetPair.chainComplexFunctorπ.{0} AddCommGrpCat.{0}).app ZAb₀).naturality
        (pairMapToSSetPairHom (Set.subset_univ ({e₂ p₀}ᶜ : Set (stdSphere k)))
          (Set.subset_univ ({p₀}ᶜ : Set (stdSphere k))) e₂InvUniv he₂_sub)).symm
      have hH := congrArg (fun t => HomologicalComplex.homologyMap t k) hchain
      exact (HomologicalComplex.homologyMap_comp _ _ k).symm.trans (hH.trans (HomologicalComplex.homologyMap_comp _ _ k))
    have hUniv : (singHIsoOfHomeo (Homeomorph.Set.univ (stdSphere k)).symm k).hom ≫ singHMap e₂InvUniv k =
        singHMap ⟨e₂.symm, e₂.symm.continuous⟩ k ≫
          (singHIsoOfHomeo (Homeomorph.Set.univ (stdSphere k)).symm k).hom := by
      change singHMap _ k ≫ singHMap _ k = singHMap _ k ≫ singHMap _ k
      rw [← singHMap_comp, ← singHMap_comp]; congr 1
    dsimp only [sphereToPointRelHIso]
    have h1 : ((singHIsoOfHomeo (Homeomorph.Set.univ (stdSphere k)).symm k).hom ≫
          ((topSSetPair (Set.subset_univ ({e₂ p₀}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k)) ≫ hRel₂ =
        (singHIsoOfHomeo (Homeomorph.Set.univ (stdSphere k)).symm k).hom ≫
          (((topSSetPair (Set.subset_univ ({e₂ p₀}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k) ≫ hRel₂) :=
      Category.assoc _ _ _
    have h2 : (singHIsoOfHomeo (Homeomorph.Set.univ (stdSphere k)).symm k).hom ≫
          (singHMap e₂InvUniv k ≫ ((topSSetPair (Set.subset_univ ({p₀}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k)) =
        ((singHIsoOfHomeo (Homeomorph.Set.univ (stdSphere k)).symm k).hom ≫ singHMap e₂InvUniv k) ≫
          ((topSSetPair (Set.subset_univ ({p₀}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k) :=
      (Category.assoc _ _ _).symm
    have h3 : (singHMap ⟨e₂.symm, e₂.symm.continuous⟩ k ≫
          (singHIsoOfHomeo (Homeomorph.Set.univ (stdSphere k)).symm k).hom) ≫
          ((topSSetPair (Set.subset_univ ({p₀}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k) =
        (singHIsoOfHomeo (Homeomorph.Set.univ (stdSphere k)).symm k).hom ≫
          ((topSSetPair (Set.subset_univ ({p₀}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k) := by
      rw [hH₂, Category.id_comp]
    exact h1.trans ((congrArg ((singHIsoOfHomeo (Homeomorph.Set.univ (stdSphere k)).symm k).hom ≫ ·) hnatπ).trans
      (h2.trans ((congrArg (· ≫ ((topSSetPair (Set.subset_univ ({p₀}ᶜ : Set (stdSphere k)))).homologyπ ZAb₀ k)) hUniv).trans h3)))
  -- Excised neighborhood map `e₁Loc : (U', U' \ {x₀}) → (U, U \ {e₁ x₀})`!
  let e₁Loc : C((Set.univ \ U'ᶜ : Set (stdSphere k)), (Set.univ \ Uᶜ : Set (stdSphere k))) :=
    ⟨fun y => ⟨e₁ y.1, trivial, fun h => y.2.2 h⟩,
     Continuous.subtype_mk (e₁.continuous.comp continuous_subtype_val) _⟩
  have he₁Loc_sub : ∀ a : ({x₀}ᶜ \ U'ᶜ : Set (stdSphere k)),
      (e₁Loc ⟨a.1, Set.sdiff_subset_sdiff_left (Set.subset_univ _) a.2⟩).1 ∈ ({e₁ x₀}ᶜ \ Uᶜ : Set (stdSphere k)) :=
    fun a => ⟨fun h => a.2.1 (e₁.injective h), fun h => a.2.2 h⟩
  let hRel₁Loc := relHMap (Set.sdiff_subset_sdiff_left (t := U'ᶜ) (Set.subset_univ ({x₀}ᶜ : Set (stdSphere k))))
    (Set.sdiff_subset_sdiff_left (t := Uᶜ) (Set.subset_univ ({e₁ x₀}ᶜ : Set (stdSphere k)))) e₁Loc he₁Loc_sub k
  let eExcU' := @asIso _ _ _ _ _ (isIso_sphereLocalExcision k x₀ U' (hU.preimage e₁.continuous) hxU k)
  let eExcU := @asIso _ _ _ _ _ (isIso_sphereLocalExcision k (e₁ x₀) U hU hxU k)
  have hExcComm : eExcU'.hom ≫ hRel₁ = hRel₁Loc ≫ eExcU.hom := by
    change SSetPair.homologyMap _ ZAb₀ k ≫ SSetPair.homologyMap _ ZAb₀ k =
      SSetPair.homologyMap _ ZAb₀ k ≫ SSetPair.homologyMap _ ZAb₀ k
    rw [← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp]; congr 1
  have hExcCommInv : hRel₁ ≫ eExcU.inv = eExcU'.inv ≫ hRel₁Loc := by
    rw [← cancel_epi eExcU'.hom, ← cancel_mono eExcU.hom, ← Category.assoc, hExcComm,
      Category.assoc, Category.assoc, eExcU.inv_hom_id, Category.comp_id,
      ← Category.assoc, eExcU'.hom_inv_id, Category.id_comp]
  let fLocU : C((Set.univ \ Uᶜ : Set (stdSphere k)), (Set.univ : Set (stdSphere k))) :=
    ⟨fun y => ⟨f y.1, trivial⟩, Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _⟩
  let f'LocU' : C((Set.univ \ U'ᶜ : Set (stdSphere k)), (Set.univ : Set (stdSphere k))) :=
    ⟨fun y => ⟨f' y.1, trivial⟩, Continuous.subtype_mk (f'.continuous.comp continuous_subtype_val) _⟩
  have hfLocU_sub : ∀ a : ({e₁ x₀}ᶜ \ Uᶜ : Set (stdSphere k)),
      (fLocU ⟨a.1, Set.sdiff_subset_sdiff_left (Set.subset_univ _) a.2⟩).1 ∈ ({e₂ p₀}ᶜ : Set (stdSphere k)) :=
    fun a hfp => a.2.1 (hpre a.1 (by simpa using a.2.2) hfp)
  have hf'LocU'_sub : ∀ a : ({x₀}ᶜ \ U'ᶜ : Set (stdSphere k)),
      (f'LocU' ⟨a.1, Set.sdiff_subset_sdiff_left (Set.subset_univ _) a.2⟩).1 ∈ ({p₀}ᶜ : Set (stdSphere k)) :=
    fun a hfp => a.2.1 (by
      have h1 : f (e₁ a.1) = e₂ p₀ := by have := congrArg e₂ hfp; simpa [f', f'LocU'] using this
      exact e₁.injective (hpre (e₁ a.1) (by simpa [U'] using a.2.2) h1))
  have hMapComm : hRel₁Loc ≫
        relHMap (Set.sdiff_subset_sdiff_left (t := Uᶜ) (Set.subset_univ ({e₁ x₀}ᶜ : Set (stdSphere k))))
          (Set.subset_univ ({e₂ p₀}ᶜ : Set (stdSphere k))) fLocU hfLocU_sub k ≫
        hRel₂ =
      relHMap (Set.sdiff_subset_sdiff_left (t := U'ᶜ) (Set.subset_univ ({x₀}ᶜ : Set (stdSphere k))))
        (Set.subset_univ ({p₀}ᶜ : Set (stdSphere k))) f'LocU' hf'LocU'_sub k := by
    change SSetPair.homologyMap _ ZAb₀ k ≫ SSetPair.homologyMap _ ZAb₀ k ≫ SSetPair.homologyMap _ ZAb₀ k =
      SSetPair.homologyMap _ ZAb₀ k
    rw [← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp]; congr 1
  -- Assemble the full chain!
  unfold localSphereDegree
  dsimp only
  have hEqHom :
      ((sphereHomologyTopIsoZ k hk).symm.trans (sphereToPointRelHIso k hk x₀)).hom ≫
        eExcU'.inv ≫
        relHMap (Set.sdiff_subset_sdiff_left (t := U'ᶜ) (Set.subset_univ ({x₀}ᶜ : Set (stdSphere k))))
          (Set.subset_univ ({p₀}ᶜ : Set (stdSphere k))) f'LocU' hf'LocU'_sub k ≫
        ((sphereToPointRelHIso k hk p₀).symm.trans (sphereHomologyTopIsoZ k hk)).hom =
      ((sphereHomologyTopIsoZ k hk).symm.trans (sphereToPointRelHIso k hk (e₁ x₀))).hom ≫
        eExcU.inv ≫
        relHMap (Set.sdiff_subset_sdiff_left (t := Uᶜ) (Set.subset_univ ({e₁ x₀}ᶜ : Set (stdSphere k))))
          (Set.subset_univ ({e₂ p₀}ᶜ : Set (stdSphere k))) fLocU hfLocU_sub k ≫
        ((sphereToPointRelHIso k hk (e₂ p₀)).symm.trans (sphereHomologyTopIsoZ k hk)).hom := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← hMapComm]
    simp only [Category.assoc]
    rw [← Category.assoc hRel₂, hComm₂, ← Category.assoc eExcU'.inv hRel₁Loc, ← hExcCommInv,
      Category.assoc, ← Category.assoc (sphereToPointRelHIso k hk x₀).hom hRel₁, hComm₁]
  exact ConcreteCategory.congr_hom hEqHom (1 : ℤ)

/-! ### Part 6C — Canonical Degree-`+1` Orthogonal Sphere Rotations & Stereographic Charts at ANY Point -/

/-- Householder reflection in `ℝ^{k+1}` across `u^⊥` for any nonzero `u : EucN (k + 1)`. -/
def householderEuc {k : ℕ} (u : EucN (k + 1)) (y : EucN (k + 1)) : EucN (k + 1) :=
  y - ((2 * (∑ i : Fin (k + 1), y i * u i)) / (∑ i : Fin (k + 1), u i ^ 2)) • u

lemma continuous_householderEuc {k : ℕ} (u : EucN (k + 1)) :
    Continuous (householderEuc u) :=
  continuous_id.sub
    ((((continuous_const.mul
        (continuous_finsetSum _ fun i _ =>
          (PiLp.continuous_apply 2 (fun _ : Fin (k + 1) => ℝ) i).mul continuous_const)).div_const
      _)).smul continuous_const)

lemma norm_householderEuc {k : ℕ} {u : EucN (k + 1)} (hu : u ≠ 0) (y : EucN (k + 1)) :
    ‖householderEuc u y‖ = ‖y‖ := by
  have hu_pos : 0 < ∑ i : Fin (k + 1), u i ^ 2 := by
    have hnorm : ‖u‖ ^ 2 = ∑ i : Fin (k + 1), u i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [← hnorm]; exact sq_pos_of_pos (norm_pos_iff.mpr hu)
  set c : ℝ := (2 * (∑ i : Fin (k + 1), y i * u i)) / (∑ i : Fin (k + 1), u i ^ 2)
  have hsq : ‖householderEuc u y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [householderEuc, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have hexp : ∀ i : Fin (k + 1), (y i - c * u i) ^ 2 = y i ^ 2 - 2 * c * (y i * u i) + c ^ 2 * u i ^ 2 :=
      fun i => by ring
    have hsum_eq : ∑ i : Fin (k + 1), (y i - c * u i) ^ 2 =
        (∑ i : Fin (k + 1), y i ^ 2) - 2 * c * (∑ i : Fin (k + 1), y i * u i) +
          c ^ 2 * (∑ i : Fin (k + 1), u i ^ 2) := by
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change ∑ i : Fin (k + 1), (y i - c * u i) ^ 2 = ∑ i : Fin (k + 1), y i ^ 2
    rw [hsum_eq]
    have hcancel : c ^ 2 * (∑ i : Fin (k + 1), u i ^ 2) = 2 * c * (∑ i : Fin (k + 1), y i * u i) := by
      dsimp only [c]; field_simp [ne_of_gt hu_pos]
    linarith
  nlinarith [norm_nonneg (householderEuc u y), norm_nonneg y]

lemma householderEuc_invol {k : ℕ} {u : EucN (k + 1)} (hu : u ≠ 0) (y : EucN (k + 1)) :
    householderEuc u (householderEuc u y) = y := by
  have hu_pos : 0 < ∑ i : Fin (k + 1), u i ^ 2 := by
    have hnorm : ‖u‖ ^ 2 = ∑ i : Fin (k + 1), u i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [← hnorm]; exact sq_pos_of_pos (norm_pos_iff.mpr hu)
  set c : ℝ := (2 * (∑ i : Fin (k + 1), y i * u i)) / (∑ i : Fin (k + 1), u i ^ 2)
  have hdot : ∑ i : Fin (k + 1), (householderEuc u y) i * u i = -(∑ i : Fin (k + 1), y i * u i) := by
    have h1 : ∀ i : Fin (k + 1), (householderEuc u y) i * u i = y i * u i - c * u i ^ 2 := fun i => by
      change (y i - c * u i) * u i = y i * u i - c * u i ^ 2; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hc : c * (∑ i : Fin (k + 1), u i ^ 2) = 2 * (∑ i : Fin (k + 1), y i * u i) := by
      dsimp only [c]; field_simp [ne_of_gt hu_pos]
    linarith
  ext i
  change (y i - c * u i) - ((2 * ∑ j, (householderEuc u y) j * u j) / ∑ j, u j ^ 2) * u i = y i
  rw [hdot]; dsimp only [c]; ring

/-- Householder reflection on `S^k` along a unit vector `v : stdSphere k`. -/
def householderSphere (k : ℕ) (v : stdSphere k) : stdSphere k ≃ₜ stdSphere k :=
  have hv : v.1 ≠ 0 := fun h => by
    have hn : ‖v.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using v.2
    rw [h, norm_zero] at hn; norm_num at hn
  { toFun := fun x => ⟨householderEuc v.1 x.1, by
      simp only [stdSphere, Metric.mem_sphere, dist_zero_right, norm_householderEuc hv]
      simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2⟩
    invFun := fun x => ⟨householderEuc v.1 x.1, by
      simp only [stdSphere, Metric.mem_sphere, dist_zero_right, norm_householderEuc hv]
      simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using x.2⟩
    left_inv := fun x => Subtype.ext (householderEuc_invol hv x.1)
    right_inv := fun x => Subtype.ext (householderEuc_invol hv x.1)
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_householderEuc v.1).comp continuous_subtype_val
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_householderEuc v.1).comp continuous_subtype_val }

/-- EVERY Householder reflection on `S^k` (`k ≥ 1`) has Brouwer degree `-1` (by path-connectedness of `S^k`
to `e_0`, whose Householder reflection IS `coordReflSphere k`!)! -/
theorem sphereDegree_householderSphere (k : ℕ) (hk : k ≠ 0) (v : stdSphere k) :
    sphereDegree k hk ⟨householderSphere k v, (householderSphere k v).continuous⟩ = -1 := by
  cases k with
  | zero => exact absurd rfl hk
  | succ m =>
    let e0 : stdSphere (m + 1) :=
      ⟨EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℝ), by
        simp only [stdSphere, Metric.mem_sphere, dist_zero_right, norm_eucSingle, abs_one]⟩
    have : PathConnectedSpace (stdSphere (m + 1)) := pathConnectedSpace_stdSphere_succ m
    let γ : Path v e0 := PathConnectedSpace.somePath v e0
    have hsum_one : ∀ t : unitInterval, ∑ i : Fin (m + 2), (γ t).1 i ^ 2 = 1 := fun t => by
      have hn : ‖(γ t).1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using (γ t).2
      have h1 : ∑ i : Fin (m + 2), ‖(γ t).1 i‖ ^ 2 = ‖(γ t).1‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
      rw [hn, one_pow] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hH_cont : Continuous (fun tx : unitInterval × stdSphere (m + 1) =>
        householderEuc (γ tx.1).1 tx.2.1) := by
      have hdot : Continuous (fun tx : unitInterval × stdSphere (m + 1) =>
          ∑ i : Fin (m + 2), tx.2.1 i * (γ tx.1).1 i) :=
        continuous_finsetSum _ fun i _ =>
          ((PiLp.continuous_apply 2 (fun _ : Fin (m + 2) => ℝ) i).comp
            (continuous_subtype_val.comp continuous_snd)).mul
            ((PiLp.continuous_apply 2 (fun _ : Fin (m + 2) => ℝ) i).comp
              (continuous_subtype_val.comp (γ.continuous.comp continuous_fst)))
      have hden : Continuous (fun tx : unitInterval × stdSphere (m + 1) =>
          ∑ i : Fin (m + 2), (γ tx.1).1 i ^ 2) :=
        continuous_finsetSum _ fun i _ =>
          (((PiLp.continuous_apply 2 (fun _ : Fin (m + 2) => ℝ) i).comp
            (continuous_subtype_val.comp (γ.continuous.comp continuous_fst))).pow 2)
      exact (continuous_subtype_val.comp continuous_snd).sub
        (((continuous_const.mul hdot).div hden fun tx => by rw [hsum_one tx.1]; exact one_ne_zero).smul
          (continuous_subtype_val.comp (γ.continuous.comp continuous_fst)))
    have hv_ne : ∀ t : unitInterval, (γ t).1 ≠ 0 := fun t h => by
      have hn : ‖(γ t).1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using (γ t).2
      rw [h, norm_zero] at hn; norm_num at hn
    let H : (⟨householderSphere (m + 1) v, (householderSphere (m + 1) v).continuous⟩ :
          C(stdSphere (m + 1), stdSphere (m + 1))).Homotopy (coordReflSphere (m + 1)) :=
      { toFun := fun tx => ⟨householderEuc (γ tx.1).1 tx.2.1, by
          simp only [stdSphere, Metric.mem_sphere, dist_zero_right, norm_householderEuc (hv_ne tx.1)]
          simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using tx.2.2⟩
        continuous_toFun := by refine Continuous.subtype_mk ?_ _; exact hH_cont
        map_zero_left := fun x => by apply Subtype.ext; simp [householderSphere, γ]
        map_one_left := fun x => by
          apply Subtype.ext; ext i
          have hγ1 : γ 1 = e0 := γ.target
          change (householderEuc (γ 1).1 x.1) i = (coordReflEuc (m + 1) x.1) i
          rw [hγ1]
          have hdot : ∑ j : Fin (m + 2), x.1 j * e0.1 j = x.1 0 := by
            rw [Finset.sum_eq_single (0 : Fin (m + 2))]
            · simp [e0]
            · intro j _ hj; simp [e0, hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hsq : ∑ j : Fin (m + 2), e0.1 j ^ 2 = 1 := by
            rw [Finset.sum_eq_single (0 : Fin (m + 2))]
            · simp [e0]
            · intro j _ hj; simp [e0, hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          change x.1 i - ((2 * ∑ j, x.1 j * e0.1 j) / ∑ j, e0.1 j ^ 2) * e0.1 i =
            (coordReflEuc (m + 1) x.1) i
          rw [hdot, hsq, div_one]
          by_cases hi : i = 0
          · subst hi; simp [e0, coordReflEuc]; ring
          · simp [e0, hi, coordReflEuc] }
    rw [sphereDegree_eq_of_homotopy (m + 1) hk H, sphereDegree_coordRefl_eq_neg_one (m + 1) hk]

/-- Canonical degree-`+1` orthogonal homeomorphism `stdSphereRot k hk p : S^k ≃ₜ S^k` sending `northPole k ↦ p`! -/
def stdSphereRot (k : ℕ) (_hk : k ≠ 0) (p : stdSphere k) : stdSphere k ≃ₜ stdSphere k :=
  if hp : p = northPole k then Homeomorph.refl (stdSphere k)
  else
    let u : EucN (k + 1) := (northPole k).1 - p.1
    have hu : u ≠ 0 := sub_ne_zero.mpr fun h => hp (Subtype.ext h.symm)
    let v : stdSphere k := ⟨‖u‖⁻¹ • u, by
      simp only [stdSphere, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)⟩
    let eRefl : stdSphere k ≃ₜ stdSphere k :=
      { toFun := coordReflSphere k
        invFun := coordReflSphere k
        left_inv := fun x => by
          apply Subtype.ext; ext i; by_cases hi : i = 0 <;> simp [coordReflSphere, coordReflEuc, hi]
        right_inv := fun x => by
          apply Subtype.ext; ext i; by_cases hi : i = 0 <;> simp [coordReflSphere, coordReflEuc, hi]
        continuous_toFun := (coordReflSphere k).continuous
        continuous_invFun := (coordReflSphere k).continuous }
    eRefl.trans (householderSphere k v)

lemma stdSphereRot_northPole (k : ℕ) (hk : k ≠ 0) (p : stdSphere k) :
    stdSphereRot k hk p (northPole k) = p := by
  unfold stdSphereRot
  by_cases hp : p = northPole k
  · simp [hp]
  · simp only [hp, ↓reduceDIte, Homeomorph.trans_apply]
    have hlast_ne0 : Fin.last k ≠ (0 : Fin (k + 1)) := fun h =>
      hk (by have := congrArg Fin.val h; simpa using this)
    have hrefl_N : coordReflSphere k (northPole k) = northPole k := by
      apply Subtype.ext; ext i
      by_cases hi : i = 0
      · subst hi
        simp [coordReflSphere, coordReflEuc, northPole, Ne.symm hlast_ne0]
      · simp [coordReflSphere, coordReflEuc, hi]
    change (householderSphere k _ (coordReflSphere k (northPole k))) = p
    rw [hrefl_N]
    set u : EucN (k + 1) := (northPole k).1 - p.1
    have hu : u ≠ 0 := sub_ne_zero.mpr fun h => hp (Subtype.ext h.symm)
    have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hscale : ∀ y : EucN (k + 1), householderEuc (‖u‖⁻¹ • u) y = householderEuc u y := fun y => by
      ext i
      simp only [householderEuc, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mul_pow]
      have h1 : ∑ j : Fin (k + 1), y j * (‖u‖⁻¹ * u j) = ‖u‖⁻¹ * ∑ j : Fin (k + 1), y j * u j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ j : Fin (k + 1), (‖u‖⁻¹) ^ 2 * u j ^ 2 = (‖u‖⁻¹) ^ 2 * ∑ j : Fin (k + 1), u j ^ 2 := by
        rw [Finset.mul_sum]
      rw [h1, h2]
      have husq : ∑ j : Fin (k + 1), u j ^ 2 ≠ 0 := by
        have h3 : ‖u‖ ^ 2 = ∑ j : Fin (k + 1), u j ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        rw [← h3]; exact ne_of_gt (sq_pos_of_pos hnu)
      field_simp [ne_of_gt hnu, husq]
    apply Subtype.ext
    change householderEuc (‖u‖⁻¹ • u) (northPole k).1 = p.1
    rw [hscale]
    have hNsq : ∑ i : Fin (k + 1), (northPole k).1 i ^ 2 = 1 := by
      have hn : ‖(northPole k).1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using (northPole k).2
      have h1 := EuclideanSpace.norm_sq_eq (northPole k).1
      rw [hn, one_pow] at h1; simpa [Real.norm_eq_abs, sq_abs] using h1.symm
    have hpsq : ∑ i : Fin (k + 1), p.1 i ^ 2 = 1 := by
      have hn : ‖p.1‖ = 1 := by simpa only [stdSphere, Metric.mem_sphere, dist_zero_right] using p.2
      have h1 := EuclideanSpace.norm_sq_eq p.1
      rw [hn, one_pow] at h1; simpa [Real.norm_eq_abs, sq_abs] using h1.symm
    have husq : ∑ i : Fin (k + 1), u i ^ 2 = 2 * (∑ i : Fin (k + 1), (northPole k).1 i * u i) := by
      have h1 : ∀ i : Fin (k + 1), u i ^ 2 = (northPole k).1 i ^ 2 - 2 * ((northPole k).1 i * p.1 i) + p.1 i ^ 2 :=
        fun i => by simp [u]; ring
      have h2 : ∀ i : Fin (k + 1), (northPole k).1 i * u i = (northPole k).1 i ^ 2 - (northPole k).1 i * p.1 i :=
        fun i => by simp [u]; ring
      simp_rw [h1, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    have hu_ne0 : ∑ i : Fin (k + 1), u i ^ 2 ≠ 0 := by
      have h3 : ‖u‖ ^ 2 = ∑ i : Fin (k + 1), u i ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [← h3]; exact ne_of_gt (sq_pos_of_pos hnu)
    have hcoeff : (2 * ∑ i : Fin (k + 1), (northPole k).1 i * u i) / ∑ i : Fin (k + 1), u i ^ 2 = 1 := by
      rw [← husq, div_self hu_ne0]
    simp only [householderEuc, hcoeff, one_smul, u, sub_sub_cancel]

theorem sphereDegree_stdSphereRot (k : ℕ) (hk : k ≠ 0) (p : stdSphere k) :
    sphereDegree k hk ⟨stdSphereRot k hk p, (stdSphereRot k hk p).continuous⟩ = 1 := by
  unfold stdSphereRot
  by_cases hp : p = northPole k
  · simp only [hp, ↓reduceDIte]
    exact sphereDegree_id k hk
  · simp only [hp, ↓reduceDIte]
    set u : EucN (k + 1) := (northPole k).1 - p.1
    have hu : u ≠ 0 := sub_ne_zero.mpr fun h => hp (Subtype.ext h.symm)
    let v : stdSphere k := ⟨‖u‖⁻¹ • u, by
      simp only [stdSphere, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)⟩
    have hcomp : sphereDegree k hk
        ((⟨householderSphere k v, (householderSphere k v).continuous⟩ : C(stdSphere k, stdSphere k)).comp
          (coordReflSphere k)) = 1 := by
      rw [sphereDegree_comp, sphereDegree_householderSphere k hk v, sphereDegree_coordRefl_eq_neg_one k hk]
      norm_num
    exact hcomp

/-- Local stereographic chart expression of `f : S^k → S^k` at `x` (mapped to `p`):
`(stereoFwd ∘ (stdSphereRot p)⁻¹ ∘ f ∘ (stdSphereRot x) ∘ stereoInv) : EucN k → EucN k`
(extended by `0` at the antipodal point `southPole k`). -/
def stereoLocalExpr (k : ℕ) (hk : k ≠ 0) (f : C(stdSphere k, stdSphere k))
    (x p : stdSphere k) (y : EucN k) : EucN k :=
  let z : stdSphere k := (stdSphereRot k hk p).symm (f (stdSphereRot k hk x (stereoInv k y)))
  if hz : z ≠ southPole k then stereoFwd k ⟨z, hz⟩ else 0

/-- **LOCAL REGULAR-VALUE LINEARIZATION THEOREM**:
At any isolated preimage `x ∈ U` of `p` (`f⁻¹({p}) ∩ U = {x}`), if `stereoLocalExpr k hk f x p`
has invertible Fréchet derivative `L : EucN k ≃ₗ[ℝ] EucN k` at `0`, then
**`localSphereDegree k hk f U hU x hxU p hpre = if 0 < LinearMap.det L.toLinearMap then 1 else -1`**! -/
theorem localSphereDegree_eq_sign_det_of_hasFDerivAt (k : ℕ) (hk : k ≠ 0)
    (f : C(stdSphere k, stdSphere k))
    (U : Set (stdSphere k)) (hU : IsOpen U) (x : stdSphere k) (hxU : x ∈ U) (p : stdSphere k)
    (hfx : f x = p)
    (hpre : ∀ y ∈ U, f y = p → y = x)
    (L : EucN k ≃ₗ[ℝ] EucN k)
    (hderiv : HasFDerivAt (stereoLocalExpr k hk f x p) (L.toLinearMap.toContinuousLinearMap) 0) :
    localSphereDegree k hk f U hU x hxU p hpre =
      if 0 < LinearMap.det L.toLinearMap then 1 else -1 := by
  let e₁ := stdSphereRot k hk x
  let e₂ := stdSphereRot k hk p
  let f' : C(stdSphere k, stdSphere k) :=
    (⟨e₂.symm, e₂.symm.continuous⟩ : C(stdSphere k, stdSphere k)).comp
      (f.comp ⟨e₁, e₁.continuous⟩)
  let U' : Set (stdSphere k) := e₁ ⁻¹' U
  have hU' : IsOpen U' := hU.preimage e₁.continuous
  have hx0U' : northPole k ∈ U' := by
    change e₁ (northPole k) ∈ U
    rw [stdSphereRot_northPole]; exact hxU
  have hpre' : ∀ y ∈ U', f' y = northPole k → y = northPole k := fun y hy hfy => by
    have h1 : f (e₁ y) = e₂ (northPole k) := by
      have := congrArg e₂ hfy; simpa [f'] using this
    rw [stdSphereRot_northPole] at h1
    have h2 : e₁ y = e₁ (northPole k) := by rw [stdSphereRot_northPole]; exact hpre (e₁ y) hy h1
    exact e₁.injective h2
  -- Step 1: Conjugate to `(northPole k, northPole k)`!
  have hconj : localSphereDegree k hk f' U' hU' (northPole k) hx0U' (northPole k) hpre' =
      localSphereDegree k hk f U hU x hxU p hpre := by
    have h := localSphereDegree_conj_homeo k hk f e₁ e₂
      (sphereDegree_stdSphereRot k hk x) (sphereDegree_stdSphereRot k hk p)
      U hU (northPole k) (northPole k) (by rw [stdSphereRot_northPole]; exact hxU)
      (fun y hy hfy => by
        rw [stdSphereRot_northPole] at hfy ⊢
        exact hpre y hy hfy)
    convert h using 2
    · exact (stdSphereRot_northPole k hk x).symm
    · exact (stdSphereRot_northPole k hk p).symm
  rw [← hconj]
  -- Step 2: Apply `exists_local_linearization_homotopy` to `g := stereoLocalExpr k hk f x p`!
  let g : EucN k → EucN k := stereoLocalExpr k hk f x p
  have hg0 : g 0 = 0 := by
    dsimp only [g, stereoLocalExpr]
    have hz : (stdSphereRot k hk p).symm (f (stdSphereRot k hk x (stereoInv k 0))) = northPole k := by
      rw [stereoInv_zero, stdSphereRot_northPole, hfx]
      apply (stdSphereRot k hk p).injective
      rw [Homeomorph.apply_symm_apply, stdSphereRot_northPole]
    simp [hz, northPole_ne_southPole, stereoFwd_northPole]
  obtain ⟨δ₁, hδ₁_pos, hlin_ne⟩ := exists_local_linearization_homotopy g hg0 L hderiv
  -- Step 3: Pick `δ₂ > 0` so `stereoInv '' ball 0 δ₂ ⊆ U' ∩ {southPole}ᶜ` and `f'(stereoInv '' ball 0 δ₂) ⊆ {southPole}ᶜ`!
  have hopen_good : IsOpen {y : EucN k | stereoInv k y ∈ U' ∧ f' (stereoInv k y) ≠ southPole k} :=
    (hU'.preimage (continuous_stereoInv k)).inter
      (isClosed_singleton.isOpen_compl.preimage (f'.continuous.comp (continuous_stereoInv k)))
  have h0_good : stereoInv k 0 ∈ U' ∧ f' (stereoInv k 0) ≠ southPole k := by
    refine ⟨by rw [stereoInv_zero]; exact hx0U', ?_⟩
    have hfN : f' (northPole k) = northPole k := by
      dsimp only [f', e₁, e₂]
      change (stdSphereRot k hk p).symm (f (stdSphereRot k hk x (northPole k))) = northPole k
      rw [stdSphereRot_northPole, hfx]
      apply (stdSphereRot k hk p).injective
      rw [Homeomorph.apply_symm_apply, stdSphereRot_northPole]
    rw [stereoInv_zero, hfN]; exact northPole_ne_southPole k
  obtain ⟨δ₂, hδ₂_pos, hball_good⟩ := Metric.isOpen_iff.mp hopen_good 0 h0_good
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  -- Open neighborhood `V := stereoInv '' Metric.ball (0 : EucN k) δ` of `northPole k`!
  let V : Set (stdSphere k) := {z : stdSphere k | ∃ hz : z ≠ southPole k, ‖stereoFwd k ⟨z, hz⟩‖ < δ}
  have hV_open : IsOpen V := by
    have hS_open : IsOpen ({z : stdSphere k | z ≠ southPole k}) := isClosed_singleton.isOpen_compl
    have hV_eq : V = Subtype.val '' ((stereoFwd k) ⁻¹' Metric.ball (0 : EucN k) δ) := by
      ext z
      constructor
      · rintro ⟨hz, hlt⟩
        exact ⟨⟨z, hz⟩, by simpa [Metric.mem_ball, dist_zero_right] using hlt, rfl⟩
      · rintro ⟨⟨z, hz⟩, hlt, rfl⟩
        exact ⟨hz, by simpa [Metric.mem_ball, dist_zero_right] using hlt⟩
    rw [hV_eq]
    exact hS_open.isOpenMap_subtype_val _ (Metric.isOpen_ball.preimage (continuous_stereoFwd k))
  have hx0V : northPole k ∈ V := ⟨northPole_ne_southPole k, by rw [stereoFwd_northPole, norm_zero]; exact hδ_pos⟩
  have hVU' : V ⊆ U' := fun z ⟨hz, hlt⟩ => by
    have hlt2 : stereoFwd k ⟨z, hz⟩ ∈ Metric.ball (0 : EucN k) δ₂ := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hlt (min_le_right _ _)
    have hgood : stereoInv k (stereoFwd k ⟨z, hz⟩) ∈ U' ∧ f' (stereoInv k (stereoFwd k ⟨z, hz⟩)) ≠ southPole k :=
      hball_good hlt2
    rw [stereoInv_stereoFwd] at hgood
    exact hgood.1
  -- Step 4: Shrink `U' → V`, homotope `f'|_V` to `(stereoLift k L)|_V`, and evaluate via `sphereDegree_stereoLift_eq_sign_det`!
  rw [localSphereDegree_of_subset k hk f' hU' hV_open hVU' (northPole k) hx0V (northPole k) hpre']
  have hH_val_good : ∀ y : (Set.univ \ Vᶜ : Set (stdSphere k)),
      ∃ hy : y.1 ≠ southPole k, ‖stereoFwd k ⟨y.1, hy⟩‖ < δ ∧ f' y.1 ≠ southPole k := fun y => by
    have hyV : y.1 ∈ V := by simpa using y.2.2
    obtain ⟨hy, hlt⟩ := hyV
    have hlt2 : stereoFwd k ⟨y.1, hy⟩ ∈ Metric.ball (0 : EucN k) δ₂ := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hlt (min_le_right _ _)
    have hgood : stereoInv k (stereoFwd k ⟨y.1, hy⟩) ∈ U' ∧ f' (stereoInv k (stereoFwd k ⟨y.1, hy⟩)) ≠ southPole k :=
      hball_good hlt2
    rw [stereoInv_stereoFwd] at hgood
    exact ⟨hy, hlt, hgood.2⟩
  let toEuc : C((Set.univ \ Vᶜ : Set (stdSphere k)), EucN k) :=
    ⟨fun y => stereoFwd k ⟨y.1, (hH_val_good y).1⟩, by
      exact (continuous_stereoFwd k).comp
        (Continuous.subtype_mk continuous_subtype_val fun y => (hH_val_good y).1)⟩
  let f'ToEuc : C((Set.univ \ Vᶜ : Set (stdSphere k)), EucN k) :=
    ⟨fun y => stereoFwd k ⟨f' y.1, (hH_val_good y).2.2⟩, by
      exact (continuous_stereoFwd k).comp
        (Continuous.subtype_mk (f'.continuous.comp continuous_subtype_val) fun y => (hH_val_good y).2.2)⟩
  let H : C(unitInterval × (Set.univ \ Vᶜ : Set (stdSphere k)), stdSphere k) :=
    ⟨fun ty => stereoInv k ((1 - (ty.1 : ℝ)) • f'ToEuc ty.2 + (ty.1 : ℝ) • L (toEuc ty.2)), by
      refine (continuous_stereoInv k).comp ?_
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (f'ToEuc.continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul
          ((L.toLinearMap.continuous_of_finiteDimensional.comp toEuc.continuous).comp continuous_snd))⟩
  have hH0 : ∀ y : (Set.univ \ Vᶜ : Set (stdSphere k)), H (0, y) = f' y.1 := fun y => by
    change stereoInv k ((1 - (0 : ℝ)) • stereoFwd k ⟨f' y.1, (hH_val_good y).2.2⟩ + (0 : ℝ) • _) = f' y.1
    simp only [sub_zero, one_smul, zero_smul, add_zero]
    exact stereoInv_stereoFwd k ⟨f' y.1, (hH_val_good y).2.2⟩
  have hH1 : ∀ y : (Set.univ \ Vᶜ : Set (stdSphere k)), H (1, y) = stereoLift k L y.1 := fun y => by
    have hy := (hH_val_good y).1
    change stereoInv k ((1 - (1 : ℝ)) • _ + (1 : ℝ) • L (stereoFwd k ⟨y.1, hy⟩)) =
      if h : y.1 ≠ southPole k then stereoInv k (L (stereoFwd k ⟨y.1, h⟩)) else southPole k
    rw [dite_eq_left hy]
    simp only [sub_self, zero_smul, one_smul, zero_add]
  have hH_ne : ∀ (t : unitInterval) (y : (Set.univ \ Vᶜ : Set (stdSphere k))),
      y.1 ≠ northPole k → H (t, y) ≠ northPole k := fun t y hyN hEq => by
    have hyS := (hH_val_good y).1
    have hlt1 : ‖toEuc y‖ < δ₁ := lt_of_lt_of_le (hH_val_good y).2.1 (min_le_left _ _)
    have htoEuc_ne : toEuc y ≠ 0 := fun h0 => hyN (by
      have := congrArg (stereoInv k) h0
      rw [stereoInv_zero] at this
      exact (stereoInv_stereoFwd k ⟨y.1, hyS⟩).symm.trans this)
    have hf'_eq_g : f'ToEuc y = g (toEuc y) := by
      have hz_eq : (stdSphereRot k hk p).symm (f (stdSphereRot k hk x (stereoInv k (stereoFwd k ⟨y.1, hyS⟩)))) =
          f' y.1 := by
        rw [stereoInv_stereoFwd]; rfl
      change stereoFwd k ⟨f' y.1, (hH_val_good y).2.2⟩ =
        if hz : (stdSphereRot k hk p).symm (f (stdSphereRot k hk x (stereoInv k (stereoFwd k ⟨y.1, hyS⟩)))) ≠ southPole k
        then stereoFwd k ⟨_, hz⟩ else 0
      split_ifs with hz
      · congr 1; exact Subtype.ext hz_eq.symm
      · exact False.elim (hz (hz_eq.symm ▸ (hH_val_good y).2.2))
    have h0 : (1 - (t : ℝ)) • g (toEuc y) + (t : ℝ) • L (toEuc y) = 0 := by
      rw [← hf'_eq_g]
      have hfwd := congrArg (fun z : {z : stdSphere k // z ≠ southPole k} => stereoFwd k z)
        (show (⟨H (t, y), stereoInv_ne_southPole k _⟩ : {z : stdSphere k // z ≠ southPole k}) =
            ⟨northPole k, northPole_ne_southPole k⟩ from Subtype.ext hEq)
      rw [stereoFwd_northPole] at hfwd
      simpa [H, stereoFwd_stereoInv] using hfwd
    exact hlin_ne t (toEuc y) hlt1 htoEuc_ne h0
  have hpreL : ∀ y ∈ V, stereoLift k L y = northPole k → y = northPole k := fun y hy hLy => by
    obtain ⟨hyS, _⟩ := hy
    change (if h : y ≠ southPole k then stereoInv k (L (stereoFwd k ⟨y, h⟩)) else southPole k) = northPole k at hLy
    rw [dite_eq_left hyS] at hLy
    have h0 : L (stereoFwd k ⟨y, hyS⟩) = 0 := by
      have hfwd := congrArg (fun z : {z : stdSphere k // z ≠ southPole k} => stereoFwd k z)
        (show (⟨stereoInv k (L (stereoFwd k ⟨y, hyS⟩)), stereoInv_ne_southPole k _⟩ :
            {z : stdSphere k // z ≠ southPole k}) = ⟨northPole k, northPole_ne_southPole k⟩ from Subtype.ext hLy)
      simpa [stereoFwd_stereoInv, stereoFwd_northPole] using hfwd
    have hfw0 : stereoFwd k ⟨y, hyS⟩ = 0 := L.injective (h0.trans (map_zero L).symm)
    have := congrArg (stereoInv k) hfw0
    rw [stereoInv_stereoFwd, stereoInv_zero] at this
    exact this
  rw [localSphereDegree_eq_of_localHomotopy k hk V hV_open (northPole k) hx0V (northPole k)
    (fun y hy => hpre' y (hVU' hy)) hpreL H hH0 hH1 hH_ne]
  -- Evaluate `localSphereDegree (stereoLift k L)` via singleton preimage `= sphereDegree (stereoLift k L)`!
  have hpreL_glob : (stereoLift k L) ⁻¹' {northPole k} = {northPole k} := by
    ext y
    constructor
    · intro hLy
      change (if h : y ≠ southPole k then stereoInv k (L (stereoFwd k ⟨y, h⟩)) else southPole k) = northPole k at hLy
      by_cases hyS : y ≠ southPole k
      · rw [dite_eq_left hyS] at hLy
        have h0 : L (stereoFwd k ⟨y, hyS⟩) = 0 := by
          have hfwd := congrArg (fun z : {z : stdSphere k // z ≠ southPole k} => stereoFwd k z)
            (show (⟨stereoInv k (L (stereoFwd k ⟨y, hyS⟩)), stereoInv_ne_southPole k _⟩ :
                {z : stdSphere k // z ≠ southPole k}) = ⟨northPole k, northPole_ne_southPole k⟩ from Subtype.ext hLy)
          simpa [stereoFwd_stereoInv, stereoFwd_northPole] using hfwd
        have hfw0 : stereoFwd k ⟨y, hyS⟩ = 0 := L.injective (h0.trans (map_zero L).symm)
        have := congrArg (stereoInv k) hfw0
        rw [stereoInv_stereoFwd, stereoInv_zero] at this
        exact this
      · rw [dite_eq_right hyS] at hLy
        exact absurd hLy.symm (northPole_ne_southPole k)
    · intro hy; rw [Set.mem_singleton_iff] at hy; subst hy
      change (if h : northPole k ≠ southPole k then stereoInv k (L (stereoFwd k ⟨northPole k, h⟩)) else southPole k) =
        northPole k
      rw [dite_eq_left (northPole_ne_southPole k), stereoFwd_northPole, map_zero, stereoInv_zero]
  rw [localSphereDegree_eq_sphereDegree_of_unique_preimage k hk (stereoLift k L) (northPole k) (northPole k)
    hpreL_glob V hV_open hx0V, sphereDegree_stereoLift_eq_sign_det k hk L]

/-- **MASTER THEOREM (MILNOR REGULAR-VALUE BROUWER DEGREE FORMULA FOR ALL `k ≥ 1`)**:
For EVERY `k ≥ 1`, EVERY continuous map `f : S^k → S^k`, and EVERY regular value `p : S^k` with
finite preimage `f ⁻¹' {p} = Set.range x` (`x : ι → S^k`, injective) where the canonical
stereographic local expression `stereoLocalExpr k hk f (x i) p` at each `x i` has invertible
Fréchet derivative `L i : EucN k ≃ₗ[ℝ] EucN k` at `0`:
**`sphereDegree k hk f = ∑ i : ι, if 0 < LinearMap.det (L i).toLinearMap then (1 : ℤ) else -1`**!! -/
theorem sphereDegree_eq_sum_sign_fderiv (k : ℕ) (hk : k ≠ 0)
    (f : C(stdSphere k, stdSphere k)) (p : stdSphere k)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : ι → stdSphere k) (hx_inj : Function.Injective x)
    (hf_pre : f ⁻¹' {p} = Set.range x)
    (L : ι → EucN k ≃ₗ[ℝ] EucN k)
    (hderiv : ∀ i : ι, HasFDerivAt (stereoLocalExpr k hk f (x i) p)
      ((L i).toLinearMap.toContinuousLinearMap) 0) :
    sphereDegree k hk f =
      ∑ i : ι, if 0 < LinearMap.det (L i).toLinearMap then (1 : ℤ) else -1 := by
  -- Construct pairwise-disjoint metric balls around `{x i}` automatically!
  have hsep : ∃ r > 0, ∀ i j : ι, i ≠ j → r ≤ dist (x i) (x j) / 2 := by
    let S : Finset (ι × ι) := Finset.univ.filter fun pq => pq.1 ≠ pq.2
    by_cases hS : S.Nonempty
    · obtain ⟨⟨i₀, j₀⟩, hmem, hmin⟩ := Finset.exists_min_image S (fun pq => dist (x pq.1) (x pq.2) / 2) hS
      have hne0 : i₀ ≠ j₀ := (Finset.mem_filter.mp hmem).2
      have hpos : 0 < dist (x i₀) (x j₀) / 2 :=
        half_pos (dist_pos.mpr fun h => hne0 (hx_inj h))
      exact ⟨dist (x i₀) (x j₀) / 2, hpos, fun i j hij =>
        hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)⟩
    · refine ⟨1, zero_lt_one, fun i j hij => ?_⟩
      exact False.elim (hS ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩)
  obtain ⟨r, hr_pos, hr_sep⟩ := hsep
  let U : ι → Set (stdSphere k) := fun i => Metric.ball (x i) r
  have hopen : ∀ i, IsOpen (U i) := fun _ => Metric.isOpen_ball
  have hxU : ∀ i, x i ∈ U i := fun i => Metric.mem_ball_self hr_pos
  have hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j) := fun i j hij => by
    rw [Set.disjoint_left]
    intro y hyi hyj
    have h1 : dist (x i) (x j) ≤ dist (x i) y + dist y (x j) := dist_triangle _ _ _
    have h2 : dist y (x i) < r := Metric.mem_ball.mp hyi
    have h3 : dist y (x j) < r := Metric.mem_ball.mp hyj
    rw [dist_comm] at h2
    linarith [hr_sep i j hij]
  rw [sphereDegree_eq_sum_localDegrees k hk f p x U hopen hxU hdisj hf_pre]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfx : f (x i) = p := by
    have : x i ∈ f ⁻¹' {p} := by rw [hf_pre]; exact ⟨i, rfl⟩
    exact this
  exact localSphereDegree_eq_sign_det_of_hasFDerivAt k hk f (U i) (hopen i) (x i) (hxU i) p hfx _ (L i) (hderiv i)

end SmoothRegularValueDegree

end Poincare4DModern.DiffTop
