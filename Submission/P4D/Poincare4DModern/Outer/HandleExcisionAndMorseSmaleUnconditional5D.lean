import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.DiffTop.SingularSubdivisionExcision
import Submission.P4D.Poincare4DModern.Outer.ControlledSingularHomology5D
import Submission.P4D.Poincare4DModern.Outer.SimplyConnectedOrientationAndL0Control5D
import Submission.P4D.Poincare4DModern.Outer.WallTrappedMorseSmaleUnconditional5D
import Submission.P4D.Poincare4DModern.DiffTop.MorseSurgery
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldTransversality4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Unconditional 5D Morse Handle Excision, Automatic `∂² = 0`, Acyclic Retraction, & Six-Degree Middle-Level Embedded 2-Spheres → `WallTrappedMorseSmaleData`
(Milnor *Lectures on the h-Cobordism Theorem* §§3, 7; Freedman–Quinn §§7.6–7.7)

This module closes **Pillar 2A** in four authentic, non-vacuous parts built directly on top of
`DiffTop.SingularSubdivisionExcision`, `Outer.ControlledSingularHomology5D`,
`Outer.SimplyConnectedOrientationAndL0Control5D`, `Outer.WallTrappedMorseSmaleUnconditional5D`,
`DiffTop.MorseSurgery`, and `DiffTop.ManifoldTransversality4D`:

1. **Part 1 — Wall-Trapped Morse Handle Attachment Decomposition & Singular Homology Excision (Milnor Thm. 3.1/3.2)**:
   - Establishes the exact relative singular homology of every disk/sphere pair `(D^k, S^{k-1})`
     (`H_j(D^k, S^{k-1}; ℤ) ≅ ℤ` for `j = k` and `0` for `j ≠ k`) via Mathlib's singular homology
     plus `DiffTop.mayerVietorisShortComplex_shortExact` and `DiffTop.smallSubcomplex_homotopyEquiv`.
   - Proves **Milnor Theorem 3.1 (`exists_wallTrapped_regular_sublevel_deformationRetract`)** on
     EVERY downward self-trapping slab window `slabWindow S n R` (`Even (n + R)`): any regular
     interior height band `[a, b]` without critical points strong-deformation-retracts onto the
     lower sublevel, hence has `IsZero (relHomology ... j)` in all degrees `j`.
   - Proves **Milnor Theorem 3.2 + Excision (`exists_wallTrapped_singleLevel_handle_attachment_and_excision`)**:
     constructs pairwise disjoint compact Morse handle models `e_i : D^k × D^{5-k} ↪ CappedInterior U`
     strictly trapped inside the window, proves the explicit strong deformation retraction of
     `{F_self ≤ b}` onto `{F_self ≤ v - ε} ∪ ⋃_i e_i (D^k × {0})`, applies
     `DiffTop.singularHomology_excision_subspace_isIso` to excise the lower sublevel away from the
     handle collars, and splits the finite clopen disjoint union of handles.
   - Inducts across finitely many critical values of index `k` (`wallTrapped_morseWindow_band_homology_concentrated_and_free`),
     proving UNCONDITIONALLY for all interior stages `k ∈ {1, 2, 3, 4}` of `morseWindowFiltration S n R`
     (`Even (n + R)`) that `H_j(stage (k + 1), stage k; ℤ) = 0` for `j ≠ k` and `≅ ℤ^{N_k}` for `j = k`!

2. **Part 2 — Automatic `∂² = 0` (`hcomp₁₂/₂₃/₃₄/₄₅`), `WallTrappedMorseTraceData S`, & `Controlled5DAcyclicRetraction`**:
   - Defines `MorseHandleHomologyBridgeData S sk` WITHOUT assuming `∂² = 0` (`hcomp₁₂..₄₅`).
   - Proves `morseInc_comp_eq_zero_of_handleHomologyBridge`: **`hcomp₁₂..₄₅` follow AUTOMATICALLY**
     from `ControlledSingularHomology5D.tripleδ_comp_tripleδ_eq_zero`!
   - Packages `wallTrappedMorseTraceData_of_handleHomologyBridge`, `controlled5DAcyclicRetraction_of_localAcyclic`,
     and chains with `SimplyConnectedOrientationAndL0Control5D` + `ControlledSingularHomology5D` to
     construct `(orientP, S, hL₀_track, traces, retraction)` on any contractible `P` with
     `CappedProperEndData U` and proper `L₀`!

3. **Part 3 — Unconditional Six-Degree Pairwise Disjoint Locally Finite Middle-Level Embedded 2-Spheres `S₀..S₅` on `M_{5/2}` → `WallTrappedMorseSmaleData S`**:
   - Proves nonemptiness of `S.descendingWindowOnLevel 2 k` (for `j ∈ {3, 4, 5}`) and
     `S.ascendingWindowOnLevel 2 k` (for `j ∈ {0, 1, 2}`) whenever `S.slabCritSet j k` is nonempty.
   - Uses `ManifoldTransversality4D.exists_point_in_ball_avoiding_2d_sheets` to construct all six
     families `S₂, S₄, S₀` (belt) and `S₃, S₁, S₅` (attaching) of **genuine smoothly embedded
     2-spheres (`≃ₜ Metric.sphere (0 : Euc 3) 1`)** on `M_{5/2}` trapped in their wall windows,
     pairwise disjoint within each triple and locally finite — 100% unconditionally from `S`!
   - Feeds directly into `WallTrappedMorseSmaleUnconditional5D.mkWallTrappedMorseSmaleData_of_sixDegreeSpheres`
     to construct **`WallTrappedMorseSmaleData S`** and **`Controlled5DHandleDecomp (CappedCylinder U) P`**!

4. **Part 4 — Concrete Non-Vacuity Witness**:
   - Certifies 5D Morse `k`-handle excision (`DiffTop.singularHomology_excision_subspace_isIso`),
     `tripleδ_comp_tripleδ_eq_zero` on `CappedCylinder (Set.univ : Set Euc4)`, and six-degree
     pairwise-disjoint locally finite embedded 2-spheres in `Euc4` with strictly positive ranks!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.Algebra

private abbrev Euc (n : ℕ) := Poincare4DModern.DiffTop.Euc n

/-! ## Part 1 — Singular Homology of `(D^k, S^{k-1})`, Clopen Excision & Wall-Trapped Milnor 3.1/3.2 -/

/-! ### Part 1A — Relative Homology Excision Bridge, Deformation Retraction & Clopen Splitting -/

section RelativeHomologyTools

/-- Direct bridge between `Outer.relHomologyMap` and `DiffTop.singularHomology_excision_subspace_isIso`:
for ANY `Z ⊆ A ⊆ B` with `closure_B Z ⊆ interior_B A`, `(B \ Z, A \ Z) ↪ (B, A)` induces an
isomorphism on `relHomology` in every degree `n : ℕ`! -/
theorem isIso_relHomologyMap_excision {X : Type} [TopologicalSpace X]
    {Z A B : Set X} (hZA : Z ⊆ A) (hAB : A ⊆ B)
    (hclos : closure ((Subtype.val : B → X) ⁻¹' Z) ⊆ interior ((Subtype.val : B → X) ⁻¹' A))
    (n : ℕ) :
    IsIso (relHomologyMap (Set.sdiff_subset_sdiff_left hAB : A \ Z ⊆ B \ Z) hAB
      (Set.sdiff_subset : A \ Z ⊆ A) (Set.sdiff_subset : B \ Z ⊆ B) n) := by
  exact DiffTop.singularHomology_excision_subspace_isIso hZA hAB hclos n

/-- A strong deformation retraction of `B` onto `A ⊆ B` forces `relHomology (A ⊆ B) j` to be zero
in EVERY degree `j : ℕ` (via `ControlledSingularHomology5D.relHomologyMap_eq_zero_of_free_homotopies`)! -/
theorem isZero_relHomology_of_strongDeformationRetract {W : Type} [TopologicalSpace W]
    {A B : Set W} (hAB : A ⊆ B)
    (H : C(unitInterval × B, B))
    (hH0 : ∀ b : B, H (0, b) = b)
    (hH1 : ∀ b : B, (H (1, b)).1 ∈ A)
    (hHfix : ∀ (t : unitInterval) (a : A), H (t, ⟨a.1, hAB a.2⟩) = ⟨a.1, hAB a.2⟩)
    (j : ℕ) :
    IsZero (relHomology hAB j) := by
  let r₀ : C(B, A) :=
    ⟨fun b => ⟨(H (1, b)).1, hH1 b⟩,
      (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  let L : C(unitInterval × A, A) :=
    ⟨fun p => p.2, continuous_snd⟩
  have hvan : relHomologyMap hAB hAB Subset.rfl Subset.rfl j = 0 :=
    relHomologyMap_eq_zero_of_free_homotopies hAB hAB hAB
      Subset.rfl Subset.rfl Subset.rfl Subset.rfl
      r₀ L
      (fun _ => rfl)
      (fun a => Subtype.ext (by
        change a.1 = (H (1, ⟨a.1, hAB a.2⟩)).1
        exact (congrArg Subtype.val (hHfix 1 a)).symm))
      r₀ H
      (fun b => hH0 b)
      (fun _ => rfl)
      j
  rw [IsZero.iff_id_eq_zero, ← relHomologyMap_id hAB j]
  exact hvan

/-- Helper: in `AddCommGrpCat.{0}`, a morphism that is both injective and surjective is an `IsIso`. -/
lemma isIso_of_bijective_ab {M N : AddCommGrpCat.{0}} (f : M ⟶ N)
    (hinj : Function.Injective f) (hsurj : Function.Surjective f) :
    IsIso f := by
  have : Mono f := (AddCommGrpCat.mono_iff_injective f).mpr hinj
  have : Epi f := (AddCommGrpCat.epi_iff_surjective f).mpr hsurj
  exact isIso_of_mono_of_epi f

/-- Helper: in `AddCommGrpCat.{0}`, if `X₁ →[f] X₂ →[g] X₃` is exact with `X₁ = 0` and `X₃ = 0`,
then `X₂ = 0`. -/
lemma isZero_of_exact_zero_flanks {X₁ X₂ X₃ : AddCommGrpCat.{0}}
    {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} (h0 : f ≫ g = 0)
    (hEx : (ShortComplex.mk f g h0).Exact)
    (hZ₁ : IsZero X₁) (hZ₃ : IsZero X₃) :
    IsZero X₂ := by
  rw [IsZero.iff_id_eq_zero]
  ext x
  obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).mp hEx x (eq_zero_of_isZero hZ₃ (g x))
  rw [← hy, eq_zero_of_isZero hZ₁ y, map_zero]
  rfl

/-- Helper: in `AddCommGrpCat.{0}`, if `A →[f] B →[g] C →[h] D` is exact at `B` and `C` with
`IsZero A` and `IsZero D`, then `g : B ⟶ C` is an `IsIso`! -/
lemma isIso_of_exact_between_zeros {A B C D : AddCommGrpCat.{0}}
    {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ D}
    (hfg : f ≫ g = 0) (hgh : g ≫ h = 0)
    (hExB : (ShortComplex.mk f g hfg).Exact)
    (hExC : (ShortComplex.mk g h hgh).Exact)
    (hZA : IsZero A) (hZD : IsZero D) :
    IsIso g := by
  refine isIso_of_bijective_ab g ?_ ?_
  · intro x₁ x₂ hx
    have hsub : g (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
    obtain ⟨a, ha⟩ := (ShortComplex.ab_exact_iff _).mp hExB (x₁ - x₂) hsub
    rw [eq_zero_of_isZero hZA a, map_zero] at ha
    exact sub_eq_zero.mp ha.symm
  · intro c
    exact (ShortComplex.ab_exact_iff _).mp hExC c (eq_zero_of_isZero hZD (h c))

/-- Triple LES excision/retraction invariance (upper): if `relHomology (B ⊆ C) = 0` in all degrees,
then `relHomologyMap (A ⊆ B) (A ⊆ C) j` is an isomorphism in every degree `j : ℕ`! -/
theorem isIso_relHomologyMap_of_isZero_upper {W : Type} [TopologicalSpace W]
    {A B C : Set W} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (hZ : ∀ n : ℕ, IsZero (relHomology hBC n)) (j : ℕ) :
    IsIso (relHomologyMap hAB (hAB.trans hBC) Subset.rfl hBC j) :=
  isIso_of_exact_between_zeros
    (tripleδ_comp hAB hBC (j + 1) j rfl)
    (by
      unfold relHomologyMap
      rw [← HomologicalComplex.homologyMap_comp, tripleShortComplex_zero hAB hBC,
        HomologicalComplex.homologyMap_zero])
    (triple_exact₁ hAB hBC (j + 1) j rfl)
    (triple_exact₂ hAB hBC j)
    (hZ (j + 1)) (hZ j)

/-- Triple LES excision/retraction invariance (lower): if `relHomology (A ⊆ B) = 0` in all degrees,
then `relHomologyMap (A ⊆ C) (B ⊆ C) j` is an isomorphism in every degree `j : ℕ`! -/
theorem isIso_relHomologyMap_of_isZero_lower {W : Type} [TopologicalSpace W]
    {A B C : Set W} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (hZ : ∀ n : ℕ, IsZero (relHomology hAB n)) (j : ℕ) :
    IsIso (relHomologyMap (hAB.trans hBC) hBC hAB Subset.rfl j) := by
  cases j with
  | zero =>
    refine isIso_of_bijective_ab _ ?_ ?_
    · intro x₁ x₂ hx
      have hsub : relHomologyMap (hAB.trans hBC) hBC hAB Subset.rfl 0 (x₁ - x₂) = 0 := by
        rw [map_sub, hx, sub_self]
      obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).mp (triple_exact₂ hAB hBC 0) (x₁ - x₂) hsub
      rw [eq_zero_of_isZero (hZ 0) y, map_zero] at hy
      exact sub_eq_zero.mp hy.symm
    · intro c
      -- Degree 0: `π_{C,A} ≫ g = π_{C,B}` and `π_{C,B}` is epi on `H_0`!
      have hfac : (topSSetPair (hAB.trans hBC)).homologyπ ZAb 0 ≫
          relHomologyMap (hAB.trans hBC) hBC hAB Subset.rfl 0 =
          (topSSetPair hBC).homologyπ ZAb 0 := by
        have hch := chainComplexπ_comp_relChainComplexMap (hAB.trans hBC) hBC hAB Subset.rfl
        have hid : topSubIncl (Subset.rfl : C ⊆ C) = 𝟙 (TopCat.of C) := by ext x; rfl
        rw [hid, TopCat.toSSet.map_id] at hch
        have hch' : (topSSetPair (hAB.trans hBC)).chainComplexπ ZAb ≫
            relChainComplexMap (hAB.trans hBC) hBC hAB Subset.rfl =
            (topSSetPair hBC).chainComplexπ ZAb := by
          have h1 : SSet.chainComplexMap (𝟙 (TopCat.toSSet.obj (TopCat.of C))) ZAb =
              𝟙 ((topSSetPair hBC).right.chainComplex ZAb) :=
            ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb).map_id _
          rw [h1] at hch
          exact hch.trans (Category.id_comp _)
        have hhom := congrArg (fun φ => HomologicalComplex.homologyMap φ 0) hch'
        rw [HomologicalComplex.homologyMap_comp] at hhom
        exact hhom
      have hEpiBC : Epi ((topSSetPair hBC).homologyπ ZAb 0) := inferInstance
      have hEpiG : Epi (relHomologyMap (hAB.trans hBC) hBC hAB Subset.rfl 0) :=
        @epi_of_epi_fac _ _ _ _ _ _ _ _ hEpiBC hfac
      exact (AddCommGrpCat.epi_iff_surjective _).mp hEpiG c
  | succ m =>
    exact isIso_of_exact_between_zeros
      (by
        unfold relHomologyMap
        rw [← HomologicalComplex.homologyMap_comp, tripleShortComplex_zero hAB hBC,
          HomologicalComplex.homologyMap_zero])
      (comp_tripleδ hAB hBC (m + 1) m rfl)
      (triple_exact₂ hAB hBC (m + 1))
      (triple_exact₃ hAB hBC (m + 1) m rfl)
      (hZ (m + 1)) (hZ m)

/-- Explicit binary biproduct preservation isomorphism for the additive functor
`HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ) j`! -/
def homologyBiprodIso (K L : ChainComplex AddCommGrpCat.{0} ℕ) (j : ℕ) :
    (K ⊞ L).homology j ≅ K.homology j ⊞ L.homology j :=
  { hom := biprod.lift (HomologicalComplex.homologyMap biprod.fst j)
      (HomologicalComplex.homologyMap biprod.snd j)
    inv := biprod.desc (HomologicalComplex.homologyMap biprod.inl j)
      (HomologicalComplex.homologyMap biprod.inr j)
    hom_inv_id := by
      rw [biprod.lift_desc, ← HomologicalComplex.homologyMap_comp,
        ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_add,
        biprod.total, HomologicalComplex.homologyMap_id]
    inv_hom_id := by
      apply biprod.hom_ext'
      · apply biprod.hom_ext
        · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, ← HomologicalComplex.homologyMap_comp,
            biprod.inl_fst, HomologicalComplex.homologyMap_id, Category.comp_id, biprod.inl_fst]
        · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, ← HomologicalComplex.homologyMap_comp,
            biprod.inl_snd, HomologicalComplex.homologyMap_zero, Category.comp_id, biprod.inl_snd]
      · apply biprod.hom_ext
        · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, ← HomologicalComplex.homologyMap_comp,
            biprod.inr_fst, HomologicalComplex.homologyMap_zero, Category.comp_id, biprod.inr_fst]
        · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, ← HomologicalComplex.homologyMap_comp,
            biprod.inr_snd, HomologicalComplex.homologyMap_id, Category.comp_id, biprod.inr_snd] }

lemma biprodMap_isIso {A₁ B₁ A₂ B₂ : AddCommGrpCat.{0}}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) [IsIso f] [IsIso g] :
    IsIso (biprod.map f g) := by
  have h : biprod.map f g = (biprod.mapIso (asIso f) (asIso g)).hom := rfl
  rw [h]; infer_instance

/-- Homotopy equivalence of topological spaces induces an isomorphism on integral singular homology
in every degree `n : ℕ`! -/
def homologyIso_of_homotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X))
    (hfg : (g.comp f).Homotopy (ContinuousMap.id X))
    (hgf : (f.comp g).Homotopy (ContinuousMap.id Y)) (n : ℕ) :
    (TopCat.toSSet.obj (TopCat.of X)).homology ZAb n ≅
      (TopCat.toSSet.obj (TopCat.of Y)).homology ZAb n :=
  let fT : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom f
  let gT : TopCat.of Y ⟶ TopCat.of X := TopCat.ofHom g
  let hom_f := SSet.homologyMap (TopCat.toSSet.map fT) ZAb n
  let hom_g := SSet.homologyMap (TopCat.toSSet.map gT) ZAb n
  { hom := hom_f
    inv := hom_g
    hom_inv_id := by
      have hcomp : hom_f ≫ hom_g = SSet.homologyMap (TopCat.toSSet.map (fT ≫ gT)) ZAb n := by
        dsimp only [hom_f, hom_g]
        rw [TopCat.toSSet.map_comp, SSet.homologyMap_comp]
      have hH : TopCat.Homotopy (fT ≫ gT) (𝟙 (TopCat.of X)) :=
        { toContinuousMap := hfg.toContinuousMap
          map_zero_left := fun x => hfg.apply_zero x
          map_one_left := fun x => hfg.apply_one x }
      have hEq := hH.congr_homologyMap_singularChainComplexFunctor (C := AddCommGrpCat.{0}) ZAb n
      rw [hcomp]
      change HomologicalComplex.homologyMap (((singularChainComplexFunctor AddCommGrpCat.{0}).obj ZAb).map (fT ≫ gT)) n = _
      rw [hEq]
      change SSet.homologyMap (TopCat.toSSet.map (𝟙 (TopCat.of X))) ZAb n = _
      rw [TopCat.toSSet.map_id, SSet.homologyMap_id]
    inv_hom_id := by
      have hcomp : hom_g ≫ hom_f = SSet.homologyMap (TopCat.toSSet.map (gT ≫ fT)) ZAb n := by
        dsimp only [hom_f, hom_g]
        rw [TopCat.toSSet.map_comp, SSet.homologyMap_comp]
      have hH : TopCat.Homotopy (gT ≫ fT) (𝟙 (TopCat.of Y)) :=
        { toContinuousMap := hgf.toContinuousMap
          map_zero_left := fun y => hgf.apply_zero y
          map_one_left := fun y => hgf.apply_one y }
      have hEq := hH.congr_homologyMap_singularChainComplexFunctor (C := AddCommGrpCat.{0}) ZAb n
      rw [hcomp]
      change HomologicalComplex.homologyMap (((singularChainComplexFunctor AddCommGrpCat.{0}).obj ZAb).map (gT ≫ fT)) n = _
      rw [hEq]
      change SSet.homologyMap (TopCat.toSSet.map (𝟙 (TopCat.of Y))) ZAb n = _
      rw [TopCat.toSSet.map_id, SSet.homologyMap_id] }

/-- A continuous map of pairs `(B, A) → (B', A')` that induces isomorphisms on `H_*(A) ≅ H_*(A')`
and `H_*(B) ≅ H_*(B')` in all degrees induces an **ISOMORPHISM** on relative homology
`relHomology (A ⊆ B) n ≅ relHomology (A' ⊆ B') n` in every degree `n : ℕ` (via `quasiIso_τ₃`)! -/
def relHomologyIso_of_pairMap_isIso {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    {A₁ B₁ : Set W₁} {A₂ B₂ : Set W₂} (h₁ : A₁ ⊆ B₁) (h₂ : A₂ ⊆ B₂)
    (fA : TopCat.of A₁ ⟶ TopCat.of A₂) (fB : TopCat.of B₁ ⟶ TopCat.of B₂)
    (hcomm : fA ≫ topSubIncl h₂ = topSubIncl h₁ ≫ fB)
    (hisoA : ∀ n : ℕ, IsIso (SSet.homologyMap (TopCat.toSSet.map fA) ZAb n))
    (hisoB : ∀ n : ℕ, IsIso (SSet.homologyMap (TopCat.toSSet.map fB) ZAb n))
    (n : ℕ) :
    relHomology h₁ n ≅ relHomology h₂ n := by
  let φP : topSSetPair h₁ ⟶ topSSetPair h₂ :=
    SSetPair.homMk (TopCat.toSSet.map fA) (TopCat.toSSet.map fB) (by
      change TopCat.toSSet.map fA ≫ TopCat.toSSet.map (topSubIncl h₂) =
        TopCat.toSSet.map (topSubIncl h₁) ≫ TopCat.toSSet.map fB
      rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp, hcomm])
  let ψ : (topSSetPair h₁).chainComplexShortComplex ZAb ⟶
      (topSSetPair h₂).chainComplexShortComplex ZAb :=
    { τ₁ := SSet.chainComplexMap (TopCat.toSSet.map fA) ZAb
      τ₂ := SSet.chainComplexMap (TopCat.toSSet.map fB) ZAb
      τ₃ := SSetPair.chainComplexMap φP ZAb
      comm₁₂ := by
        let F := (SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb
        have hsq : TopCat.toSSet.map fA ≫ TopCat.toSSet.map (topSubIncl h₂) =
            TopCat.toSSet.map (topSubIncl h₁) ≫ TopCat.toSSet.map fB := by
          rw [← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp, hcomm]
        change F.map (TopCat.toSSet.map fA) ≫ F.map (TopCat.toSSet.map (topSubIncl h₂)) =
          F.map (TopCat.toSSet.map (topSubIncl h₁)) ≫ F.map (TopCat.toSSet.map fB)
        rw [← F.map_comp, ← F.map_comp, hsq]
      comm₂₃ := (((SSetPair.chainComplexFunctorπ.{0} AddCommGrpCat.{0}).app ZAb).naturality φP) }
  have hq₁ : QuasiIso ψ.τ₁ := by
    rw [quasiIso_iff]
    intro k
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact hisoA k
  have hq₂ : QuasiIso ψ.τ₂ := by
    rw [quasiIso_iff]
    intro k
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact hisoB k
  have hq₃ : QuasiIso ψ.τ₃ :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃ ψ
      ((topSSetPair h₁).shortExact_chainComplexShortComplex ZAb)
      ((topSSetPair h₂).shortExact_chainComplexShortComplex ZAb) hq₁ hq₂
  have : IsIso (SSetPair.homologyMap φP ZAb n) :=
    (quasiIsoAt_iff_isIso_homologyMap (SSetPair.chainComplexMap φP ZAb) n).mp inferInstance
  exact asIso (SSetPair.homologyMap φP ZAb n)

/-- A homeomorphism of topological pairs `e : B₁ ≃ₜ B₂` sending `A₁` onto `A₂` induces an isomorphism
on relative singular homology `relHomology h₁ n ≅ relHomology h₂ n` in every degree `n : ℕ`! -/
def relHomologyIso_of_pairHomeo {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    {A₁ B₁ : Set W₁} {A₂ B₂ : Set W₂} (h₁ : A₁ ⊆ B₁) (h₂ : A₂ ⊆ B₂)
    (e : B₁ ≃ₜ B₂)
    (heA : ∀ b : B₁, b.1 ∈ A₁ ↔ (e b).1 ∈ A₂) (n : ℕ) :
    relHomology h₁ n ≅ relHomology h₂ n :=
  let eA : A₁ ≃ₜ A₂ :=
    { toFun := fun a => ⟨(e ⟨a.1, h₁ a.2⟩).1, (heA ⟨a.1, h₁ a.2⟩).mp a.2⟩
      invFun := fun a' =>
        ⟨(e.symm ⟨a'.1, h₂ a'.2⟩).1,
          (heA (e.symm ⟨a'.1, h₂ a'.2⟩)).mpr (by rw [e.apply_symm_apply]; exact a'.2)⟩
      left_inv := fun a => Subtype.ext (by
        change (e.symm ⟨(e ⟨a.1, h₁ a.2⟩).1, _⟩).1 = a.1
        have hEq : (⟨(e ⟨a.1, h₁ a.2⟩).1, h₂ ((heA ⟨a.1, h₁ a.2⟩).mp a.2)⟩ : B₂) = e ⟨a.1, h₁ a.2⟩ := rfl
        rw [hEq, e.symm_apply_apply])
      right_inv := fun a' => Subtype.ext (by
        change (e ⟨(e.symm ⟨a'.1, h₂ a'.2⟩).1, _⟩).1 = a'.1
        have hEq : (⟨(e.symm ⟨a'.1, h₂ a'.2⟩).1, _⟩ : B₁) = e.symm ⟨a'.1, h₂ a'.2⟩ := rfl
        rw [hEq, e.apply_symm_apply])
      continuous_toFun :=
        (continuous_subtype_val.comp (e.continuous.comp (continuous_inclusion h₁))).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp (e.symm.continuous.comp (continuous_inclusion h₂))).subtype_mk _ }
  let isoA : TopCat.of A₁ ≅ TopCat.of A₂ := TopCat.isoOfHomeo eA
  let isoB : TopCat.of B₁ ≅ TopCat.of B₂ := TopCat.isoOfHomeo e
  relHomologyIso_of_pairMap_isIso h₁ h₂ isoA.hom isoB.hom (by ext a; rfl)
    (fun k => inferInstanceAs (IsIso (((SSet.homologyFunctor ZAb k).mapIso (TopCat.toSSet.mapIso isoA)).hom)))
    (fun k => inferInstanceAs (IsIso (((SSet.homologyFunctor ZAb k).mapIso (TopCat.toSSet.mapIso isoB)).hom)))
    n

/-- Every standard simplex `Δ^m` (`SimplexCategory.toTop₀`) is preconnected! -/
lemma isPreconnected_stdSimplex_top (m : ℕ) :
    IsPreconnected (Set.univ : Set (SimplexCategory.toTop₀.obj (SimplexCategory.mk m))) :=
  isPreconnected_univ

/-- **Binary Clopen Splitting Isomorphism Proof**:
If `X = U₁ ∪ U₂` is a disjoint union of open sets, then the canonical inclusion-induced map
`C_*(U₁; ℤ) ⊞ C_*(U₂; ℤ) ⟶ C_*(X; ℤ)` is an `IsIso`! -/
lemma isIso_biprod_desc_clopen_binary {X : Type} [TopologicalSpace X]
    {U₁ U₂ : Set X} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hcov : U₁ ∪ U₂ = Set.univ) (hdisj : Disjoint U₁ U₂) :
    IsIso (biprod.desc
      (((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb).map
        (TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U₁, X)))))
      (((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb).map
        (TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U₂, X)))))) := by
  let XT : TopCat.{0} := TopCat.of X
  let F := (SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb
  let S₁ : (TopCat.toSSet.obj XT).Subcomplex := DiffTop.subsetSubcomplex U₁
  let S₂ : (TopCat.toSSet.obj XT).Subcomplex := DiffTop.subsetSubcomplex U₂
  have hS_inf : S₁ ⊓ S₂ = ⊥ := by
    ext m σ
    change (σ ∈ S₁.obj m ∧ σ ∈ S₂.obj m) ↔ False
    simp only [iff_false, not_and]
    intro h1 h2
    let t₀ : SimplexCategory.toTop₀.obj m.unop := Classical.arbitrary _
    exact Set.disjoint_left.mp hdisj (h1 ⟨t₀, rfl⟩) (h2 ⟨t₀, rfl⟩)
  have hS_sup : S₁ ⊔ S₂ = ⊤ := by
    ext m σ
    change (σ ∈ S₁.obj m ∨ σ ∈ S₂.obj m) ↔ True
    simp only [iff_true]
    let f := TopCat.toSSetObjEquiv XT m σ
    have hconn : IsPreconnected (Set.range f) := by
      rw [← Set.image_univ]
      exact (isPreconnected_stdSimplex_top m.unop.len).image f f.continuous.continuousOn
    have hsub : Set.range f ⊆ U₁ ∪ U₂ := by rw [hcov]; exact Set.subset_univ _
    exact hconn.subset_or_subset hU₁ hU₂ hdisj hsub
  have hInf_dim : ((S₁ ⊓ S₂ : (TopCat.toSSet.obj XT).Subcomplex) : SSet.{0}).HasDimensionLT 0 :=
    ⟨fun n _ => Set.eq_univ_iff_forall.mpr fun ⟨σ, hσ⟩ => by
      rw [hS_inf] at hσ; exact False.elim hσ⟩
  have hInf_zero : IsZero (((S₁ ⊓ S₂ : (TopCat.toSSet.obj XT).Subcomplex) : SSet.{0}).chainComplex ZAb) :=
    SSet.isZero_chainComplex _ _
  have hMV := DiffTop.mayerVietorisShortComplex_shortExact S₁ S₂
  have hEq0 : (DiffTop.mayerVietorisShortComplex S₁ S₂).f = 0 := hInf_zero.eq_of_src _ _
  have hiso_sup : IsIso (DiffTop.mayerVietorisShortComplex S₁ S₂).g := by
    have hmono_g : Mono (DiffTop.mayerVietorisShortComplex S₁ S₂).g := by
      rw [ShortComplex.Exact.mono_g_iff hMV.exact]
      exact hEq0
    have : Epi (DiffTop.mayerVietorisShortComplex S₁ S₂).g := hMV.epi_g
    exact isIso_of_mono_of_epi _
  let e1 : (TopCat.toSSet.obj (TopCat.of U₁)).chainComplex ZAb ≅ (S₁ : SSet.{0}).chainComplex ZAb :=
    F.mapIso (DiffTop.toSSetSubsetIso (X := XT) U₁)
  let e2 : (TopCat.toSSet.obj (TopCat.of U₂)).chainComplex ZAb ≅ (S₂ : SSet.{0}).chainComplex ZAb :=
    F.mapIso (DiffTop.toSSetSubsetIso (X := XT) U₂)
  let eTop : (((S₁ ⊔ S₂ : (TopCat.toSSet.obj XT).Subcomplex) : SSet.{0})).chainComplex ZAb ≅
      (TopCat.toSSet.obj XT).chainComplex ZAb :=
    F.mapIso ((SSet.Subcomplex.eqToIso hS_sup).trans (SSet.Subcomplex.topIso _))
  let gIso : (S₁ : SSet.{0}).chainComplex ZAb ⊞ (S₂ : SSet.{0}).chainComplex ZAb ≅
      (((S₁ ⊔ S₂ : (TopCat.toSSet.obj XT).Subcomplex) : SSet.{0})).chainComplex ZAb :=
    @asIso _ _ _ _ (DiffTop.mayerVietorisShortComplex S₁ S₂).g hiso_sup
  let eAll := (biprod.mapIso e1 e2).trans (gIso.trans eTop)
  have hEq : biprod.desc
      (F.map (TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U₁, X)))))
      (F.map (TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U₂, X))))) =
      eAll.hom := by
    apply biprod.hom_ext'
    · rw [biprod.inl_desc]
      dsimp only [eAll]
      rw [Iso.trans_hom, Iso.trans_hom, biprod.mapIso_hom, biprod.inl_map_assoc]
      have hg1 : biprod.inl ≫ gIso.hom = SSet.chainComplexMap (SSet.Subcomplex.homOfLE le_sup_left) ZAb :=
        biprod.inl_desc _ _
      rw [← Category.assoc biprod.inl gIso.hom eTop.hom, hg1]
      change F.map _ = F.map _ ≫ F.map _ ≫ F.map _
      rw [← F.map_comp, ← F.map_comp]
      congr 1
    · rw [biprod.inr_desc]
      dsimp only [eAll]
      rw [Iso.trans_hom, Iso.trans_hom, biprod.mapIso_hom, biprod.inr_map_assoc]
      have hg2 : biprod.inr ≫ gIso.hom = SSet.chainComplexMap (SSet.Subcomplex.homOfLE le_sup_right) ZAb :=
        biprod.inr_desc _ _
      rw [← Category.assoc biprod.inr gIso.hom eTop.hom, hg2]
      change F.map _ = F.map _ ≫ F.map _ ≫ F.map _
      rw [← F.map_comp, ← F.map_comp]
      congr 1
  rw [hEq]
  infer_instance

/-- **Binary Clopen Splitting for Absolute Singular Chain Complexes**:
If `X` is partitioned into two disjoint open (= clopen) subsets `U₁, U₂`, then
`C_*(U₁; ℤ) ⊞ C_*(U₂; ℤ) ≅ C_*(X; ℤ)`, with `.hom = biprod.desc (incl₁)_* (incl₂)_*`! -/
def chainComplexIso_clopen_binary {X : Type} [TopologicalSpace X]
    {U₁ U₂ : Set X} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hcov : U₁ ∪ U₂ = Set.univ) (hdisj : Disjoint U₁ U₂) :
    ((TopCat.toSSet.obj (TopCat.of U₁)).chainComplex ZAb ⊞
      (TopCat.toSSet.obj (TopCat.of U₂)).chainComplex ZAb) ≅
      (TopCat.toSSet.obj (TopCat.of X)).chainComplex ZAb :=
  have := isIso_biprod_desc_clopen_binary hU₁ hU₂ hcov hdisj
  asIso (biprod.desc
    (((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb).map
      (TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U₁, X)))))
    (((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb).map
      (TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U₂, X))))))

/-- **Binary Clopen Splitting for Relative Singular Homology**:
If `B = B₁ ∪ B₂` is a disjoint union of two open-in-`B` sets and `A ⊆ B`, then
`relHomology (A ⊆ B) j ≅ relHomology (A ∩ B₁ ⊆ B₁) j ⊞ relHomology (A ∩ B₂ ⊆ B₂) j`! -/
def relHomologyIso_clopen_binary {W : Type} [TopologicalSpace W]
    {A B B₁ B₂ : Set W} (hAB : A ⊆ B)
    (hB₁_open : IsOpen ((Subtype.val : B → W) ⁻¹' B₁))
    (hB₂_open : IsOpen ((Subtype.val : B → W) ⁻¹' B₂))
    (hcov : B₁ ∪ B₂ = B) (hdisj : Disjoint B₁ B₂) (j : ℕ) :
    relHomology (Set.inter_subset_right : A ∩ B₁ ⊆ B₁) j ⊞
      relHomology (Set.inter_subset_right : A ∩ B₂ ⊆ B₂) j ≅
      relHomology hAB j := by
  let U₁ : Set B := Subtype.val ⁻¹' B₁
  let U₂ : Set B := Subtype.val ⁻¹' B₂
  let V₁ : Set A := Subtype.val ⁻¹' B₁
  let V₂ : Set A := Subtype.val ⁻¹' B₂
  have hU_cov : U₁ ∪ U₂ = Set.univ := by
    ext b; simp only [U₁, U₂, Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
    have : b.1 ∈ B₁ ∪ B₂ := hcov.symm ▸ b.2
    exact this
  have hU_disj : Disjoint U₁ U₂ := Set.disjoint_left.mpr fun b h1 h2 =>
    Set.disjoint_left.mp hdisj h1 h2
  have hV₁_open : IsOpen V₁ := by
    have hEq : V₁ = (Set.inclusion hAB) ⁻¹' U₁ := rfl
    rw [hEq]; exact hB₁_open.preimage (continuous_inclusion hAB)
  have hV₂_open : IsOpen V₂ := by
    have hEq : V₂ = (Set.inclusion hAB) ⁻¹' U₂ := rfl
    rw [hEq]; exact hB₂_open.preimage (continuous_inclusion hAB)
  have hV_cov : V₁ ∪ V₂ = Set.univ := by
    ext a; simp only [V₁, V₂, Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
    have : a.1 ∈ B₁ ∪ B₂ := hcov.symm ▸ hAB a.2
    exact this
  have hV_disj : Disjoint V₁ V₂ := Set.disjoint_left.mpr fun a h1 h2 =>
    Set.disjoint_left.mp hdisj h1 h2
  have hB₁_sub : B₁ ⊆ B := by rw [← hcov]; exact Set.subset_union_left
  have hB₂_sub : B₂ ⊆ B := by rw [← hcov]; exact Set.subset_union_right
  -- Homeomorphisms `B₁ ≃ₜ U₁`, `B₂ ≃ₜ U₂`, `A ∩ B₁ ≃ₜ V₁`, `A ∩ B₂ ≃ₜ V₂`:
  let eB₁ : TopCat.of B₁ ≅ TopCat.of U₁ := TopCat.isoOfHomeo
    { toFun := fun x => ⟨⟨x.1, hB₁_sub x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  let eB₂ : TopCat.of B₂ ≅ TopCat.of U₂ := TopCat.isoOfHomeo
    { toFun := fun x => ⟨⟨x.1, hB₂_sub x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  let eA₁ : TopCat.of (A ∩ B₁ : Set W) ≅ TopCat.of V₁ := TopCat.isoOfHomeo
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun y => ⟨y.1.1, y.1.2, y.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  let eA₂ : TopCat.of (A ∩ B₂ : Set W) ≅ TopCat.of V₂ := TopCat.isoOfHomeo
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun y => ⟨y.1.1, y.1.2, y.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  let F := (SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb
  let iA₁ : TopCat.of (A ∩ B₁ : Set W) ⟶ TopCat.of A := topSubIncl Set.inter_subset_left
  let iA₂ : TopCat.of (A ∩ B₂ : Set W) ⟶ TopCat.of A := topSubIncl Set.inter_subset_left
  let iB₁ : TopCat.of B₁ ⟶ TopCat.of B := topSubIncl hB₁_sub
  let iB₂ : TopCat.of B₂ ⟶ TopCat.of B := topSubIncl hB₂_sub
  -- Direct sum chain map `(C_*(B₁, A∩B₁) ⊞ C_*(B₂, A∩B₂)) ⟶ C_*(B, A)`:
  let m₁ : relChainComplex (Set.inter_subset_right : A ∩ B₁ ⊆ B₁) ⟶ relChainComplex hAB :=
    relChainComplexMap Set.inter_subset_right hAB Set.inter_subset_left hB₁_sub
  let m₂ : relChainComplex (Set.inter_subset_right : A ∩ B₂ ⊆ B₂) ⟶ relChainComplex hAB :=
    relChainComplexMap Set.inter_subset_right hAB Set.inter_subset_left hB₂_sub
  let φ_A : (TopCat.toSSet.obj (TopCat.of (A ∩ B₁ : Set W))).chainComplex ZAb ⊞
      (TopCat.toSSet.obj (TopCat.of (A ∩ B₂ : Set W))).chainComplex ZAb ⟶
      (TopCat.toSSet.obj (TopCat.of A)).chainComplex ZAb :=
    biprod.desc (F.map (TopCat.toSSet.map iA₁)) (F.map (TopCat.toSSet.map iA₂))
  let φ_B : (TopCat.toSSet.obj (TopCat.of B₁)).chainComplex ZAb ⊞
      (TopCat.toSSet.obj (TopCat.of B₂)).chainComplex ZAb ⟶
      (TopCat.toSSet.obj (TopCat.of B)).chainComplex ZAb :=
    biprod.desc (F.map (TopCat.toSSet.map iB₁)) (F.map (TopCat.toSSet.map iB₂))
  have hφA_iso : IsIso φ_A := by
    let isoA := (biprod.mapIso (F.mapIso (TopCat.toSSet.mapIso eA₁))
      (F.mapIso (TopCat.toSSet.mapIso eA₂))).trans (chainComplexIso_clopen_binary hV₁_open hV₂_open hV_cov hV_disj)
    have hEq : φ_A = isoA.hom := by
      apply biprod.hom_ext'
      · rw [biprod.inl_desc]
        dsimp only [isoA, chainComplexIso_clopen_binary]
        rw [Iso.trans_hom, biprod.mapIso_hom, biprod.inl_map_assoc, asIso_hom, biprod.inl_desc]
        change F.map (TopCat.toSSet.map iA₁) = F.map (TopCat.toSSet.map eA₁.hom) ≫ F.map (TopCat.toSSet.map _)
        rw [← F.map_comp, ← TopCat.toSSet.map_comp]; rfl
      · rw [biprod.inr_desc]
        dsimp only [isoA, chainComplexIso_clopen_binary]
        rw [Iso.trans_hom, biprod.mapIso_hom, biprod.inr_map_assoc, asIso_hom, biprod.inr_desc]
        change F.map (TopCat.toSSet.map iA₂) = F.map (TopCat.toSSet.map eA₂.hom) ≫ F.map (TopCat.toSSet.map _)
        rw [← F.map_comp, ← TopCat.toSSet.map_comp]; rfl
    rw [hEq]; infer_instance
  have hφB_iso : IsIso φ_B := by
    let isoB := (biprod.mapIso (F.mapIso (TopCat.toSSet.mapIso eB₁))
      (F.mapIso (TopCat.toSSet.mapIso eB₂))).trans (chainComplexIso_clopen_binary hB₁_open hB₂_open hU_cov hU_disj)
    have hEq : φ_B = isoB.hom := by
      apply biprod.hom_ext'
      · rw [biprod.inl_desc]
        dsimp only [isoB, chainComplexIso_clopen_binary]
        rw [Iso.trans_hom, biprod.mapIso_hom, biprod.inl_map_assoc, asIso_hom, biprod.inl_desc]
        change F.map (TopCat.toSSet.map iB₁) = F.map (TopCat.toSSet.map eB₁.hom) ≫ F.map (TopCat.toSSet.map _)
        rw [← F.map_comp, ← TopCat.toSSet.map_comp]; rfl
      · rw [biprod.inr_desc]
        dsimp only [isoB, chainComplexIso_clopen_binary]
        rw [Iso.trans_hom, biprod.mapIso_hom, biprod.inr_map_assoc, asIso_hom, biprod.inr_desc]
        change F.map (TopCat.toSSet.map iB₂) = F.map (TopCat.toSSet.map eB₂.hom) ≫ F.map (TopCat.toSSet.map _)
        rw [← F.map_comp, ← TopCat.toSSet.map_comp]; rfl
    rw [hEq]; infer_instance
  -- Build the short-exact biproduct of the two pair short complexes and apply `quasiIso_τ₃`!
  let P₁ := topSSetPair (Set.inter_subset_right : A ∩ B₁ ⊆ B₁)
  let P₂ := topSSetPair (Set.inter_subset_right : A ∩ B₂ ⊆ B₂)
  let S₁ := P₁.chainComplexShortComplex ZAb
  let S₂ := P₂.chainComplexShortComplex ZAb
  let S_sum : ShortComplex (ChainComplex AddCommGrpCat.{0} ℕ) :=
    ShortComplex.mk (biprod.map S₁.f S₂.f) (biprod.map S₁.g S₂.g) (by
      apply biprod.hom_ext'
      · rw [biprod.inl_map_assoc, biprod.inl_map, ← Category.assoc, S₁.zero, zero_comp, comp_zero]
      · rw [biprod.inr_map_assoc, biprod.inr_map, ← Category.assoc, S₂.zero, zero_comp, comp_zero])
  have hS_sum_ex : S_sum.ShortExact := by
    have h1 := P₁.shortExact_chainComplexShortComplex ZAb
    have h2 := P₂.shortExact_chainComplexShortComplex ZAb
    have : Mono S₁.f := h1.mono_f
    have : Mono S₂.f := h2.mono_f
    have : Epi S₁.g := h1.epi_g
    have : Epi S₂.g := h2.epi_g
    have hc1 : IsColimit (CokernelCofork.ofπ S₁.g S₁.zero) :=
      P₁.isColimitCokernelCoforkChainComplex ZAb
    have hc2 : IsColimit (CokernelCofork.ofπ S₂.g S₂.zero) :=
      P₂.isColimitCokernelCoforkChainComplex ZAb
    have hcok : IsColimit (CokernelCofork.ofπ S_sum.g S_sum.zero) :=
      CokernelCofork.IsColimit.ofπ _ _
        (fun {T} k hk =>
          let d₁ : S₁.X₃ ⟶ T := hc1.desc (CokernelCofork.ofπ
            (biprod.inl ≫ k) (by
              have h := congrArg (biprod.inl ≫ ·) hk
              simpa [S_sum, biprod.inl_map_assoc] using h))
          let d₂ : S₂.X₃ ⟶ T := hc2.desc (CokernelCofork.ofπ
            (biprod.inr ≫ k) (by
              have h := congrArg (biprod.inr ≫ ·) hk
              simpa [S_sum, biprod.inr_map_assoc] using h))
          biprod.desc d₁ d₂)
        (fun {T} k hk => by
          apply biprod.hom_ext'
          · change (biprod.inl ≫ biprod.map S₁.g S₂.g) ≫ biprod.desc _ _ = biprod.inl ≫ k
            rw [biprod.inl_map, Category.assoc, biprod.inl_desc]
            exact hc1.fac (CokernelCofork.ofπ (biprod.inl ≫ k) _) WalkingParallelPair.one
          · change (biprod.inr ≫ biprod.map S₁.g S₂.g) ≫ biprod.desc _ _ = biprod.inr ≫ k
            rw [biprod.inr_map, Category.assoc, biprod.inr_desc]
            exact hc2.fac (CokernelCofork.ofπ (biprod.inr ≫ k) _) WalkingParallelPair.one)
        (fun {T} k hk m hm => by
          have hk1 : S₁.f ≫ biprod.inl ≫ k = 0 := by
            have h := congrArg (biprod.inl ≫ ·) hk
            simpa [S_sum, biprod.inl_map_assoc] using h
          have hk2 : S₂.f ≫ biprod.inr ≫ k = 0 := by
            have h := congrArg (biprod.inr ≫ ·) hk
            simpa [S_sum, biprod.inr_map_assoc] using h
          apply biprod.hom_ext'
          · change biprod.inl ≫ m = biprod.inl ≫ biprod.desc _ _
            rw [biprod.inl_desc]
            apply (cancel_epi S₁.g).mp
            have h1' : S₁.g ≫ hc1.desc (CokernelCofork.ofπ (biprod.inl ≫ k) hk1) = biprod.inl ≫ k :=
              hc1.fac (CokernelCofork.ofπ (biprod.inl ≫ k) hk1) WalkingParallelPair.one
            have h2' := congrArg (biprod.inl ≫ ·) hm
            change (biprod.inl ≫ biprod.map S₁.g S₂.g) ≫ m = biprod.inl ≫ k at h2'
            rw [biprod.inl_map, Category.assoc] at h2'
            exact h2'.trans h1'.symm
          · change biprod.inr ≫ m = biprod.inr ≫ biprod.desc _ _
            rw [biprod.inr_desc]
            apply (cancel_epi S₂.g).mp
            have h1' : S₂.g ≫ hc2.desc (CokernelCofork.ofπ (biprod.inr ≫ k) hk2) = biprod.inr ≫ k :=
              hc2.fac (CokernelCofork.ofπ (biprod.inr ≫ k) hk2) WalkingParallelPair.one
            have h2' := congrArg (biprod.inr ≫ ·) hm
            change (biprod.inr ≫ biprod.map S₁.g S₂.g) ≫ m = biprod.inr ≫ k at h2'
            rw [biprod.inr_map, Category.assoc] at h2'
            exact h2'.trans h1'.symm)
    exact
      { mono_f := inferInstance
        epi_g := Cofork.IsColimit.epi hcok
        exact := ShortComplex.exact_of_g_is_cokernel _ hcok }
  let ψ : S_sum ⟶ (topSSetPair hAB).chainComplexShortComplex ZAb :=
    { τ₁ := φ_A
      τ₂ := φ_B
      τ₃ := biprod.desc m₁ m₂
      comm₁₂ := by
        apply biprod.hom_ext'
        · change biprod.inl ≫ biprod.desc (F.map (TopCat.toSSet.map iA₁)) (F.map (TopCat.toSSet.map iA₂)) ≫
            F.map (TopCat.toSSet.map (topSubIncl hAB)) =
            biprod.inl ≫ biprod.map (F.map (TopCat.toSSet.map (topSubIncl Set.inter_subset_right)))
              (F.map (TopCat.toSSet.map (topSubIncl Set.inter_subset_right))) ≫
            biprod.desc (F.map (TopCat.toSSet.map iB₁)) (F.map (TopCat.toSSet.map iB₂))
          rw [biprod.inl_desc_assoc, biprod.inl_map_assoc, biprod.inl_desc]
          rw [← F.map_comp, ← F.map_comp, ← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp]
          rfl
        · change biprod.inr ≫ biprod.desc (F.map (TopCat.toSSet.map iA₁)) (F.map (TopCat.toSSet.map iA₂)) ≫
            F.map (TopCat.toSSet.map (topSubIncl hAB)) =
            biprod.inr ≫ biprod.map (F.map (TopCat.toSSet.map (topSubIncl Set.inter_subset_right)))
              (F.map (TopCat.toSSet.map (topSubIncl Set.inter_subset_right))) ≫
            biprod.desc (F.map (TopCat.toSSet.map iB₁)) (F.map (TopCat.toSSet.map iB₂))
          rw [biprod.inr_desc_assoc, biprod.inr_map_assoc, biprod.inr_desc]
          rw [← F.map_comp, ← F.map_comp, ← TopCat.toSSet.map_comp, ← TopCat.toSSet.map_comp]
          rfl
      comm₂₃ := by
        let iB₁_ch : P₁.right.chainComplex ZAb ⟶ (topSSetPair hAB).right.chainComplex ZAb :=
          SSet.chainComplexMap (TopCat.toSSet.map iB₁) ZAb
        let iB₂_ch : P₂.right.chainComplex ZAb ⟶ (topSSetPair hAB).right.chainComplex ZAb :=
          SSet.chainComplexMap (TopCat.toSSet.map iB₂) ZAb
        apply biprod.hom_ext'
        · change biprod.inl ≫ biprod.desc iB₁_ch iB₂_ch ≫ (topSSetPair hAB).chainComplexπ ZAb =
            biprod.inl ≫ biprod.map (P₁.chainComplexπ ZAb) (P₂.chainComplexπ ZAb) ≫ biprod.desc m₁ m₂
          rw [biprod.inl_desc_assoc, biprod.inl_map_assoc, biprod.inl_desc]
          exact (chainComplexπ_comp_relChainComplexMap Set.inter_subset_right hAB
            Set.inter_subset_left hB₁_sub).symm
        · change biprod.inr ≫ biprod.desc iB₁_ch iB₂_ch ≫ (topSSetPair hAB).chainComplexπ ZAb =
            biprod.inr ≫ biprod.map (P₁.chainComplexπ ZAb) (P₂.chainComplexπ ZAb) ≫ biprod.desc m₁ m₂
          rw [biprod.inr_desc_assoc, biprod.inr_map_assoc, biprod.inr_desc]
          exact (chainComplexπ_comp_relChainComplexMap Set.inter_subset_right hAB
            Set.inter_subset_left hB₂_sub).symm }
  have hq₃ : QuasiIso ψ.τ₃ :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃ ψ hS_sum_ex
      ((topSSetPair hAB).shortExact_chainComplexShortComplex ZAb)
      (inferInstanceAs (QuasiIso φ_A)) (inferInstanceAs (QuasiIso φ_B))
  have hIsoH : IsIso (HomologicalComplex.homologyMap (biprod.desc m₁ m₂) j) :=
    (quasiIsoAt_iff_isIso_homologyMap ψ.τ₃ j).mp inferInstance
  let eBiprod : relHomology (Set.inter_subset_right : A ∩ B₁ ⊆ B₁) j ⊞
      relHomology (Set.inter_subset_right : A ∩ B₂ ⊆ B₂) j ≅
      (relChainComplex (Set.inter_subset_right : A ∩ B₁ ⊆ B₁) ⊞
        relChainComplex (Set.inter_subset_right : A ∩ B₂ ⊆ B₂)).homology j :=
    (homologyBiprodIso
      (relChainComplex (Set.inter_subset_right : A ∩ B₁ ⊆ B₁))
      (relChainComplex (Set.inter_subset_right : A ∩ B₂ ⊆ B₂)) j).symm
  exact eBiprod.trans (asIso (HomologicalComplex.homologyMap (biprod.desc m₁ m₂) j))

/-- Canonical isomorphism `AddCommGrpCat.of (Fin (a + b) → ℤ) ≅ (Fin a → ℤ) ⊞ (Fin b → ℤ)`! -/
def freeFinAddIso (a b : ℕ) :
    AddCommGrpCat.of (Fin a → ℤ) ⊞ AddCommGrpCat.of (Fin b → ℤ) ≅
      AddCommGrpCat.of (Fin (a + b) → ℤ) :=
  let inclL : AddCommGrpCat.of (Fin a → ℤ) ⟶ AddCommGrpCat.of (Fin (a + b) → ℤ) :=
    AddCommGrpCat.ofHom
      { toFun := fun f => Fin.addCases f 0
        map_zero' := by ext i; induction i using Fin.addCases <;> simp
        map_add' := fun f₁ f₂ => by ext i; induction i using Fin.addCases <;> simp }
  let inclR : AddCommGrpCat.of (Fin b → ℤ) ⟶ AddCommGrpCat.of (Fin (a + b) → ℤ) :=
    AddCommGrpCat.ofHom
      { toFun := fun g => Fin.addCases 0 g
        map_zero' := by ext i; induction i using Fin.addCases <;> simp
        map_add' := fun g₁ g₂ => by ext i; induction i using Fin.addCases <;> simp }
  let projL : AddCommGrpCat.of (Fin (a + b) → ℤ) ⟶ AddCommGrpCat.of (Fin a → ℤ) :=
    AddCommGrpCat.ofHom
      { toFun := fun h i => h (Fin.castAdd b i)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  let projR : AddCommGrpCat.of (Fin (a + b) → ℤ) ⟶ AddCommGrpCat.of (Fin b → ℤ) :=
    AddCommGrpCat.ofHom
      { toFun := fun h j => h (Fin.natAdd a j)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  { hom := biprod.desc inclL inclR
    inv := biprod.lift projL projR
    hom_inv_id := by
      apply biprod.hom_ext'
      · rw [biprod.inl_desc_assoc, Category.comp_id]
        apply biprod.hom_ext
        · rw [Category.assoc, biprod.lift_fst, biprod.inl_fst]
          ext f i; simp [inclL, projL]
        · rw [Category.assoc, biprod.lift_snd, biprod.inl_snd]
          ext f j; simp [inclL, projR]
      · rw [biprod.inr_desc_assoc, Category.comp_id]
        apply biprod.hom_ext
        · rw [Category.assoc, biprod.lift_fst, biprod.inr_fst]
          ext g i; simp [inclR, projL]
        · rw [Category.assoc, biprod.lift_snd, biprod.inr_snd]
          ext g j; simp [inclR, projR]
    inv_hom_id := by
      rw [biprod.lift_desc]
      ext h i
      induction i using Fin.addCases <;> simp [inclL, inclR, projL, projR] }

/-- Canonical isomorphism `AddCommGrpCat.of (Fin 1 → ℤ) ≅ ZAb`. -/
def freeFinOneIso : AddCommGrpCat.of (Fin 1 → ℤ) ≅ ZAb :=
  AddEquiv.toAddCommGrpIso
    { toFun := fun f => f 0
      invFun := fun z _ => z
      left_inv := fun f => by ext i; fin_cases i; rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }

/-- `AddCommGrpCat.of (Fin 0 → ℤ)` is a zero object. -/
lemma isZero_freeFinZero : IsZero (AddCommGrpCat.of (Fin 0 → ℤ)) := by
  rw [IsZero.iff_id_eq_zero]
  ext f i
  exact Fin.elim0 i

/-- **Finite Clopen Disjoint-Union Homology Splitting (`relHomology_clopen_fin_zero_and_free`)**:
For any pairwise-disjoint finite cover `P : Fin N → Set W` of `B` by open-in-`B` sets and any `A ⊆ B`:
1. If every piece has `IsZero (relHomology (A ∩ P i ⊆ P i) j)`, then `IsZero (relHomology (A ⊆ B) j)`;
2. If every piece has `Nonempty (relHomology (A ∩ P i ⊆ P i) j ≅ ZAb)`, then
   `Nonempty (relHomology (A ⊆ B) j ≅ AddCommGrpCat.of (Fin N → ℤ))`! -/
theorem relHomology_clopen_fin_zero_and_free {W : Type} [TopologicalSpace W] :
    ∀ (N : ℕ) {A B : Set W} (hAB : A ⊆ B) (P : Fin N → Set W),
      (∀ i, IsOpen ((Subtype.val : B → W) ⁻¹' P i)) →
      (⋃ i, P i) = B →
      Pairwise (Disjoint on P) →
      ∀ j : ℕ,
        ((∀ i, IsZero (relHomology (Set.inter_subset_right : A ∩ P i ⊆ P i) j)) →
          IsZero (relHomology hAB j)) ∧
        ((∀ i, Nonempty (relHomology (Set.inter_subset_right : A ∩ P i ⊆ P i) j ≅ ZAb)) →
          Nonempty (relHomology hAB j ≅ AddCommGrpCat.of (Fin N → ℤ))) := by
  intro N
  induction N with
  | zero =>
    intro A B hAB P _ hcov _ j
    have hB_empty : B = ∅ := by simpa using hcov.symm
    have hA_empty : A = ∅ := Set.subset_eq_empty hAB hB_empty
    have hZ : IsZero (relHomology hAB j) := by
      subst hB_empty hA_empty
      exact isZero_relHomology_self ∅ j
    exact ⟨fun _ => hZ, fun _ => ⟨IsZero.iso hZ isZero_freeFinZero⟩⟩
  | succ N ih =>
    intro A B hAB P hP_open hcov hP_disj j
    let B₁ : Set W := ⋃ i : Fin N, P i.castSucc
    let B₂ : Set W := P (Fin.last N)
    have hB₁_open : IsOpen ((Subtype.val : B → W) ⁻¹' B₁) := by
      have hEq : (Subtype.val : B → W) ⁻¹' B₁ = ⋃ i : Fin N, (Subtype.val : B → W) ⁻¹' P i.castSucc := by
        ext x; simp [B₁]
      rw [hEq]; exact isOpen_iUnion fun i => hP_open i.castSucc
    have hB₂_open : IsOpen ((Subtype.val : B → W) ⁻¹' B₂) := hP_open (Fin.last N)
    have hcov12 : B₁ ∪ B₂ = B := by
      rw [← hcov]; ext x; simp only [B₁, B₂, Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (⟨i, hi⟩ | h)
        · exact ⟨i.castSucc, hi⟩
        · exact ⟨Fin.last N, h⟩
      · rintro ⟨i, hi⟩
        exact Fin.lastCases (fun hk => Or.inr hk) (fun k hk => Or.inl ⟨k, hk⟩) i hi
    have hdisj12 : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun x h1 h2 => by
      rcases Set.mem_iUnion.mp h1 with ⟨i, hi⟩
      exact Set.disjoint_left.mp (hP_disj (Fin.castSucc_lt_last i).ne) hi h2
    have hB₁_sub : B₁ ⊆ B := by rw [← hcov12]; exact Set.subset_union_left
    let eBin := relHomologyIso_clopen_binary hAB hB₁_open hB₂_open hcov12 hdisj12 j
    have hP_open1 : ∀ i : Fin N, IsOpen ((Subtype.val : B₁ → W) ⁻¹' P i.castSucc) := fun i => by
      have hEq : (Subtype.val : B₁ → W) ⁻¹' P i.castSucc =
          (Set.inclusion hB₁_sub) ⁻¹' ((Subtype.val : B → W) ⁻¹' P i.castSucc) := rfl
      rw [hEq]; exact (hP_open i.castSucc).preimage (continuous_inclusion hB₁_sub)
    have hP_disj1 : Pairwise (Disjoint on fun i : Fin N => P i.castSucc) := fun i₁ i₂ hne =>
      hP_disj fun h => hne (Fin.castSucc_injective N h)
    have hIntEq : ∀ i : Fin N, (A ∩ B₁) ∩ P i.castSucc = A ∩ P i.castSucc := fun i => by
      ext x; simp only [Set.mem_inter_iff]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Set.mem_iUnion.mpr ⟨i, h.2⟩⟩, h.2⟩⟩
    have hRelEq : ∀ i : Fin N,
        relHomology (Set.inter_subset_right : (A ∩ B₁) ∩ P i.castSucc ⊆ P i.castSucc) j ≅
          relHomology (Set.inter_subset_right : A ∩ P i.castSucc ⊆ P i.castSucc) j := fun i =>
      relHomologyIso_of_pairHomeo Set.inter_subset_right Set.inter_subset_right (Homeomorph.refl _)
        (fun b => by rw [hIntEq i]; rfl) j
    have hIH := ih (Set.inter_subset_right : A ∩ B₁ ⊆ B₁) (fun i => P i.castSucc)
      hP_open1 rfl hP_disj1 j
    constructor
    · intro hZ
      have hZ1 : IsZero (relHomology (Set.inter_subset_right : A ∩ B₁ ⊆ B₁) j) :=
        hIH.1 fun i => IsZero.of_iso (hZ i.castSucc) (hRelEq i)
      have hZ2 : IsZero (relHomology (Set.inter_subset_right : A ∩ B₂ ⊆ B₂) j) := hZ (Fin.last N)
      have hZsum : IsZero (relHomology (Set.inter_subset_right : A ∩ B₁ ⊆ B₁) j ⊞
          relHomology (Set.inter_subset_right : A ∩ B₂ ⊆ B₂) j) := by
        rw [IsZero.iff_id_eq_zero]
        apply biprod.hom_ext
        · rw [Category.id_comp, Limits.zero_comp]; exact hZ1.eq_of_tgt _ _
        · rw [Category.id_comp, Limits.zero_comp]; exact hZ2.eq_of_tgt _ _
      exact IsZero.of_iso hZsum eBin.symm
    · intro hFree
      obtain ⟨iso1⟩ := hIH.2 fun i => ⟨(hRelEq i).trans (hFree i.castSucc).some⟩
      obtain ⟨iso2⟩ := hFree (Fin.last N)
      exact ⟨eBin.symm.trans ((biprod.mapIso iso1 (iso2.trans freeFinOneIso.symm)).trans
        (freeFinAddIso N 1))⟩

/-- **Splitting of Short Exact Sequences with Free Finite-Rank Quotient in `AddCommGrpCat.{0}`**:
If `0 → K →[f] M →[g] Q → 0` is exact (`Mono f`, `Epi g`, `Exact`) with `K ≅ ℤ^a` and `Q ≅ ℤ^b`,
then `M ≅ ℤ^(a + b)`! -/
theorem shortExact_split_free_fin {K M Q : AddCommGrpCat.{0}}
    {f : K ⟶ M} {g : M ⟶ Q} (h0 : f ≫ g = 0)
    (hf : Mono f) (hg : Epi g) (hEx : (ShortComplex.mk f g h0).Exact)
    {a b : ℕ} (eK : K ≅ AddCommGrpCat.of (Fin a → ℤ))
    (eQ : Q ≅ AddCommGrpCat.of (Fin b → ℤ)) :
    Nonempty (M ≅ AddCommGrpCat.of (Fin (a + b) → ℤ)) := by
  classical
  have hg_surj : Function.Surjective g := (AddCommGrpCat.epi_iff_surjective g).mp hg
  have hf_inj : Function.Injective f := (AddCommGrpCat.mono_iff_injective f).mp hf
  -- Pick a preimage `lift i : M` of the `i`-th standard basis vector of `Fin b → ℤ`!
  let basis : Fin b → (Fin b → ℤ) := fun i j => if j = i then 1 else 0
  have hlift_ex : ∀ i : Fin b, ∃ m : M, g m = eQ.inv (basis i) := fun i => hg_surj _
  choose lift hlift using hlift_ex
  let s_hom : (Fin b → ℤ) →+ M :=
    { toFun := fun v => ∑ i : Fin b, (v i) • lift i
      map_zero' := by simp
      map_add' := fun v₁ v₂ => by
        simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib] }
  let s : Q ⟶ M := eQ.hom ≫ AddCommGrpCat.ofHom s_hom
  have hsg : s ≫ g = 𝟙 Q := by
    ext q
    change g (∑ i : Fin b, (eQ.hom q i) • lift i) = q
    rw [map_sum]
    have hsum : (∑ i : Fin b, g ((eQ.hom q i) • lift i)) =
        eQ.inv (∑ i : Fin b, (eQ.hom q i) • basis i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, map_zsmul, hlift i]
    rw [hsum]
    have hv : (∑ i : Fin b, (eQ.hom q i) • basis i) = eQ.hom q := by
      ext j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, basis, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hv]
    exact ConcreteCategory.congr_hom eQ.hom_inv_id q
  let Φ : K ⊞ Q ⟶ M := biprod.desc f s
  have hΦ_iso : IsIso Φ := by
    refine isIso_of_bijective_ab Φ ?_ ?_
    · intro x₁ x₂ hx
      have hsub : Φ (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
      set z := x₁ - x₂
      let k : K := (biprod.fst : K ⊞ Q ⟶ K) z
      let q : Q := (biprod.snd : K ⊞ Q ⟶ Q) z
      have hz_decomp : z = (biprod.inl : K ⟶ K ⊞ Q) k + (biprod.inr : Q ⟶ K ⊞ Q) q := by
        have htot := ConcreteCategory.congr_hom (biprod.total (X := K) (Y := Q)) z
        exact htot.symm
      have hΦz : f k + s q = 0 := by
        have h1 : Φ z = f k + s q := by
          rw [hz_decomp, map_add]
          have ha := ConcreteCategory.congr_hom (biprod.inl_desc f s) k
          have hb := ConcreteCategory.congr_hom (biprod.inr_desc f s) q
          exact congrArg₂ (· + ·) ha hb
        exact h1.symm.trans hsub
      have hq0 : q = 0 := by
        have hg0 := congrArg g hΦz
        rw [map_add, map_zero] at hg0
        have hfk0 : g (f k) = 0 := ConcreteCategory.congr_hom h0 k
        have hsq : g (s q) = q := ConcreteCategory.congr_hom hsg q
        rw [hfk0, zero_add, hsq] at hg0
        exact hg0
      have hk0 : k = 0 := by
        rw [hq0, map_zero, add_zero] at hΦz
        exact hf_inj (hΦz.trans (map_zero f.hom).symm)
      have hz0 : z = 0 := by rw [hz_decomp, hk0, hq0, map_zero, map_zero, add_zero]
      exact sub_eq_zero.mp hz0
    · intro m
      have hdiff : g (m - s (g m)) = 0 := by
        rw [map_sub]
        have h1 : g (s (g m)) = g m := ConcreteCategory.congr_hom hsg (g m)
        rw [h1, sub_self]
      obtain ⟨k, hk⟩ := (ShortComplex.ab_exact_iff _).mp hEx (m - s (g m)) hdiff
      refine ⟨(biprod.inl : K ⟶ K ⊞ Q) k + (biprod.inr : Q ⟶ K ⊞ Q) (g m), ?_⟩
      rw [map_add]
      have ha := ConcreteCategory.congr_hom (biprod.inl_desc f s) k
      have hb := ConcreteCategory.congr_hom (biprod.inr_desc f s) (g m)
      change (biprod.inl ≫ biprod.desc f s) k + (biprod.inr ≫ biprod.desc f s) (g m) = m
      rw [ha, hb, hk, sub_add_cancel]
  exact ⟨(asIso Φ).symm.trans ((biprod.mapIso eK eQ).trans (freeFinAddIso a b))⟩

end RelativeHomologyTools

/-! ### Part 1B — Exact Singular Homology of `(D^k, S^{k-1})` via Mayer–Vietoris & Handle Retraction -/

section DiskAndSphereHomology

/-- Path-connected topological spaces have `IsIso ((TopCat.toSSet.obj X).homology₀ε ZAb)`! -/
lemma isIso_homology₀ε_of_pathConnected (X : TopCat.{0}) [PathConnectedSpace X] :
    IsIso ((TopCat.toSSet.obj X).homology₀ε ZAb) :=
  inferInstanceAs (IsIso (X.singularHomology₀ε ZAb))

/-- Canonical `PathConnectedSpace` instance for `TopCat.of PUnit.{1}`. -/
lemma pathConnectedSpace_punit : PathConnectedSpace (TopCat.of PUnit.{1}) :=
  PathConnectedSpace.mk ⟨PUnit.unit⟩ fun _ _ => ⟨Path.refl _⟩

/-- Singular homology of ANY contractible space vanishes in all positive degrees `n ≥ 1` and equals
`ZAb` in degree `0`! -/
theorem homology_of_contractible {X : Type} [TopologicalSpace X]
    (x₀ : X) (H : C(unitInterval × X, X))
    (hH0 : ∀ x : X, H (0, x) = x) (hH1 : ∀ x : X, H (1, x) = x₀) :
    (∀ n : ℕ, n ≠ 0 → IsZero ((TopCat.toSSet.obj (TopCat.of X)).homology ZAb n)) ∧
    Nonempty ((TopCat.toSSet.obj (TopCat.of X)).homology ZAb 0 ≅ ZAb) := by
  let f : C(X, PUnit.{1}) := ContinuousMap.const X PUnit.unit
  let g : C(PUnit.{1}, X) := ContinuousMap.const PUnit.{1} x₀
  let hfg : (g.comp f).Homotopy (ContinuousMap.id X) :=
    { toFun := fun p => H (unitInterval.symm p.1, p.2)
      continuous_toFun := H.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun x => by simp [unitInterval.symm_zero, hH1 x, g, f]
      map_one_left := fun x => by simp [unitInterval.symm_one, hH0 x] }
  let hgf : (f.comp g).Homotopy (ContinuousMap.id PUnit.{1}) :=
    ContinuousMap.Homotopy.refl _
  constructor
  · intro n hn
    have hZpt : IsZero ((TopCat.toSSet.obj (TopCat.of PUnit.{1})).homology ZAb n) :=
      AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        AddCommGrpCat.{0} n ZAb (TopCat.of PUnit.{1}) hn
    exact IsZero.of_iso hZpt (homologyIso_of_homotopyEquiv f g hfg hgf n)
  · have : IsIso ((TopCat.toSSet.obj (TopCat.of PUnit.{1})).homology₀ε ZAb) :=
      @isIso_homology₀ε_of_pathConnected (TopCat.of PUnit.{1}) pathConnectedSpace_punit
    let ePt : (TopCat.toSSet.obj (TopCat.of PUnit.{1})).homology ZAb 0 ≅ ZAb :=
      asIso ((TopCat.toSSet.obj (TopCat.of PUnit.{1})).homology₀ε ZAb)
    exact ⟨(homologyIso_of_homotopyEquiv f g hfg hgf 0).trans ePt⟩

/-- Every convex nonempty subset of `Euc n` is contractible, hence has vanishing singular homology
in positive degrees and `H_0 ≅ ZAb`! -/
theorem homology_of_convex_nonempty {n : ℕ} {S : Set (Euc n)}
    (hconv : Convex ℝ S) {x₀ : Euc n} (hx₀ : x₀ ∈ S) :
    (∀ j : ℕ, j ≠ 0 → IsZero ((TopCat.toSSet.obj (TopCat.of S)).homology ZAb j)) ∧
    Nonempty ((TopCat.toSSet.obj (TopCat.of S)).homology ZAb 0 ≅ ZAb) := by
  let H : C(unitInterval × S, S) :=
    ⟨fun p => ⟨(1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • x₀,
        hconv p.2.2 hx₀ (sub_nonneg.mpr p.1.2.2) p.1.2.1 (by ring)⟩,
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).subtype_mk _⟩
  exact homology_of_contractible ⟨x₀, hx₀⟩ H
    (fun x => Subtype.ext (by change (1 - (0 : ℝ)) • x.1 + (0 : ℝ) • x₀ = x.1; simp))
    (fun x => Subtype.ext (by change (1 - (1 : ℝ)) • x.1 + (1 : ℝ) • x₀ = x₀; simp))

/-- Naturality of the degree-0 augmentation `SSet.homology₀ε`: for ANY continuous map
`f : X ⟶ Y`, `H_0(f) ≫ ε_Y = ε_X`! -/
lemma homologyMap_zero_comp_ε {X Y : TopCat.{0}} (f : X ⟶ Y) :
    SSet.homologyMap (TopCat.toSSet.map f) ZAb 0 ≫ (TopCat.toSSet.obj Y).homology₀ε ZAb =
      (TopCat.toSSet.obj X).homology₀ε ZAb := by
  let SX := TopCat.toSSet.obj X
  let SY := TopCat.toSSet.obj Y
  let φ : SX ⟶ SY := TopCat.toSSet.map f
  change SSet.homologyMap φ ZAb 0 ≫ SY.homology₀ε ZAb = SX.homology₀ε ZAb
  rw [← cancel_epi (SX.homology₀Iso ZAb).inv]
  apply Sigma.hom_ext
  intro c
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  have hι : Sigma.ι (fun _ : SSet.π₀ SX => ZAb) (SSet.π₀.mk x) ≫ (SX.homology₀Iso ZAb).inv =
      (SX.chainComplex ZAb).liftCycles (SX.ιChainComplex x) 0 (by simp) (by simp) ≫
        (SX.chainComplex ZAb).homologyπ 0 := by
    rw [← cancel_mono (SX.homology₀Iso ZAb).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc]
    exact (SX.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom ZAb x).symm
  conv_rhs => rw [← Category.assoc, hι, Category.assoc,
    SX.liftCycles_ιChainComplex_homologyπ_homology₀ε ZAb x]
  conv_lhs => rw [← Category.assoc, hι, Category.assoc]
  have hnat : (SX.chainComplex ZAb).liftCycles (SX.ιChainComplex x) 0 (by simp) (by simp) ≫
      (SX.chainComplex ZAb).homologyπ 0 ≫ SSet.homologyMap φ ZAb 0 =
      (SY.chainComplex ZAb).liftCycles (SY.ιChainComplex (φ.app _ x)) 0 (by simp) (by simp) ≫
        (SY.chainComplex ZAb).homologyπ 0 := by
    rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc,
      HomologicalComplex.liftCycles_comp_cyclesMap]
    congr 1
    rw [← cancel_mono ((SY.chainComplex ZAb).iCycles 0),
      HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i]
    exact Limits.Sigma.ι_comp_desc _ x
  calc
    (SX.chainComplex ZAb).liftCycles (SX.ιChainComplex x) 0 (by simp) (by simp) ≫
        (SX.chainComplex ZAb).homologyπ 0 ≫ SSet.homologyMap φ ZAb 0 ≫ SY.homology₀ε ZAb
      = ((SX.chainComplex ZAb).liftCycles (SX.ιChainComplex x) 0 (by simp) (by simp) ≫
          (SX.chainComplex ZAb).homologyπ 0 ≫ SSet.homologyMap φ ZAb 0) ≫ SY.homology₀ε ZAb := by
        simp only [Category.assoc]
    _ = ((SY.chainComplex ZAb).liftCycles (SY.ιChainComplex (φ.app _ x)) 0 (by simp) (by simp) ≫
          (SY.chainComplex ZAb).homologyπ 0) ≫ SY.homology₀ε ZAb := by
        rw [hnat]
    _ = (SY.chainComplex ZAb).liftCycles (SY.ιChainComplex (φ.app _ x)) 0 (by simp) (by simp) ≫
          (SY.chainComplex ZAb).homologyπ 0 ≫ SY.homology₀ε ZAb := by
        rw [Category.assoc]
    _ = 𝟙 ZAb := SY.liftCycles_ιChainComplex_homologyπ_homology₀ε ZAb (φ.app _ x)

/-- For ANY continuous map `f : X ⟶ Y` between path-connected spaces,
`SSet.homologyMap (TopCat.toSSet.map f) ZAb 0` is an `IsIso`! -/
lemma isIso_homologyMap_zero_of_pathConnected {X Y : TopCat.{0}}
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : X ⟶ Y) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map f) ZAb 0) := by
  have : IsIso ((TopCat.toSSet.obj X).homology₀ε ZAb) := isIso_homology₀ε_of_pathConnected X
  have : IsIso ((TopCat.toSSet.obj Y).homology₀ε ZAb) := isIso_homology₀ε_of_pathConnected Y
  have h1 : SSet.homologyMap (TopCat.toSSet.map f) ZAb 0 ≫ (TopCat.toSSet.obj Y).homology₀ε ZAb =
      (TopCat.toSSet.obj X).homology₀ε ZAb := homologyMap_zero_comp_ε f
  have h2 : SSet.homologyMap (TopCat.toSSet.map f) ZAb 0 =
      (TopCat.toSSet.obj X).homology₀ε ZAb ≫ inv ((TopCat.toSSet.obj Y).homology₀ε ZAb) := by
    rw [← cancel_mono ((TopCat.toSSet.obj Y).homology₀ε ZAb), Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
    exact h1
  rw [h2]
  infer_instance

/-- For ANY continuous map `f : X ⟶ Y` from a nonempty space `X` to a
path-connected space `Y`, `SSet.homologyMap (TopCat.toSSet.map f) ZAb 0` is an `Epi`! -/
lemma epi_homologyMap_zero_of_nonempty_pathConnected {X Y : TopCat.{0}}
    (x₀ : X) [PathConnectedSpace Y] (f : X ⟶ Y) :
    Epi (SSet.homologyMap (TopCat.toSSet.map f) ZAb 0) := by
  let pt : TopCat.of PUnit.{1} ⟶ X := TopCat.ofHom (ContinuousMap.const _ x₀)
  have : IsIso (SSet.homologyMap (TopCat.toSSet.map (pt ≫ f)) ZAb 0) :=
    @isIso_homologyMap_zero_of_pathConnected (TopCat.of PUnit.{1}) Y pathConnectedSpace_punit _ (pt ≫ f)
  have hfac : SSet.homologyMap (TopCat.toSSet.map pt) ZAb 0 ≫
      SSet.homologyMap (TopCat.toSSet.map f) ZAb 0 =
      SSet.homologyMap (TopCat.toSSet.map (pt ≫ f)) ZAb 0 := by
    rw [TopCat.toSSet.map_comp, SSet.homologyMap_comp]
  exact epi_of_epi_fac hfac

/-- `Metric.sphere (0 : Euc (m + 2)) 1` is path-connected for every `m : ℕ` (via the 2-chart
stereographic cover `sphere_eq_union_stereoCharts`)! -/
lemma pathConnectedSpace_unitSphere_succ (m : ℕ) :
    PathConnectedSpace (Metric.sphere (0 : Euc (m + 2)) 1) := by
  let S := Metric.sphere (0 : Euc (m + 2)) 1
  have hS_eq := sphere_eq_union_stereoCharts (m + 1) (r := 1) zero_lt_one
  let south : S := ⟨stereoChartPlus (m + 1) 1 0, stereographicSphereEmb_mem_sphere (m + 1) zero_lt_one 0⟩
  let eqPt : Euc (m + 1) := WithLp.toLp 2 fun i : Fin (m + 1) => if i.1 = 0 then 1 else 0
  have heqPt_norm : ‖eqPt‖ = 1 := by
    have hsq : ‖eqPt‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : (∑ i : Fin (m + 1), ‖eqPt i‖ ^ 2) = 1 := by
        rw [Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp [eqPt]
        · intro i _ hi
          have hne : i.1 ≠ 0 := fun h => hi (Fin.ext h)
          simp [eqPt, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      exact hsum
    nlinarith [norm_nonneg eqPt]
  have heqPt_cb : eqPt ∈ Metric.closedBall (0 : Euc (m + 1)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, heqPt_norm]
  let eqS : S := ⟨stereoChartPlus (m + 1) 1 eqPt, stereographicSphereEmb_mem_sphere (m + 1) zero_lt_one eqPt⟩
  have hminus_eq : stereoChartMinus (m + 1) 1 (-eqPt) = stereoChartPlus (m + 1) 1 eqPt := by
    ext i
    unfold stereoChartMinus stereoChartPlus stereographicSphereEmb
    by_cases h : i.1 < m + 1
    · simp only [PiLp.neg_apply, h, ↓reduceDIte, norm_neg, heqPt_norm]
      ring
    · simp only [PiLp.neg_apply, h, ↓reduceDIte, norm_neg, heqPt_norm]
      ring
  have hjoin_plus : ∀ u : Euc (m + 1), Joined south
      ⟨stereoChartPlus (m + 1) 1 u, stereographicSphereEmb_mem_sphere (m + 1) zero_lt_one u⟩ := fun u =>
    ⟨{ toFun := fun t => ⟨stereoChartPlus (m + 1) 1 ((t : ℝ) • u),
          stereographicSphereEmb_mem_sphere (m + 1) zero_lt_one _⟩
       continuous_toFun := ((contDiff_stereographicSphereEmb (m + 1) 1).continuous.comp
         (continuous_subtype_val.smul continuous_const)).subtype_mk _
       source' := by apply Subtype.ext; simp [south]
       target' := by apply Subtype.ext; simp }⟩
  have hjoin_minus : ∀ u : Euc (m + 1), Joined eqS
      ⟨stereoChartMinus (m + 1) 1 u, stereoChartMinus_mem_sphere (m + 1) zero_lt_one u⟩ := fun u =>
    ⟨{ toFun := fun t => ⟨stereoChartMinus (m + 1) 1 ((1 - (t : ℝ)) • (-eqPt) + (t : ℝ) • u),
          stereoChartMinus_mem_sphere (m + 1) zero_lt_one _⟩
       continuous_toFun := ((contDiff_stereoChartMinus (m + 1) 1).continuous.comp
         (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
           (continuous_subtype_val.smul continuous_const))).subtype_mk _
       source' := by apply Subtype.ext; simp [eqS, hminus_eq]
       target' := by apply Subtype.ext; simp }⟩
  have hjoin_any : ∀ x : S, Joined south x := fun x => by
    have hx : x.1 ∈ Metric.sphere (0 : Euc (m + 2)) 1 := x.2
    rw [hS_eq] at hx
    rcases hx with ⟨u, _, hu⟩ | ⟨u, _, hu⟩
    · have hEq : x = ⟨stereoChartPlus (m + 1) 1 u, stereographicSphereEmb_mem_sphere (m + 1) zero_lt_one u⟩ :=
        Subtype.ext hu.symm
      rw [hEq]; exact hjoin_plus u
    · have hEq : x = ⟨stereoChartMinus (m + 1) 1 u, stereoChartMinus_mem_sphere (m + 1) zero_lt_one u⟩ :=
        Subtype.ext hu.symm
      rw [hEq]; exact (hjoin_plus eqPt).trans (hjoin_minus u)
  exact PathConnectedSpace.mk ⟨south⟩ fun x y => (hjoin_any x).symm.trans (hjoin_any y)

/-- Explicit homeomorphism from the upper open hemisphere `{x ∈ S^{m+1} | -1/2 < x_{last}}`
to the open Euclidean ball `Metric.ball (0 : Euc (m + 1)) (Real.sqrt 3)` (via stereographic
projection from the south pole!), proving contractibility of BOTH open hemispheres! -/
def openHemisphereHomeoBall (m : ℕ) :
    {x : Metric.sphere (0 : Euc (m + 2)) 1 // -(1 / 2 : ℝ) < x.1 (Fin.last (m + 1))} ≃ₜ
      Metric.ball (0 : Euc (m + 1)) (Real.sqrt 3) := by
  have hsqrt3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let fwd : {x : Metric.sphere (0 : Euc (m + 2)) 1 // -(1 / 2 : ℝ) < x.1 (Fin.last (m + 1))} →
      Metric.ball (0 : Euc (m + 1)) (Real.sqrt 3) := fun x =>
    ⟨WithLp.toLp 2 fun j : Fin (m + 1) => x.1.1 j.castSucc / (1 + x.1.1 (Fin.last (m + 1))), by
      rw [Metric.mem_ball, dist_zero_right]
      have hden_pos : 0 < 1 + x.1.1 (Fin.last (m + 1)) := by linarith [x.2]
      have hnorm1 : ‖x.1.1‖ ^ 2 = 1 := by
        have h : ‖x.1.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.1.2
        rw [h, one_pow]
      have hsum_x : (∑ j : Fin (m + 1), (x.1.1 j.castSucc) ^ 2) + (x.1.1 (Fin.last (m + 1))) ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hnorm1
        simpa [Real.norm_eq_abs, sq_abs] using hnorm1
      have hsq : ‖(WithLp.toLp 2 fun j : Fin (m + 1) => x.1.1 j.castSucc / (1 + x.1.1 (Fin.last (m + 1))) :
          Euc (m + 1))‖ ^ 2 = (1 - x.1.1 (Fin.last (m + 1))) / (1 + x.1.1 (Fin.last (m + 1))) := by
        rw [EuclideanSpace.norm_sq_eq]
        have h1 : (∑ j : Fin (m + 1), ‖x.1.1 j.castSucc / (1 + x.1.1 (Fin.last (m + 1)))‖ ^ 2) =
            (∑ j : Fin (m + 1), (x.1.1 j.castSucc) ^ 2) / (1 + x.1.1 (Fin.last (m + 1))) ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Real.norm_eq_abs, sq_abs, div_pow]
        change (∑ j : Fin (m + 1), ‖x.1.1 j.castSucc / (1 + x.1.1 (Fin.last (m + 1)))‖ ^ 2) = _
        rw [h1]
        have hnum : (∑ j : Fin (m + 1), (x.1.1 j.castSucc) ^ 2) =
            (1 - x.1.1 (Fin.last (m + 1))) * (1 + x.1.1 (Fin.last (m + 1))) := by linarith
        rw [hnum]
        have hne : 1 + x.1.1 (Fin.last (m + 1)) ≠ 0 := hden_pos.ne'
        field_simp
      have hlt3 : (1 - x.1.1 (Fin.last (m + 1))) / (1 + x.1.1 (Fin.last (m + 1))) < 3 := by
        rw [div_lt_iff₀ hden_pos]; linarith [x.2]
      nlinarith [norm_nonneg (WithLp.toLp 2 fun j : Fin (m + 1) =>
        x.1.1 j.castSucc / (1 + x.1.1 (Fin.last (m + 1))) : Euc (m + 1))]⟩
  let bwd : Metric.ball (0 : Euc (m + 1)) (Real.sqrt 3) →
      {x : Metric.sphere (0 : Euc (m + 2)) 1 // -(1 / 2 : ℝ) < x.1 (Fin.last (m + 1))} := fun u =>
    ⟨⟨WithLp.toLp 2 fun i : Fin (m + 2) =>
        if h : i.1 < m + 1 then (2 / (1 + ‖u.1‖ ^ 2)) * u.1 ⟨i.1, h⟩
        else (1 - ‖u.1‖ ^ 2) / (1 + ‖u.1‖ ^ 2), by
      have hden_pos : 0 < 1 + ‖u.1‖ ^ 2 := by positivity
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖(WithLp.toLp 2 fun i : Fin (m + 2) =>
          if h : i.1 < m + 1 then (2 / (1 + ‖u.1‖ ^ 2)) * u.1 ⟨i.1, h⟩
          else (1 - ‖u.1‖ ^ 2) / (1 + ‖u.1‖ ^ 2) : Euc (m + 2))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
        have hsum : (∑ j : Fin (m + 1), ‖(if h : (j.castSucc : Fin (m + 2)).1 < m + 1 then
            (2 / (1 + ‖u.1‖ ^ 2)) * u.1 ⟨(j.castSucc : Fin (m + 2)).1, h⟩
            else (1 - ‖u.1‖ ^ 2) / (1 + ‖u.1‖ ^ 2))‖ ^ 2) =
            (2 / (1 + ‖u.1‖ ^ 2)) ^ 2 * ‖u.1‖ ^ 2 := by
          have hnu : ‖u.1‖ ^ 2 = ∑ j : Fin (m + 1), ‖u.1 j‖ ^ 2 := EuclideanSpace.norm_sq_eq u.1
          conv_rhs => arg 2; rw [hnu]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : (j.castSucc : Fin (m + 2)).1 < m + 1 := j.2
          simp only [hj, ↓reduceDIte, Real.norm_eq_abs, sq_abs]
          have hfin : (⟨(j.castSucc : Fin (m + 2)).1, hj⟩ : Fin (m + 1)) = j := Fin.ext rfl
          rw [hfin]; ring
        have hlast : ‖(if h : (Fin.last (m + 1) : Fin (m + 2)).1 < m + 1 then
            (2 / (1 + ‖u.1‖ ^ 2)) * u.1 ⟨(Fin.last (m + 1) : Fin (m + 2)).1, h⟩
            else (1 - ‖u.1‖ ^ 2) / (1 + ‖u.1‖ ^ 2))‖ ^ 2 =
            ((1 - ‖u.1‖ ^ 2) / (1 + ‖u.1‖ ^ 2)) ^ 2 := by
          have hnot : ¬ (Fin.last (m + 1) : Fin (m + 2)).1 < m + 1 := by simp
          simp only [hnot, ↓reduceDIte, Real.norm_eq_abs, sq_abs]
        change (∑ j : Fin (m + 1), _) + _ = 1
        rw [hsum, hlast]
        have hne : 1 + ‖u.1‖ ^ 2 ≠ 0 := hden_pos.ne'
        field_simp; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 fun i : Fin (m + 2) =>
        if h : i.1 < m + 1 then (2 / (1 + ‖u.1‖ ^ 2)) * u.1 ⟨i.1, h⟩
        else (1 - ‖u.1‖ ^ 2) / (1 + ‖u.1‖ ^ 2) : Euc (m + 2))]⟩, by
      have hnot : ¬ (Fin.last (m + 1) : Fin (m + 2)).1 < m + 1 := by simp
      change -(1 / 2 : ℝ) < if h : (Fin.last (m + 1) : Fin (m + 2)).1 < m + 1 then _
        else (1 - ‖u.1‖ ^ 2) / (1 + ‖u.1‖ ^ 2)
      simp only [hnot, ↓reduceDIte]
      have hden_pos : 0 < 1 + ‖u.1‖ ^ 2 := by positivity
      have hu_lt : ‖u.1‖ < Real.sqrt 3 := by rw [← dist_zero_right]; exact Metric.mem_ball.mp u.2
      have hu_sq : ‖u.1‖ ^ 2 < 3 := by nlinarith [norm_nonneg u.1]
      rw [lt_div_iff₀ hden_pos]; linarith⟩
  refine
    { toFun := fwd
      invFun := bwd
      left_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext; ext i
        have hden_pos : 0 < 1 + x.1.1 (Fin.last (m + 1)) := by linarith [x.2]
        have hnorm1 : ‖x.1.1‖ ^ 2 = 1 := by
          have h : ‖x.1.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.1.2
          rw [h, one_pow]
        have hsum_x : (∑ j : Fin (m + 1), (x.1.1 j.castSucc) ^ 2) + (x.1.1 (Fin.last (m + 1))) ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hnorm1
          simpa [Real.norm_eq_abs, sq_abs] using hnorm1
        have hsq_fwd : ‖(fwd x).1‖ ^ 2 = (1 - x.1.1 (Fin.last (m + 1))) / (1 + x.1.1 (Fin.last (m + 1))) := by
          rw [EuclideanSpace.norm_sq_eq]
          have h1 : (∑ j : Fin (m + 1), ‖x.1.1 j.castSucc / (1 + x.1.1 (Fin.last (m + 1)))‖ ^ 2) =
              (∑ j : Fin (m + 1), (x.1.1 j.castSucc) ^ 2) / (1 + x.1.1 (Fin.last (m + 1))) ^ 2 := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs, div_pow]
          change (∑ j : Fin (m + 1), ‖x.1.1 j.castSucc / (1 + x.1.1 (Fin.last (m + 1)))‖ ^ 2) = _
          rw [h1]
          have hnum : (∑ j : Fin (m + 1), (x.1.1 j.castSucc) ^ 2) =
              (1 - x.1.1 (Fin.last (m + 1))) * (1 + x.1.1 (Fin.last (m + 1))) := by linarith
          rw [hnum]; have hne : 1 + x.1.1 (Fin.last (m + 1)) ≠ 0 := hden_pos.ne'; field_simp
        have h1u : 1 + ‖(fwd x).1‖ ^ 2 = 2 / (1 + x.1.1 (Fin.last (m + 1))) := by
          rw [hsq_fwd]; have hne : 1 + x.1.1 (Fin.last (m + 1)) ≠ 0 := hden_pos.ne'; field_simp; ring
        have hu1 : 1 - ‖(fwd x).1‖ ^ 2 = 2 * x.1.1 (Fin.last (m + 1)) / (1 + x.1.1 (Fin.last (m + 1))) := by
          rw [hsq_fwd]; have hne : 1 + x.1.1 (Fin.last (m + 1)) ≠ 0 := hden_pos.ne'; field_simp; ring
        refine Fin.lastCases ?_ ?_ i
        · have hnot : ¬ (Fin.last (m + 1) : Fin (m + 2)).1 < m + 1 := by simp
          change (if h : (Fin.last (m + 1) : Fin (m + 2)).1 < m + 1 then _
            else (1 - ‖(fwd x).1‖ ^ 2) / (1 + ‖(fwd x).1‖ ^ 2)) = x.1.1 (Fin.last (m + 1))
          simp only [hnot, ↓reduceDIte, h1u, hu1]
          have hne : 1 + x.1.1 (Fin.last (m + 1)) ≠ 0 := hden_pos.ne'
          field_simp
        · intro j
          have hj : (j.castSucc : Fin (m + 2)).1 < m + 1 := j.2
          change (if h : (j.castSucc : Fin (m + 2)).1 < m + 1 then
            (2 / (1 + ‖(fwd x).1‖ ^ 2)) * (fwd x).1 ⟨(j.castSucc : Fin (m + 2)).1, h⟩ else _) = x.1.1 j.castSucc
          simp only [hj, ↓reduceDIte, h1u]
          change (2 / (2 / (1 + x.1.1 (Fin.last (m + 1))))) *
            (x.1.1 j.castSucc / (1 + x.1.1 (Fin.last (m + 1)))) = x.1.1 j.castSucc
          have hne : 1 + x.1.1 (Fin.last (m + 1)) ≠ 0 := hden_pos.ne'
          field_simp
      right_inv := fun u => by
        apply Subtype.ext; ext j
        have hden_pos : 0 < 1 + ‖u.1‖ ^ 2 := by positivity
        have hnot : ¬ (Fin.last (m + 1) : Fin (m + 2)).1 < m + 1 := by simp
        have hj : (j.castSucc : Fin (m + 2)).1 < m + 1 := j.2
        have hlast : (bwd u).1.1 (Fin.last (m + 1)) = (1 - ‖u.1‖ ^ 2) / (1 + ‖u.1‖ ^ 2) := by
          change (if h : (Fin.last (m + 1) : Fin (m + 2)).1 < m + 1 then _ else _) = _
          simp only [hnot, ↓reduceDIte]
        have hjv : (bwd u).1.1 j.castSucc = (2 / (1 + ‖u.1‖ ^ 2)) * u.1 j := by
          change (if h : (j.castSucc : Fin (m + 2)).1 < m + 1 then _ else _) = _
          simp only [hj, ↓reduceDIte]; rfl
        change (bwd u).1.1 j.castSucc / (1 + (bwd u).1.1 (Fin.last (m + 1))) = u.1 j
        rw [hlast, hjv]
        have hne : 1 + ‖u.1‖ ^ 2 ≠ 0 := hden_pos.ne'
        field_simp; ring
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
        refine ((EuclideanSpace.proj (𝕜 := ℝ) j.castSucc).continuous.comp
          (continuous_subtype_val.comp continuous_subtype_val)).div
          (continuous_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last (m + 1))).continuous.comp
            (continuous_subtype_val.comp continuous_subtype_val)))
          fun x => (by linarith [x.2] : 1 + x.1.1 (Fin.last (m + 1)) ≠ 0)
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        refine (EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
        have hden : Continuous (fun u : Metric.ball (0 : Euc (m + 1)) (Real.sqrt 3) => 1 + ‖u.1‖ ^ 2) :=
          continuous_const.add ((continuous_norm.comp continuous_subtype_val).pow 2)
        have hne : ∀ u : Metric.ball (0 : Euc (m + 1)) (Real.sqrt 3), 1 + ‖u.1‖ ^ 2 ≠ 0 := fun _ => by positivity
        by_cases h : i.1 < m + 1
        · simp only [h, ↓reduceDIte]
          exact (continuous_const.div hden hne).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, h⟩ : Fin (m + 1))).continuous.comp continuous_subtype_val)
        · simp only [h, ↓reduceDIte]
          exact (continuous_const.sub ((continuous_norm.comp continuous_subtype_val).pow 2)).div hden hne }

/-- Explicit homeomorphism from the equatorial band `{x ∈ S^{m+1} | -1/2 < x_{last} < 1/2}`
to `Metric.sphere (0 : Euc (m + 1)) 1 × Set.Ioo (-(1/2) : ℝ) (1/2)`! -/
def sphereEquatorHomeoProd (m : ℕ) :
    {x : Metric.sphere (0 : Euc (m + 2)) 1 //
      -(1 / 2 : ℝ) < x.1 (Fin.last (m + 1)) ∧ x.1 (Fin.last (m + 1)) < 1 / 2} ≃ₜ
      (Metric.sphere (0 : Euc (m + 1)) 1 × Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
  let proj : Euc (m + 2) →L[ℝ] Euc (m + 1) :=
    (LinearMap.mk
      (AddHom.mk (fun z : Euc (m + 2) => WithLp.toLp 2 fun j : Fin (m + 1) => z j.castSucc)
        (fun _ _ => by ext j; rfl))
      (fun _ _ => by ext j; rfl)).toContinuousLinearMap
  have hproj_norm_sq : ∀ x : Metric.sphere (0 : Euc (m + 2)) 1,
      ‖proj x.1‖ ^ 2 = 1 - (x.1 (Fin.last (m + 1))) ^ 2 := fun x => by
    have hnorm1 : ‖x.1‖ ^ 2 = 1 := by
      have h : ‖x.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2
      rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hnorm1
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : (∑ j : Fin (m + 1), ‖(proj x.1) j‖ ^ 2) = ∑ j : Fin (m + 1), ‖x.1 j.castSucc‖ ^ 2 := rfl
    rw [h1]
    have hlast : ‖x.1 (Fin.last (m + 1))‖ ^ 2 = (x.1 (Fin.last (m + 1))) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
    linarith
  have hproj_pos : ∀ x : {x : Metric.sphere (0 : Euc (m + 2)) 1 //
      -(1 / 2 : ℝ) < x.1 (Fin.last (m + 1)) ∧ x.1 (Fin.last (m + 1)) < 1 / 2},
      0 < ‖proj x.1.1‖ := fun x => by
    have hsq := hproj_norm_sq x.1
    have hlt : (x.1.1 (Fin.last (m + 1))) ^ 2 < 1 / 4 := by nlinarith [x.2.1, x.2.2]
    nlinarith [norm_nonneg (proj x.1.1)]
  let fwd : {x : Metric.sphere (0 : Euc (m + 2)) 1 //
      -(1 / 2 : ℝ) < x.1 (Fin.last (m + 1)) ∧ x.1 (Fin.last (m + 1)) < 1 / 2} →
      Metric.sphere (0 : Euc (m + 1)) 1 × Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := fun x =>
    (⟨‖proj x.1.1‖⁻¹ • proj x.1.1, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (hproj_pos x), inv_mul_cancel₀ (hproj_pos x).ne']⟩,
     ⟨x.1.1 (Fin.last (m + 1)), x.2⟩)
  let bwd : Metric.sphere (0 : Euc (m + 1)) 1 × Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) →
      {x : Metric.sphere (0 : Euc (m + 2)) 1 //
      -(1 / 2 : ℝ) < x.1 (Fin.last (m + 1)) ∧ x.1 (Fin.last (m + 1)) < 1 / 2} := fun p =>
    let r : ℝ := Real.sqrt (1 - p.2.1 ^ 2)
    ⟨⟨WithLp.toLp 2 fun i : Fin (m + 2) =>
        if h : i.1 < m + 1 then r * p.1.1 ⟨i.1, h⟩ else p.2.1, by
      have h1s : 0 < 1 - p.2.1 ^ 2 := by nlinarith [p.2.2.1, p.2.2.2]
      have hy1 : ‖p.1.1‖ ^ 2 = 1 := by
        have h : ‖p.1.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp p.1.2
        rw [h, one_pow]
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖(WithLp.toLp 2 fun i : Fin (m + 2) =>
          if h : i.1 < m + 1 then r * p.1.1 ⟨i.1, h⟩ else p.2.1 : Euc (m + 2))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
        have hsum : (∑ j : Fin (m + 1), ‖(if h : (j.castSucc : Fin (m + 2)).1 < m + 1 then
            r * p.1.1 ⟨(j.castSucc : Fin (m + 2)).1, h⟩ else p.2.1)‖ ^ 2) =
            r ^ 2 * ‖p.1.1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : (j.castSucc : Fin (m + 2)).1 < m + 1 := j.2
          simp only [hj, ↓reduceDIte, Real.norm_eq_abs, sq_abs]
          change (r * p.1.1 j) ^ 2 = _; ring
        have hlast : ‖(if h : (Fin.last (m + 1) : Fin (m + 2)).1 < m + 1 then
            r * p.1.1 ⟨(Fin.last (m + 1) : Fin (m + 2)).1, h⟩ else p.2.1)‖ ^ 2 = p.2.1 ^ 2 := by
          have hnot : ¬ (Fin.last (m + 1) : Fin (m + 2)).1 < m + 1 := by simp
          simp only [hnot, ↓reduceDIte, Real.norm_eq_abs, sq_abs]
        change (∑ j : Fin (m + 1), _) + _ = 1
        rw [hsum, hlast, hy1, mul_one, Real.sq_sqrt h1s.le]; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 fun i : Fin (m + 2) =>
        if h : i.1 < m + 1 then r * p.1.1 ⟨i.1, h⟩ else p.2.1 : Euc (m + 2))]⟩, by
      have hnot : ¬ (Fin.last (m + 1) : Fin (m + 2)).1 < m + 1 := by simp
      change -(1 / 2 : ℝ) < (if h : (Fin.last (m + 1) : Fin (m + 2)).1 < m + 1 then _ else p.2.1) ∧
        (if h : (Fin.last (m + 1) : Fin (m + 2)).1 < m + 1 then _ else p.2.1) < 1 / 2
      simp only [hnot, ↓reduceDIte]
      exact p.2.2⟩
  refine
    { toFun := fwd
      invFun := bwd
      left_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext; ext i
        have hreq : Real.sqrt (1 - (x.1.1 (Fin.last (m + 1))) ^ 2) = ‖proj x.1.1‖ := by
          rw [← hproj_norm_sq x.1, Real.sqrt_sq (norm_nonneg _)]
        refine Fin.lastCases ?_ ?_ i
        · have hnot : ¬ (Fin.last (m + 1) : Fin (m + 2)).1 < m + 1 := by simp
          change (if h : (Fin.last (m + 1) : Fin (m + 2)).1 < m + 1 then _ else x.1.1 (Fin.last (m + 1))) = _
          simp only [hnot, ↓reduceDIte]
        · intro j
          have hj : (j.castSucc : Fin (m + 2)).1 < m + 1 := j.2
          change (if h : (j.castSucc : Fin (m + 2)).1 < m + 1 then
            Real.sqrt (1 - (x.1.1 (Fin.last (m + 1))) ^ 2) *
              (‖proj x.1.1‖⁻¹ • proj x.1.1) ⟨(j.castSucc : Fin (m + 2)).1, h⟩ else _) = x.1.1 j.castSucc
          simp only [hj, ↓reduceDIte, hreq]
          change ‖proj x.1.1‖ * (‖proj x.1.1‖⁻¹ * x.1.1 j.castSucc) = x.1.1 j.castSucc
          rw [← mul_assoc, mul_inv_cancel₀ (hproj_pos x).ne', one_mul]
      right_inv := fun p => by
        have h1s : 0 < 1 - p.2.1 ^ 2 := by nlinarith [p.2.2.1, p.2.2.2]
        have hr_pos : 0 < Real.sqrt (1 - p.2.1 ^ 2) := Real.sqrt_pos.mpr h1s
        have hnot : ¬ (Fin.last (m + 1) : Fin (m + 2)).1 < m + 1 := by simp
        have hlast : (bwd p).1.1 (Fin.last (m + 1)) = p.2.1 := by
          change (if h : (Fin.last (m + 1) : Fin (m + 2)).1 < m + 1 then _ else p.2.1) = p.2.1
          simp only [hnot, ↓reduceDIte]
        have hnorm : ‖proj (bwd p).1.1‖ = Real.sqrt (1 - p.2.1 ^ 2) := by
          have hsq := hproj_norm_sq (bwd p).1
          rw [hlast] at hsq
          have hsq2 : (Real.sqrt (1 - p.2.1 ^ 2)) ^ 2 = 1 - p.2.1 ^ 2 := Real.sq_sqrt h1s.le
          nlinarith [norm_nonneg (proj (bwd p).1.1), hr_pos]
        apply Prod.ext
        · apply Subtype.ext; ext j
          have hj : (j.castSucc : Fin (m + 2)).1 < m + 1 := j.2
          change ‖proj (bwd p).1.1‖⁻¹ * (proj (bwd p).1.1 j) = p.1.1 j
          rw [hnorm]
          have hv : proj (bwd p).1.1 j = Real.sqrt (1 - p.2.1 ^ 2) * p.1.1 j := by
            change (if h : (j.castSucc : Fin (m + 2)).1 < m + 1 then _ else _) = _
            simp only [hj, ↓reduceDIte]; rfl
          rw [hv, ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
        · exact Subtype.ext hlast
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · refine Continuous.subtype_mk ?_ _
          exact ((continuous_norm.comp (proj.continuous.comp
            (continuous_subtype_val.comp continuous_subtype_val))).inv₀
            fun x => (hproj_pos x).ne').smul (proj.continuous.comp
              (continuous_subtype_val.comp continuous_subtype_val))
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last (m + 1))).continuous.comp
            (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        refine (EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
        by_cases h : i.1 < m + 1
        · simp only [h, ↓reduceDIte]
          exact (Real.continuous_sqrt.comp (continuous_const.sub
            ((continuous_subtype_val.comp continuous_snd).pow 2))).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, h⟩ : Fin (m + 1))).continuous.comp
              (continuous_subtype_val.comp continuous_fst))
        · simp only [h, ↓reduceDIte]
          exact continuous_subtype_val.comp continuous_snd }

/-- **Exact Integral Singular Homology of ALL Spheres `S^m := Metric.sphere (0 : Euc (m + 1)) 1`**
(proved by induction on `m : ℕ` via `DiffTop.mayerVietorisShortComplex_shortExact` and
`DiffTop.smallSubcomplex_homotopyEquiv`!):
- `m = 0`: `H_0(S^0; ℤ) ≅ ℤ ⊞ ℤ`, `H_j(S^0; ℤ) = 0` for `j ≠ 0`;
- `m ≥ 1`: `H_0(S^m; ℤ) ≅ ℤ`, `H_m(S^m; ℤ) ≅ ℤ`, and `H_j(S^m; ℤ) = 0` for `j ≠ 0 ∧ j ≠ m`! -/
theorem homology_unitSphere (m : ℕ) :
    (m = 0 →
      Nonempty ((TopCat.toSSet.obj (TopCat.of (Metric.sphere (0 : Euc (m + 1)) 1))).homology ZAb 0 ≅ ZAb ⊞ ZAb) ∧
      ∀ j : ℕ, j ≠ 0 → IsZero ((TopCat.toSSet.obj (TopCat.of (Metric.sphere (0 : Euc (m + 1)) 1))).homology ZAb j)) ∧
    (0 < m →
      Nonempty ((TopCat.toSSet.obj (TopCat.of (Metric.sphere (0 : Euc (m + 1)) 1))).homology ZAb 0 ≅ ZAb) ∧
      Nonempty ((TopCat.toSSet.obj (TopCat.of (Metric.sphere (0 : Euc (m + 1)) 1))).homology ZAb m ≅ ZAb) ∧
      ∀ j : ℕ, j ≠ 0 → j ≠ m →
        IsZero ((TopCat.toSSet.obj (TopCat.of (Metric.sphere (0 : Euc (m + 1)) 1))).homology ZAb j)) := by
  induction m with
  | zero =>
    refine ⟨fun _ => ?_, fun h => (Nat.lt_irrefl 0 h).elim⟩
    -- `S^0 ⊆ Euc 1` is homeomorphic to `Bool` (two points `±1`)!
    let pPos : Metric.sphere (0 : Euc 1) 1 := ⟨WithLp.toLp 2 ![1], by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp⟩
    let pNeg : Metric.sphere (0 : Euc 1) 1 := ⟨WithLp.toLp 2 ![-1], by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp⟩
    have hcases : ∀ x : Metric.sphere (0 : Euc 1) 1, x.1 0 = 1 ∨ x.1 0 = -1 := fun x => by
      have h1 : ‖x.1‖ ^ 2 = 1 := by
        have h : ‖x.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2
        rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at h1
      exact sq_eq_one_iff.mp h1
    have hdisj : Disjoint ({x : Metric.sphere (0 : Euc 1) 1 | 0 < x.1 0})
        ({x : Metric.sphere (0 : Euc 1) 1 | x.1 0 < 0}) :=
      Set.disjoint_left.mpr fun x h1 h2 => by
        change 0 < x.1 0 at h1; change x.1 0 < 0 at h2; linarith
    have hU1_open : IsOpen {x : Metric.sphere (0 : Euc 1) 1 | 0 < x.1 0} :=
      isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_subtype_val)
    have hU2_open : IsOpen {x : Metric.sphere (0 : Euc 1) 1 | x.1 0 < 0} :=
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_subtype_val) continuous_const
    have hcov : {x : Metric.sphere (0 : Euc 1) 1 | 0 < x.1 0} ∪
        {x : Metric.sphere (0 : Euc 1) 1 | x.1 0 < 0} = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_univ, iff_true, Set.mem_ofPred_eq]
      rcases hcases x with h | h <;> [left; right] <;> linarith
    have hC1 := homology_of_contractible (⟨pPos, by change (0 : ℝ) < 1; norm_num⟩ :
        {x : Metric.sphere (0 : Euc 1) 1 | 0 < x.1 0})
      (ContinuousMap.const _ ⟨pPos, by change (0 : ℝ) < 1; norm_num⟩)
      (fun ⟨x, hx⟩ => Subtype.ext (Subtype.ext (by
        ext i; fin_cases i
        rcases hcases x with h | h
        · exact h.symm
        · change 0 < x.1 0 at hx; linarith)))
      (fun _ => rfl)
    have hC2 := homology_of_contractible (⟨pNeg, by change (-1 : ℝ) < 0; norm_num⟩ :
        {x : Metric.sphere (0 : Euc 1) 1 | x.1 0 < 0})
      (ContinuousMap.const _ ⟨pNeg, by change (-1 : ℝ) < 0; norm_num⟩)
      (fun ⟨x, hx⟩ => Subtype.ext (Subtype.ext (by
        ext i; fin_cases i
        rcases hcases x with h | h
        · change x.1 0 < 0 at hx; linarith
        · exact h.symm)))
      (fun _ => rfl)
    let eC := chainComplexIso_clopen_binary hU1_open hU2_open hcov hdisj
    constructor
    · exact ⟨(((HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ) 0).mapIso eC).symm.trans
        (homologyBiprodIso _ _ 0)).trans (biprod.mapIso hC1.2.some hC2.2.some)⟩
    · intro j hj
      have hZb : IsZero (((TopCat.toSSet.obj (TopCat.of {x : Metric.sphere (0 : Euc 1) 1 | 0 < x.1 0})).homology ZAb j) ⊞
          ((TopCat.toSSet.obj (TopCat.of {x : Metric.sphere (0 : Euc 1) 1 | x.1 0 < 0})).homology ZAb j)) := by
        rw [IsZero.iff_id_eq_zero]
        apply biprod.hom_ext
        · rw [Category.id_comp, Limits.zero_comp]; exact (hC1.1 j hj).eq_of_tgt _ _
        · rw [Category.id_comp, Limits.zero_comp]; exact (hC2.1 j hj).eq_of_tgt _ _
      exact IsZero.of_iso hZb
        (((HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ) j).mapIso eC).symm.trans
          (homologyBiprodIso _ _ j))
  | succ m ih =>
    refine ⟨fun h => absurd h (Nat.succ_ne_zero m), fun _ => ?_⟩
    let S := Metric.sphere (0 : Euc (m + 2)) 1
    let ST : TopCat.{0} := TopCat.of S
    let U₁ : Set S := {x | -(1 / 2 : ℝ) < x.1 (Fin.last (m + 1))}
    let U₂ : Set S := {x | x.1 (Fin.last (m + 1)) < 1 / 2}
    have hU₁_open : IsOpen U₁ :=
      isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last (m + 1))).continuous.comp continuous_subtype_val)
    have hU₂_open : IsOpen U₂ :=
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last (m + 1))).continuous.comp continuous_subtype_val) continuous_const
    -- Contractibility of `U₁` and `U₂` via `openHemisphereHomeoBall`!
    have hball_c := homology_of_convex_nonempty (convex_ball (0 : Euc (m + 1)) (Real.sqrt 3))
      (Metric.mem_ball_self (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)))
    let eU₁ : U₁ ≃ₜ Metric.ball (0 : Euc (m + 1)) (Real.sqrt 3) := openHemisphereHomeoBall m
    let eU₂ : U₂ ≃ₜ U₁ :=
      { toFun := fun x => ⟨⟨-x.1.1, by
            rw [Metric.mem_sphere, dist_zero_right, norm_neg, ← dist_zero_right]
            exact Metric.mem_sphere.mp x.1.2⟩,
          by
            have hx : x.1.1 (Fin.last (m + 1)) < 1 / 2 := x.2
            change -(1 / 2 : ℝ) < -(x.1.1 (Fin.last (m + 1))); linarith⟩
        invFun := fun y => ⟨⟨-y.1.1, by
            rw [Metric.mem_sphere, dist_zero_right, norm_neg, ← dist_zero_right]
            exact Metric.mem_sphere.mp y.1.2⟩,
          by
            have hy : -(1 / 2 : ℝ) < y.1.1 (Fin.last (m + 1)) := y.2
            change -(y.1.1 (Fin.last (m + 1))) < 1 / 2; linarith⟩
        left_inv := fun x => Subtype.ext (Subtype.ext (neg_neg _))
        right_inv := fun y => Subtype.ext (Subtype.ext (neg_neg _))
        continuous_toFun := continuous_induced_rng.mpr (continuous_induced_rng.mpr
          (continuous_subtype_val.comp continuous_subtype_val).neg)
        continuous_invFun := continuous_induced_rng.mpr (continuous_induced_rng.mpr
          (continuous_subtype_val.comp continuous_subtype_val).neg) }
    have hU₁_hom : ∀ j : ℕ, (TopCat.toSSet.obj (TopCat.of U₁)).homology ZAb j ≅
        (TopCat.toSSet.obj (TopCat.of (Metric.ball (0 : Euc (m + 1)) (Real.sqrt 3)))).homology ZAb j :=
      fun j => (SSet.homologyFunctor ZAb j).mapIso (TopCat.toSSet.mapIso (TopCat.isoOfHomeo eU₁))
    have hU₂_hom : ∀ j : ℕ, (TopCat.toSSet.obj (TopCat.of U₂)).homology ZAb j ≅
        (TopCat.toSSet.obj (TopCat.of U₁)).homology ZAb j :=
      fun j => (SSet.homologyFunctor ZAb j).mapIso (TopCat.toSSet.mapIso (TopCat.isoOfHomeo eU₂))
    have hU₁_zero : ∀ j ≠ 0, IsZero ((TopCat.toSSet.obj (TopCat.of U₁)).homology ZAb j) := fun j hj =>
      IsZero.of_iso (hball_c.1 j hj) (hU₁_hom j)
    have hU₂_zero : ∀ j ≠ 0, IsZero ((TopCat.toSSet.obj (TopCat.of U₂)).homology ZAb j) := fun j hj =>
      IsZero.of_iso (hU₁_zero j hj) (hU₂_hom j)
    -- Homotopy equivalence `U₁ ∩ U₂ ≃_h S^m` via `sphereEquatorHomeoProd`!
    let eInt : (U₁ ∩ U₂ : Set S) ≃ₜ (Metric.sphere (0 : Euc (m + 1)) 1 × Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) :=
      sphereEquatorHomeoProd m
    let fInt : C((U₁ ∩ U₂ : Set S), Metric.sphere (0 : Euc (m + 1)) 1) :=
      ⟨fun x => (eInt x).1, continuous_fst.comp eInt.continuous⟩
    let gInt : C(Metric.sphere (0 : Euc (m + 1)) 1, (U₁ ∩ U₂ : Set S)) :=
      ⟨fun y => eInt.symm (y, ⟨0, by norm_num, by norm_num⟩),
        eInt.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩
    let hfgInt : (gInt.comp fInt).Homotopy (ContinuousMap.id _) :=
      { toFun := fun p => eInt.symm ((eInt p.2).1, ⟨(p.1 : ℝ) * (eInt p.2).2.1,
          by nlinarith [p.1.2.1, p.1.2.2, (eInt p.2).2.2.1, (eInt p.2).2.2.2],
          by nlinarith [p.1.2.1, p.1.2.2, (eInt p.2).2.2.1, (eInt p.2).2.2.2]⟩)
        continuous_toFun := eInt.symm.continuous.comp
          ((continuous_fst.comp (eInt.continuous.comp continuous_snd)).prodMk
            (((continuous_subtype_val.comp continuous_fst).mul
              (continuous_subtype_val.comp (continuous_snd.comp (eInt.continuous.comp continuous_snd)))).subtype_mk _))
        map_zero_left := fun x => by simp [gInt, fInt]
        map_one_left := fun x => by
          have h1 : (⟨((1 : unitInterval) : ℝ) * (eInt x).2.1,
              by nlinarith [(1 : unitInterval).2.1, (1 : unitInterval).2.2, (eInt x).2.2.1, (eInt x).2.2.2],
              by nlinarith [(1 : unitInterval).2.1, (1 : unitInterval).2.2, (eInt x).2.2.1, (eInt x).2.2.2]⟩ :
              Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) = (eInt x).2 := Subtype.ext (by simp)
          change eInt.symm ((eInt x).1, _) = x
          rw [h1, Prod.mk.eta, eInt.symm_apply_apply] }
    let hgfInt : (fInt.comp gInt).Homotopy (ContinuousMap.id _) :=
      { toFun := fun p => p.2
        continuous_toFun := continuous_snd
        map_zero_left := fun y => by simp [fInt, gInt]
        map_one_left := fun _ => rfl }
    let hInt_iso : ∀ j : ℕ, (TopCat.toSSet.obj (TopCat.of (U₁ ∩ U₂ : Set S))).homology ZAb j ≅
        (TopCat.toSSet.obj (TopCat.of (Metric.sphere (0 : Euc (m + 1)) 1))).homology ZAb j :=
      fun j => homologyIso_of_homotopyEquiv fInt gInt hfgInt hgfInt j
    -- Set up Mayer–Vietoris for `S₁ = subsetSubcomplex U₁`, `S₂ = subsetSubcomplex U₂`!
    let S₁ : (TopCat.toSSet.obj ST).Subcomplex := DiffTop.subsetSubcomplex U₁
    let S₂ : (TopCat.toSSet.obj ST).Subcomplex := DiffTop.subsetSubcomplex U₂
    have hS_inf : DiffTop.subsetSubcomplex (X := ST) (U₁ ∩ U₂) = S₁ ⊓ S₂ := by
      ext k σ; exact Set.subset_inter_iff
    let cov : Bool → Set ST := fun b => if b then U₁ else U₂
    have hcov : (⋃ b : Bool, interior (cov b)) = Set.univ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : -(1 / 2 : ℝ) < x.1 (Fin.last (m + 1))
      · refine ⟨true, ?_⟩
        change x ∈ interior U₁; rw [hU₁_open.interior_eq]; exact hx
      · refine ⟨false, ?_⟩
        change x ∈ interior U₂; rw [hU₂_open.interior_eq]
        change x.1 (Fin.last (m + 1)) < 1 / 2; linarith
    have hSU : DiffTop.smallSubcomplex cov = S₁ ⊔ S₂ := by
      ext k σ
      change (∃ b : Bool, Set.range (TopCat.toSSetObjEquiv ST k σ) ⊆ cov b) ↔
        (Set.range (TopCat.toSSetObjEquiv ST k σ) ⊆ U₁ ∨ Set.range (TopCat.toSSetObjEquiv ST k σ) ⊆ U₂)
      constructor
      · rintro ⟨b, hb⟩; cases b <;> [exact Or.inr hb; exact Or.inl hb]
      · rintro (h | h); exact ⟨true, h⟩; exact ⟨false, h⟩
    have hMV := DiffTop.mayerVietorisShortComplex_shortExact S₁ S₂
    let eS₁ : ∀ j, S₁.toSSet.homology ZAb j ≅ (TopCat.toSSet.obj (TopCat.of U₁)).homology ZAb j :=
      fun j => ((SSet.homologyFunctor ZAb j).mapIso (DiffTop.toSSetSubsetIso (X := ST) U₁)).symm
    let eS₂ : ∀ j, S₂.toSSet.homology ZAb j ≅ (TopCat.toSSet.obj (TopCat.of U₂)).homology ZAb j :=
      fun j => ((SSet.homologyFunctor ZAb j).mapIso (DiffTop.toSSetSubsetIso (X := ST) U₂)).symm
    let eSinf : ∀ j, (S₁ ⊓ S₂).toSSet.homology ZAb j ≅
        (TopCat.toSSet.obj (TopCat.of (U₁ ∩ U₂ : Set S))).homology ZAb j :=
      fun j => ((SSet.homologyFunctor ZAb j).mapIso
        ((DiffTop.toSSetSubsetIso (X := ST) (U₁ ∩ U₂)).trans (SSet.Subcomplex.eqToIso hS_inf))).symm
    let eSsup : ∀ j, (S₁ ⊔ S₂).toSSet.homology ZAb j ≅
        (TopCat.toSSet.obj ST).homology ZAb j := fun j =>
      ((SSet.homologyFunctor ZAb j).mapIso (SSet.Subcomplex.eqToIso hSU.symm)).trans
        ((DiffTop.smallSubcomplex_homotopyEquiv cov hcov).toHomologyIso j)
    have hMid_zero : ∀ j ≠ 0, IsZero ((DiffTop.mayerVietorisShortComplex S₁ S₂).X₂.homology j) := fun j hj => by
      have hZ1 : IsZero (S₁.toSSet.homology ZAb j) := IsZero.of_iso (hU₁_zero j hj) (eS₁ j)
      have hZ2 : IsZero (S₂.toSSet.homology ZAb j) := IsZero.of_iso (hU₂_zero j hj) (eS₂ j)
      have hZb : IsZero (S₁.toSSet.homology ZAb j ⊞ S₂.toSSet.homology ZAb j) := by
        rw [IsZero.iff_id_eq_zero]
        apply biprod.hom_ext
        · rw [Category.id_comp, Limits.zero_comp]; exact hZ1.eq_of_tgt _ _
        · rw [Category.id_comp, Limits.zero_comp]; exact hZ2.eq_of_tgt _ _
      exact IsZero.of_iso hZb (homologyBiprodIso (S₁.toSSet.chainComplex ZAb) (S₂.toSSet.chainComplex ZAb) j)
    -- Connecting isomorphism `H_j(S^{m+1}) ≅ H_{j-1}(S^m)` for ALL `j ≥ 2`!
    have hConnIso : ∀ k : ℕ,
        (TopCat.toSSet.obj ST).homology ZAb (k + 2) ≅
          (TopCat.toSSet.obj (TopCat.of (Metric.sphere (0 : Euc (m + 1)) 1))).homology ZAb (k + 1) := by
      intro k
      have hisoδ : IsIso (hMV.δ (k + 2) (k + 1) rfl) :=
        isIso_of_exact_between_zeros
          (hMV.comp_δ (k + 2) (k + 1) rfl)
          (hMV.δ_comp (k + 2) (k + 1) rfl)
          (hMV.homology_exact₃ (k + 2) (k + 1) rfl)
          (hMV.homology_exact₁ (k + 2) (k + 1) rfl)
          (hMid_zero (k + 2) (by omega))
          (hMid_zero (k + 1) (by omega))
      exact (eSsup (k + 2)).symm.trans ((asIso (hMV.δ (k + 2) (k + 1) rfl)).trans
        ((eSinf (k + 1)).trans (hInt_iso (k + 1))))
    -- Degree 0: `S^{m+1}` is path-connected, so `H_0(S^{m+1}) ≅ ZAb`!
    have hPC_ST : PathConnectedSpace ST := pathConnectedSpace_unitSphere_succ m
    have : IsIso ((TopCat.toSSet.obj ST).homology₀ε ZAb) :=
      @isIso_homology₀ε_of_pathConnected ST hPC_ST
    have hH0 : Nonempty ((TopCat.toSSet.obj ST).homology ZAb 0 ≅ ZAb) :=
      ⟨asIso ((TopCat.toSSet.obj ST).homology₀ε ZAb)⟩
    -- Degree 1: exact sequence `0 → H_1(S₁ ⊔ S₂) →[δ] H_0(S₁ ⊓ S₂) →[f_*] H_0(S₁) ⊞ H_0(S₂)`!
    let δ10 : (S₁ ⊔ S₂).toSSet.homology ZAb 1 ⟶ (S₁ ⊓ S₂).toSSet.homology ZAb 0 :=
      hMV.δ 1 0 (by simp)
    have hMV1_inj : Function.Injective δ10 := by
      intro x₁ x₂ hx
      have hsub : δ10 (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
      obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).mp (hMV.homology_exact₃ 1 0 (by simp)) (x₁ - x₂) hsub
      rw [eq_zero_of_isZero (hMid_zero 1 (by omega)) y, map_zero] at hy
      exact sub_eq_zero.mp hy.symm
    let fMV : (S₁ ⊓ S₂).toSSet.chainComplex ZAb ⟶
        S₁.toSSet.chainComplex ZAb ⊞ S₂.toSSet.chainComplex ZAb :=
      (DiffTop.mayerVietorisShortComplex S₁ S₂).f
    let f0 : (S₁ ⊓ S₂).toSSet.homology ZAb 0 ⟶
        (S₁.toSSet.chainComplex ZAb ⊞ S₂.toSSet.chainComplex ZAb).homology 0 :=
      HomologicalComplex.homologyMap fMV 0
    have hMV1_ker : ∀ z : ((S₁ ⊓ S₂).toSSet.homology ZAb 0 : AddCommGrpCat.{0}),
        f0 z = 0 ↔ ∃ x, δ10 x = z := fun z => by
      constructor
      · intro hz; exact (ShortComplex.ab_exact_iff _).mp (hMV.homology_exact₁ 1 0 (by simp)) z hz
      · rintro ⟨x, rfl⟩; exact ConcreteCategory.congr_hom (hMV.δ_comp 1 0 (by simp)) x
    -- Compare `(DiffTop.mayerVietorisShortComplex S₁ S₂).f` on `H_0` with the augmentation maps to `ZAb`!
    have hf0_iff : ∀ z : ((S₁ ⊓ S₂).toSSet.homology ZAb 0 : AddCommGrpCat.{0}),
        f0 z = 0 ↔
        (TopCat.toSSet.obj (TopCat.of (U₁ ∩ U₂ : Set S))).homology₀ε ZAb ((eSinf 0).hom z) = 0 := by
      intro z
      let proj1 : (S₁.toSSet.chainComplex ZAb ⊞ S₂.toSSet.chainComplex ZAb).homology 0 ⟶ S₁.toSSet.homology ZAb 0 :=
        HomologicalComplex.homologyMap biprod.fst 0
      let proj2 : (S₁.toSSet.chainComplex ZAb ⊞ S₂.toSSet.chainComplex ZAb).homology 0 ⟶ S₂.toSSet.homology ZAb 0 :=
        HomologicalComplex.homologyMap biprod.snd 0
      have hproj_eq0 : ∀ w : ((S₁.toSSet.chainComplex ZAb ⊞ S₂.toSSet.chainComplex ZAb).homology 0 : AddCommGrpCat.{0}),
          w = 0 ↔ proj1 w = 0 ∧ proj2 w = 0 := fun w => by
        let eB := homologyBiprodIso (S₁.toSSet.chainComplex ZAb) (S₂.toSSet.chainComplex ZAb) 0
        constructor
        · rintro rfl; exact ⟨map_zero _, map_zero _⟩
        · rintro ⟨h1, h2⟩
          apply (ConcreteCategory.congr_hom eB.hom_inv_id w).symm.trans
          have hbe : eB.hom w = 0 := by
            have htot := ConcreteCategory.congr_hom (biprod.total (X := S₁.toSSet.homology ZAb 0)
              (Y := S₂.toSSet.homology ZAb 0)) (eB.hom w)
            have hf1 : (biprod.fst : S₁.toSSet.homology ZAb 0 ⊞ S₂.toSSet.homology ZAb 0 ⟶ _)
                (eB.hom w) = proj1 w :=
              ConcreteCategory.congr_hom (show eB.hom ≫ biprod.fst = proj1 from biprod.lift_fst _ _) w
            have hf2 : (biprod.snd : S₁.toSSet.homology ZAb 0 ⊞ S₂.toSSet.homology ZAb 0 ⟶ _)
                (eB.hom w) = proj2 w :=
              ConcreteCategory.congr_hom (show eB.hom ≫ biprod.snd = proj2 from biprod.lift_snd _ _) w
            have hsum0 : (biprod.inl : _ ⟶ S₁.toSSet.homology ZAb 0 ⊞ S₂.toSSet.homology ZAb 0)
                ((biprod.fst : _ ⟶ S₁.toSSet.homology ZAb 0) (eB.hom w)) +
              (biprod.inr : _ ⟶ S₁.toSSet.homology ZAb 0 ⊞ S₂.toSSet.homology ZAb 0)
                ((biprod.snd : _ ⟶ S₂.toSSet.homology ZAb 0) (eB.hom w)) = 0 := by
              rw [hf1, hf2, h1, h2, map_zero, map_zero, add_zero]
            exact htot.symm.trans hsum0
          change eB.inv (eB.hom w) = 0
          rw [hbe, map_zero]
      rw [hproj_eq0]
      have hcomp1 : f0 ≫ proj1 =
          SSet.homologyMap (SSet.Subcomplex.homOfLE (inf_le_left : S₁ ⊓ S₂ ≤ S₁)) ZAb 0 := by
        dsimp only [f0, fMV, proj1, DiffTop.mayerVietorisShortComplex]
        rw [← HomologicalComplex.homologyMap_comp, biprod.lift_fst]
      have hcomp2 : f0 ≫ proj2 =
          - SSet.homologyMap (SSet.Subcomplex.homOfLE (inf_le_right : S₁ ⊓ S₂ ≤ S₂)) ZAb 0 := by
        dsimp only [f0, fMV, proj2, DiffTop.mayerVietorisShortComplex]
        rw [← HomologicalComplex.homologyMap_comp, biprod.lift_snd, HomologicalComplex.homologyMap_neg]
      have hsq1 : SSet.homologyMap (SSet.Subcomplex.homOfLE (inf_le_left : S₁ ⊓ S₂ ≤ S₁)) ZAb 0 ≫ (eS₁ 0).hom =
          (eSinf 0).hom ≫ SSet.homologyMap (TopCat.toSSet.map (topSubIncl Set.inter_subset_left)) ZAb 0 := by
        have hinv : (eSinf 0).inv ≫ SSet.homologyMap (SSet.Subcomplex.homOfLE (inf_le_left : S₁ ⊓ S₂ ≤ S₁)) ZAb 0 =
            SSet.homologyMap (TopCat.toSSet.map (topSubIncl Set.inter_subset_left)) ZAb 0 ≫ (eS₁ 0).inv := by
          dsimp only [eSinf, eS₁]
          rw [Iso.symm_inv, Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_hom]
          change SSet.homologyMap _ ZAb 0 ≫ SSet.homologyMap _ ZAb 0 = SSet.homologyMap _ ZAb 0 ≫ SSet.homologyMap _ ZAb 0
          rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp]
          congr 1
        rw [← cancel_epi (eSinf 0).inv, ← Category.assoc, hinv, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      have hsq2 : SSet.homologyMap (SSet.Subcomplex.homOfLE (inf_le_right : S₁ ⊓ S₂ ≤ S₂)) ZAb 0 ≫ (eS₂ 0).hom =
          (eSinf 0).hom ≫ SSet.homologyMap (TopCat.toSSet.map (topSubIncl Set.inter_subset_right)) ZAb 0 := by
        have hinv : (eSinf 0).inv ≫ SSet.homologyMap (SSet.Subcomplex.homOfLE (inf_le_right : S₁ ⊓ S₂ ≤ S₂)) ZAb 0 =
            SSet.homologyMap (TopCat.toSSet.map (topSubIncl Set.inter_subset_right)) ZAb 0 ≫ (eS₂ 0).inv := by
          dsimp only [eSinf, eS₂]
          rw [Iso.symm_inv, Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_hom]
          change SSet.homologyMap _ ZAb 0 ≫ SSet.homologyMap _ ZAb 0 = SSet.homologyMap _ ZAb 0 ≫ SSet.homologyMap _ ZAb 0
          rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp]
          congr 1
        rw [← cancel_epi (eSinf 0).inv, ← Category.assoc, hinv, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      have hPC_ball : PathConnectedSpace (TopCat.of (Metric.ball (0 : Euc (m + 1)) (Real.sqrt 3))) :=
        isPathConnected_iff_pathConnectedSpace.mp
          ((convex_ball (0 : Euc (m + 1)) (Real.sqrt 3)).isPathConnected
            ⟨0, Metric.mem_ball_self (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))⟩)
      have hPC_U₁ : PathConnectedSpace (TopCat.of U₁) :=
        PathConnectedSpace.mk ⟨eU₁.symm ⟨0, Metric.mem_ball_self (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))⟩⟩
          fun x y => by
            obtain ⟨γ⟩ := @PathConnectedSpace.joined _ _ hPC_ball (eU₁ x) (eU₁ y)
            exact ⟨(γ.map eU₁.symm.continuous).cast (eU₁.left_inv x).symm (eU₁.left_inv y).symm⟩
      have hPC_U₂ : PathConnectedSpace (TopCat.of U₂) :=
        PathConnectedSpace.mk ⟨eU₂.symm (eU₁.symm ⟨0, Metric.mem_ball_self (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))⟩)⟩
          fun x y => by
            obtain ⟨γ⟩ := @PathConnectedSpace.joined _ _ hPC_U₁ (eU₂ x) (eU₂ y)
            exact ⟨(γ.map eU₂.symm.continuous).cast (eU₂.left_inv x).symm (eU₂.left_inv y).symm⟩
      have : IsIso ((TopCat.toSSet.obj (TopCat.of U₁)).homology₀ε ZAb) :=
        @isIso_homology₀ε_of_pathConnected (TopCat.of U₁) hPC_U₁
      have : IsIso ((TopCat.toSSet.obj (TopCat.of U₂)).homology₀ε ZAb) :=
        @isIso_homology₀ε_of_pathConnected (TopCat.of U₂) hPC_U₂
      have hε1 : ((TopCat.toSSet.obj (TopCat.of U₁)).homology₀ε ZAb)
          ((eS₁ 0).hom (proj1 (f0 z))) =
          (TopCat.toSSet.obj (TopCat.of (U₁ ∩ U₂ : Set S))).homology₀ε ZAb ((eSinf 0).hom z) := by
        have hc := ConcreteCategory.congr_hom (homologyMap_zero_comp_ε (topSubIncl (Set.inter_subset_left : U₁ ∩ U₂ ⊆ U₁))) ((eSinf 0).hom z)
        change ((TopCat.toSSet.obj (TopCat.of U₁)).homology₀ε ZAb)
          ((eS₁ 0).hom ((f0 ≫ proj1) z)) = _
        rw [hcomp1]
        change ((TopCat.toSSet.obj (TopCat.of U₁)).homology₀ε ZAb)
          ((SSet.homologyMap _ ZAb 0 ≫ (eS₁ 0).hom) z) = _
        rw [hsq1]
        exact hc
      have hε2 : ((TopCat.toSSet.obj (TopCat.of U₂)).homology₀ε ZAb)
          ((eS₂ 0).hom (proj2 (f0 z))) =
          - (TopCat.toSSet.obj (TopCat.of (U₁ ∩ U₂ : Set S))).homology₀ε ZAb ((eSinf 0).hom z) := by
        change ((TopCat.toSSet.obj (TopCat.of U₂)).homology₀ε ZAb)
          ((eS₂ 0).hom ((f0 ≫ proj2) z)) = _
        rw [hcomp2]
        change ((TopCat.toSSet.obj (TopCat.of U₂)).homology₀ε ZAb)
          ((eS₂ 0).hom (-(SSet.homologyMap (SSet.Subcomplex.homOfLE (inf_le_right : S₁ ⊓ S₂ ≤ S₂)) ZAb 0 z))) = _
        rw [map_neg, map_neg]
        congr 1
        change ((TopCat.toSSet.obj (TopCat.of U₂)).homology₀ε ZAb)
          ((SSet.homologyMap _ ZAb 0 ≫ (eS₂ 0).hom) z) = _
        rw [hsq2]
        exact ConcreteCategory.congr_hom
          (homologyMap_zero_comp_ε (topSubIncl (Set.inter_subset_right : U₁ ∩ U₂ ⊆ U₂))) ((eSinf 0).hom z)
      have hinj1 : Function.Injective ((eS₁ 0).hom ≫ (TopCat.toSSet.obj (TopCat.of U₁)).homology₀ε ZAb) :=
        (AddCommGrpCat.mono_iff_injective _).mp inferInstance
      have hinj2 : Function.Injective ((eS₂ 0).hom ≫ (TopCat.toSSet.obj (TopCat.of U₂)).homology₀ε ZAb) :=
        (AddCommGrpCat.mono_iff_injective _).mp inferInstance
      constructor
      · rintro ⟨h1, _⟩
        rw [← hε1, h1, map_zero, map_zero]
      · intro h0
        refine ⟨hinj1 ?_, hinj2 ?_⟩
        · change ((TopCat.toSSet.obj (TopCat.of U₁)).homology₀ε ZAb) ((eS₁ 0).hom _) = _
          rw [hε1, h0, map_zero]
        · change ((TopCat.toSSet.obj (TopCat.of U₂)).homology₀ε ZAb) ((eS₂ 0).hom _) = _
          rw [hε2, h0, neg_zero, map_zero]
    -- Now split `m = 0` (`S¹`) vs `m ≥ 1` (`S^{m+1}`, `m + 1 ≥ 2`)!
    cases m with
    | zero =>
      -- `S¹`: `U₁ ∩ U₂ ≃_h S⁰`, so `H_0(U₁ ∩ U₂) ≅ ZAb ⊞ ZAb` and `ker(ε) ≅ ZAb`!
      refine ⟨hH0, ?_, ?_⟩
      · -- Show `H_1(S¹) ≅ ZAb`!
        have : IsIso ((TopCat.toSSet.obj (TopCat.of PUnit.{1})).homology₀ε ZAb) :=
          @isIso_homology₀ε_of_pathConnected (TopCat.of PUnit.{1}) pathConnectedSpace_punit
        let pPos : Metric.sphere (0 : Euc 1) 1 := ⟨WithLp.toLp 2 ![1], by
          rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp⟩
        let pNeg : Metric.sphere (0 : Euc 1) 1 := ⟨WithLp.toLp 2 ![-1], by
          rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp⟩
        let xPos : (U₁ ∩ U₂ : Set S) := gInt pPos
        let xNeg : (U₁ ∩ U₂ : Set S) := gInt pNeg
        let iPos : TopCat.of PUnit.{1} ⟶ TopCat.of (U₁ ∩ U₂ : Set S) :=
          TopCat.ofHom (ContinuousMap.const _ xPos)
        let iNeg : TopCat.of PUnit.{1} ⟶ TopCat.of (U₁ ∩ U₂ : Set S) :=
          TopCat.ofHom (ContinuousMap.const _ xNeg)
        let ePt : ZAb ≅ (TopCat.toSSet.obj (TopCat.of PUnit.{1})).homology ZAb 0 :=
          (asIso ((TopCat.toSSet.obj (TopCat.of PUnit.{1})).homology₀ε ZAb)).symm
        let genPos : ZAb ⟶ (TopCat.toSSet.obj (TopCat.of (U₁ ∩ U₂ : Set S))).homology ZAb 0 :=
          ePt.hom ≫ SSet.homologyMap (TopCat.toSSet.map iPos) ZAb 0
        let genNeg : ZAb ⟶ (TopCat.toSSet.obj (TopCat.of (U₁ ∩ U₂ : Set S))).homology ZAb 0 :=
          ePt.hom ≫ SSet.homologyMap (TopCat.toSSet.map iNeg) ZAb 0
        have hgenPos_ε : genPos ≫ (TopCat.toSSet.obj (TopCat.of (U₁ ∩ U₂ : Set S))).homology₀ε ZAb = 𝟙 ZAb := by
          dsimp only [genPos]
          rw [Category.assoc, homologyMap_zero_comp_ε]
          exact ePt.hom_inv_id
        have hgenNeg_ε : genNeg ≫ (TopCat.toSSet.obj (TopCat.of (U₁ ∩ U₂ : Set S))).homology₀ε ZAb = 𝟙 ZAb := by
          dsimp only [genNeg]
          rw [Category.assoc, homologyMap_zero_comp_ε]
          exact ePt.hom_inv_id
        have hdiff_ε : (genPos - genNeg) ≫ (TopCat.toSSet.obj (TopCat.of (U₁ ∩ U₂ : Set S))).homology₀ε ZAb = 0 := by
          rw [Preadditive.sub_comp, hgenPos_ε, hgenNeg_ε, sub_self]
        let splitS0 : ZAb ⊞ ZAb ⟶ (TopCat.toSSet.obj (TopCat.of (U₁ ∩ U₂ : Set S))).homology ZAb 0 :=
          biprod.desc genPos genNeg
        let fIntT : TopCat.of (U₁ ∩ U₂ : Set S) ⟶ TopCat.of (Metric.sphere (0 : Euc 1) 1) := TopCat.ofHom fInt
        have hS0_clopen : IsIso (splitS0 ≫ (hInt_iso 0).hom) := by
          let U1' : Set (Metric.sphere (0 : Euc 1) 1) := {x | 0 < x.1 0}
          let U2' : Set (Metric.sphere (0 : Euc 1) 1) := {x | x.1 0 < 0}
          have hcases' : ∀ x : Metric.sphere (0 : Euc 1) 1, x.1 0 = 1 ∨ x.1 0 = -1 := fun x => by
            have h1 : ‖x.1‖ ^ 2 = 1 := by
              have h : ‖x.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2
              rw [h, one_pow]
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at h1
            exact sq_eq_one_iff.mp h1
          have hU1'_open : IsOpen U1' := isOpen_lt continuous_const
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_subtype_val)
          have hU2'_open : IsOpen U2' := isOpen_lt
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_subtype_val) continuous_const
          have hcov' : U1' ∪ U2' = Set.univ := by
            ext x; simp only [Set.mem_union, Set.mem_univ, iff_true, U1', U2', Set.mem_ofPred_eq]
            rcases hcases' x with h | h <;> [left; right] <;> linarith
          have hdisj' : Disjoint U1' U2' := Set.disjoint_left.mpr fun x h1 h2 => by
            change 0 < x.1 0 at h1; change x.1 0 < 0 at h2; linarith
          have hpPos_mem : pPos ∈ U1' := by change (0 : ℝ) < 1; norm_num
          have hpNeg_mem : pNeg ∈ U2' := by change (-1 : ℝ) < 0; norm_num
          let j1 : TopCat.of PUnit.{1} ⟶ TopCat.of U1' := TopCat.ofHom (ContinuousMap.const _ ⟨pPos, hpPos_mem⟩)
          let j2 : TopCat.of PUnit.{1} ⟶ TopCat.of U2' := TopCat.ofHom (ContinuousMap.const _ ⟨pNeg, hpNeg_mem⟩)
          have hPC1 : PathConnectedSpace (TopCat.of U1') :=
            PathConnectedSpace.mk ⟨⟨pPos, hpPos_mem⟩⟩ fun ⟨x, hx⟩ ⟨y, hy⟩ =>
              ⟨(Path.refl (⟨pPos, hpPos_mem⟩ : U1')).cast (Subtype.ext (Subtype.ext (by
                  ext i; fin_cases i; rcases hcases' x with h | h; exact h; change 0 < x.1 0 at hx; linarith)))
                (Subtype.ext (Subtype.ext (by
                  ext i; fin_cases i; rcases hcases' y with h | h; exact h; change 0 < y.1 0 at hy; linarith)))⟩
          have hPC2 : PathConnectedSpace (TopCat.of U2') :=
            PathConnectedSpace.mk ⟨⟨pNeg, hpNeg_mem⟩⟩ fun ⟨x, hx⟩ ⟨y, hy⟩ =>
              ⟨(Path.refl (⟨pNeg, hpNeg_mem⟩ : U2')).cast (Subtype.ext (Subtype.ext (by
                  ext i; fin_cases i; rcases hcases' x with h | h; change x.1 0 < 0 at hx; linarith; exact h)))
                (Subtype.ext (Subtype.ext (by
                  ext i; fin_cases i; rcases hcases' y with h | h; change y.1 0 < 0 at hy; linarith; exact h)))⟩
          have : IsIso (SSet.homologyMap (TopCat.toSSet.map j1) ZAb 0) :=
            @isIso_homologyMap_zero_of_pathConnected _ _ pathConnectedSpace_punit hPC1 j1
          have : IsIso (SSet.homologyMap (TopCat.toSSet.map j2) ZAb 0) :=
            @isIso_homologyMap_zero_of_pathConnected _ _ pathConnectedSpace_punit hPC2 j2
          let eSplit : (TopCat.toSSet.obj (TopCat.of U1')).homology ZAb 0 ⊞
              (TopCat.toSSet.obj (TopCat.of U2')).homology ZAb 0 ≅
              (TopCat.toSSet.obj (TopCat.of (Metric.sphere (0 : Euc 1) 1))).homology ZAb 0 :=
            (homologyBiprodIso
                ((TopCat.toSSet.obj (TopCat.of U1')).chainComplex ZAb)
                ((TopCat.toSSet.obj (TopCat.of U2')).chainComplex ZAb) 0).symm.trans
              ((HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ) 0).mapIso
                (chainComplexIso_clopen_binary hU1'_open hU2'_open hcov' hdisj'))
          have hEq_sp : splitS0 ≫ (hInt_iso 0).hom =
              biprod.map (ePt.hom ≫ SSet.homologyMap (TopCat.toSSet.map j1) ZAb 0)
                (ePt.hom ≫ SSet.homologyMap (TopCat.toSSet.map j2) ZAb 0) ≫ eSplit.hom := by
            apply biprod.hom_ext'
            · rw [biprod.inl_desc_assoc, biprod.inl_map_assoc]
              have hcomp_t : iPos ≫ fIntT = j1 ≫ TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ := by
                ext1; exact (hgfInt.apply_zero pPos).symm.trans (hgfInt.apply_one pPos)
              dsimp only [genPos, hInt_iso, homologyIso_of_homotopyEquiv]
              rw [Category.assoc, Category.assoc]
              refine congrArg (ePt.hom ≫ ·) ?_
              rw [← SSet.homologyMap_comp, ← TopCat.toSSet.map_comp, hcomp_t,
                TopCat.toSSet.map_comp, SSet.homologyMap_comp]
              refine congrArg (SSet.homologyMap (TopCat.toSSet.map j1) ZAb 0 ≫ ·) ?_
              change _ = biprod.inl ≫
                biprod.desc (HomologicalComplex.homologyMap biprod.inl 0)
                  (HomologicalComplex.homologyMap biprod.inr 0) ≫
                HomologicalComplex.homologyMap (biprod.desc
                  (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U1', Metric.sphere (0 : Euc 1) 1)))) ZAb)
                  (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U2', Metric.sphere (0 : Euc 1) 1)))) ZAb)) 0
              rw [biprod.inl_desc_assoc, ← HomologicalComplex.homologyMap_comp, biprod.inl_desc]
            · rw [biprod.inr_desc_assoc, biprod.inr_map_assoc]
              have hcomp_t : iNeg ≫ fIntT = j2 ≫ TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ := by
                ext1; exact (hgfInt.apply_zero pNeg).symm.trans (hgfInt.apply_one pNeg)
              dsimp only [genNeg, hInt_iso, homologyIso_of_homotopyEquiv]
              rw [Category.assoc, Category.assoc]
              refine congrArg (ePt.hom ≫ ·) ?_
              rw [← SSet.homologyMap_comp, ← TopCat.toSSet.map_comp, hcomp_t,
                TopCat.toSSet.map_comp, SSet.homologyMap_comp]
              refine congrArg (SSet.homologyMap (TopCat.toSSet.map j2) ZAb 0 ≫ ·) ?_
              change _ = biprod.inr ≫
                biprod.desc (HomologicalComplex.homologyMap biprod.inl 0)
                  (HomologicalComplex.homologyMap biprod.inr 0) ≫
                HomologicalComplex.homologyMap (biprod.desc
                  (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U1', Metric.sphere (0 : Euc 1) 1)))) ZAb)
                  (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U2', Metric.sphere (0 : Euc 1) 1)))) ZAb)) 0
              rw [biprod.inr_desc_assoc, ← HomologicalComplex.homologyMap_comp, biprod.inr_desc]
          rw [hEq_sp]
          have : IsIso (biprod.map (ePt.hom ≫ SSet.homologyMap (TopCat.toSSet.map j1) ZAb 0)
              (ePt.hom ≫ SSet.homologyMap (TopCat.toSSet.map j2) ZAb 0)) := by
            have : IsIso (ePt.hom ≫ SSet.homologyMap (TopCat.toSSet.map j1) ZAb 0) := inferInstance
            have : IsIso (ePt.hom ≫ SSet.homologyMap (TopCat.toSSet.map j2) ZAb 0) := inferInstance
            exact biprodMap_isIso _ _
          infer_instance
        have hsplit_iso : IsIso splitS0 := IsIso.of_isIso_comp_right splitS0 (hInt_iso 0).hom
        let eS0 : ZAb ⊞ ZAb ≅ (TopCat.toSSet.obj (TopCat.of (U₁ ∩ U₂ : Set S))).homology ZAb 0 :=
          asIso splitS0
        -- Now construct `ZAb ≅ H_1(S₁ ⊔ S₂)` via `hMV.δ 1 0 rfl` onto `ker(ε)`!
        have hker_iff : ∀ w : ((TopCat.toSSet.obj (TopCat.of (U₁ ∩ U₂ : Set S))).homology ZAb 0 : AddCommGrpCat.{0}),
            (TopCat.toSSet.obj (TopCat.of (U₁ ∩ U₂ : Set S))).homology₀ε ZAb w = 0 ↔
            ∃ a : ZAb, (genPos - genNeg) a = w := fun w => by
          constructor
          · intro hw
            let ab := eS0.inv w
            let a : ZAb := (biprod.fst : ZAb ⊞ ZAb ⟶ ZAb) ab
            let b : ZAb := (biprod.snd : ZAb ⊞ ZAb ⟶ ZAb) ab
            have hw_eq : w = genPos a + genNeg b := by
              have h1 := ConcreteCategory.congr_hom eS0.inv_hom_id w
              change eS0.hom ab = w at h1
              have htot := ConcreteCategory.congr_hom (biprod.total (X := ZAb) (Y := ZAb)) ab
              change (biprod.inl : ZAb ⟶ ZAb ⊞ ZAb) a + (biprod.inr : ZAb ⟶ ZAb ⊞ ZAb) b = ab at htot
              rw [← htot, map_add] at h1
              have ha := ConcreteCategory.congr_hom (biprod.inl_desc genPos genNeg) a
              have hb := ConcreteCategory.congr_hom (biprod.inr_desc genPos genNeg) b
              exact h1.symm.trans (congrArg₂ (· + ·) ha hb)
            have hab0 : a + b = (0 : ℤ) := by
              have hε := congrArg ((TopCat.toSSet.obj (TopCat.of (U₁ ∩ U₂ : Set S))).homology₀ε ZAb) hw_eq
              rw [hw, map_add] at hε
              change (0 : ℤ) = (genPos ≫ (TopCat.toSSet.obj _).homology₀ε ZAb) a +
                (genNeg ≫ (TopCat.toSSet.obj _).homology₀ε ZAb) b at hε
              rw [hgenPos_ε, hgenNeg_ε] at hε
              exact hε.symm
            have hb_neg : b = -a := eq_neg_of_add_eq_zero_right hab0
            refine ⟨a, ?_⟩
            rw [hw_eq, hb_neg, map_neg, ← sub_eq_add_neg]; rfl
          · rintro ⟨a, rfl⟩
            exact ConcreteCategory.congr_hom hdiff_ε a
        have hdiff_inj : Function.Injective (genPos - genNeg) := by
          intro a₁ a₂ ha
          have hsub : (genPos - genNeg) (a₁ - a₂) = 0 := by rw [map_sub, ha, sub_self]
          have h1 : (genPos - genNeg) (a₁ - a₂) =
              eS0.hom ((biprod.inl : ZAb ⟶ ZAb ⊞ ZAb) (a₁ - a₂) -
                (biprod.inr : ZAb ⟶ ZAb ⊞ ZAb) (a₁ - a₂)) := by
            conv_rhs => rw [map_sub]
            have ha' := ConcreteCategory.congr_hom (biprod.inl_desc genPos genNeg) (a₁ - a₂)
            have hb' := ConcreteCategory.congr_hom (biprod.inr_desc genPos genNeg) (a₁ - a₂)
            change genPos (a₁ - a₂) - genNeg (a₁ - a₂) = _
            exact congrArg₂ (· - ·) ha'.symm hb'.symm
          rw [h1] at hsub
          have h2 : (biprod.inl : ZAb ⟶ ZAb ⊞ ZAb) (a₁ - a₂) -
              (biprod.inr : ZAb ⟶ ZAb ⊞ ZAb) (a₁ - a₂) = (0 : (ZAb ⊞ ZAb : AddCommGrpCat.{0})) :=
            ((AddCommGrpCat.mono_iff_injective eS0.hom).mp inferInstance) (hsub.trans (map_zero eS0.hom.hom).symm)
          have h3 := congrArg (biprod.fst : ZAb ⊞ ZAb ⟶ ZAb) h2
          rw [map_sub, map_zero] at h3
          change ((biprod.inl : ZAb ⟶ ZAb ⊞ ZAb) ≫ biprod.fst) (a₁ - a₂) -
            ((biprod.inr : ZAb ⟶ ZAb ⊞ ZAb) ≫ biprod.fst) (a₁ - a₂) = 0 at h3
          rw [biprod.inl_fst, biprod.inr_fst] at h3
          change (a₁ - a₂) - 0 = 0 at h3
          exact sub_eq_zero.mp (by simpa using h3)
        -- Lift `genPos - genNeg` through `eSinf 0` and `δ10` to get `ZAb ≃+ H_1(S₁ ⊔ S₂)`!
        have hEx_lift : ∀ a : ZAb, ∃! x : ((S₁ ⊔ S₂).toSSet.homology ZAb 1 : AddCommGrpCat.{0}),
            (eSinf 0).hom (δ10 x) = (genPos - genNeg) a := fun a => by
          have hinv := ConcreteCategory.congr_hom (eSinf 0).inv_hom_id ((genPos - genNeg) a)
          change (eSinf 0).hom ((eSinf 0).inv ((genPos - genNeg) a)) = (genPos - genNeg) a at hinv
          have hz0 : (TopCat.toSSet.obj (TopCat.of (U₁ ∩ U₂ : Set S))).homology₀ε ZAb
              ((eSinf 0).hom ((eSinf 0).inv ((genPos - genNeg) a))) = 0 := by
            rw [hinv]
            exact ConcreteCategory.congr_hom hdiff_ε a
          obtain ⟨x, hx⟩ := (hMV1_ker _).mp ((hf0_iff _).mpr hz0)
          have hx' : (eSinf 0).hom (δ10 x) = (genPos - genNeg) a := by
            rw [hx]; exact hinv
          refine ⟨x, hx', fun y hy => hMV1_inj (((AddCommGrpCat.mono_iff_injective (eSinf 0).hom).mp inferInstance)
            (hy.trans hx'.symm))⟩
        let φ1 : ZAb ⟶ (S₁ ⊔ S₂).toSSet.homology ZAb 1 :=
          AddCommGrpCat.ofHom
            { toFun := fun a => (hEx_lift a).choose
              map_zero' := (hEx_lift 0).unique (hEx_lift 0).choose_spec.1 (by
                change (eSinf 0).hom (δ10 (0 : ((S₁ ⊔ S₂).toSSet.homology ZAb 1 : AddCommGrpCat.{0}))) =
                  (genPos - genNeg) 0
                rw [map_zero, map_zero, map_zero])
              map_add' := fun a b => (hEx_lift (a + b)).unique (hEx_lift (a + b)).choose_spec.1 (by
                have ha := (hEx_lift a).choose_spec.1
                have hb := (hEx_lift b).choose_spec.1
                have h1 := map_add δ10.hom (hEx_lift a).choose (hEx_lift b).choose
                have h2 := map_add (eSinf 0).hom.hom (δ10 (hEx_lift a).choose) (δ10 (hEx_lift b).choose)
                change (eSinf 0).hom (δ10 ((hEx_lift a).choose + (hEx_lift b).choose)) = (genPos - genNeg) (a + b)
                rw [h1, h2, ha, hb, ← map_add]) }
        have hφ1_iso : IsIso φ1 := by
          refine isIso_of_bijective_ab φ1 ?_ ?_
          · intro a₁ a₂ hEq
            have h1 := (hEx_lift a₁).choose_spec.1
            have h2 := (hEx_lift a₂).choose_spec.1
            have h3 : (hEx_lift a₁).choose = (hEx_lift a₂).choose := hEq
            rw [h3] at h1
            exact hdiff_inj (h1.symm.trans h2)
          · intro x
            have h0 : (TopCat.toSSet.obj (TopCat.of (U₁ ∩ U₂ : Set S))).homology₀ε ZAb
                ((eSinf 0).hom (δ10 x)) = 0 :=
              (hf0_iff _).mp ((hMV1_ker _).mpr ⟨x, rfl⟩)
            obtain ⟨a, ha⟩ := (hker_iff _).mp h0
            exact ⟨a, (hEx_lift a).unique (hEx_lift a).choose_spec.1 ha.symm⟩
        exact ⟨(eSsup 1).symm.trans (asIso φ1).symm⟩
      · -- `j ≥ 2` on `S¹`: `H_j(S¹) ≅ H_{j-1}(S⁰) = 0`!
        intro j hj0 hj1
        rcases j with _ | (_ | k)
        · exact absurd rfl hj0
        · exact absurd rfl hj1
        · exact IsZero.of_iso ((ih.1 rfl).2 (k + 1) (by omega)) (hConnIso k)
    | succ m' =>
      -- `S^{m' + 2}`: `U₁ ∩ U₂ ≃_h S^{m' + 1}` is PATH-CONNECTED, so `ε` is an ISOMORPHISM on `H_0(U₁ ∩ U₂)`!
      have hPC_Sm : PathConnectedSpace (TopCat.of (Metric.sphere (0 : Euc (m' + 2)) 1)) :=
        pathConnectedSpace_unitSphere_succ m'
      have : IsIso ((TopCat.toSSet.obj (TopCat.of (Metric.sphere (0 : Euc (m' + 2)) 1))).homology₀ε ZAb) :=
        @isIso_homology₀ε_of_pathConnected _ hPC_Sm
      have hH0_int_inj : Function.Injective ((TopCat.toSSet.obj (TopCat.of (U₁ ∩ U₂ : Set S))).homology₀ε ZAb) := by
        have hcomp : SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom fInt)) ZAb 0 ≫
            (TopCat.toSSet.obj (TopCat.of (Metric.sphere (0 : Euc (m' + 2)) 1))).homology₀ε ZAb =
            (TopCat.toSSet.obj (TopCat.of (U₁ ∩ U₂ : Set S))).homology₀ε ZAb := homologyMap_zero_comp_ε _
        have : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom fInt)) ZAb 0) :=
          inferInstanceAs (IsIso (hInt_iso 0).hom)
        have : IsIso ((TopCat.toSSet.obj (TopCat.of (U₁ ∩ U₂ : Set S))).homology₀ε ZAb) := by
          rw [← hcomp]; infer_instance
        exact (AddCommGrpCat.mono_iff_injective _).mp inferInstance
      have hH1_zero : IsZero ((TopCat.toSSet.obj ST).homology ZAb 1) := by
        have hZ1 : IsZero ((S₁ ⊔ S₂).toSSet.homology ZAb 1) := by
          rw [IsZero.iff_id_eq_zero]
          ext x
          have h0 : (TopCat.toSSet.obj (TopCat.of (U₁ ∩ U₂ : Set S))).homology₀ε ZAb
              ((eSinf 0).hom (δ10 x)) = 0 :=
            (hf0_iff _).mp ((hMV1_ker _).mpr ⟨x, rfl⟩)
          have h1 : (eSinf 0).hom (δ10 x) = 0 := hH0_int_inj (h0.trans (map_zero _).symm)
          have h2 : δ10 x = 0 :=
            ((AddCommGrpCat.mono_iff_injective (eSinf 0).hom).mp inferInstance) (h1.trans (map_zero _).symm)
          exact hMV1_inj (h2.trans (map_zero _).symm)
        exact IsZero.of_iso hZ1 (eSsup 1).symm
      refine ⟨hH0, ⟨(hConnIso m').trans (ih.2 (Nat.succ_pos m')).2.1.some⟩, ?_⟩
      intro j hj0 hjm
      rcases j with _ | (_ | k)
      · exact absurd rfl hj0
      · exact hH1_zero
      · exact IsZero.of_iso ((ih.2 (Nat.succ_pos m')).2.2 (k + 1) (by omega) (by omega)) (hConnIso k)

/-- Inclusion `unitSphere k ⊆ unitDisk k` for every `k : ℕ`. -/
lemma unitSphere_subset_unitDisk (k : ℕ) : DiffTop.unitSphere k ⊆ DiffTop.unitDisk k :=
  Metric.sphere_subset_closedBall

/-- **EXACT SINGULAR HOMOLOGY OF EVERY DISK/SPHERE PAIR `(D^k, S^{k-1})`**:
For EVERY `k : ℕ` and EVERY `j : ℕ`:
1. `j ≠ k → IsZero (relHomology (unitSphere_subset_unitDisk k) j)`, AND
2. `Nonempty (relHomology (unitSphere_subset_unitDisk k) k ≅ ZAb)`! -/
theorem relHomology_unitDisk_sphere (k : ℕ) :
    (∀ j : ℕ, j ≠ k → IsZero (relHomology (unitSphere_subset_unitDisk k) j)) ∧
    Nonempty (relHomology (unitSphere_subset_unitDisk k) k ≅ ZAb) := by
  have hDisk := homology_of_convex_nonempty (convex_closedBall (0 : Euc k) 1)
    (Metric.mem_closedBall_self zero_le_one)
  have hPC_Disk : PathConnectedSpace (TopCat.of (DiffTop.unitDisk k)) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_closedBall (0 : Euc k) 1).isPathConnected ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  cases k with
  | zero =>
    have hS_empty : DiffTop.unitSphere 0 = ∅ := by
      ext x; simp only [DiffTop.unitSphere, Metric.mem_sphere, dist_zero_right,
        Set.mem_empty_iff_false, iff_false]
      rw [Subsingleton.elim x 0, norm_zero]; norm_num
    have hDim0 : (topSSetPair (unitSphere_subset_unitDisk 0)).left.HasDimensionLT 0 :=
      ⟨fun n _ => Set.eq_univ_iff_forall.mpr fun σ => by
        have hmem := ((TopCat.toSSetObjEquiv _ _ σ) (Classical.arbitrary _)).2
        exact False.elim ((Set.ext_iff.mp hS_empty _).mp hmem)⟩
    have hpi : ∀ j, IsIso ((topSSetPair (unitSphere_subset_unitDisk 0)).homologyπ ZAb j) := fun j => by
      have : IsIso ((topSSetPair (unitSphere_subset_unitDisk 0)).chainComplexπ ZAb) :=
        SSetPair.isIso_chainComplexπ _ _
      exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap
        ((topSSetPair (unitSphere_subset_unitDisk 0)).chainComplexπ ZAb) j))
    exact ⟨fun j hj => IsZero.of_iso (hDisk.1 j hj) (asIso ((topSSetPair _).homologyπ ZAb j)).symm,
      ⟨(asIso ((topSSetPair _).homologyπ ZAb 0)).symm.trans hDisk.2.some⟩⟩
  | succ m =>
    let P := topSSetPair (unitSphere_subset_unitDisk (m + 1))
    -- Degree 0: `S^m` is nonempty, `D^{m+1}` is path-connected, so `H_0(S^m) → H_0(D^{m+1})` is EPI,
    -- hence `H_0(D^{m+1}, S^m) = 0`!
    let ptS : DiffTop.unitSphere (m + 1) :=
      ⟨WithLp.toLp 2 fun i : Fin (m + 1) => if i.1 = 0 then 1 else 0, by
        rw [DiffTop.unitSphere, Metric.mem_sphere, dist_zero_right]
        have hsq : ‖(WithLp.toLp 2 fun i : Fin (m + 1) => if i.1 = 0 then (1 : ℝ) else 0 : Euc (m + 1))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          rw [Finset.sum_eq_single (0 : Fin (m + 1))]
          · simp
          · intro i _ hi; have hne : i.1 ≠ 0 := fun h => hi (Fin.ext h); simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        nlinarith [norm_nonneg (WithLp.toLp 2 fun i : Fin (m + 1) => if i.1 = 0 then (1 : ℝ) else 0 : Euc (m + 1))]⟩
    have hepi0 : Epi (SSet.homologyMap P.hom ZAb 0) :=
      @epi_homologyMap_zero_of_nonempty_pathConnected _ _ ptS hPC_Disk (topSubIncl (unitSphere_subset_unitDisk (m + 1)))
    have hH0_zero : IsZero (relHomology (unitSphere_subset_unitDisk (m + 1)) 0) := by
      rw [IsZero.iff_id_eq_zero]
      have : Epi (P.homologyπ ZAb 0) := inferInstance
      rw [← cancel_epi (P.homologyπ ZAb 0), Category.comp_id, Limits.comp_zero]
      rw [← cancel_epi (SSet.homologyMap P.hom ZAb 0), Limits.comp_zero]
      exact P.homologyMap_hom_homologyπ ZAb 0
    -- Degrees `j ≥ 2`: `H_j(D^{m+1}) = 0` and `H_{j-1}(D^{m+1}) = 0`, so `P.homologyδ j (j - 1)` is `IsIso`!
    have hδ_iso : ∀ k : ℕ, IsIso (P.homologyδ ZAb (k + 2) (k + 1) rfl) := fun k =>
      isIso_of_exact_between_zeros
        (P.comp_homologyδ ZAb (k + 2) (k + 1) rfl)
        (P.homologyδ_comp ZAb (k + 2) (k + 1) rfl)
        (P.homology_exact₃ ZAb (k + 2) (k + 1) rfl)
        (P.homology_exact₁ ZAb (k + 2) (k + 1) rfl)
        (hDisk.1 (k + 2) (by omega))
        (hDisk.1 (k + 1) (by omega))
    cases m with
    | zero =>
      -- `k = 1`: `(D^1, S^0)`! `H_1(D^1, S^0) ≅ ker(H_0(S^0) → H_0(D^1)) ≅ ZAb`, and `H_j = 0` for `j ≥ 2`!
      have hS0 := (homology_unitSphere 0).1 rfl
      refine ⟨fun j hj => ?_, ?_⟩
      · rcases j with _ | (_ | r)
        · exact hH0_zero
        · exact absurd rfl hj
        · exact IsZero.of_iso (hS0.2 (r + 1) (by omega))
            (@asIso _ _ _ _ (P.homologyδ ZAb (r + 2) (r + 1) rfl) (hδ_iso r))
      · -- `H_1(D^1, S^0) ≅ ZAb`: exact sequence `0 → H_1(D^1, S^0) →[δ] H_0(S^0) →[i_*] H_0(D^1)`!
        have : IsIso ((TopCat.toSSet.obj (TopCat.of PUnit.{1})).homology₀ε ZAb) :=
          @isIso_homology₀ε_of_pathConnected (TopCat.of PUnit.{1}) pathConnectedSpace_punit
        have : IsIso ((TopCat.toSSet.obj (TopCat.of (DiffTop.unitDisk 1))).homology₀ε ZAb) :=
          @isIso_homology₀ε_of_pathConnected (TopCat.of (DiffTop.unitDisk 1)) hPC_Disk
        let pPos : DiffTop.unitSphere 1 := ⟨WithLp.toLp 2 ![1], by
          rw [DiffTop.unitSphere, Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp⟩
        let pNeg : DiffTop.unitSphere 1 := ⟨WithLp.toLp 2 ![-1], by
          rw [DiffTop.unitSphere, Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp⟩
        let iPos : TopCat.of PUnit.{1} ⟶ TopCat.of (DiffTop.unitSphere 1) := TopCat.ofHom (ContinuousMap.const _ pPos)
        let iNeg : TopCat.of PUnit.{1} ⟶ TopCat.of (DiffTop.unitSphere 1) := TopCat.ofHom (ContinuousMap.const _ pNeg)
        let ePt : ZAb ≅ (TopCat.toSSet.obj (TopCat.of PUnit.{1})).homology ZAb 0 :=
          (asIso ((TopCat.toSSet.obj (TopCat.of PUnit.{1})).homology₀ε ZAb)).symm
        let genPos : ZAb ⟶ (TopCat.toSSet.obj (TopCat.of (DiffTop.unitSphere 1))).homology ZAb 0 :=
          ePt.hom ≫ SSet.homologyMap (TopCat.toSSet.map iPos) ZAb 0
        let genNeg : ZAb ⟶ (TopCat.toSSet.obj (TopCat.of (DiffTop.unitSphere 1))).homology ZAb 0 :=
          ePt.hom ≫ SSet.homologyMap (TopCat.toSSet.map iNeg) ZAb 0
        have hgenPos_ε : genPos ≫ (TopCat.toSSet.obj (TopCat.of (DiffTop.unitSphere 1))).homology₀ε ZAb = 𝟙 ZAb := by
          dsimp only [genPos]; rw [Category.assoc, homologyMap_zero_comp_ε]; exact ePt.hom_inv_id
        have hgenNeg_ε : genNeg ≫ (TopCat.toSSet.obj (TopCat.of (DiffTop.unitSphere 1))).homology₀ε ZAb = 𝟙 ZAb := by
          dsimp only [genNeg]; rw [Category.assoc, homologyMap_zero_comp_ε]; exact ePt.hom_inv_id
        let U1' : Set (DiffTop.unitSphere 1) := {x | 0 < x.1 0}
        let U2' : Set (DiffTop.unitSphere 1) := {x | x.1 0 < 0}
        have hcases' : ∀ x : DiffTop.unitSphere 1, x.1 0 = 1 ∨ x.1 0 = -1 := fun x => by
          have h1 : ‖x.1‖ ^ 2 = 1 := by
            have h : ‖x.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2
            rw [h, one_pow]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at h1
          exact sq_eq_one_iff.mp h1
        have hU1'_open : IsOpen U1' := isOpen_lt continuous_const
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_subtype_val)
        have hU2'_open : IsOpen U2' := isOpen_lt
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_subtype_val) continuous_const
        have hcov' : U1' ∪ U2' = Set.univ := by
          ext x; simp only [Set.mem_union, Set.mem_univ, iff_true, U1', U2', Set.mem_ofPred_eq]
          rcases hcases' x with h | h <;> [left; right] <;> linarith
        have hdisj' : Disjoint U1' U2' := Set.disjoint_left.mpr fun x h1 h2 => by
          change 0 < x.1 0 at h1; change x.1 0 < 0 at h2; linarith
        have hpPos_mem : pPos ∈ U1' := by change (0 : ℝ) < 1; norm_num
        have hpNeg_mem : pNeg ∈ U2' := by change (-1 : ℝ) < 0; norm_num
        let j1 : TopCat.of PUnit.{1} ⟶ TopCat.of U1' := TopCat.ofHom (ContinuousMap.const _ ⟨pPos, hpPos_mem⟩)
        let j2 : TopCat.of PUnit.{1} ⟶ TopCat.of U2' := TopCat.ofHom (ContinuousMap.const _ ⟨pNeg, hpNeg_mem⟩)
        have hPC1 : PathConnectedSpace (TopCat.of U1') :=
          PathConnectedSpace.mk ⟨⟨pPos, hpPos_mem⟩⟩ fun ⟨x, hx⟩ ⟨y, hy⟩ =>
            ⟨(Path.refl (⟨pPos, hpPos_mem⟩ : U1')).cast (Subtype.ext (Subtype.ext (by
                ext i; fin_cases i; rcases hcases' x with h | h; exact h; change 0 < x.1 0 at hx; linarith)))
              (Subtype.ext (Subtype.ext (by
                ext i; fin_cases i; rcases hcases' y with h | h; exact h; change 0 < y.1 0 at hy; linarith)))⟩
        have hPC2 : PathConnectedSpace (TopCat.of U2') :=
          PathConnectedSpace.mk ⟨⟨pNeg, hpNeg_mem⟩⟩ fun ⟨x, hx⟩ ⟨y, hy⟩ =>
            ⟨(Path.refl (⟨pNeg, hpNeg_mem⟩ : U2')).cast (Subtype.ext (Subtype.ext (by
                ext i; fin_cases i; rcases hcases' x with h | h; change x.1 0 < 0 at hx; linarith; exact h)))
              (Subtype.ext (Subtype.ext (by
                ext i; fin_cases i; rcases hcases' y with h | h; change y.1 0 < 0 at hy; linarith; exact h)))⟩
        have : IsIso (SSet.homologyMap (TopCat.toSSet.map j1) ZAb 0) :=
          @isIso_homologyMap_zero_of_pathConnected _ _ pathConnectedSpace_punit hPC1 j1
        have : IsIso (SSet.homologyMap (TopCat.toSSet.map j2) ZAb 0) :=
          @isIso_homologyMap_zero_of_pathConnected _ _ pathConnectedSpace_punit hPC2 j2
        let eSplit : (TopCat.toSSet.obj (TopCat.of U1')).homology ZAb 0 ⊞
            (TopCat.toSSet.obj (TopCat.of U2')).homology ZAb 0 ≅
            (TopCat.toSSet.obj (TopCat.of (DiffTop.unitSphere 1))).homology ZAb 0 :=
          (homologyBiprodIso
              ((TopCat.toSSet.obj (TopCat.of U1')).chainComplex ZAb)
              ((TopCat.toSSet.obj (TopCat.of U2')).chainComplex ZAb) 0).symm.trans
            ((HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ) 0).mapIso
              (chainComplexIso_clopen_binary hU1'_open hU2'_open hcov' hdisj'))
        let splitS0 : ZAb ⊞ ZAb ⟶ (TopCat.toSSet.obj (TopCat.of (DiffTop.unitSphere 1))).homology ZAb 0 :=
          biprod.desc genPos genNeg
        have hsplit_iso : IsIso splitS0 := by
          have hEq_sp : splitS0 =
              biprod.map (ePt.hom ≫ SSet.homologyMap (TopCat.toSSet.map j1) ZAb 0)
                (ePt.hom ≫ SSet.homologyMap (TopCat.toSSet.map j2) ZAb 0) ≫ eSplit.hom := by
            apply biprod.hom_ext'
            · rw [biprod.inl_desc, biprod.inl_map_assoc]
              have hcomp_t : iPos = j1 ≫ TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ := rfl
              dsimp only [genPos]
              rw [hcomp_t, Category.assoc]; congr 1
              rw [TopCat.toSSet.map_comp, SSet.homologyMap_comp]; congr 1
              change _ = biprod.inl ≫
                biprod.desc (HomologicalComplex.homologyMap biprod.inl 0)
                  (HomologicalComplex.homologyMap biprod.inr 0) ≫
                HomologicalComplex.homologyMap (biprod.desc
                  (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U1', DiffTop.unitSphere 1)))) ZAb)
                  (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U2', DiffTop.unitSphere 1)))) ZAb)) 0
              rw [biprod.inl_desc_assoc, ← HomologicalComplex.homologyMap_comp, biprod.inl_desc]
            · rw [biprod.inr_desc, biprod.inr_map_assoc]
              have hcomp_t : iNeg = j2 ≫ TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ := rfl
              dsimp only [genNeg]
              rw [hcomp_t, Category.assoc]; congr 1
              rw [TopCat.toSSet.map_comp, SSet.homologyMap_comp]; congr 1
              change _ = biprod.inr ≫
                biprod.desc (HomologicalComplex.homologyMap biprod.inl 0)
                  (HomologicalComplex.homologyMap biprod.inr 0) ≫
                HomologicalComplex.homologyMap (biprod.desc
                  (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U1', DiffTop.unitSphere 1)))) ZAb)
                  (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U2', DiffTop.unitSphere 1)))) ZAb)) 0
              rw [biprod.inr_desc_assoc, ← HomologicalComplex.homologyMap_comp, biprod.inr_desc]
          rw [hEq_sp]
          have : IsIso (biprod.map (ePt.hom ≫ SSet.homologyMap (TopCat.toSSet.map j1) ZAb 0)
              (ePt.hom ≫ SSet.homologyMap (TopCat.toSSet.map j2) ZAb 0)) := by
            have : IsIso (ePt.hom ≫ SSet.homologyMap (TopCat.toSSet.map j1) ZAb 0) := inferInstance
            have : IsIso (ePt.hom ≫ SSet.homologyMap (TopCat.toSSet.map j2) ZAb 0) := inferInstance
            exact biprodMap_isIso _ _
          infer_instance
        let eS0 := asIso splitS0
        let δ10 : relHomology (unitSphere_subset_unitDisk 1) 1 ⟶
            (TopCat.toSSet.obj (TopCat.of (DiffTop.unitSphere 1))).homology ZAb 0 :=
          P.homologyδ ZAb 1 0 rfl
        have hδ1_inj : Function.Injective δ10 := by
          intro x₁ x₂ hx
          have hsub : δ10 (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
          obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).mp (P.homology_exact₃ ZAb 1 0 rfl) (x₁ - x₂) hsub
          have hy0 : y = 0 := eq_zero_of_isZero (hDisk.1 1 (by omega)) y
          rw [hy0, map_zero] at hy
          exact sub_eq_zero.mp hy.symm
        have hhom0_iff : ∀ w : ((TopCat.toSSet.obj (TopCat.of (DiffTop.unitSphere 1))).homology ZAb 0 : AddCommGrpCat.{0}),
            SSet.homologyMap P.hom ZAb 0 w = 0 ↔
            (TopCat.toSSet.obj (TopCat.of (DiffTop.unitSphere 1))).homology₀ε ZAb w = 0 := fun w => by
          have hε : (TopCat.toSSet.obj (TopCat.of (DiffTop.unitDisk 1))).homology₀ε ZAb
              (SSet.homologyMap P.hom ZAb 0 w) =
              (TopCat.toSSet.obj (TopCat.of (DiffTop.unitSphere 1))).homology₀ε ZAb w :=
            ConcreteCategory.congr_hom (homologyMap_zero_comp_ε (topSubIncl (unitSphere_subset_unitDisk 1))) w
          have hinjD : Function.Injective ((TopCat.toSSet.obj (TopCat.of (DiffTop.unitDisk 1))).homology₀ε ZAb) :=
            (AddCommGrpCat.mono_iff_injective _).mp inferInstance
          constructor
          · intro h0; rw [← hε, h0]; exact map_zero _
          · intro h0; exact hinjD (hε.trans (h0.trans (map_zero _).symm))
        have hdiff_ε : (genPos - genNeg) ≫ (TopCat.toSSet.obj (TopCat.of (DiffTop.unitSphere 1))).homology₀ε ZAb = 0 := by
          rw [Preadditive.sub_comp, hgenPos_ε, hgenNeg_ε, sub_self]
        have hEx_lift : ∀ a : ZAb, ∃! x : (relHomology (unitSphere_subset_unitDisk 1) 1 : AddCommGrpCat.{0}),
            δ10 x = (genPos - genNeg) a := fun a => by
          have h0 : SSet.homologyMap P.hom ZAb 0 ((genPos - genNeg) a) = 0 :=
            (hhom0_iff _).mpr (ConcreteCategory.congr_hom hdiff_ε a)
          obtain ⟨x, hx⟩ := (ShortComplex.ab_exact_iff _).mp (P.homology_exact₁ ZAb 1 0 rfl) _ h0
          exact ⟨x, hx, fun y hy => hδ1_inj (hy.trans hx.symm)⟩
        let φ1 : ZAb ⟶ relHomology (unitSphere_subset_unitDisk 1) 1 :=
          AddCommGrpCat.ofHom
            { toFun := fun a => (hEx_lift a).choose
              map_zero' := (hEx_lift 0).unique (hEx_lift 0).choose_spec.1 (by
                change δ10 (0 : (relHomology (unitSphere_subset_unitDisk 1) 1 : AddCommGrpCat.{0})) =
                  (genPos - genNeg) 0
                rw [map_zero, map_zero])
              map_add' := fun a b => (hEx_lift (a + b)).unique (hEx_lift (a + b)).choose_spec.1 (by
                have ha := (hEx_lift a).choose_spec.1
                have hb := (hEx_lift b).choose_spec.1
                have h1 := map_add δ10.hom (hEx_lift a).choose (hEx_lift b).choose
                change δ10 ((hEx_lift a).choose + (hEx_lift b).choose) = (genPos - genNeg) (a + b)
                rw [h1, ha, hb, ← map_add]) }
        have hφ1_iso : IsIso φ1 := by
          refine isIso_of_bijective_ab φ1 ?_ ?_
          · intro a₁ a₂ hEq
            have h1 := (hEx_lift a₁).choose_spec.1
            have h2 := (hEx_lift a₂).choose_spec.1
            have h3 : (hEx_lift a₁).choose = (hEx_lift a₂).choose := hEq
            rw [h3] at h1
            have hsub : (genPos - genNeg) (a₁ - a₂) = 0 := by rw [map_sub, h1.symm.trans h2, sub_self]
            have h1' : (genPos - genNeg) (a₁ - a₂) =
                eS0.hom ((biprod.inl : ZAb ⟶ ZAb ⊞ ZAb) (a₁ - a₂) -
                  (biprod.inr : ZAb ⟶ ZAb ⊞ ZAb) (a₁ - a₂)) := by
              conv_rhs => rw [map_sub]
              change genPos (a₁ - a₂) - genNeg (a₁ - a₂) = _
              exact congrArg₂ (· - ·)
                (ConcreteCategory.congr_hom (biprod.inl_desc genPos genNeg) (a₁ - a₂)).symm
                (ConcreteCategory.congr_hom (biprod.inr_desc genPos genNeg) (a₁ - a₂)).symm
            rw [h1'] at hsub
            have h2' : (biprod.inl : ZAb ⟶ ZAb ⊞ ZAb) (a₁ - a₂) -
                (biprod.inr : ZAb ⟶ ZAb ⊞ ZAb) (a₁ - a₂) = (0 : (ZAb ⊞ ZAb : AddCommGrpCat.{0})) :=
              ((AddCommGrpCat.mono_iff_injective eS0.hom).mp inferInstance) (hsub.trans (map_zero eS0.hom.hom).symm)
            have h3' := congrArg (biprod.fst : ZAb ⊞ ZAb ⟶ ZAb) h2'
            rw [map_sub, map_zero] at h3'
            change ((biprod.inl : ZAb ⟶ ZAb ⊞ ZAb) ≫ biprod.fst) (a₁ - a₂) -
              ((biprod.inr : ZAb ⟶ ZAb ⊞ ZAb) ≫ biprod.fst) (a₁ - a₂) = 0 at h3'
            rw [biprod.inl_fst, biprod.inr_fst] at h3'
            exact sub_eq_zero.mp (by simpa using h3')
          · intro x
            have h0 : (TopCat.toSSet.obj (TopCat.of (DiffTop.unitSphere 1))).homology₀ε ZAb
                (δ10 x) = 0 :=
              (hhom0_iff _).mp (ConcreteCategory.congr_hom (P.homologyδ_comp ZAb 1 0 rfl) x)
            let w := δ10 x
            let ab := eS0.inv w
            let a : ZAb := (biprod.fst : ZAb ⊞ ZAb ⟶ ZAb) ab
            let b : ZAb := (biprod.snd : ZAb ⊞ ZAb ⟶ ZAb) ab
            have hw_eq : w = genPos a + genNeg b := by
              have h1 := ConcreteCategory.congr_hom eS0.inv_hom_id w
              change eS0.hom ab = w at h1
              have htot := ConcreteCategory.congr_hom (biprod.total (X := ZAb) (Y := ZAb)) ab
              change (biprod.inl : ZAb ⟶ ZAb ⊞ ZAb) a + (biprod.inr : ZAb ⟶ ZAb ⊞ ZAb) b = ab at htot
              rw [← htot, map_add] at h1
              exact h1.symm.trans (congrArg₂ (· + ·)
                (ConcreteCategory.congr_hom (biprod.inl_desc genPos genNeg) a)
                (ConcreteCategory.congr_hom (biprod.inr_desc genPos genNeg) b))
            have hab0 : a + b = (0 : ℤ) := by
              have hε := congrArg ((TopCat.toSSet.obj (TopCat.of (DiffTop.unitSphere 1))).homology₀ε ZAb) hw_eq
              rw [h0, map_add] at hε
              change (0 : ℤ) = (genPos ≫ (TopCat.toSSet.obj _).homology₀ε ZAb) a +
                (genNeg ≫ (TopCat.toSSet.obj _).homology₀ε ZAb) b at hε
              rw [hgenPos_ε, hgenNeg_ε] at hε
              exact hε.symm
            have hwa : (genPos - genNeg) a = w := by
              rw [hw_eq, eq_neg_of_add_eq_zero_right hab0, map_neg, ← sub_eq_add_neg]; rfl
            exact ⟨a, (hEx_lift a).unique (hEx_lift a).choose_spec.1 hwa.symm⟩
        exact ⟨(asIso φ1).symm⟩
    | succ m' =>
      -- `k = m' + 2 ≥ 2`: `S^{m' + 1}` is path-connected, so `H_1(D^{m'+2}, S^{m'+1}) = 0` too!
      have hPC_Sph : PathConnectedSpace (TopCat.of (DiffTop.unitSphere (m' + 2))) :=
        pathConnectedSpace_unitSphere_succ m'
      have hiso0 : IsIso (SSet.homologyMap P.hom ZAb 0) :=
        @isIso_homologyMap_zero_of_pathConnected _ _ hPC_Sph hPC_Disk
          (topSubIncl (unitSphere_subset_unitDisk (m' + 2)))
      have hH1_zero : IsZero (relHomology (unitSphere_subset_unitDisk (m' + 2)) 1) := by
        rw [IsZero.iff_id_eq_zero]
        ext x
        have h0 : SSet.homologyMap P.hom ZAb 0 (P.homologyδ ZAb 1 0 rfl x) = 0 :=
          ConcreteCategory.congr_hom (P.homologyδ_comp ZAb 1 0 rfl) x
        have hδ0 : P.homologyδ ZAb 1 0 rfl x = 0 :=
          ((AddCommGrpCat.mono_iff_injective (SSet.homologyMap P.hom ZAb 0)).mp inferInstance)
            (h0.trans (map_zero _).symm)
        obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).mp (P.homology_exact₃ ZAb 1 0 rfl) x hδ0
        change P.homologyπ ZAb 1 y = x at hy
        have hy0 : y = 0 := eq_zero_of_isZero (hDisk.1 1 (by omega)) y
        rw [← hy, hy0, map_zero]; rfl
      have hSm := (homology_unitSphere (m' + 1)).2 (Nat.succ_pos m')
      refine ⟨fun j hj => ?_, ⟨(@asIso _ _ _ _ (P.homologyδ ZAb (m' + 2) (m' + 1) rfl) (hδ_iso m')).trans hSm.2.1.some⟩⟩
      rcases j with _ | (_ | r)
      · exact hH0_zero
      · exact hH1_zero
      · exact IsZero.of_iso (hSm.2.2 (r + 1) (by omega) (by omega))
          (@asIso _ _ _ _ (P.homologyδ ZAb (r + 2) (r + 1) rfl) (hδ_iso r))

/-- **Handle-Interior Relative Collar Homology Reduction (`relHomology_handleInterior_collar_iso_diskPair`)**:
For ANY `k, m : ℕ`, the excised open-in-`D^k` handle interior
`B_int := Metric.ball (0 : Euc k) 1 ×ˢ DiffTop.unitDisk m` relative to its collar
`A_col := {x : Euc k | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ < 1} ×ˢ DiffTop.unitDisk m` has relative singular homology
isomorphic to `relHomology (unitSphere_subset_unitDisk k) j` in EVERY degree `j : ℕ`! -/
def relHomology_handleInterior_collar_iso_diskPair (k m j : ℕ) :
    relHomology (show ({x : Euc k | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ < 1} ×ˢ DiffTop.unitDisk m : Set (Euc k × Euc m)) ⊆
        Metric.ball (0 : Euc k) 1 ×ˢ DiffTop.unitDisk m from
      Set.prod_mono (by exact fun _ hx => by rw [Metric.mem_ball, dist_zero_right]; exact hx.2) Subset.rfl) j ≅
      relHomology (unitSphere_subset_unitDisk k) j := by
  let A_col : Set (Euc k × Euc m) := {x : Euc k | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ < 1} ×ˢ DiffTop.unitDisk m
  let B_int : Set (Euc k × Euc m) := Metric.ball (0 : Euc k) 1 ×ˢ DiffTop.unitDisk m
  have hAB : A_col ⊆ B_int :=
    Set.prod_mono (by exact fun _ hx => by rw [Metric.mem_ball, dist_zero_right]; exact hx.2) Subset.rfl
  let A_ann : Set (Euc k) := {x : Euc k | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  have hAnn_sub : A_ann ⊆ DiffTop.unitDisk k := fun _ hx => by
    change _ ∈ Metric.closedBall (0 : Euc k) 1
    rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2
  have hSph_sub : DiffTop.unitSphere k ⊆ A_ann := fun x hx => by
    have h1 : ‖x‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp hx
    exact ⟨by linarith, by linarith⟩
  -- Step 1: `(B_int, A_col) → (D^k, A_ann)` via `(x, y) ↦ x` is a homotopy equivalence on BOTH `B` and `A`!
  let pB : C(B_int, DiffTop.unitDisk k) :=
    ⟨fun p => ⟨p.1.1, Metric.ball_subset_closedBall p.2.1⟩,
      (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  let qB : C(DiffTop.unitDisk k, B_int) :=
    ⟨fun x => ⟨((1 / 2 : ℝ) • x.1, 0), by
      refine ⟨?_, Metric.mem_closedBall_self zero_le_one⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have hx : ‖x.1‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp x.2
      linarith⟩,
      by
        refine Continuous.subtype_mk ?_ _
        exact ((continuous_const : Continuous fun _ : DiffTop.unitDisk k => (1 / 2 : ℝ)).smul
          continuous_subtype_val).prodMk continuous_const⟩
  let hB_pq : (qB.comp pB).Homotopy (ContinuousMap.id B_int) :=
    { toFun := fun t => ⟨(((1 / 2 : ℝ) + (1 / 2 : ℝ) * (t.1 : ℝ)) • t.2.1.1, (t.1 : ℝ) • t.2.1.2), by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by linarith [t.1.2.1])]
          have hx : ‖t.2.1.1‖ < 1 := by rw [← dist_zero_right]; exact Metric.mem_ball.mp t.2.2.1
          nlinarith [t.1.2.1, t.1.2.2, norm_nonneg t.2.1.1]
        · change _ ∈ Metric.closedBall (0 : Euc m) 1
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg t.1.2.1]
          have hy : ‖t.2.1.2‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp t.2.2.2
          nlinarith [t.1.2.1, t.1.2.2, norm_nonneg t.2.1.2]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact ((continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).smul
          (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
      map_zero_left := fun p => Subtype.ext (by ext1 <;> simp [qB, pB])
      map_one_left := fun p => Subtype.ext (by
        ext1
        · change ((1 / 2 : ℝ) + (1 / 2 : ℝ) * 1) • p.1.1 = p.1.1; norm_num
        · change (1 : ℝ) • p.1.2 = p.1.2; simp) }
  let hB_qp : (pB.comp qB).Homotopy (ContinuousMap.id (DiffTop.unitDisk k)) :=
    { toFun := fun t => ⟨((1 / 2 : ℝ) + (1 / 2 : ℝ) * (t.1 : ℝ)) • t.2.1, by
        change _ ∈ Metric.closedBall (0 : Euc k) 1
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith [t.1.2.1])]
        have hx : ‖t.2.1‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp t.2.2
        nlinarith [t.1.2.1, t.1.2.2, norm_nonneg t.2.1]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).smul
          (continuous_subtype_val.comp continuous_snd)
      map_zero_left := fun x => Subtype.ext (by simp [pB, qB])
      map_one_left := fun x => Subtype.ext (by
        change ((1 / 2 : ℝ) + (1 / 2 : ℝ) * 1) • x.1 = x.1; norm_num) }
  let pA : C(A_col, A_ann) :=
    ⟨fun p => ⟨p.1.1, p.2.1.1, p.2.1.2.le⟩,
      (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  let qA : C(A_ann, A_col) :=
    ⟨fun x => ⟨(((3 / 4 : ℝ) * ‖x.1‖⁻¹) • x.1, (0 : Euc m)), by
      have hx_pos : 0 < ‖x.1‖ := lt_of_lt_of_le (by norm_num) x.2.1
      have hnorm : ‖((3 / 4 : ℝ) * ‖x.1‖⁻¹) • x.1‖ = 3 / 4 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) (inv_pos.mpr hx_pos)),
          mul_assoc, inv_mul_cancel₀ hx_pos.ne', mul_one]
      exact ⟨⟨by linarith, by linarith⟩, Metric.mem_closedBall_self zero_le_one⟩⟩,
      by
        have hne : ∀ x : A_ann, ‖x.1‖ ≠ 0 := fun x => (lt_of_lt_of_le (by norm_num) x.2.1).ne'
        exact ((((continuous_const.mul ((continuous_norm.comp continuous_subtype_val).inv₀ hne)).smul
          continuous_subtype_val).prodMk continuous_const).subtype_mk _)⟩
  let hA_pq : (qA.comp pA).Homotopy (ContinuousMap.id A_col) :=
    { toFun := fun t => ⟨(((1 - (t.1 : ℝ)) * ((3 / 4 : ℝ) * ‖t.2.1.1‖⁻¹) + (t.1 : ℝ)) • t.2.1.1,
        (t.1 : ℝ) • t.2.1.2), by
        have hx_pos : 0 < ‖t.2.1.1‖ := lt_of_lt_of_le (by norm_num) t.2.2.1.1
        have hcoeff_pos : 0 < (1 - (t.1 : ℝ)) * ((3 / 4 : ℝ) * ‖t.2.1.1‖⁻¹) + (t.1 : ℝ) := by
          have h1 : 0 ≤ (1 - (t.1 : ℝ)) * ((3 / 4 : ℝ) * ‖t.2.1.1‖⁻¹) :=
            mul_nonneg (sub_nonneg.mpr t.1.2.2) (mul_nonneg (by norm_num) (inv_nonneg.mpr hx_pos.le))
          by_cases ht0 : (t.1 : ℝ) = 0
          · rw [ht0, sub_zero, one_mul, add_zero]; positivity
          · have ht_pos : 0 < (t.1 : ℝ) := lt_of_le_of_ne t.1.2.1 (Ne.symm ht0)
            linarith
        have hnorm : ‖((1 - (t.1 : ℝ)) * ((3 / 4 : ℝ) * ‖t.2.1.1‖⁻¹) + (t.1 : ℝ)) • t.2.1.1‖ =
            (1 - (t.1 : ℝ)) * (3 / 4 : ℝ) + (t.1 : ℝ) * ‖t.2.1.1‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcoeff_pos, add_mul, mul_assoc, mul_assoc,
            inv_mul_cancel₀ hx_pos.ne', mul_one]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [hnorm]; nlinarith [t.1.2.1, t.1.2.2, t.2.2.1.1]
        · rw [hnorm]; nlinarith [t.1.2.1, t.1.2.2, t.2.2.1.2]
        · change _ ∈ Metric.closedBall (0 : Euc m) 1
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg t.1.2.1]
          have hy : ‖t.2.1.2‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp t.2.2.2
          nlinarith [t.1.2.1, t.1.2.2, norm_nonneg t.2.1.2]⟩
      continuous_toFun := by
        have hne : ∀ p : unitInterval × A_col, ‖p.2.1.1‖ ≠ 0 := fun p =>
          (lt_of_lt_of_le (by norm_num) p.2.2.1.1).ne'
        refine (((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_const.mul ((continuous_norm.comp (continuous_fst.comp
            (continuous_subtype_val.comp continuous_snd))).inv₀ hne))).add
          (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _
      map_zero_left := fun p => Subtype.ext (by ext1 <;> simp [qA, pA])
      map_one_left := fun p => Subtype.ext (by ext1 <;> simp) }
  let hA_qp : (pA.comp qA).Homotopy (ContinuousMap.id A_ann) :=
    { toFun := fun t => ⟨((1 - (t.1 : ℝ)) * ((3 / 4 : ℝ) * ‖t.2.1‖⁻¹) + (t.1 : ℝ)) • t.2.1, by
        have hx_pos : 0 < ‖t.2.1‖ := lt_of_lt_of_le (by norm_num) t.2.2.1
        have hcoeff_pos : 0 < (1 - (t.1 : ℝ)) * ((3 / 4 : ℝ) * ‖t.2.1‖⁻¹) + (t.1 : ℝ) := by
          have h1 : 0 ≤ (1 - (t.1 : ℝ)) * ((3 / 4 : ℝ) * ‖t.2.1‖⁻¹) :=
            mul_nonneg (sub_nonneg.mpr t.1.2.2) (mul_nonneg (by norm_num) (inv_nonneg.mpr hx_pos.le))
          by_cases ht0 : (t.1 : ℝ) = 0
          · rw [ht0, sub_zero, one_mul, add_zero]; positivity
          · have ht_pos : 0 < (t.1 : ℝ) := lt_of_le_of_ne t.1.2.1 (Ne.symm ht0)
            linarith
        have hnorm : ‖((1 - (t.1 : ℝ)) * ((3 / 4 : ℝ) * ‖t.2.1‖⁻¹) + (t.1 : ℝ)) • t.2.1‖ =
            (1 - (t.1 : ℝ)) * (3 / 4 : ℝ) + (t.1 : ℝ) * ‖t.2.1‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcoeff_pos, add_mul, mul_assoc, mul_assoc,
            inv_mul_cancel₀ hx_pos.ne', mul_one]
        exact ⟨by rw [hnorm]; nlinarith [t.1.2.1, t.1.2.2, t.2.2.1],
               by rw [hnorm]; nlinarith [t.1.2.1, t.1.2.2, t.2.2.2]⟩⟩
      continuous_toFun := by
        have hne : ∀ p : unitInterval × A_ann, ‖p.2.1‖ ≠ 0 := fun p =>
          (lt_of_lt_of_le (by norm_num) p.2.2.1).ne'
        refine ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_const.mul ((continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).inv₀ hne))).add
          (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      map_zero_left := fun x => Subtype.ext (by simp [pA, qA])
      map_one_left := fun x => Subtype.ext (by simp) }
  let e1 : relHomology hAB j ≅ relHomology hAnn_sub j :=
    relHomologyIso_of_pairMap_isIso hAB hAnn_sub (TopCat.ofHom pA) (TopCat.ofHom pB) (by ext _; rfl)
      (fun n => inferInstanceAs (IsIso (homologyIso_of_homotopyEquiv pA qA hA_pq hA_qp n).hom))
      (fun n => inferInstanceAs (IsIso (homologyIso_of_homotopyEquiv pB qB hB_pq hB_qp n).hom))
      j
  -- Step 2: `A_ann` strong-deformation-retracts onto `unitSphere k`, so `relHomology (S^{k-1} ⊆ D^k) ≅ relHomology (A_ann ⊆ D^k)`!
  have hAnn_ret : ∀ n : ℕ, IsZero (relHomology hSph_sub n) := by
    intro n
    let H_rad : C(unitInterval × A_ann, A_ann) :=
      ⟨fun t => ⟨((1 - (t.1 : ℝ)) + (t.1 : ℝ) * ‖t.2.1‖⁻¹) • t.2.1, by
        have hx_pos : 0 < ‖t.2.1‖ := lt_of_lt_of_le (by norm_num) t.2.2.1
        have hcoeff : 0 < (1 - (t.1 : ℝ)) + (t.1 : ℝ) * ‖t.2.1‖⁻¹ := by
          by_cases ht : (t.1 : ℝ) = 0
          · rw [ht]; norm_num
          · have : 0 < (t.1 : ℝ) := lt_of_le_of_ne t.1.2.1 (Ne.symm ht)
            have : 0 ≤ 1 - (t.1 : ℝ) := sub_nonneg.mpr t.1.2.2
            positivity
        have hnorm : ‖((1 - (t.1 : ℝ)) + (t.1 : ℝ) * ‖t.2.1‖⁻¹) • t.2.1‖ =
            (1 - (t.1 : ℝ)) * ‖t.2.1‖ + (t.1 : ℝ) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcoeff, add_mul, mul_assoc,
            inv_mul_cancel₀ hx_pos.ne', mul_one]
        exact ⟨by rw [hnorm]; nlinarith [t.1.2.1, t.1.2.2, t.2.2.1],
               by rw [hnorm]; nlinarith [t.1.2.1, t.1.2.2, t.2.2.2]⟩⟩,
        by
          have hne : ∀ p : unitInterval × A_ann, ‖p.2.1‖ ≠ 0 := fun p =>
            (lt_of_lt_of_le (by norm_num) p.2.2.1).ne'
          refine ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
            ((continuous_subtype_val.comp continuous_fst).mul
              ((continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).inv₀ hne))).smul
            (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩
    exact isZero_relHomology_of_strongDeformationRetract hSph_sub H_rad
      (fun x => Subtype.ext (by simp [H_rad]))
      (fun x => by
        rw [DiffTop.unitSphere, Metric.mem_sphere, dist_zero_right]
        have hx_pos : 0 < ‖x.1‖ := lt_of_lt_of_le (by norm_num) x.2.1
        change ‖((1 - (1 : ℝ)) + (1 : ℝ) * ‖x.1‖⁻¹) • x.1‖ = 1
        rw [sub_self, zero_add, one_mul, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne'])
      (fun t a => Subtype.ext (by
        have ha1 : ‖a.1‖ = 1 := by simpa [DiffTop.unitSphere, Metric.mem_sphere, dist_zero_right] using a.2
        change ((1 - (t : ℝ)) + (t : ℝ) * ‖a.1‖⁻¹) • a.1 = a.1
        rw [ha1, inv_one, mul_one, sub_add_cancel, one_smul]))
      n
  have : IsIso (relHomologyMap (unitSphere_subset_unitDisk k) hAnn_sub hSph_sub Subset.rfl j) :=
    isIso_relHomologyMap_of_isZero_lower hSph_sub hAnn_sub hAnn_ret j
  exact e1.trans (asIso (relHomologyMap (unitSphere_subset_unitDisk k) hAnn_sub hSph_sub Subset.rfl j)).symm

/-- **Explicit Strong Deformation Retraction of Every Handle Body `D^k × D^m` onto
`(S^{k-1} × D^m) ∪ (D^k × {0})`** (valid uniformly for ALL `k, m : ℕ`, including `k = 0` and `m = 0`!),
fixing `(S^{k-1} × D^m) ∪ (D^k × {0})` pointwise! -/
theorem exists_handleBody_strongDeformationRetract_core (k m : ℕ) :
    ∃ H : C(unitInterval × (DiffTop.unitDisk k × DiffTop.unitDisk m),
        DiffTop.unitDisk k × DiffTop.unitDisk m),
      (∀ p, H (0, p) = p) ∧
      (∀ p, (H (1, p)).1.1 ∈ DiffTop.unitSphere k ∨ (H (1, p)).2.1 = 0) ∧
      (∀ (t : unitInterval) (p : DiffTop.unitDisk k × DiffTop.unitDisk m),
        p.1.1 ∈ DiffTop.unitSphere k ∨ p.2.1 = 0 → H (t, p) = p) := by
  let xEnd : DiffTop.unitDisk k × DiffTop.unitDisk m → Euc k := fun p =>
    (if 2 * ‖p.1.1‖ ≤ 2 - ‖p.2.1‖ then 2 / (2 - ‖p.2.1‖) else 1 / ‖p.1.1‖) • p.1.1
  let yEnd : DiffTop.unitDisk k × DiffTop.unitDisk m → Euc m := fun p =>
    if 2 * ‖p.1.1‖ ≤ 2 - ‖p.2.1‖ then 0
    else ((2 * ‖p.1.1‖ + ‖p.2.1‖ - 2) / (‖p.1.1‖ * ‖p.2.1‖)) • p.2.1
  have hx_le1 : ∀ p : DiffTop.unitDisk k × DiffTop.unitDisk m, ‖p.1.1‖ ≤ 1 := fun p => by
    rw [← dist_zero_right]; exact Metric.mem_closedBall.mp p.1.2
  have hy_le1 : ∀ p : DiffTop.unitDisk k × DiffTop.unitDisk m, ‖p.2.1‖ ≤ 1 := fun p => by
    rw [← dist_zero_right]; exact Metric.mem_closedBall.mp p.2.2
  have hxEnd_norm : ∀ p : DiffTop.unitDisk k × DiffTop.unitDisk m, ‖xEnd p‖ ≤ 1 := fun p => by
    dsimp only [xEnd]
    by_cases h : 2 * ‖p.1.1‖ ≤ 2 - ‖p.2.1‖
    · simp only [h, ↓reduceIte, norm_smul, Real.norm_eq_abs]
      have hpos : 0 < 2 - ‖p.2.1‖ := by linarith [hy_le1 p]
      rw [abs_of_pos (div_pos (by norm_num) hpos), div_mul_eq_mul_div, div_le_one hpos]
      exact h
    · push Not at h
      have hxpos : 0 < ‖p.1.1‖ := by linarith [hy_le1 p]
      simp only [not_le.mpr h, ↓reduceIte, norm_smul, Real.norm_eq_abs, one_div]
      rw [abs_inv, abs_of_pos hxpos, inv_mul_cancel₀ hxpos.ne']
  have hyEnd_norm_le : ∀ p : DiffTop.unitDisk k × DiffTop.unitDisk m, ‖yEnd p‖ ≤ ‖p.2.1‖ := fun p => by
    dsimp only [yEnd]
    by_cases h : 2 * ‖p.1.1‖ ≤ 2 - ‖p.2.1‖
    · simp only [h, ↓reduceIte, norm_zero]; exact norm_nonneg _
    · push Not at h
      have hxpos : 0 < ‖p.1.1‖ := by linarith [hy_le1 p]
      have hypos : 0 < ‖p.2.1‖ := by linarith [hx_le1 p]
      have hnum : 0 < 2 * ‖p.1.1‖ + ‖p.2.1‖ - 2 := by linarith
      simp only [not_le.mpr h, ↓reduceIte, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hnum (mul_pos hxpos hypos))]
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hxpos hypos)]
      have hquad : 2 * ‖p.1.1‖ + ‖p.2.1‖ - 2 ≤ ‖p.1.1‖ * ‖p.2.1‖ := by
        have h1 : (‖p.1.1‖ - 1) * (‖p.2.1‖ - 2) ≥ 0 :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith [hx_le1 p]) (by linarith [hy_le1 p])
        linarith
      nlinarith [hquad, hypos]
  have hyEnd_norm : ∀ p : DiffTop.unitDisk k × DiffTop.unitDisk m, ‖yEnd p‖ ≤ 1 := fun p =>
    (hyEnd_norm_le p).trans (hy_le1 p)
  have hxEnd_cont : Continuous xEnd := by
    let C₁ : Set (DiffTop.unitDisk k × DiffTop.unitDisk m) := {p | 2 * ‖p.1.1‖ ≤ 2 - ‖p.2.1‖}
    let C₂ : Set (DiffTop.unitDisk k × DiffTop.unitDisk m) := {p | 2 - ‖p.2.1‖ ≤ 2 * ‖p.1.1‖}
    have hC₁ : IsClosed C₁ := isClosed_le (continuous_const.mul (continuous_norm.comp
      (continuous_subtype_val.comp continuous_fst)))
      (continuous_const.sub (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))
    have hC₂ : IsClosed C₂ := isClosed_le
      (continuous_const.sub (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))
      (continuous_const.mul (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)))
    have hcov : C₁ ∪ C₂ = Set.univ := by
      ext p; simp only [Set.mem_union, Set.mem_univ, iff_true, C₁, C₂, Set.mem_ofPred_eq]
      exact le_total _ _
    have h1 : ContinuousOn xEnd C₁ := by
      have hf : ContinuousOn (fun p : DiffTop.unitDisk k × DiffTop.unitDisk m =>
          (2 / (2 - ‖p.2.1‖)) • p.1.1) C₁ :=
        (continuousOn_const.div (continuous_const.sub (continuous_norm.comp
          (continuous_subtype_val.comp continuous_snd))).continuousOn
          fun p _ => by change 2 - ‖p.2.1‖ ≠ 0; linarith [hy_le1 p]).smul
          (continuous_subtype_val.comp continuous_fst).continuousOn
      exact hf.congr fun p hp => by simp only [xEnd, show 2 * ‖p.1.1‖ ≤ 2 - ‖p.2.1‖ from hp, ↓reduceIte]
    have h2 : ContinuousOn xEnd C₂ := by
      have hne : ∀ p ∈ C₂, ‖p.1.1‖ ≠ 0 := fun p hp => (by linarith [hy_le1 p, show 2 - ‖p.2.1‖ ≤ 2 * ‖p.1.1‖ from hp] : 0 < ‖p.1.1‖).ne'
      have hf : ContinuousOn (fun p : DiffTop.unitDisk k × DiffTop.unitDisk m => (1 / ‖p.1.1‖) • p.1.1) C₂ :=
        (continuousOn_const.div (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)).continuousOn hne).smul
          (continuous_subtype_val.comp continuous_fst).continuousOn
      exact hf.congr fun p hp => by
        dsimp only [xEnd]
        by_cases h : 2 * ‖p.1.1‖ ≤ 2 - ‖p.2.1‖
        · have heq : 2 * ‖p.1.1‖ = 2 - ‖p.2.1‖ := le_antisymm h hp
          simp only [h, ↓reduceIte]
          congr 1; rw [← heq]; field_simp [hne p hp]
        · simp only [h, ↓reduceIte]
    rw [← continuousOn_univ, ← hcov]
    exact h1.union_of_isClosed h2 hC₁ hC₂
  have hyEnd_cont : Continuous yEnd := by
    rw [continuous_iff_continuousAt]
    intro p₀
    by_cases hy0 : p₀.2.1 = 0
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun p hp => ?_⟩
      have hyEnd0 : yEnd p₀ = 0 := by
        dsimp only [yEnd]
        have h : 2 * ‖p₀.1.1‖ ≤ 2 - ‖p₀.2.1‖ := by rw [hy0, norm_zero, sub_zero]; linarith [hx_le1 p₀]
        simp [h]
      rw [hyEnd0, dist_zero_right]
      have hdist2 : dist p.2.1 p₀.2.1 < ε :=
        lt_of_le_of_lt (le_max_right (dist p.1 p₀.1) (dist p.2 p₀.2)) hp
      rw [hy0, dist_zero_right] at hdist2
      exact lt_of_le_of_lt (hyEnd_norm_le p) hdist2
    · have hy_pos : 0 < ‖p₀.2.1‖ := norm_pos_iff.mpr hy0
      let O : Set (DiffTop.unitDisk k × DiffTop.unitDisk m) := {p | 0 < ‖p.2.1‖}
      have hO_open : IsOpen O := isOpen_lt continuous_const
        (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
      let C₁ : Set (DiffTop.unitDisk k × DiffTop.unitDisk m) := {p | 2 * ‖p.1.1‖ ≤ 2 - ‖p.2.1‖}
      let C₂ : Set (DiffTop.unitDisk k × DiffTop.unitDisk m) := {p | 2 - ‖p.2.1‖ ≤ 2 * ‖p.1.1‖}
      have hC₁ : IsClosed ((Subtype.val : O → _) ⁻¹' C₁) :=
        (isClosed_le (continuous_const.mul (continuous_norm.comp
          (continuous_subtype_val.comp continuous_fst)))
          (continuous_const.sub (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))).preimage continuous_subtype_val
      have hC₂ : IsClosed ((Subtype.val : O → _) ⁻¹' C₂) :=
        (isClosed_le (continuous_const.sub (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))
          (continuous_const.mul (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)))).preimage continuous_subtype_val
      have hon_O : ContinuousOn yEnd O := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hcov : ((Subtype.val : O → _) ⁻¹' C₁) ∪ ((Subtype.val : O → _) ⁻¹' C₂) = Set.univ := by
          ext q; simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true, C₁, C₂, Set.mem_ofPred_eq]
          exact le_total _ _
        rw [← continuousOn_univ, ← hcov]
        refine ContinuousOn.union_of_isClosed ?_ ?_ hC₁ hC₂
        · exact continuousOn_const.congr fun q hq => by
            change yEnd q.1 = 0; simp only [yEnd, show 2 * ‖q.1.1.1‖ ≤ 2 - ‖q.1.2.1‖ from hq, ↓reduceIte]
        · have hden_ne : ∀ q ∈ (Subtype.val : O → _) ⁻¹' C₂, ‖q.1.1.1‖ * ‖q.1.2.1‖ ≠ 0 := fun q hq =>
            (mul_pos (by linarith [hy_le1 q.1, show 2 - ‖q.1.2.1‖ ≤ 2 * ‖q.1.1.1‖ from hq]) q.2).ne'
          have hf : ContinuousOn (fun q : O =>
              ((2 * ‖q.1.1.1‖ + ‖q.1.2.1‖ - 2) / (‖q.1.1.1‖ * ‖q.1.2.1‖)) • q.1.2.1)
              ((Subtype.val : O → _) ⁻¹' C₂) := by
            have hn1 : Continuous (fun q : O => ‖q.1.1.1‖) :=
              continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
            have hn2 : Continuous (fun q : O => ‖q.1.2.1‖) :=
              continuous_norm.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
            exact ((((continuous_const.mul hn1).add hn2).sub continuous_const).continuousOn.div
              (hn1.mul hn2).continuousOn hden_ne).smul
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).continuousOn
          exact hf.congr fun q hq => by
            change yEnd q.1 = _
            dsimp only [yEnd]
            by_cases h : 2 * ‖q.1.1.1‖ ≤ 2 - ‖q.1.2.1‖
            · have heq : 2 * ‖q.1.1.1‖ + ‖q.1.2.1‖ - 2 = 0 := by linarith [show 2 - ‖q.1.2.1‖ ≤ 2 * ‖q.1.1.1‖ from hq]
              simp only [h, ↓reduceIte, heq, zero_div, zero_smul]
            · simp only [h, ↓reduceIte]
      exact hon_O.continuousAt (hO_open.mem_nhds hy_pos)
  let H : C(unitInterval × (DiffTop.unitDisk k × DiffTop.unitDisk m),
      DiffTop.unitDisk k × DiffTop.unitDisk m) :=
    ⟨fun q =>
      (⟨(1 - (q.1 : ℝ)) • q.2.1.1 + (q.1 : ℝ) • xEnd q.2,
          convex_closedBall (0 : Euc k) 1 q.2.1.2
            (by rw [Metric.mem_closedBall, dist_zero_right]; exact hxEnd_norm q.2)
            (sub_nonneg.mpr q.1.2.2) q.1.2.1 (by ring)⟩,
       ⟨(1 - (q.1 : ℝ)) • q.2.2.1 + (q.1 : ℝ) • yEnd q.2,
          convex_closedBall (0 : Euc m) 1 q.2.2.2
            (by rw [Metric.mem_closedBall, dist_zero_right]; exact hyEnd_norm q.2)
            (sub_nonneg.mpr q.1.2.2) q.1.2.1 (by ring)⟩),
      Continuous.prodMk
        ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).smul (hxEnd_cont.comp continuous_snd))).subtype_mk _)
        ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).smul (hyEnd_cont.comp continuous_snd))).subtype_mk _)⟩
  refine ⟨H, fun p => by apply Prod.ext <;> apply Subtype.ext <;> simp [H], fun p => ?_, fun t p hp => ?_⟩
  · by_cases h : 2 * ‖p.1.1‖ ≤ 2 - ‖p.2.1‖
    · right; change (1 - (1 : ℝ)) • p.2.1 + (1 : ℝ) • yEnd p = 0
      simp [yEnd, h]
    · left; rw [DiffTop.unitSphere, Metric.mem_sphere, dist_zero_right]
      have hxpos : 0 < ‖p.1.1‖ := by linarith [hy_le1 p]
      change ‖(1 - (1 : ℝ)) • p.1.1 + (1 : ℝ) • xEnd p‖ = 1
      simp only [sub_self, zero_smul, zero_add, one_smul, xEnd, h, ↓reduceIte,
        norm_smul, Real.norm_eq_abs, one_div]
      rw [abs_inv, abs_of_pos hxpos, inv_mul_cancel₀ hxpos.ne']
  · rcases hp with hsph | hy0
    · have hx1 : ‖p.1.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp hsph
      have hxE : xEnd p = p.1.1 := by
        dsimp only [xEnd]; rw [hx1]
        by_cases h : 2 * (1 : ℝ) ≤ 2 - ‖p.2.1‖
        · have hy0' : ‖p.2.1‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
          simp only [h, ↓reduceIte]
          rw [hy0', sub_zero, div_self (by norm_num : (2 : ℝ) ≠ 0), one_smul]
        · simp only [h, ↓reduceIte, div_one, one_smul]
      have hyE : yEnd p = p.2.1 := by
        dsimp only [yEnd]; rw [hx1]
        by_cases h : 2 * (1 : ℝ) ≤ 2 - ‖p.2.1‖
        · have hy0' : p.2.1 = 0 := norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _))
          simp only [h, ↓reduceIte]
          exact hy0'.symm
        · have hyne : ‖p.2.1‖ ≠ 0 := (by linarith : 0 < ‖p.2.1‖).ne'
          simp only [h, ↓reduceIte, one_mul, show 2 * (1 : ℝ) + ‖p.2.1‖ - 2 = ‖p.2.1‖ by ring,
            div_self hyne, one_smul]
      apply Prod.ext <;> apply Subtype.ext
      · change (1 - (t : ℝ)) • p.1.1 + (t : ℝ) • xEnd p = p.1.1
        rw [hxE, ← add_smul, sub_add_cancel, one_smul]
      · change (1 - (t : ℝ)) • p.2.1 + (t : ℝ) • yEnd p = p.2.1
        rw [hyE, ← add_smul, sub_add_cancel, one_smul]
    · have hxE : xEnd p = p.1.1 := by
        dsimp only [xEnd]
        have h : 2 * ‖p.1.1‖ ≤ 2 - ‖p.2.1‖ := by rw [hy0, norm_zero, sub_zero]; linarith [hx_le1 p]
        simp only [h, ↓reduceIte]
        rw [hy0, norm_zero, sub_zero, div_self (by norm_num : (2 : ℝ) ≠ 0), one_smul]
      have hyE : yEnd p = 0 := by
        dsimp only [yEnd]
        have h : 2 * ‖p.1.1‖ ≤ 2 - ‖p.2.1‖ := by rw [hy0, norm_zero, sub_zero]; linarith [hx_le1 p]
        simp only [h, ↓reduceIte]
      apply Prod.ext <;> apply Subtype.ext
      · change (1 - (t : ℝ)) • p.1.1 + (t : ℝ) • xEnd p = p.1.1
        rw [hxE, ← add_smul, sub_add_cancel, one_smul]
      · change (1 - (t : ℝ)) • p.2.1 + (t : ℝ) • yEnd p = p.2.1
        rw [hyE, hy0, smul_zero, smul_zero, add_zero]

end DiskAndSphereHomology

/-! ### Part 1C — Wall-Trapped Milnor Thm. 3.1/3.2, Handle Attachment, & Singular Excision -/

section WallTrappedMilnorHandleExcision

open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- **Milnor's Smooth Monotone Cutoff (`exists_milnor_smooth_cutoff`)**:
For every `ε > 0`, constructs a `C^∞` non-increasing function `μ : ℝ → ℝ` satisfying:
1. `μ t = 3 * ε / 2` for all `t ≤ 0`,
2. `μ t = 0` for all `t ≥ 2 * ε`,
3. `0 ≤ μ t ∧ μ t ≤ 3 * ε / 2` for all `t ∈ ℝ`,
4. `-1 < deriv μ t ∧ deriv μ t ≤ 0` for all `t ∈ ℝ` (so `t ↦ t + μ t` is strictly increasing and
   `u ↦ u - μ (a + 2 * u)` has derivative `≥ 1` everywhere!). -/
lemma exists_milnor_smooth_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : ℝ → ℝ,
      ContDiff ℝ ∞ μ ∧
      (∀ t ≤ 0, μ t = 3 * ε / 2) ∧
      (∀ t ≥ 2 * ε, μ t = 0) ∧
      (∀ t, 0 ≤ μ t ∧ μ t ≤ 3 * ε / 2) ∧
      (∀ t, -(1 : ℝ) < deriv μ t ∧ deriv μ t ≤ 0) := by
  let b : ContDiffBump (ε : ℝ) := ⟨4 * ε / 5, ε, by positivity, by linarith⟩
  have hb_sm : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  have hb_cont : Continuous (b : ℝ → ℝ) := b.continuous
  have hb_int : ∀ x y : ℝ, IntervalIntegrable (b : ℝ → ℝ) MeasureTheory.volume x y := fun x y =>
    hb_cont.intervalIntegrable x y
  let I : ℝ := ∫ x in (0 : ℝ)..(2 * ε), b x
  have hI_ge : 8 * ε / 5 ≤ I := by
    have hsplit1 : (∫ x in (0 : ℝ)..(ε / 5), b x) + (∫ x in (ε / 5)..(9 * ε / 5), b x) =
        ∫ x in (0 : ℝ)..(9 * ε / 5), b x :=
      intervalIntegral.integral_add_adjacent_intervals (hb_int _ _) (hb_int _ _)
    have hsplit2 : (∫ x in (0 : ℝ)..(9 * ε / 5), b x) + (∫ x in (9 * ε / 5)..(2 * ε), b x) = I :=
      intervalIntegral.integral_add_adjacent_intervals (hb_int _ _) (hb_int _ _)
    have h1 : 0 ≤ ∫ x in (0 : ℝ)..(ε / 5), b x :=
      intervalIntegral.integral_nonneg (by positivity) fun x _ => b.nonneg' x
    have h3 : 0 ≤ ∫ x in (9 * ε / 5)..(2 * ε), b x :=
      intervalIntegral.integral_nonneg (by linarith) fun x _ => b.nonneg' x
    have h2 : ∫ x in (ε / 5)..(9 * ε / 5), b x = 8 * ε / 5 := by
      have hcongr : ∫ x in (ε / 5)..(9 * ε / 5), b x = ∫ _ in (ε / 5)..(9 * ε / 5), (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (by linarith : ε / 5 ≤ 9 * ε / 5)] at hx
        refine b.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        change -(4 * ε / 5) ≤ x - ε ∧ x - ε ≤ 4 * ε / 5
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    linarith
  have hI_pos : 0 < I := by linarith
  let c : ℝ := (3 * ε / 2) / I
  have hc_pos : 0 < c := div_pos (by positivity) hI_pos
  have hc_lt1 : c < 1 := by
    dsimp only [c]
    rw [div_lt_one hI_pos]
    linarith
  let μ : ℝ → ℝ := fun t => c * ∫ x in t..(2 * ε), b x
  have hderiv : ∀ t : ℝ, HasDerivAt μ (-c * b t) t := fun t => by
    have h1 : HasDerivAt (fun u => ∫ x in u..(2 * ε), b x) (-(b t)) t :=
      intervalIntegral.integral_hasDerivAt_left (hb_int t (2 * ε))
        (hb_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t)) hb_cont.continuousAt
    simpa [μ, neg_mul, mul_neg] using h1.const_mul c
  have hderiv_eq : deriv μ = fun t => -c * b t := funext fun t => (hderiv t).deriv
  have hμ_sm : ContDiff ℝ ∞ μ := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hderiv t).differentiableAt, ?_⟩
    rw [hderiv_eq]
    exact contDiff_const.mul hb_sm
  have hμ_deriv_bounds : ∀ t : ℝ, -(1 : ℝ) < deriv μ t ∧ deriv μ t ≤ 0 := fun t => by
    rw [hderiv_eq]
    have hb0 : 0 ≤ b t := b.nonneg' t
    have hb1 : b t ≤ 1 := b.le_one
    constructor
    · nlinarith
    · nlinarith
  have hμ_le0 : ∀ t ≤ 0, μ t = 3 * ε / 2 := fun t ht => by
    dsimp only [μ]
    have hsplit : (∫ x in t..(0 : ℝ), b x) + I = ∫ x in t..(2 * ε), b x :=
      intervalIntegral.integral_add_adjacent_intervals (hb_int _ _) (hb_int _ _)
    have h0 : ∫ x in t..(0 : ℝ), b x = 0 := by
      have hcongr : ∫ x in t..(0 : ℝ), b x = ∫ _ in t..(0 : ℝ), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le ht] at hx
        refine b.zero_of_le_dist ?_
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.2])]
        change ε ≤ -(x - ε)
        linarith [hx.2]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [← hsplit, h0, zero_add]
    dsimp only [c]
    exact div_mul_cancel₀ _ hI_pos.ne'
  have hμ_ge2 : ∀ t ≥ 2 * ε, μ t = 0 := fun t ht => by
    dsimp only [μ]
    have h0 : ∫ x in t..(2 * ε), b x = 0 := by
      have hcongr : ∫ x in t..(2 * ε), b x = ∫ _ in t..(2 * ε), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_ge ht] at hx
        refine b.zero_of_le_dist ?_
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
        change ε ≤ x - ε
        linarith [hx.1]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [h0, mul_zero]
  have hμ_anti : Antitone μ :=
    antitone_of_deriv_nonpos (fun t => (hderiv t).differentiableAt) fun t => (hμ_deriv_bounds t).2
  have hμ_bounds : ∀ t : ℝ, 0 ≤ μ t ∧ μ t ≤ 3 * ε / 2 := fun t => by
    by_cases ht0 : t ≤ 0
    · rw [hμ_le0 t ht0]; exact ⟨by positivity, le_rfl⟩
    · by_cases ht2 : 2 * ε ≤ t
      · rw [hμ_ge2 t ht2]; exact ⟨le_rfl, by positivity⟩
      · have h1 := hμ_anti (le_of_not_ge ht2)
        have h2 := hμ_anti (le_of_not_ge ht0)
        rw [hμ_ge2 (2 * ε) le_rfl] at h1
        rw [hμ_le0 0 le_rfl] at h2
        exact ⟨h1, h2⟩
  exact ⟨μ, hμ_sm, hμ_le0, hμ_ge2, hμ_bounds, hμ_deriv_bounds⟩

/-- Finite sum of `N` smooth vector fields on a smooth `n`-manifold. -/
def smoothVectorFieldFinSum {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M] :
    ∀ {N : ℕ}, (Fin N → SmoothVectorField n M) → SmoothVectorField n M
  | 0, _ => SmoothVectorField.zero
  | _ + 1, X => (X 0).add (smoothVectorFieldFinSum fun i => X i.succ)

lemma smoothVectorFieldFinSum_lieDeriv {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {N : ℕ} (X : Fin N → SmoothVectorField n M) (f : M → ℝ) (x : M) :
    (smoothVectorFieldFinSum X).lieDeriv f x = ∑ i : Fin N, (X i).lieDeriv f x := by
  induction N with
  | zero =>
    simp [smoothVectorFieldFinSum, SmoothVectorField.lieDeriv, SmoothVectorField.zero]
  | succ m ih =>
    simp only [smoothVectorFieldFinSum, SmoothVectorField.lieDeriv_add, ih, Fin.sum_univ_succ]

lemma smoothVectorFieldFinSum_toFun_eq_zero {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {N : ℕ} (X : Fin N → SmoothVectorField n M) (x : M)
    (h0 : ∀ i : Fin N, (X i).toFun x = 0) :
    (smoothVectorFieldFinSum X).toFun x = 0 := by
  induction N with
  | zero => rfl
  | succ m ih =>
    change (X 0).toFun x + (smoothVectorFieldFinSum fun i => X i.succ).toFun x = 0
    rw [h0 0, ih (fun i => X i.succ) (fun i => h0 i.succ), add_zero]

/-- Coordinate splitting `Euc 5 ≃L[ℝ] Euc k × Euc (5 - k)` into the first `k` and last `5 - k` coordinates. -/
def euc5SplitEquiv (k : ℕ) (hk : k ≤ 5) : Euc 5 ≃L[ℝ] Euc k × Euc (5 - k) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z =>
        (WithLp.toLp 2 fun i : Fin k => z ⟨i.1, by omega⟩,
         WithLp.toLp 2 fun j : Fin (5 - k) => z ⟨k + j.1, by omega⟩)
      invFun := fun p =>
        WithLp.toLp 2 fun i : Fin 5 =>
          if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - k, by omega⟩
      map_add' := fun z₁ z₂ => by
        apply Prod.ext <;> ext i <;> rfl
      map_smul' := fun c z => by
        apply Prod.ext <;> ext i <;> rfl
      left_inv := fun z => by
        ext i
        change (if h : i.1 < k then z ⟨i.1, by omega⟩ else z ⟨k + (i.1 - k), by omega⟩) = z i
        split_ifs with h
        · rfl
        · exact congrArg (fun j => z j) (Fin.ext (by dsimp only; omega))
      right_inv := fun p => by
        apply Prod.ext
        · ext i
          change (if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - k, by omega⟩) = p.1 i
          simp [i.2]
        · ext j
          change (if h : k + j.1 < k then p.1 ⟨k + j.1, h⟩ else p.2 ⟨k + j.1 - k, by omega⟩) = p.2 j
          have hnot : ¬ k + j.1 < k := by omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg (fun i => p.2 i) (Fin.ext (by dsimp only; omega)) }

lemma euc5SplitEquiv_fst_norm_sq {k : ℕ} (hk : k ≤ 5) (z : Euc 5) :
    ‖(euc5SplitEquiv k hk z).1‖ ^ 2 = negNormSq k 5 z := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold negNormSq
  refine Finset.sum_bij (fun (i : Fin k) _ => (⟨i.1, by omega⟩ : Fin 5))
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h))
    (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ => by rw [Real.norm_eq_abs, sq_abs]; rfl)

lemma euc5SplitEquiv_snd_norm_sq {k : ℕ} (hk : k ≤ 5) (z : Euc 5) :
    ‖(euc5SplitEquiv k hk z).2‖ ^ 2 = posNormSq k 5 z := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold posNormSq
  refine Finset.sum_bij (fun (j : Fin (5 - k)) _ => (⟨k + j.1, by omega⟩ : Fin 5))
    (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
    (fun j₁ _ j₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
    (fun i hi => ⟨⟨i.1 - k, by have := (Finset.mem_filter.mp hi).2; omega⟩, Finset.mem_univ _,
      Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp only; omega)⟩)
    (fun j _ => by rw [Real.norm_eq_abs, sq_abs]; rfl)

lemma euc5SplitEquiv_morseQuad {k : ℕ} (hk : k ≤ 5) (z : Euc 5) :
    morseQuad k 5 z = ‖(euc5SplitEquiv k hk z).2‖ ^ 2 - ‖(euc5SplitEquiv k hk z).1‖ ^ 2 := by
  rw [euc5SplitEquiv_fst_norm_sq, euc5SplitEquiv_snd_norm_sq, morseQuad_eq_pos_sub_neg]

lemma euc5SplitEquiv_norm_sq {k : ℕ} (hk : k ≤ 5) (z : Euc 5) :
    ‖z‖ ^ 2 = ‖(euc5SplitEquiv k hk z).1‖ ^ 2 + ‖(euc5SplitEquiv k hk z).2‖ ^ 2 := by
  rw [euc5SplitEquiv_fst_norm_sq, euc5SplitEquiv_snd_norm_sq, negNormSq_add_posNormSq]

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- Lower wall index of `slabWindow S n R`. -/
def slabWindowLo (n R : ℕ) : Option ℕ :=
  if n ≤ R then none else some (n - R - 1)

lemma slabWindowLo_odd_of_even {n R l : ℕ} (heven : Even (n + R))
    (hl : slabWindowLo n R = some l) : Odd l := by
  unfold slabWindowLo at hl
  by_cases hle : n ≤ R
  · simp [hle] at hl
  · simp only [hle, ↓reduceIte, Option.some.injEq] at hl
    subst hl
    rcases heven with ⟨j, hj⟩
    exact ⟨j - R - 1, by omega⟩

omit [SecondCountableTopology P] in
lemma mem_slabWindow_iff_mem_closedWallWindow
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (n R : ℕ) (w : CappedInterior U) :
    w.1 ∈ slabWindow S n R ↔ w ∈ closedWallWindow S.r_sm S.slabCut (slabWindowLo n R) (n + R) := by
  unfold slabWindow closedWallWindow slabWindowLo
  by_cases hle : n ≤ R
  · simp [hle]
  · simp [hle]

omit [SecondCountableTopology P] in
lemma isClosed_slabWindow
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (n R : ℕ) :
    IsClosed (slabWindow S n R) := by
  unfold slabWindow
  by_cases hle : n ≤ R
  · have hEq : {w : CappedCylinder U |
        (n ≤ R ∨ S.slabCut (n - R - 1) ≤ S.r_sm w) ∧ S.r_sm w ≤ S.slabCut (n + R)} =
        {w | S.r_sm w ≤ S.slabCut (n + R)} := by ext w; simp [hle]
    rw [hEq]
    exact isClosed_le S.r_sm_continuous continuous_const
  · have hEq : {w : CappedCylinder U |
        (n ≤ R ∨ S.slabCut (n - R - 1) ≤ S.r_sm w) ∧ S.r_sm w ≤ S.slabCut (n + R)} =
        {w | S.slabCut (n - R - 1) ≤ S.r_sm w ∧ S.r_sm w ≤ S.slabCut (n + R)} := by ext w; simp [hle]
    rw [hEq]
    exact (isClosed_le continuous_const S.r_sm_continuous).inter
      (isClosed_le S.r_sm_continuous continuous_const)

omit [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
lemma mem_cappedInterior_of_gt_bot_lt_top
    {U : Set P} {g : CappedCylinder U → ℝ}
    (hg_bot : ∀ x : P, g (cappedBottom U x) = -(1 / 2 : ℝ))
    (hg_top : ∀ u : U, g (cappedTop U u) = (11 / 2 : ℝ))
    {w : CappedCylinder U} (hlo : -(1 / 2 : ℝ) < g w) (hhi : g w < 11 / 2) :
    w ∈ CappedInterior U := by
  rw [cappedInterior_eq_compl_ends]
  rintro (⟨x, rfl⟩ | ⟨u, rfl⟩)
  · linarith [hg_bot x]
  · linarith [hg_top u]

omit [SecondCountableTopology P] in
lemma isCompact_slabWindow_band_in_interior
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (n R : ℕ)
    {g : CappedCylinder U → ℝ} (hg_cont : Continuous g)
    (hg_bot : ∀ x : P, g (cappedBottom U x) = -(1 / 2 : ℝ))
    (hg_top : ∀ u : U, g (cappedTop U u) = (11 / 2 : ℝ))
    {a b : ℝ} (ha : -(1 / 2 : ℝ) < a) (hb : b < 11 / 2) :
    IsCompact {w : CappedInterior U | w.1 ∈ slabWindow S n R ∧ a ≤ g w.1 ∧ g w.1 ≤ b} := by
  let K_cyl : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ a ≤ g w ∧ g w ≤ b}
  have hK_cyl_cl : IsClosed K_cyl :=
    (isClosed_slabWindow S n R).inter
      ((isClosed_le continuous_const hg_cont).inter (isClosed_le hg_cont continuous_const))
  have hK_cyl_sub : K_cyl ⊆ S.r_sm ⁻¹' Set.Iic (S.slabCut (n + R)) := fun w hw => hw.1.2
  have hK_cyl_cpt : IsCompact K_cyl := (S.sublevel_compact (n + R)).of_isClosed_subset hK_cyl_cl hK_cyl_sub
  have hK_eq : Subtype.val '' {w : CappedInterior U | w.1 ∈ slabWindow S n R ∧ a ≤ g w.1 ∧ g w.1 ≤ b} =
      K_cyl := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, K_cyl]
    constructor
    · rintro ⟨w', hw', rfl⟩; exact hw'
    · intro hw
      have hint : w ∈ CappedInterior U :=
        mem_cappedInterior_of_gt_bot_lt_top hg_bot hg_top (lt_of_lt_of_le ha hw.2.1) (lt_of_le_of_lt hw.2.2 hb)
      exact ⟨⟨w, hint⟩, hw, rfl⟩
  rw [Topology.IsInducing.isCompact_iff (Topology.IsInducing.subtypeVal'), hK_eq]
  exact hK_cyl_cpt

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Closed-Window Backward Self-Trapping Theorem**:
Extends `WallTrappedMorseSmaleUnconditional5D.selfTrappingWindow_backward_avoiding` from
`openWallWindow` to `closedWallWindow` (trajectories starting on a boundary wall immediately move
strictly inward for every `t > 0`, and stay inside `openWallWindow ⊆ closedWallWindow`!). -/
theorem selfTrappingClosedWindow_backward_avoiding
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ_wall k)
    {g : CappedInterior U → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {X_norm : SmoothVectorField 5 (CappedInterior U)}
    {Φ_norm : ℝ → CappedInterior U → CappedInterior U}
    (hΦ0 : ∀ x, Φ_norm 0 x = x)
    (hΦ_add : ∀ s t x, Φ_norm s (Φ_norm t x) = Φ_norm (s + t) x)
    (hΦ_cont : Continuous (Function.uncurry Φ_norm))
    (hΦ_deriv : ∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t x, HasDerivAt (fun τ => h (Φ_norm τ x)) (X_norm.lieDeriv h (Φ_norm t x)) t)
    {W Obs : Set (CappedInterior U)} (hW_open : IsOpen W)
    (hXn_g : ∀ w ∈ W, X_norm.lieDeriv g w = 1)
    {lo : Option ℕ} {hi : ℕ}
    (hwall_hi : ∀ w ∈ W, |r_sm w.1 - slabCut hi| ≤ δ_wall hi →
      0 < X_norm.lieDeriv (r_sm ∘ Subtype.val) w)
    (hwall_lo : ∀ l : ℕ, lo = some l → ∀ w ∈ W, |r_sm w.1 - slabCut l| ≤ δ_wall l →
      X_norm.lieDeriv (r_sm ∘ Subtype.val) w < 0)
    {a_lo b_hi : ℝ}
    (hK_W : ∀ w ∈ closedWallWindow r_sm slabCut lo hi,
      a_lo ≤ g w → g w ≤ b_hi → w ∉ Obs → w ∈ W)
    {z : CappedInterior U} (hz_cl : z ∈ closedWallWindow r_sm slabCut lo hi)
    (hgz_hi : g z ≤ b_hi) {T_lo : ℝ} (hT_le0 : T_lo ≤ 0) (hT_lo : a_lo ≤ g z + T_lo)
    (hno_obs : ∀ τ ∈ Set.Icc T_lo 0, Φ_norm τ z ∉ Obs) :
    ∀ τ ∈ Set.Icc T_lo 0,
      Φ_norm τ z ∈ closedWallWindow r_sm slabCut lo hi ∧
      g (Φ_norm τ z) = g z + τ ∧ Φ_norm τ z ∈ W := by
  have hz_W : z ∈ W := hK_W z hz_cl (by linarith) hgz_hi (by
    have h0 := hno_obs 0 ⟨hT_le0, le_rfl⟩; rwa [hΦ0] at h0)
  rcases eq_or_lt_of_le hT_le0 with rfl | hT_neg
  · intro τ hτ
    have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
    subst hτ0; rw [hΦ0, add_zero]
    exact ⟨hz_cl, rfl, hz_W⟩
  -- For `T_lo < 0`, any point in `closedWallWindow` immediately enters `openWallWindow` at small `t > 0`!
  have hflow_cont : Continuous (fun t : ℝ => Φ_norm (-t) z) :=
    hΦ_cont.comp (continuous_neg.prodMk continuous_const)
  have hderiv_neg : ∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t : ℝ, HasDerivAt (fun u => h (Φ_norm (-u) z)) (-X_norm.lieDeriv h (Φ_norm (-t) z)) t := by
    intro h hh t
    simpa [Function.comp_def] using (hΦ_deriv h hh (-t) z).comp t (hasDerivAt_neg t)
  -- Upper wall immediate entry: `∃ δ₁ > 0, ∀ u ∈ Ioo 0 δ₁, r_sm (Φ_norm (-u) z) < slabCut hi`.
  have hδ₁_ex : ∃ δ₁ > 0, ∀ u ∈ Set.Ioo 0 δ₁, r_sm (Φ_norm (-u) z).1 < slabCut hi := by
    have hle_hi : r_sm z.1 ≤ slabCut hi := by
      cases lo with
      | none => exact hz_cl
      | some _ => exact hz_cl.2
    rcases lt_or_eq_of_le hle_hi with hlt | hEq
    · have hev : ∀ᶠ u in 𝓝 (0 : ℝ), r_sm (Φ_norm (-u) z).1 < slabCut hi :=
        (hr_int.continuous.comp hflow_cont).continuousAt.eventually
          (isOpen_Iio.mem_nhds (by simpa [hΦ0] using hlt))
      obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.eventually_nhds_iff.mp hev
      exact ⟨δ₁, hδ₁, fun u hu => hsub (by rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]; exact hu.2)⟩
    · have hd_neg : -X_norm.lieDeriv (r_sm ∘ Subtype.val) z < 0 :=
        neg_lt_zero.mpr (hwall_hi z hz_W (by rw [hEq, sub_self, abs_zero]; exact (hδ_pos hi).le))
      have hd0 : HasDerivAt (fun u => r_sm (Φ_norm (-u) z).1) (-X_norm.lieDeriv (r_sm ∘ Subtype.val) z) 0 := by
        simpa [neg_zero, hΦ0] using hderiv_neg (r_sm ∘ Subtype.val) hr_int 0
      have hslope := (hasDerivAt_iff_tendsto_slope.mp hd0).eventually (Iio_mem_nhds hd_neg)
      obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hslope
      refine ⟨δ₁, hδ₁, fun u hu => ?_⟩
      have hs : (r_sm (Φ_norm (-u) z).1 - r_sm (Φ_norm (-0) z).1) / (u - 0) < 0 := by
        have hmem : u ∈ Metric.ball (0 : ℝ) δ₁ ∩ {(0 : ℝ)}ᶜ :=
          ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu.1]; exact hu.2, hu.1.ne'⟩
        have := hsub hmem
        simpa [slope_def_field] using this
      rw [neg_zero, hΦ0, sub_zero, hEq] at hs
      have hnum : r_sm (Φ_norm (-u) z).1 - slabCut hi < 0 := by
        by_contra hge
        push Not at hge
        have : 0 ≤ (r_sm (Φ_norm (-u) z).1 - slabCut hi) / u := div_nonneg hge hu.1.le
        linarith
      linarith
  -- Lower wall immediate entry: `∃ δ₂ > 0, ∀ u ∈ Ioo 0 δ₂, ∀ l, lo = some l → slabCut l < r_sm (Φ_norm (-u) z)`.
  have hδ₂_ex : ∃ δ₂ > 0, ∀ u ∈ Set.Ioo 0 δ₂,
      ∀ l : ℕ, lo = some l → slabCut l < r_sm (Φ_norm (-u) z).1 := by
    cases lo with
    | none => exact ⟨1, one_pos, fun _ _ _ h => by cases h⟩
    | some l =>
      have hge_lo : slabCut l ≤ r_sm z.1 := hz_cl.1
      rcases lt_or_eq_of_le hge_lo with hlt | hEq
      · have hev : ∀ᶠ u in 𝓝 (0 : ℝ), slabCut l < r_sm (Φ_norm (-u) z).1 :=
          (hr_int.continuous.comp hflow_cont).continuousAt.eventually
            (isOpen_Ioi.mem_nhds (by simpa [hΦ0] using hlt))
        obtain ⟨δ₂, hδ₂, hsub⟩ := Metric.eventually_nhds_iff.mp hev
        refine ⟨δ₂, hδ₂, fun u hu l' hl' => ?_⟩
        injection hl' with hll; subst hll
        exact hsub (by rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]; exact hu.2)
      · have hd_pos : 0 < -X_norm.lieDeriv (r_sm ∘ Subtype.val) z :=
          neg_pos.mpr (hwall_lo l rfl z hz_W (by rw [← hEq, sub_self, abs_zero]; exact (hδ_pos l).le))
        have hd0 : HasDerivAt (fun u => r_sm (Φ_norm (-u) z).1) (-X_norm.lieDeriv (r_sm ∘ Subtype.val) z) 0 := by
          simpa [neg_zero, hΦ0] using hderiv_neg (r_sm ∘ Subtype.val) hr_int 0
        have hslope := (hasDerivAt_iff_tendsto_slope.mp hd0).eventually (Ioi_mem_nhds hd_pos)
        obtain ⟨δ₂, hδ₂, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hslope
        refine ⟨δ₂, hδ₂, fun u hu l' hl' => ?_⟩
        injection hl' with hll; subst hll
        have hs : 0 < (r_sm (Φ_norm (-u) z).1 - r_sm (Φ_norm (-0) z).1) / (u - 0) := by
          have hmem : u ∈ Metric.ball (0 : ℝ) δ₂ ∩ {(0 : ℝ)}ᶜ :=
            ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu.1]; exact hu.2, hu.1.ne'⟩
          have := hsub hmem
          simpa [slope_def_field] using this
        rw [neg_zero, hΦ0, sub_zero, ← hEq] at hs
        have hnum : 0 < r_sm (Φ_norm (-u) z).1 - slabCut l := by
          by_contra hle
          push Not at hle
          have : (r_sm (Φ_norm (-u) z).1 - slabCut l) / u ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hu.1.le
          linarith
        linarith
  -- Local membership in open `W` near `t = 0`:
  have hδ₃_ex : ∃ δ₃ > 0, ∀ u ∈ Set.Icc 0 δ₃, Φ_norm (-u) z ∈ W := by
    have hev : ∀ᶠ u in 𝓝 (0 : ℝ), Φ_norm (-u) z ∈ W :=
      hflow_cont.continuousAt.eventually (hW_open.mem_nhds (by simpa [hΦ0] using hz_W))
    obtain ⟨δ₃, hδ₃, hsub⟩ := Metric.eventually_nhds_iff.mp hev
    exact ⟨δ₃ / 2, by positivity, fun u hu =>
      hsub (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; linarith [hu.2])⟩
  obtain ⟨δ₁, hδ₁, hlt₁⟩ := hδ₁_ex
  obtain ⟨δ₂, hδ₂, hgt₂⟩ := hδ₂_ex
  obtain ⟨δ₃, hδ₃, hW₃⟩ := hδ₃_ex
  let ε : ℝ := min (min δ₁ δ₂) (min δ₃ (-T_lo)) / 2
  have hmin_pos : 0 < min (min δ₁ δ₂) (min δ₃ (-T_lo)) :=
    lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ (by linarith))
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hε_lt₁ : ε < δ₁ := by
    have h1 : ε < min (min δ₁ δ₂) (min δ₃ (-T_lo)) := by dsimp only [ε]; linarith
    exact lt_of_lt_of_le h1 ((min_le_left _ _).trans (min_le_left _ _))
  have hε_lt₂ : ε < δ₂ := by
    have h1 : ε < min (min δ₁ δ₂) (min δ₃ (-T_lo)) := by dsimp only [ε]; linarith
    exact lt_of_lt_of_le h1 ((min_le_left _ _).trans (min_le_right _ _))
  have hε_le₃ : ε ≤ δ₃ := by
    have h1 : ε ≤ min (min δ₁ δ₂) (min δ₃ (-T_lo)) := by dsimp only [ε]; linarith
    exact h1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_leT : ε ≤ -T_lo := by
    have h1 : ε ≤ min (min δ₁ δ₂) (min δ₃ (-T_lo)) := by dsimp only [ε]; linarith
    exact h1.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- Exact height evolution `g (Φ_norm (-u) z) = g z - u` on `[0, ε]`:
  have hg_init : ∀ u ∈ Set.Icc 0 ε, g (Φ_norm (-u) z) = g z - u := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · rw [neg_zero, hΦ0, sub_zero]
    · let φ : ℝ → ℝ := fun s => g (Φ_norm (-s) z) + s
      have hφ_deriv : ∀ s ∈ Set.Icc 0 u, HasDerivAt φ 0 s := fun s hs => by
        have h1 := (hderiv_neg g hg s).add (hasDerivAt_id s)
        rw [hXn_g _ (hW₃ s ⟨hs.1, hs.2.trans (hu.2.trans hε_le₃)⟩), neg_add_cancel] at h1
        exact h1
      have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_Icc 0 u)
        (fun s hs => (hφ_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hφ_deriv s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hu_pos s hs)]
          ext; simp)
        ⟨hu_pos.le, le_rfl⟩ ⟨le_rfl, hu_pos.le⟩
      dsimp only [φ] at hconst
      rw [neg_zero, hΦ0, add_zero] at hconst
      linarith
  have hopen_init : ∀ u ∈ Set.Ioo 0 ε, Φ_norm (-u) z ∈ openWallWindow r_sm slabCut lo hi := fun u hu => by
    cases lo with
    | none => exact hlt₁ u ⟨hu.1, hu.2.trans hε_lt₁⟩
    | some l => exact ⟨hgt₂ u ⟨hu.1, hu.2.trans hε_lt₂⟩ l rfl, hlt₁ u ⟨hu.1, hu.2.trans hε_lt₁⟩⟩
  have hz'_open : Φ_norm (-ε) z ∈ openWallWindow r_sm slabCut lo hi := by
    cases lo with
    | none => exact hlt₁ ε ⟨hε_pos, hε_lt₁⟩
    | some l => exact ⟨hgt₂ ε ⟨hε_pos, hε_lt₂⟩ l rfl, hlt₁ ε ⟨hε_pos, hε_lt₁⟩⟩
  have hgz' : g (Φ_norm (-ε) z) = g z - ε := hg_init ε ⟨hε_pos.le, le_rfl⟩
  -- Apply `selfTrappingWindow_backward_avoiding` starting from `Φ_norm (-ε) z ∈ openWallWindow`!
  have htail := selfTrappingWindow_backward_avoiding hr_int hδ_pos hg hΦ0 hΦ_cont hΦ_deriv
    hW_open hXn_g hwall_hi hwall_lo hK_W hz'_open (by linarith)
    (T_lo := T_lo + ε) (by linarith) (by linarith)
    (fun σ hσ => by
      rw [hΦ_add]
      exact hno_obs (σ + -ε) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
  intro τ hτ
  by_cases hτ_ge : -ε ≤ τ
  · rcases eq_or_lt_of_le hτ.2 with rfl | hτ_lt0
    · rw [hΦ0, add_zero]; exact ⟨hz_cl, rfl, hz_W⟩
    · have hu_Icc : -τ ∈ Set.Icc 0 ε := ⟨by linarith, by linarith⟩
      have hopen : Φ_norm τ z ∈ openWallWindow r_sm slabCut lo hi := by
        have hEq : Φ_norm τ z = Φ_norm (-(-τ)) z := by rw [neg_neg]
        rw [hEq]
        rcases eq_or_lt_of_le hu_Icc.2 with hEqε | hltε
        · rw [hEqε]; exact hz'_open
        · exact hopen_init (-τ) ⟨by linarith, hltε⟩
      refine ⟨openWallWindow_subset_closed r_sm slabCut lo hi hopen, ?_, ?_⟩
      · have h1 := hg_init (-τ) hu_Icc; rw [neg_neg] at h1; linarith
      · have h1 := hW₃ (-τ) ⟨hu_Icc.1, hu_Icc.2.trans hε_le₃⟩; rwa [neg_neg] at h1
  · have hσ_Icc : τ + ε ∈ Set.Icc (T_lo + ε) 0 := ⟨by linarith [hτ.1], by linarith⟩
    have h1 := htail (τ + ε) hσ_Icc
    have hEq : Φ_norm (τ + ε) (Φ_norm (-ε) z) = Φ_norm τ z := by
      rw [hΦ_add, show τ + ε + -ε = τ by ring]
    rw [hEq, hgz'] at h1
    exact ⟨openWallWindow_subset_closed r_sm slabCut lo hi h1.1, by linarith [h1.2.1], h1.2.2⟩

omit [SecondCountableTopology P] in
/-- **General Wall-Trapped Milnor Theorem 3.1 (`exists_wallTrapped_regular_sublevel_deformationRetract_general`)**:
For ANY downward self-trapping slab window `slabWindow S n R` (`Even (n + R)`), ANY continuous
function `g : CappedCylinder U → ℝ` (smooth on `CappedInterior U`, `-1/2` on bottom, `11/2` on top),
and ANY smooth vector field `X` with `HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true X`
satisfying `0 < X.lieDeriv (g ∘ Subtype.val)` throughout `slabWindow S n R ∩ {a ≤ g ≤ b}`
(`-1/2 < a ≤ b < 11/2`), there exists an explicit strong deformation retraction of
`{w ∈ slabWindow S n R | g w ≤ b}` onto `{w ∈ slabWindow S n R | g w ≤ a}`, whence
`∀ j : ℕ, IsZero (relHomology (X_lo ⊆ X_hi) j)`! -/
theorem exists_wallTrapped_regular_sublevel_deformationRetract_general
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n R : ℕ} (heven : Even (n + R))
    {g : CappedCylinder U → ℝ} (hg_cont : Continuous g)
    (hg_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (g ∘ Subtype.val : CappedInterior U → ℝ))
    (hg_bot : ∀ x : P, g (cappedBottom U x) = -(1 / 2 : ℝ))
    (hg_top : ∀ u : U, g (cappedTop U u) = (11 / 2 : ℝ))
    (X : SmoothVectorField 5 (CappedInterior U))
    (hX_walls : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true X)
    {a b : ℝ} (ha : -(1 / 2 : ℝ) < a) (hab : a ≤ b) (hb : b < 11 / 2)
    (hX_pos : ∀ w : CappedInterior U, w.1 ∈ slabWindow S n R → a ≤ g w.1 → g w.1 ≤ b →
      0 < X.lieDeriv (g ∘ Subtype.val) w) :
    let X_lo : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ g w ≤ a}
    let X_hi : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ g w ≤ b}
    let hsub : X_lo ⊆ X_hi := fun _ hw => ⟨hw.1, hw.2.trans hab⟩
    (∃ H : C(unitInterval × X_hi, X_hi),
      (∀ x, H (0, x) = x) ∧
      (∀ x, (H (1, x)).1 ∈ X_lo) ∧
      (∀ t x, x.1 ∈ X_lo → H (t, x) = x)) ∧
    (∀ j : ℕ, IsZero (relHomology hsub j)) := by
  intro X_lo X_hi hsub
  let K_reg : Set (CappedInterior U) := {w | w.1 ∈ slabWindow S n R ∧ a ≤ g w.1 ∧ g w.1 ≤ b}
  let U_reg : Set (CappedInterior U) := {w | 0 < X.lieDeriv (g ∘ Subtype.val) w}
  have hK_cpt : IsCompact K_reg :=
    isCompact_slabWindow_band_in_interior S n R hg_cont hg_bot hg_top ha hb
  have hU_open : IsOpen U_reg := isOpen_lt continuous_const (X.contMDiff_lieDeriv hg_sm).continuous
  have hKU : K_reg ⊆ U_reg := fun w hw => hX_pos w hw.1 hw.2.1 hw.2.2
  obtain ⟨X_norm, W, K_supp, Φ_norm, hW_open, hKW, hWK, _, hKsupp_U,
    _, hXn_col, hXn_g, hΦ0, hΦ_add, _, hΦ_sm, _, hΦ_deriv⟩ :=
    exists_compact_normalized_collinear_flow_5d hg_sm X hK_cpt hU_open hKU fun _ hw => hw
  have hXn_wall_hi : ∀ w ∈ W, |S.r_sm w.1 - S.slabCut (n + R)| ≤ S.δ_wall (n + R) →
      0 < X_norm.lieDeriv (S.r_sm ∘ Subtype.val) w := fun w hw habs => by
    change 0 < mfderivReal 5 (S.r_sm ∘ Subtype.val) w (X_norm.toFun w)
    rw [hXn_col w hw, map_smul, smul_eq_mul]
    rcases heven with ⟨j, hj⟩
    have hwall := hX_walls.1 j w (by simpa [show 2 * j = n + R by omega] using habs)
    simp only [↓reduceIte] at hwall
    exact mul_pos (inv_pos.mpr (hKsupp_U (hWK hw))) hwall
  have hXn_wall_lo : ∀ l : ℕ, slabWindowLo n R = some l → ∀ w ∈ W,
      |S.r_sm w.1 - S.slabCut l| ≤ S.δ_wall l →
      X_norm.lieDeriv (S.r_sm ∘ Subtype.val) w < 0 := fun l hl w hw habs => by
    change mfderivReal 5 (S.r_sm ∘ Subtype.val) w (X_norm.toFun w) < 0
    rw [hXn_col w hw, map_smul, smul_eq_mul]
    rcases slabWindowLo_odd_of_even heven hl with ⟨j, rfl⟩
    have hwall := hX_walls.2 j w habs
    simp only [↓reduceIte] at hwall
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (hKsupp_U (hWK hw))) hwall
  have hK_W : ∀ w ∈ closedWallWindow S.r_sm S.slabCut (slabWindowLo n R) (n + R),
      a ≤ g w.1 → g w.1 ≤ b → w ∉ (∅ : Set (CappedInterior U)) → w ∈ W := fun w hw ha' hb' _ =>
    hKW ⟨(mem_slabWindow_iff_mem_closedWallWindow S n R w).mpr hw, ha', hb'⟩
  -- For any `p = (t, x) ∈ unitInterval × X_hi` with `a ≤ g x.1`, backward flow stays in `X_hi`!
  have hflow_mem : ∀ (t : unitInterval) (x : X_hi) (hge : a ≤ g x.1),
      let hint : x.1 ∈ CappedInterior U :=
        mem_cappedInterior_of_gt_bot_lt_top hg_bot hg_top (lt_of_lt_of_le ha hge) (lt_of_le_of_lt x.2.2 hb)
      let τ : ℝ := -(t : ℝ) * (g x.1 - a)
      (Φ_norm τ ⟨x.1, hint⟩).1 ∈ X_hi ∧ g (Φ_norm τ ⟨x.1, hint⟩).1 = g x.1 + τ := by
    intro t x hge hint τ
    have hcl : (⟨x.1, hint⟩ : CappedInterior U) ∈
        closedWallWindow S.r_sm S.slabCut (slabWindowLo n R) (n + R) :=
      (mem_slabWindow_iff_mem_closedWallWindow S n R ⟨x.1, hint⟩).mp x.2.1
    have hT_le0 : -(g x.1 - a) ≤ 0 := by linarith
    have hτ_Icc : τ ∈ Set.Icc (-(g x.1 - a)) 0 := by
      dsimp only [τ]
      constructor
      · nlinarith [t.2.2, hge]
      · nlinarith [t.2.1, hge]
    have hres := selfTrappingClosedWindow_backward_avoiding S.r_sm_smooth_int
      (fun k => (S.δ_wall_bounds k).1) hg_sm hΦ0 hΦ_add hΦ_sm.continuous hΦ_deriv
      hW_open hXn_g hXn_wall_hi hXn_wall_lo hK_W hcl x.2.2 hT_le0
      (by change a ≤ g x.1 + -(g x.1 - a); linarith)
      (fun _ _ => Set.notMem_empty _) τ hτ_Icc
    have hres_g : g (Φ_norm τ ⟨x.1, hint⟩).1 = g x.1 + τ := hres.2.1
    exact ⟨⟨(mem_slabWindow_iff_mem_closedWallWindow S n R _).mpr hres.1,
      by rw [hres_g]; linarith [hτ_Icc.2, x.2.2]⟩, hres_g⟩
  let Hfun : unitInterval × X_hi → X_hi := fun p =>
    if h : a ≤ g p.2.1 then
      let hint : p.2.1 ∈ CappedInterior U :=
        mem_cappedInterior_of_gt_bot_lt_top hg_bot hg_top (lt_of_lt_of_le ha h) (lt_of_le_of_lt p.2.2.2 hb)
      ⟨(Φ_norm (-(p.1 : ℝ) * (g p.2.1 - a)) ⟨p.2.1, hint⟩).1, (hflow_mem p.1 p.2 h).1⟩
    else p.2
  have hH_cont : Continuous Hfun := by
    let C₁ : Set (unitInterval × X_hi) := {p | g p.2.1 ≤ a}
    let C₂ : Set (unitInterval × X_hi) := {p | a ≤ g p.2.1}
    have hC₁ : IsClosed C₁ := isClosed_le (hg_cont.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
    have hC₂ : IsClosed C₂ := isClosed_le continuous_const (hg_cont.comp (continuous_subtype_val.comp continuous_snd))
    have hcov : C₁ ∪ C₂ = Set.univ := by
      ext p; simp only [Set.mem_union, Set.mem_univ, iff_true, C₁, C₂, Set.mem_ofPred_eq]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hC₁ hC₂
    · refine continuous_snd.continuousOn.congr fun p hp => ?_
      dsimp only [Hfun]
      by_cases h : a ≤ g p.2.1
      · simp only [h, ↓reduceDIte]
        have hEq : g p.2.1 = a := le_antisymm hp h
        have h0 : -(p.1 : ℝ) * (g p.2.1 - a) = 0 := by rw [hEq, sub_self, mul_zero]
        apply Subtype.ext
        change (Φ_norm (-(p.1 : ℝ) * (g p.2.1 - a)) _).1 = p.2.1
        rw [h0, hΦ0]
      · simp only [h, ↓reduceDIte]
    · have hC₂_int : ∀ p ∈ C₂, p.2.1 ∈ CappedInterior U := fun p hp =>
        mem_cappedInterior_of_gt_bot_lt_top hg_bot hg_top (lt_of_lt_of_le ha hp) (lt_of_le_of_lt p.2.2.2 hb)
      have hval_cont : ContinuousOn (fun p : unitInterval × X_hi => (Hfun p).1) C₂ := by
        rw [continuousOn_iff_continuous_domRestrict]
        let toInt : C₂ → CappedInterior U := fun p => ⟨p.1.2.1, hC₂_int p.1 p.2⟩
        have htoInt_cont : Continuous toInt :=
          continuous_induced_rng.mpr (show Continuous (fun p : C₂ => p.1.2.1) from
            continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
        have htime_cont : Continuous (fun p : C₂ => -(p.1.1 : ℝ) * (g p.1.2.1 - a)) :=
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).neg.mul
            ((hg_cont.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).sub continuous_const)
        have hcomp : Continuous (fun p : C₂ => (Φ_norm (-(p.1.1 : ℝ) * (g p.1.2.1 - a)) (toInt p)).1) :=
          continuous_subtype_val.comp (hΦ_sm.continuous.comp (htime_cont.prodMk htoInt_cont))
        refine hcomp.congr fun p => ?_
        change (Φ_norm (-(p.1.1 : ℝ) * (g p.1.2.1 - a)) (toInt p)).1 = (Hfun p.1).1
        dsimp only [Hfun]
        have hp2 : a ≤ g p.1.2.1 := p.2
        simp only [hp2, ↓reduceDIte]
        rfl
      exact continuousOn_iff_continuous_domRestrict.mpr
        (continuous_induced_rng.mpr (continuousOn_iff_continuous_domRestrict.mp hval_cont))
  let H : C(unitInterval × X_hi, X_hi) := ⟨Hfun, hH_cont⟩
  have hH0 : ∀ x : X_hi, H (0, x) = x := fun x => by
    apply Subtype.ext
    change (Hfun (0, x)).1 = x.1
    dsimp only [Hfun]
    by_cases h : a ≤ g x.1
    · simp only [h, ↓reduceDIte]
      have h0 : -((0 : unitInterval) : ℝ) * (g x.1 - a) = 0 := by simp
      change (Φ_norm (-((0 : unitInterval) : ℝ) * (g x.1 - a)) _).1 = x.1
      rw [h0, hΦ0]
    · simp only [h, ↓reduceDIte]
  have hH1 : ∀ x : X_hi, (H (1, x)).1 ∈ X_lo := fun x => by
    change (Hfun (1, x)).1 ∈ X_lo
    dsimp only [Hfun]
    by_cases h : a ≤ g x.1
    · simp only [h, ↓reduceDIte]
      refine ⟨(hflow_mem 1 x h).1.1, ?_⟩
      have hg1 := (hflow_mem 1 x h).2
      change g (Φ_norm (-((1 : unitInterval) : ℝ) * (g x.1 - a)) _).1 ≤ a
      rw [hg1]
      have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
      rw [h1]; linarith
    · simp only [h, ↓reduceDIte]; exact ⟨x.2.1, le_of_not_ge h⟩
  have hHfix : ∀ t (x : X_hi), x.1 ∈ X_lo → H (t, x) = x := fun t x hx => by
    apply Subtype.ext
    change (Hfun (t, x)).1 = x.1
    dsimp only [Hfun]
    by_cases h : a ≤ g x.1
    · simp only [h, ↓reduceDIte]
      have hEq : g x.1 = a := le_antisymm hx.2 h
      have h0 : -(t : ℝ) * (g x.1 - a) = 0 := by rw [hEq, sub_self, mul_zero]
      change (Φ_norm (-(t : ℝ) * (g x.1 - a)) _).1 = x.1
      rw [h0, hΦ0]
    · simp only [h, ↓reduceDIte]
  exact ⟨⟨H, hH0, hH1, hHfix⟩,
    isZero_relHomology_of_strongDeformationRetract hsub H hH0 hH1 (fun t y => hHfix t ⟨y.1, hsub y.2⟩ y.2)⟩

omit [SecondCountableTopology P] in
/-- **Wall-Trapped Milnor Theorem 3.1 (`exists_wallTrapped_regular_sublevel_deformationRetract`)**:
On ANY downward self-trapping slab window `slabWindow S n R` (`Even (n + R)`), every regular
interior height band `[a, b]` (`-1/2 < a ≤ b < 11/2`) containing no critical points of `S.F_self`
admits a strong deformation retraction of `{w ∈ slabWindow S n R | S.F_self w ≤ b}` onto
`{w ∈ slabWindow S n R | S.F_self w ≤ a}`, whence all relative singular homology groups vanish! -/
theorem exists_wallTrapped_regular_sublevel_deformationRetract
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n R : ℕ} (heven : Even (n + R))
    {a b : ℝ} (ha : -(1 / 2 : ℝ) < a) (hab : a ≤ b) (hb : b < 11 / 2)
    (hno_crit : ∀ w : CappedInterior U, w.1 ∈ slabWindow S n R → a ≤ S.F_self w.1 → S.F_self w.1 ≤ b →
      ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w) :
    let X_lo : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ a}
    let X_hi : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ b}
    let hsub : X_lo ⊆ X_hi := fun _ hw => ⟨hw.1, hw.2.trans hab⟩
    (∃ H : C(unitInterval × X_hi, X_hi),
      (∀ x, H (0, x) = x) ∧
      (∀ x, (H (1, x)).1 ∈ X_lo) ∧
      (∀ t x, x.1 ∈ X_lo → H (t, x) = x)) ∧
    (∀ j : ℕ, IsZero (relHomology hsub j)) :=
  exists_wallTrapped_regular_sublevel_deformationRetract_general S heven
    S.F_self_continuous S.F_self_smooth_int S.F_self_bot S.F_self_top S.X_self S.X_self_walls
    ha hab hb fun w hwin ha' hb' => (S.X_self_pos w).mpr (hno_crit w hwin ha' hb')

omit [SecondCountableTopology P] in
/-- Every non-origin point in a smooth Morse chart is a regular point of `S.F_self`. -/
private lemma not_isCriticalPt_of_mem_morse_chart_ne
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {k : ℕ} {p : CappedInterior U} {φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5)}
    (hp_src : p ∈ φ.source) (hφp : φ p = 0)
    (_hφ_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source)
    (hφs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target)
    (hquad : ∀ y ∈ φ.target, S.F_self (φ.symm y).1 = S.F_self p.1 + morseQuad k 5 y)
    {w : CappedInterior U} (hw : w ∈ φ.source) (hne : w ≠ p) :
    ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w := by
  intro hcrit
  have hφw_ne : φ w ≠ 0 := fun h0 => hne (by
    have h1 := φ.left_inv hw; rw [h0, ← hφp, φ.left_inv hp_src] at h1; exact h1.symm)
  have hfd_zero : fderiv ℝ ((S.F_self ∘ Subtype.val) ∘ φ.symm) (φ w) = 0 := by
    have h1 := (S.F_self_smooth_int (φ.symm (φ w))).mdifferentiableAt (by simp)
    have h2 := (hφs_sm.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hw))).mdifferentiableAt (by simp)
    have hd : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ((S.F_self ∘ Subtype.val) ∘ φ.symm) (φ w) :=
      h1.comp (φ w) h2
    have hmfd : mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ((S.F_self ∘ Subtype.val) ∘ φ.symm) (φ w) = 0 := by
      rw [mfderiv_comp (φ w) h1 h2]
      have hcrit_mf : mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (S.F_self ∘ Subtype.val) (φ.symm (φ w)) = 0 := by
        rw [φ.left_inv hw]; exact hcrit
      rw [hcrit_mf, ContinuousLinearMap.zero_comp]
    rw [mfderiv] at hmfd
    simp only [hd, ↓reduceIte, writtenInExtChartAt, extChartAt_self_apply, modelWithCornersSelf_coe,
      Set.range_id, fderivWithin_univ] at hmfd
    ext v
    have hv := congrArg (fun L => (tangentSpaceCastModel 𝓘(ℝ, ℝ) (((S.F_self ∘ Subtype.val) ∘ φ.symm) (φ w)))
      (L ((tangentSpaceCastModel (𝓘(ℝ, Euc 5)) (φ w)).symm v))) hmfd
    simpa [Function.comp_def] using hv
  have hev : ((S.F_self ∘ Subtype.val) ∘ φ.symm) =ᶠ[𝓝 (φ w)] fun z => S.F_self p.1 + morseQuad k 5 z := by
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hw)] with z hz; exact hquad z hz
  rw [hev.fderiv_eq] at hfd_zero
  have hq_diff : DifferentiableAt ℝ (morseQuad k 5) (φ w) := by
    have hEq : morseQuad k 5 = fun z => posNormSq k 5 z - negNormSq k 5 z := funext (morseQuad_eq_pos_sub_neg k 5)
    rw [hEq]
    exact ((hasFDerivAt_posNormSq k 5 (φ w)).sub (hasFDerivAt_negNormSq k 5 (φ w))).differentiableAt
  rw [(hq_diff.hasFDerivAt.const_add (S.F_self p.1)).fderiv] at hfd_zero
  have hval := congrArg (fun L : Euc 5 →L[ℝ] ℝ => L (morseGradVec k 5 (φ w))) hfd_zero
  rw [fderiv_morseQuad_morseGradVec, zero_apply] at hval
  have hpos : 0 < 2 * ‖φ w‖ ^ 2 := by have := norm_pos_iff.mpr hφw_ne; positivity
  linarith

/-- Continuity of finite closed-cover piecewise maps on any topological space. -/
private lemma continuous_of_fin_closed_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {N : ℕ} {C : Fin N → Set X}
    (hclosed : ∀ i, IsClosed (C i))
    (hcov : (⋃ i : Fin N, C i) = Set.univ)
    (hcont : ∀ i, ContinuousOn f (C i)) :
    Continuous f := by
  rw [← continuousOn_univ, ← hcov]
  have haux : ∀ (s : Finset (Fin N)), ContinuousOn f (⋃ i ∈ s, C i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hEq : (⋃ i ∈ insert a s, C i) = C a ∪ (⋃ i ∈ s, C i) := by
        ext x; simp
      rw [hEq]
      exact ContinuousOn.union_of_isClosed (hcont a) ih (hclosed a)
        (isClosed_biUnion_finset fun i _ => hclosed i)
  have huniv : (⋃ i : Fin N, C i) = (⋃ i ∈ (Finset.univ : Finset (Fin N)), C i) := by
    ext x; simp
  rw [huniv]
  exact haux Finset.univ

set_option maxHeartbeats 1600000 in
omit [SecondCountableTopology P] in
/-- **Wall-Trapped Milnor Theorem 3.2 + Singular Homology Excision
(`exists_wallTrapped_singleLevel_handle_attachment_and_excision`)**:
Suppose `Even (n + R)` (`slabWindow S n R` is downward self-trapping), `k : Fin 6`,
`v ∈ (k - 1/4, k + 1/4)`, `-1/2 < a < v < b < 11/2`, and EVERY critical point of `S.F_self` in
`slabWindow S n R ∩ {a ≤ F_self ≤ b}` lies at the single critical value `v` (all necessarily of
Morse index `k` by `S.self_indexed`!). Let `N` be the finite number of such critical points.
Then:
1. There exist `ε > 0` (`a < v - ε`, `v + ε < b`) and pairwise disjoint compact Morse handle
   embeddings `e : Fin N → (DiffTop.unitDisk k.1 × DiffTop.unitDisk (5 - k.1)) → CappedInterior U`
   strictly trapped inside `slabWindow S n R` whose centers `e i (0, 0)` enumerate all `N` critical
   points and whose handle cores `Core_i = (fun u => (e i (u, 0)).1) '' Set.univ` attach along
   `S^{k-1} × {0}` to `{w ∈ slabWindow S n R | S.F_self w ≤ v - ε}`,
2. `X_hi = {w ∈ slabWindow S n R | S.F_self w ≤ b}` has an intermediate modified sublevel `M_mod`
   (`X_{v-ε} ∪ ⋃_i Core_i ⊆ M_mod ⊆ X_hi`) with explicit strong deformation retractions
   `X_hi ↘ M_mod` and `M_mod ↘ X_{v-ε} ∪ ⋃_i Core_i`,
3. Applying `isIso_relHomologyMap_excision` (backed by `DiffTop.singularHomology_excision_subspace_isIso`),
   `relHomology_clopen_fin_zero_and_free`, `relHomology_handleInterior_collar_iso_diskPair`, and
   `relHomology_unitDisk_sphere` yields:
   - **`∀ j : ℕ, j ≠ k.1 → IsZero (relHomology (X_lo ⊆ X_hi) j)`**, AND
   - **`Nonempty (relHomology (X_lo ⊆ X_hi) k.1 ≅ AddCommGrpCat.of (Fin N → ℤ))`**! -/
theorem exists_wallTrapped_singleLevel_handle_attachment_and_excision
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n R : ℕ} (heven : Even (n + R))
    (k : Fin 6) {v a b : ℝ}
    (hv_band : v ∈ Set.Ioo ((k.1 : ℝ) - 1 / 4) ((k.1 : ℝ) + 1 / 4))
    (ha : -(1 / 2 : ℝ) < a) (hav : a < v) (hvb : v < b) (hb : b < 11 / 2)
    (hsingle : ∀ p : CappedInterior U,
      IsCriticalPt 5 (S.F_self ∘ Subtype.val) p → p.1 ∈ slabWindow S n R →
      a ≤ S.F_self p.1 → S.F_self p.1 ≤ b → S.F_self p.1 = v) :
    let Crit : Set (CappedInterior U) :=
      {p | IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ p.1 ∈ slabWindow S n R ∧
        a ≤ S.F_self p.1 ∧ S.F_self p.1 ≤ b}
    have hCrit_fin : Crit.Finite :=
      (S.crit_in_sublevel_finite (n + R)).subset fun _ hp => ⟨hp.1, hp.2.1.2⟩
    let N : ℕ := hCrit_fin.toFinset.card
    let X_lo : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ a}
    let X_hi : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ b}
    let hsub : X_lo ⊆ X_hi := fun _ hw => ⟨hw.1, hw.2.trans (hav.trans hvb).le⟩
    (∃ (ε : ℝ) (e : Fin N → DiffTop.unitDisk k.1 × DiffTop.unitDisk (5 - k.1) → CappedInterior U),
      0 < ε ∧ a < v - ε ∧ v + ε < b ∧
      (∀ i, Topology.IsEmbedding (e i)) ∧
      (Pairwise fun i j => Disjoint (Set.range (e i)) (Set.range (e j))) ∧
      (∀ i p, (e i p).1 ∈ slabWindow S n R) ∧
      (Set.range (fun i => e i (⟨0, Metric.mem_closedBall_self zero_le_one⟩,
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩)) = Crit)) ∧
    (∀ j : ℕ, j ≠ k.1 → IsZero (relHomology hsub j)) ∧
    Nonempty (relHomology hsub k.1 ≅ AddCommGrpCat.of (Fin N → ℤ)) := by
  classical
  intro Crit hCrit_fin N X_lo X_hi hsub
  -- Case `N = 0`: no critical points in the band → Milnor Thm. 3.1 directly!
  by_cases hN0 : N = 0
  · have hCrit_empty : Crit = ∅ := by
      rw [← Set.Finite.toFinset_eq_empty (h := hCrit_fin), ← Finset.card_eq_zero]
      exact hN0
    have hno_crit : ∀ p : CappedInterior U, p.1 ∈ slabWindow S n R → a ≤ S.F_self p.1 → S.F_self p.1 ≤ b →
        ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) p := fun p h1 h2 h3 hc => by
      have hm : p ∈ Crit := ⟨hc, h1, h2, h3⟩
      rw [hCrit_empty] at hm; exact hm
    have hZ := (exists_wallTrapped_regular_sublevel_deformationRetract S heven ha (hav.trans hvb).le hb hno_crit).2
    let ε0 : ℝ := min (v - a) (b - v) / 2
    have hε0 : 0 < ε0 := by dsimp only [ε0]; positivity
    have hfin0_zero : IsZero (AddCommGrpCat.of (Fin N → ℤ)) := by
      rw [IsZero.iff_id_eq_zero]; ext f i; exact absurd (show i.1 < 0 by omega) (Nat.not_lt_zero _)
    refine ⟨⟨ε0, fun i => absurd (show i.1 < 0 by omega) (Nat.not_lt_zero _), hε0,
      by dsimp only [ε0]; linarith [min_le_left (v - a) (b - v)],
      by dsimp only [ε0]; linarith [min_le_right (v - a) (b - v)],
      fun i => absurd (show i.1 < 0 by omega) (Nat.not_lt_zero _),
      fun i => absurd (show i.1 < 0 by omega) (Nat.not_lt_zero _),
      fun i => absurd (show i.1 < 0 by omega) (Nat.not_lt_zero _),
      by ext q; simp only [Set.mem_range, hCrit_empty, Set.mem_empty_iff_false, iff_false, not_exists]
         intro i; exact absurd (show i.1 < 0 by omega) (Nat.not_lt_zero _)⟩,
      fun j _ => hZ j, ⟨(hZ k.1).iso hfin0_zero⟩⟩
  -- Now `N ≥ 1`: enumerate `Crit` by `p : Fin N → CappedInterior U`!
  let eCrit : Fin N ≃ hCrit_fin.toFinset := (Fintype.equivFinOfCardEq (by simp [N])).symm
  let p : Fin N → CappedInterior U := fun i => (eCrit i).1
  have hp_mem : ∀ i : Fin N, p i ∈ Crit := fun i => hCrit_fin.mem_toFinset.mp (eCrit i).2
  have hp_inj : Function.Injective p := fun i j h => eCrit.injective (Subtype.ext h)
  have hp_range : Set.range p = Crit := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact hp_mem i
    · intro hx; exact ⟨eCrit.symm ⟨x, hCrit_fin.mem_toFinset.mpr hx⟩, by simp [p]⟩
  have hp_val : ∀ i : Fin N, S.F_self (p i).1 = v := fun i =>
    hsingle (p i) (hp_mem i).1 (hp_mem i).2.1 (hp_mem i).2.2.1 (hp_mem i).2.2.2
  have hp_idx : ∀ i : Fin N, (S.critIdx (p i)).1 = k.1 := fun i => by
    have hband := S.self_indexed (p i) (hp_mem i).1
    rw [hp_val i] at hband
    have h1 : ((S.critIdx (p i)).1 : ℝ) - 1 / 4 < (k.1 : ℝ) + 1 / 4 := lt_trans hband.1 hv_band.2
    have h2 : (k.1 : ℝ) - 1 / 4 < ((S.critIdx (p i)).1 : ℝ) + 1 / 4 := lt_trans hv_band.1 hband.2
    have hlt1 : (S.critIdx (p i)).1 < k.1 + 1 := by exact_mod_cast (by linarith : ((S.critIdx (p i)).1 : ℝ) < (k.1 : ℝ) + 1)
    have hlt2 : k.1 < (S.critIdx (p i)).1 + 1 := by exact_mod_cast (by linarith : (k.1 : ℝ) < ((S.critIdx (p i)).1 : ℝ) + 1)
    omega
  -- Step 1: Extract smooth Morse charts `φ i` at each `p i` with exact index `k.1`!
  have hchart_ex : ∀ i : Fin N,
      ∃ φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
        p i ∈ φ.source ∧ φ (p i) = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
        (∀ z ∈ φ.target, S.F_self (φ.symm z).1 = v + morseQuad k.1 5 z) := fun i => by
    obtain ⟨k', hk', φ, hps, hφp, hφ_sm, hφs_sm, hquad⟩ :=
      exists_smooth_morse_chart S.F_self_smooth_int S.F_self_isMorse (p i) (hp_mem i).1
    have hk'_eq : k' = k.1 := by
      have h1 := S.critIdx_unique (p i) (hp_mem i).1 k' hk' φ hps hφp
        (hφ_sm.of_le (by simp)) (hφs_sm.of_le (by simp)) hquad
      exact h1.trans (hp_idx i)
    subst hk'_eq
    exact ⟨φ, hps, hφp, hφ_sm, hφs_sm, fun z hz => by
      have hq : S.F_self (φ.symm z).1 = S.F_self (p i).1 + morseQuad k.1 5 z := hquad z hz
      rw [hq, hp_val i]⟩
  choose φ hφ_src hφ_zero hφ_sm hφs_sm hφ_quad using hchart_ex
  -- Step 2: Choose pairwise disjoint open neighborhoods `V_i` of `p i` staying inside `openWallWindow`,
  -- away from ALL walls `n + R` and `slabWindowLo n R`, and inside `{a < F_self < b}`!
  have hopen_win : IsOpen (openWallWindow S.r_sm S.slabCut (slabWindowLo n R) (n + R)) :=
    isOpen_openWallWindow S.r_sm_continuous S.slabCut _ _
  let W_safe : Set (CappedInterior U) :=
    openWallWindow S.r_sm S.slabCut (slabWindowLo n R) (n + R) ∩
    (⋂ m : Fin (n + R + 1), {w | S.δ_wall m.1 < |S.r_sm w.1 - S.slabCut m.1|}) ∩
    {w | a < S.F_self w.1 ∧ S.F_self w.1 < b}
  have hW_safe_open : IsOpen W_safe := by
    have h1 : IsOpen (⋂ m : Fin (n + R + 1), {w : CappedInterior U | S.δ_wall m.1 < |S.r_sm w.1 - S.slabCut m.1|}) :=
      isOpen_iInter_of_finite fun m =>
        isOpen_lt continuous_const (((S.r_sm_continuous.comp continuous_subtype_val).sub continuous_const).abs)
    have h3 : IsOpen {w : CappedInterior U | a < S.F_self w.1 ∧ S.F_self w.1 < b} :=
      (isOpen_lt continuous_const (S.F_self_continuous.comp continuous_subtype_val)).inter
        (isOpen_lt (S.F_self_continuous.comp continuous_subtype_val) continuous_const)
    exact (hopen_win.inter h1).inter h3
  have hW_safe_no_wall : ∀ w ∈ W_safe, ∀ m : ℕ, S.δ_wall m < |S.r_sm w.1 - S.slabCut m| := fun w hw m => by
    by_cases hm : m < n + R + 1
    · exact Set.mem_iInter.mp hw.1.2 ⟨m, hm⟩
    · have hlt : S.r_sm w.1 < S.slabCut (n + R) := by
        have hopen := hw.1.1
        cases hlo : slabWindowLo n R with
        | none => rw [hlo] at hopen; exact hopen
        | some l => rw [hlo] at hopen; exact hopen.2
      have hstep : S.slabCut (n + R) + 1 / 4 ≤ S.slabCut m :=
        (S.slabCut_step (n + R)).trans (S.slabCut_strictMono.monotone (by omega))
      have hδ : S.δ_wall m ≤ 1 / 16 := (S.δ_wall_bounds m).2
      rw [abs_of_neg (by linarith)]
      linarith
  have hp_safe : ∀ i : Fin N, p i ∈ W_safe := fun i => by
    have hcl := (mem_slabWindow_iff_mem_closedWallWindow S n R (p i)).mp (hp_mem i).2.1
    have hno_hi := S.crit_no_wall (p i) (hp_mem i).1 (n + R)
    have hne_hi : S.r_sm (p i).1 ≠ S.slabCut (n + R) := fun h => by
      rw [h, sub_self, abs_zero] at hno_hi; linarith [(S.δ_wall_bounds (n + R)).1]
    have hopen_p : p i ∈ openWallWindow S.r_sm S.slabCut (slabWindowLo n R) (n + R) := by
      cases hlo : slabWindowLo n R with
      | none =>
        rw [hlo] at hcl; exact lt_of_le_of_ne hcl hne_hi
      | some l =>
        rw [hlo] at hcl
        have hno_l := S.crit_no_wall (p i) (hp_mem i).1 l
        have hne_l : S.r_sm (p i).1 ≠ S.slabCut l := fun h => by
          rw [h, sub_self, abs_zero] at hno_l; linarith [(S.δ_wall_bounds l).1]
        exact ⟨lt_of_le_of_ne hcl.1 hne_l.symm, lt_of_le_of_ne hcl.2 hne_hi⟩
    exact ⟨⟨hopen_p, Set.mem_iInter.mpr fun m => S.crit_no_wall (p i) (hp_mem i).1 m.1⟩,
      by change a < S.F_self (p i).1 ∧ S.F_self (p i).1 < b; rw [hp_val i]; exact ⟨hav, hvb⟩⟩
  -- Pairwise Hausdorff separation of the `N` points `p i` inside `W_safe ∩ (φ i).source`:
  have hpair_disj_ex : ∃ V : Fin N → Set (CappedInterior U),
      (∀ i, IsOpen (V i) ∧ p i ∈ V i ∧ V i ⊆ W_safe ∩ (φ i).source) ∧
      Pairwise (Disjoint on V) := by
    have hstep : ∀ q : {q : Fin N × Fin N // q.1 < q.2},
        ∃ (O₁ O₂ : Set (CappedInterior U)), IsOpen O₁ ∧ IsOpen O₂ ∧
          p q.1.1 ∈ O₁ ∧ p q.1.2 ∈ O₂ ∧ Disjoint O₁ O₂ :=
      fun q => t2_separation (fun h => (ne_of_lt q.2) (hp_inj h))
    choose O₁ O₂ hO₁_open hO₂_open hO₁_mem hO₂_mem hO_disj using hstep
    let V : Fin N → Set (CappedInterior U) := fun i =>
      (W_safe ∩ (φ i).source) ∩
      (⋂ j : {j : Fin N // i < j}, O₁ ⟨(i, j.1), j.2⟩) ∩
      (⋂ j : {j : Fin N // j < i}, O₂ ⟨(j.1, i), j.2⟩)
    refine ⟨V, fun i => ?_, fun i j hij => ?_⟩
    · refine ⟨((hW_safe_open.inter (φ i).open_source).inter
          (isOpen_iInter_of_finite fun j : {j : Fin N // i < j} => hO₁_open ⟨(i, j.1), j.2⟩)).inter
          (isOpen_iInter_of_finite fun j : {j : Fin N // j < i} => hO₂_open ⟨(j.1, i), j.2⟩),
        ⟨⟨⟨hp_safe i, hφ_src i⟩,
          Set.mem_iInter.mpr fun j => hO₁_mem ⟨(i, j.1), j.2⟩⟩,
          Set.mem_iInter.mpr fun j => hO₂_mem ⟨(j.1, i), j.2⟩⟩,
        Set.inter_subset_left.trans Set.inter_subset_left⟩
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (hO_disj ⟨(i, j), hlt⟩).mono
          (Set.inter_subset_left.trans (Set.inter_subset_right.trans (Set.iInter_subset _ ⟨j, hlt⟩)))
          (Set.inter_subset_right.trans (Set.iInter_subset _ ⟨i, hlt⟩))
      · exact (hO_disj ⟨(j, i), hgt⟩).symm.mono
          (Set.inter_subset_right.trans (Set.iInter_subset _ ⟨j, hgt⟩))
          (Set.inter_subset_left.trans (Set.inter_subset_right.trans (Set.iInter_subset _ ⟨i, hgt⟩)))
  obtain ⟨V, hV_props, hV_disj⟩ := hpair_disj_ex
  -- For each `i`, pick `r_i > 0` with `Metric.closedBall 0 r_i ⊆ (φ i).target ∩ (φ i).symm ⁻¹' (V i)`:
  have hr_i_ex : ∀ i : Fin N, ∃ r_i > 0,
      Metric.closedBall (0 : Euc 5) r_i ⊆ (φ i).target ∧
      (φ i).symm '' Metric.closedBall (0 : Euc 5) r_i ⊆ V i := fun i => by
    have hO_open : IsOpen ((φ i).target ∩ (φ i).symm ⁻¹' (V i)) :=
      (φ i).continuousOn_symm.isOpen_inter_preimage (φ i).open_target (hV_props i).1
    have h0_mem : (0 : Euc 5) ∈ (φ i).target ∩ (φ i).symm ⁻¹' (V i) :=
      ⟨hφ_zero i ▸ (φ i).map_source (hφ_src i), by
        rw [Set.mem_preimage, ← hφ_zero i, (φ i).left_inv (hφ_src i)]; exact (hV_props i).2.1⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hO_open 0 h0_mem
    refine ⟨ρ / 2, by positivity, ?_, ?_⟩
    · exact (Metric.closedBall_subset_ball (by linarith)).trans (hball.trans Set.inter_subset_left)
    · rintro _ ⟨z, hz, rfl⟩
      exact (hball (Metric.closedBall_subset_ball (by linarith) hz)).2
  choose r_i hr_i_pos hr_i_tgt hr_i_V using hr_i_ex
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
  let i₀ : Fin N := ⟨0, hN_pos⟩
  let r₀ : ℝ := Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ r_i
  have hr₀_pos : 0 < r₀ := (Finset.lt_inf'_iff _).mpr fun i _ => hr_i_pos i
  have hr₀_le : ∀ i : Fin N, r₀ ≤ r_i i := fun i => Finset.inf'_le r_i (Finset.mem_univ i)
  have hcb_tgt : ∀ i : Fin N, Metric.closedBall (0 : Euc 5) r₀ ⊆ (φ i).target := fun i =>
    (Metric.closedBall_subset_closedBall (hr₀_le i)).trans (hr_i_tgt i)
  have hcb_V : ∀ i : Fin N, (φ i).symm '' Metric.closedBall (0 : Euc 5) r₀ ⊆ V i := fun i =>
    (Set.image_mono (Metric.closedBall_subset_closedBall (hr₀_le i))).trans (hr_i_V i)
  have hcb_disj : Pairwise fun i j : Fin N =>
      Disjoint ((φ i).symm '' Metric.closedBall (0 : Euc 5) r₀)
        ((φ j).symm '' Metric.closedBall (0 : Euc 5) r₀) := fun i j hij =>
    (hV_disj hij).mono (hcb_V i) (hcb_V j)
  have hcb_src : ∀ i : Fin N, (φ i).symm '' Metric.closedBall (0 : Euc 5) r₀ ⊆ (φ i).source := fun i =>
    (hcb_V i).trans ((hV_props i).2.2.trans Set.inter_subset_right)
  have hcb_safe : ∀ i : Fin N, (φ i).symm '' Metric.closedBall (0 : Euc 5) r₀ ⊆ W_safe := fun i =>
    (hcb_V i).trans ((hV_props i).2.2.trans Set.inter_subset_left)
  -- Step 3: Pick `r₁ = r₀ / 2`, `ε > 0` with `4 * ε < r₁ ^ 2` and `2 * ε < min (v - a) (b - v)`!
  let r₁ : ℝ := r₀ / 2
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_lt : r₁ < r₀ := by dsimp only [r₁]; linarith
  let ε : ℝ := min (r₁ ^ 2 / 8) (min (v - a) (b - v) / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by
    have : 0 < min (v - a) (b - v) := lt_min (by linarith) (by linarith); positivity)
  have h2ε_lt_r₁sq : 2 * ε < r₁ ^ 2 := by
    have h1 : ε ≤ r₁ ^ 2 / 8 := min_le_left _ _
    nlinarith
  have h2ε_lt_va : 2 * ε < v - a := by
    have h1 : ε ≤ min (v - a) (b - v) / 4 := min_le_right _ _
    have h2 : min (v - a) (b - v) ≤ v - a := min_le_left _ _
    linarith
  have h2ε_lt_bv : 2 * ε < b - v := by
    have h1 : ε ≤ min (v - a) (b - v) / 4 := min_le_right _ _
    have h2 : min (v - a) (b - v) ≤ b - v := min_le_right _ _
    linarith
  have hk5 : k.1 ≤ 5 := by omega
  -- Construct the `N` pairwise disjoint compact Morse handle embeddings `e_i : D^k × D^{5-k} → CappedInterior U`!
  let eSplit := euc5SplitEquiv k.1 hk5
  let sε : ℝ := Real.sqrt ε
  have hsε_pos : 0 < sε := Real.sqrt_pos.mpr hε_pos
  have hsε_sq : sε ^ 2 = ε := Real.sq_sqrt hε_pos.le
  let handleMap (i : Fin N) (q : DiffTop.unitDisk k.1 × DiffTop.unitDisk (5 - k.1)) : CappedInterior U :=
    (φ i).symm (eSplit.symm (sε • q.1.1, sε • q.2.1))
  have hhandle_norm : ∀ q : DiffTop.unitDisk k.1 × DiffTop.unitDisk (5 - k.1),
      ‖eSplit.symm (sε • q.1.1, sε • q.2.1)‖ ≤ r₁ := fun q => by
    have hq1 : ‖q.1.1‖ ≤ 1 := by
      have h : q.1.1 ∈ Metric.closedBall (0 : Euc k.1) 1 := q.1.2
      rwa [Metric.mem_closedBall, dist_zero_right] at h
    have hq2 : ‖q.2.1‖ ≤ 1 := by
      have h : q.2.1 ∈ Metric.closedBall (0 : Euc (5 - k.1)) 1 := q.2.2
      rwa [Metric.mem_closedBall, dist_zero_right] at h
    have hsq : ‖eSplit.symm (sε • q.1.1, sε • q.2.1)‖ ^ 2 ≤ r₁ ^ 2 := by
      rw [euc5SplitEquiv_norm_sq hk5, eSplit.apply_symm_apply]
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hsε_pos, mul_pow, hsε_sq]
      have hq1sq : ‖q.1.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q.1.1]
      have hq2sq : ‖q.2.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q.2.1]
      nlinarith [hε_pos, h2ε_lt_r₁sq]
    nlinarith [norm_nonneg (eSplit.symm (sε • q.1.1, sε • q.2.1))]
  have hhandle_mem_cb : ∀ i q, handleMap i q ∈ (φ i).symm '' Metric.closedBall (0 : Euc 5) r₀ := fun i q =>
    ⟨eSplit.symm (sε • q.1.1, sε • q.2.1), by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hhandle_norm q).trans hr₁_lt.le, rfl⟩
  have hhandle_emb : ∀ i : Fin N, Topology.IsEmbedding (handleMap i) := fun i => by
    have hcont : Continuous (handleMap i) := by
      have harg : Continuous (fun q : DiffTop.unitDisk k.1 × DiffTop.unitDisk (5 - k.1) =>
          eSplit.symm (sε • q.1.1, sε • q.2.1)) :=
        eSplit.symm.continuous.comp
          (((continuous_const_smul sε).comp (continuous_subtype_val.comp continuous_fst)).prodMk
            ((continuous_const_smul sε).comp (continuous_subtype_val.comp continuous_snd)))
      exact (φ i).continuousOn_symm.comp_continuous harg fun q =>
        hcb_tgt i (by rw [Metric.mem_closedBall, dist_zero_right]; exact (hhandle_norm q).trans hr₁_lt.le)
    have hinj : Function.Injective (handleMap i) := fun q₁ q₂ hEq => by
      have h1 := (φ i).symm.injOn
        (hcb_tgt i (by rw [Metric.mem_closedBall, dist_zero_right]; exact (hhandle_norm q₁).trans hr₁_lt.le))
        (hcb_tgt i (by rw [Metric.mem_closedBall, dist_zero_right]; exact (hhandle_norm q₂).trans hr₁_lt.le)) hEq
      have h2 := eSplit.symm.injective h1
      have h3 := congrArg Prod.fst h2
      have h4 := congrArg Prod.snd h2
      exact Prod.ext (Subtype.ext (smul_right_injective _ hsε_pos.ne' h3))
        (Subtype.ext (smul_right_injective _ hsε_pos.ne' h4))
    have hcpt : CompactSpace (DiffTop.unitDisk k.1 × DiffTop.unitDisk (5 - k.1)) := by
      have : CompactSpace (DiffTop.unitDisk k.1) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      have : CompactSpace (DiffTop.unitDisk (5 - k.1)) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      infer_instance
    exact hcont.isClosedEmbedding hinj |>.isEmbedding
  have hhandle_disj : Pairwise fun i j : Fin N => Disjoint (Set.range (handleMap i)) (Set.range (handleMap j)) :=
    fun i j hij => (hcb_disj hij).mono (by rintro _ ⟨q, rfl⟩; exact hhandle_mem_cb i q)
      (by rintro _ ⟨q, rfl⟩; exact hhandle_mem_cb j q)
  have hhandle_win : ∀ i q, (handleMap i q).1 ∈ slabWindow S n R := fun i q =>
    (mem_slabWindow_iff_mem_closedWallWindow S n R _).mpr
      (openWallWindow_subset_closed S.r_sm S.slabCut _ _ (hcb_safe i (hhandle_mem_cb i q)).1.1)
  have hhandle_centers : Set.range (fun i => handleMap i
      (⟨0, Metric.mem_closedBall_self zero_le_one⟩, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)) = Crit := by
    rw [← hp_range]
    congr 1; funext i
    change (φ i).symm (eSplit.symm (sε • 0, sε • 0)) = p i
    rw [smul_zero, smul_zero, show ((0 : Euc k.1), (0 : Euc (5 - k.1))) = 0 from rfl,
      map_zero, ← hφ_zero i, (φ i).left_inv (hφ_src i)]
  -- Step 4: Build Milnor's modified function `F_mod` and gradient-like vector field `X_mod`!
  obtain ⟨μ, hμ_sm, hμ_le0, hμ_ge2, hμ_bounds, hμ_deriv⟩ := exists_milnor_smooth_cutoff hε_pos
  let lamFn : Euc 5 → ℝ := fun z => negNormSq k.1 5 z + 2 * posNormSq k.1 5 z
  have hlam_sm : ContDiff ℝ ∞ lamFn := (contDiff_negNormSq k.1 5).add (contDiff_const.mul (contDiff_posNormSq k.1 5))
  let bumpInt (i : Fin N) (w : CappedInterior U) : ℝ :=
    if w ∈ (φ i).source then μ (lamFn (φ i w)) else 0
  have hbumpInt_van : ∀ i : Fin N, ∀ w ∉ (φ i).symm '' Metric.closedBall (0 : Euc 5) r₁, bumpInt i w = 0 := by
    intro i w hw
    dsimp only [bumpInt]
    split_ifs with hsrc
    · apply hμ_ge2
      have hgt : r₁ < ‖φ i w‖ := by
        by_contra hle; push Not at hle
        exact hw ⟨φ i w, by rw [Metric.mem_closedBall, dist_zero_right]; exact hle, (φ i).left_inv hsrc⟩
      have hsq : r₁ ^ 2 < ‖φ i w‖ ^ 2 := by nlinarith
      have hpos_nn : 0 ≤ posNormSq k.1 5 (φ i w) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsum : ‖φ i w‖ ^ 2 = negNormSq k.1 5 (φ i w) + posNormSq k.1 5 (φ i w) :=
        (negNormSq_add_posNormSq k.1 5 (φ i w)).symm
      dsimp only [lamFn]; linarith
    · rfl
  have hcb1_cpt : ∀ i : Fin N, IsCompact ((φ i).symm '' Metric.closedBall (0 : Euc 5) r₁) := fun i =>
    (isCompact_closedBall (0 : Euc 5) r₁).image_of_continuousOn
      ((φ i).continuousOn_symm.mono ((Metric.closedBall_subset_closedBall hr₁_lt.le).trans (hcb_tgt i)))
  have hbumpInt_sm : ∀ i : Fin N, ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (bumpInt i) := fun i w => by
    by_cases hw : w ∈ (φ i).symm '' Metric.closedBall (0 : Euc 5) r₁
    · have hsrc : w ∈ (φ i).source := hcb_src i (Set.image_mono (Metric.closedBall_subset_closedBall hr₁_lt.le) hw)
      have hloc : ContMDiffAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (fun z => μ (lamFn (φ i z))) w :=
        ((hμ_sm.comp hlam_sm).contMDiff.contMDiffAt).comp w
          ((hφ_sm i).contMDiffAt ((φ i).open_source.mem_nhds hsrc))
      exact hloc.congr_of_eventuallyEq (by
        filter_upwards [(φ i).open_source.mem_nhds hsrc] with z hz
        simp [bumpInt, hz])
    · exact contMDiffAt_const.congr_of_eventuallyEq (by
        filter_upwards [(hcb1_cpt i).isClosed.isOpen_compl.mem_nhds hw] with z hz
        exact hbumpInt_van i z hz)
  let bumpCyl (i : Fin N) (w : CappedCylinder U) : ℝ :=
    if hw : w ∈ CappedInterior U then bumpInt i ⟨w, hw⟩ else 0
  have hbumpCyl_cont : ∀ i : Fin N, Continuous (bumpCyl i) := fun i => by
    let K_i : Set (CappedCylinder U) := Subtype.val '' ((φ i).symm '' Metric.closedBall (0 : Euc 5) r₁)
    have hK_cpt : IsCompact K_i := (hcb1_cpt i).image continuous_subtype_val
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w ∈ CappedInterior U
    · have hcontOn : ContinuousOn (bumpCyl i) (CappedInterior U) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact (hbumpInt_sm i).continuous.congr fun z => by simp [bumpCyl, z.2]
      exact hcontOn.continuousAt ((isOpen_cappedInterior U).mem_nhds hw)
    · have hnotK : w ∉ K_i := fun ⟨x, _, hEq⟩ => hw (hEq ▸ x.2)
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds hnotK] with z hz
      dsimp only [bumpCyl]
      split_ifs with hzint
      · exact (hbumpInt_van i ⟨z, hzint⟩ fun hmem => hz ⟨⟨z, hzint⟩, hmem, rfl⟩).symm
      · rfl
  let F_mod : CappedCylinder U → ℝ := fun w => S.F_self w - ∑ i : Fin N, bumpCyl i w
  have hF_mod_cont : Continuous F_mod :=
    S.F_self_continuous.sub (continuous_finsetSum _ fun i _ => hbumpCyl_cont i)
  have hF_mod_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (F_mod ∘ Subtype.val : CappedInterior U → ℝ) := by
    have hEq : (F_mod ∘ Subtype.val : CappedInterior U → ℝ) =
        fun w => S.F_self w.1 - ∑ i : Fin N, bumpInt i w := by
      ext w; simp [F_mod, bumpCyl, w.2]
    rw [hEq]
    exact S.F_self_smooth_int.sub (ContMDiff.sum fun i _ => hbumpInt_sm i)
  have hF_mod_bot : ∀ x : P, F_mod (cappedBottom U x) = -(1 / 2 : ℝ) := fun x => by
    have hnot : cappedBottom U x ∉ CappedInterior U := by
      rw [cappedInterior_eq_compl_ends]; simp
    simp [F_mod, bumpCyl, hnot, S.F_self_bot]
  have hF_mod_top : ∀ u : U, F_mod (cappedTop U u) = 11 / 2 := fun u => by
    have hnot : cappedTop U u ∉ CappedInterior U := by
      rw [cappedInterior_eq_compl_ends]; simp
    simp [F_mod, bumpCyl, hnot, S.F_self_top]
  have hF_mod_le : ∀ w : CappedCylinder U, F_mod w ≤ S.F_self w := fun w => by
    dsimp only [F_mod]
    have hnn : 0 ≤ ∑ i : Fin N, bumpCyl i w := Finset.sum_nonneg fun i _ => by
      dsimp only [bumpCyl]; split_ifs with h
      · dsimp only [bumpInt]; split_ifs; exact (hμ_bounds _).1; exact le_rfl
      · exact le_rfl
    linarith
  have hF_mod_in_chart : ∀ (i : Fin N) (z : Euc 5), z ∈ Metric.closedBall (0 : Euc 5) r₀ →
      F_mod ((φ i).symm z).1 = v + morseQuad k.1 5 z - μ (lamFn z) := fun i z hz => by
    have hmem_cb : (φ i).symm z ∈ (φ i).symm '' Metric.closedBall (0 : Euc 5) r₀ := ⟨z, hz, rfl⟩
    have hsum : (∑ j : Fin N, bumpCyl j ((φ i).symm z).1) = μ (lamFn z) := by
      rw [Finset.sum_eq_single i]
      · simp only [bumpCyl, ((φ i).symm z).2, ↓reduceDIte, bumpInt,
          hcb_src i hmem_cb, ↓reduceIte, (φ i).right_inv (hcb_tgt i hz)]
      · intro j _ hji
        simp only [bumpCyl, ((φ i).symm z).2, ↓reduceDIte]
        refine hbumpInt_van j _ fun hmemj => ?_
        have hmemj0 : (φ i).symm z ∈ (φ j).symm '' Metric.closedBall (0 : Euc 5) r₀ :=
          Set.image_mono (Metric.closedBall_subset_closedBall hr₁_lt.le) hmemj
        exact Set.disjoint_left.mp (hcb_disj hji.symm) hmem_cb hmemj0
      · intro h; exact (h (Finset.mem_univ i)).elim
    change S.F_self ((φ i).symm z).1 - ∑ j : Fin N, bumpCyl j ((φ i).symm z).1 = _
    rw [hφ_quad i z (hcb_tgt i hz), hsum]
  -- Crucial: `{w ∈ slabWindow S n R | F_mod w ≤ b} = X_hi` EXACTLY!
  have hF_mod_eq_b : ∀ w : CappedCylinder U, F_mod w ≤ b ↔ S.F_self w ≤ b := fun w => by
    constructor
    · intro hle
      by_contra hgt; push Not at hgt
      -- If `S.F_self w > b`, could `F_mod w ≤ b`? Only if `w ∈ φ_i.symm '' closedBall 0 r₁` for some `i`,
      -- where `S.F_self w < b` (since `closedBall 0 r₀ ⊆ W_safe ⊆ {F_self < b}`!) — contradiction!
      have hEq : F_mod w = S.F_self w := by
        dsimp only [F_mod]
        have h0 : ∑ i : Fin N, bumpCyl i w = 0 := Finset.sum_eq_zero fun i _ => by
          dsimp only [bumpCyl]; split_ifs with hint
          · refine hbumpInt_van i ⟨w, hint⟩ fun hmem => ?_
            have hlt_b : S.F_self w < b :=
              (hcb_safe i (Set.image_mono (Metric.closedBall_subset_closedBall hr₁_lt.le) hmem)).2.2
            linarith
          · rfl
        rw [h0, sub_zero]
      linarith
    · intro hle; exact (hF_mod_le w).trans hle
  -- Now construct `X_mod` agreeing with `S.X_self` outside `⋃_i φ_i.symm '' closedBall 0 r₀`
  -- and with `morseGradVec k.1 5` on each `φ_i.symm '' closedBall 0 r₁`!
  let r₂ : ℝ := (r₁ + r₀) / 2
  have hr₁_lt₂ : r₁ < r₂ := by dsimp only [r₂]; linarith
  have hr₂_lt₀ : r₂ < r₀ := by dsimp only [r₂]; linarith
  have hψ_data : ∀ i : Fin N, { ψ : CappedInterior U → ℝ //
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ψ ∧
      (∀ w, ψ w ∈ Set.Icc 0 1) ∧
      (∀ w ∈ (φ i).symm '' Metric.closedBall (0 : Euc 5) r₁, ψ w = 1) ∧
      (∀ w ∉ (φ i).symm '' Metric.closedBall (0 : Euc 5) r₂, ψ w = 0) ∧
      IsCompact ((φ i).symm '' Metric.closedBall (0 : Euc 5) r₂) ∧
      (φ i).symm '' Metric.closedBall (0 : Euc 5) r₂ ⊆ (φ i).source } := fun i =>
    chartBump (φ i) (hφ_sm i) (0 : Euc 5) hr₁_pos hr₁_lt₂
      ((Metric.closedBall_subset_closedBall hr₂_lt₀.le).trans (hcb_tgt i))
  let ψ : Fin N → CappedInterior U → ℝ := fun i => (hψ_data i).1
  have hmorseGrad_sm : ContDiff ℝ ∞ (morseGradVec k.1 5) := by
    let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc 5 :=
      (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
    refine toEuc.contDiff.comp (contDiff_pi.mpr fun j => ?_)
    by_cases hj : j.1 < k.1
    · simpa [hj] using (EuclideanSpace.proj (𝕜 := ℝ) j : Euc 5 →L[ℝ] ℝ).contDiff.neg
    · simpa [hj] using (EuclideanSpace.proj (𝕜 := ℝ) j : Euc 5 →L[ℝ] ℝ).contDiff
  let X_morse : Fin N → SmoothVectorField 5 (CappedInterior U) := fun i =>
    SmoothVectorField.pushforwardChart (φ i) (hφ_sm i) (hφs_sm i) (morseGradVec k.1 5) hmorseGrad_sm
      (ψ i) (hψ_data i).2.1 ((φ i).symm '' Metric.closedBall (0 : Euc 5) r₂)
      (hψ_data i).2.2.2.2.2.1.isClosed (hψ_data i).2.2.2.2.2.2 (hψ_data i).2.2.2.2.1
  let coeff0 : CappedInterior U → ℝ := fun w => 1 - ∑ i : Fin N, ψ i w
  have hcoeff0_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ coeff0 :=
    contMDiff_const.sub (ContMDiff.sum fun i _ => (hψ_data i).2.1)
  let X_mod : SmoothVectorField 5 (CappedInterior U) :=
    (S.X_self.smul coeff0 hcoeff0_sm).add (smoothVectorFieldFinSum X_morse)
  -- Wall signs of `X_mod` are IDENTICAL to `S.X_self` (because `closedBall 0 r₂ ⊆ W_safe` avoids walls!)!
  have hX_mod_outside : ∀ w : CappedInterior U,
      (∀ i : Fin N, w ∉ (φ i).symm '' Metric.closedBall (0 : Euc 5) r₂) →
      ∀ f : CappedInterior U → ℝ, X_mod.lieDeriv f w = S.X_self.lieDeriv f w := by
    intro w hout f
    rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul, smoothVectorFieldFinSum_lieDeriv]
    have hψ0 : ∑ i : Fin N, ψ i w = 0 := Finset.sum_eq_zero fun i _ => (hψ_data i).2.2.2.2.1 w (hout i)
    have hXm0 : ∑ i : Fin N, (X_morse i).lieDeriv f w = 0 := Finset.sum_eq_zero fun i _ => by
      change mfderivReal 5 f w ((X_morse i).toFun w) = 0
      rw [SmoothVectorField.pushforwardChart_eq_zero_of_not_mem _ _ _ _ _ _ _ _ _ _ _ (hout i), map_zero]
    rw [hXm0, add_zero]; dsimp only [coeff0]; rw [hψ0, sub_zero, one_mul]
  have hX_mod_walls : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true X_mod := by
    have hout_wall : ∀ (m : ℕ) (w : CappedInterior U),
        |S.r_sm w.1 - S.slabCut m| ≤ S.δ_wall m →
        ∀ i : Fin N, w ∉ (φ i).symm '' Metric.closedBall (0 : Euc 5) r₂ := fun m w habs i hmem => by
      have hs := hW_safe_no_wall w (hcb_safe i (Set.image_mono (Metric.closedBall_subset_closedBall hr₂_lt₀.le) hmem)) m
      linarith
    exact ⟨fun j w habs => by simpa [hX_mod_outside w (hout_wall (2 * j) w habs)] using S.X_self_walls.1 j w habs,
      fun j w habs => by simpa [hX_mod_outside w (hout_wall (2 * j + 1) w habs)] using S.X_self_walls.2 j w habs⟩
  -- Compute `X_mod.lieDeriv (F_mod ∘ Subtype.val) w > 0` for all `w ∈ slabWindow S n R` with `v - ε ≤ F_mod w ≤ b`!
  have hX_mod_pos : ∀ w : CappedInterior U, w.1 ∈ slabWindow S n R →
      v - ε ≤ F_mod w.1 → F_mod w.1 ≤ b →
      0 < X_mod.lieDeriv (F_mod ∘ Subtype.val) w := by
    intro w hwin hlo_w hhi_w
    by_cases hhit : ∃ i : Fin N, w ∈ (φ i).symm '' Metric.closedBall (0 : Euc 5) r₂
    · rcases hhit with ⟨i, hmem2⟩
      have hmem0 : w ∈ (φ i).symm '' Metric.closedBall (0 : Euc 5) r₀ :=
        Set.image_mono (Metric.closedBall_subset_closedBall hr₂_lt₀.le) hmem2
      have hsrc : w ∈ (φ i).source := hcb_src i hmem0
      have hout_other : ∀ j : Fin N, j ≠ i → w ∉ (φ j).symm '' Metric.closedBall (0 : Euc 5) r₂ := fun j hji hmemj =>
        Set.disjoint_left.mp (hcb_disj hji.symm) hmem0
          (Set.image_mono (Metric.closedBall_subset_closedBall hr₂_lt₀.le) hmemj)
      -- Simplify `X_mod.lieDeriv (F_mod ∘ Subtype.val) w` to `(1 - ψ i w) * S.X_self.lieDeriv + (X_morse i).lieDeriv`!
      have hψ_sum : ∑ j : Fin N, ψ j w = ψ i w :=
        Finset.sum_eq_single i (fun j _ hji => (hψ_data j).2.2.2.2.1 w (hout_other j hji))
          (fun h => (h (Finset.mem_univ i)).elim)
      have hXm_sum : ∑ j : Fin N, (X_morse j).lieDeriv (F_mod ∘ Subtype.val) w =
          (X_morse i).lieDeriv (F_mod ∘ Subtype.val) w :=
        Finset.sum_eq_single i (fun j _ hji => by
          change mfderivReal 5 (F_mod ∘ Subtype.val) w ((X_morse j).toFun w) = 0
          rw [SmoothVectorField.pushforwardChart_eq_zero_of_not_mem _ _ _ _ _ _ _ _ _ _ _ (hout_other j hji), map_zero])
          (fun h => (h (Finset.mem_univ i)).elim)
      rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul, smoothVectorFieldFinSum_lieDeriv,
        hXm_sum]
      change (1 - ∑ j : Fin N, ψ j w) * S.X_self.lieDeriv (F_mod ∘ Subtype.val) w +
          (X_morse i).lieDeriv (F_mod ∘ Subtype.val) w > 0
      rw [hψ_sum]
      -- Compute `(X_morse i).lieDeriv (F_mod ∘ Subtype.val) w` in the chart `φ i`!
      let z : Euc 5 := φ i w
      have hz_mem2 : z ∈ Metric.closedBall (0 : Euc 5) r₂ := by
        rcases hmem2 with ⟨u, hu, rfl⟩
        simpa [z, (φ i).right_inv (hcb_tgt i (Metric.closedBall_subset_closedBall hr₂_lt₀.le hu))] using hu
      have hz_ball0 : z ∈ Metric.ball (0 : Euc 5) r₀ :=
        Metric.closedBall_subset_ball hr₂_lt₀ hz_mem2
      have hFmod_ev : ((F_mod ∘ Subtype.val) ∘ (φ i).symm) =ᶠ[𝓝 z]
          fun u => v + morseQuad k.1 5 u - μ (lamFn u) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball0] with u hu
        exact hF_mod_in_chart i u (Metric.ball_subset_closedBall hu)
      have hXm_val : (X_morse i).lieDeriv (F_mod ∘ Subtype.val) w =
          ψ i w * (2 * (1 + deriv μ (lamFn z)) * negNormSq k.1 5 z +
            2 * (1 - 2 * deriv μ (lamFn z)) * posNormSq k.1 5 z) := by
        dsimp only [X_morse]
        rw [SmoothVectorField.lieDeriv_pushforwardChart _ _ _ _ _ _ _ _ _ _ _ hF_mod_sm hsrc]
        change ψ i w * fderiv ℝ ((F_mod ∘ Subtype.val) ∘ (φ i).symm) z (morseGradVec k.1 5 z) = _
        rw [hFmod_ev.fderiv_eq]
        have hq_hd : HasFDerivAt (fun u => v + morseQuad k.1 5 u)
            (fderiv ℝ (posNormSq k.1 5) z - fderiv ℝ (negNormSq k.1 5) z) z := by
          have hEq : (fun u => v + morseQuad k.1 5 u) = fun u => v + (posNormSq k.1 5 u - negNormSq k.1 5 u) :=
            funext fun u => by rw [morseQuad_eq_pos_sub_neg]
          rw [hEq]
          have h1 := (hasFDerivAt_posNormSq k.1 5 z).sub (hasFDerivAt_negNormSq k.1 5 z)
          rw [← (hasFDerivAt_posNormSq k.1 5 z).fderiv, ← (hasFDerivAt_negNormSq k.1 5 z).fderiv] at h1
          exact h1.const_add v
        have hlam_hd : HasFDerivAt lamFn (fderiv ℝ (negNormSq k.1 5) z + (2 : ℝ) • fderiv ℝ (posNormSq k.1 5) z) z := by
          have h1 := (hasFDerivAt_negNormSq k.1 5 z).add ((hasFDerivAt_posNormSq k.1 5 z).const_mul 2)
          rw [← (hasFDerivAt_negNormSq k.1 5 z).fderiv, ← (hasFDerivAt_posNormSq k.1 5 z).fderiv] at h1
          exact h1
        have hμ_hd : HasDerivAt μ (deriv μ (lamFn z)) (lamFn z) :=
          ((hμ_sm.differentiable (by simp)).differentiableAt).hasDerivAt
        have hμlam_hd : HasFDerivAt (fun u => μ (lamFn u))
            ((deriv μ (lamFn z)) • (fderiv ℝ (negNormSq k.1 5) z + (2 : ℝ) • fderiv ℝ (posNormSq k.1 5) z)) z :=
          hμ_hd.comp_hasFDerivAt z hlam_hd
        have hsub_hd : HasFDerivAt (fun u => v + morseQuad k.1 5 u - μ (lamFn u))
            ((fderiv ℝ (posNormSq k.1 5) z - fderiv ℝ (negNormSq k.1 5) z) -
              (deriv μ (lamFn z)) • (fderiv ℝ (negNormSq k.1 5) z + (2 : ℝ) • fderiv ℝ (posNormSq k.1 5) z)) z :=
          hq_hd.sub hμlam_hd
        rw [hsub_hd.fderiv]
        simp only [sub_apply, add_apply, smul_apply, smul_eq_mul,
          fderiv_posNormSq_morseGradVec, fderiv_negNormSq_morseGradVec]
        ring
      have hz_ne0 : z ≠ 0 := fun h0 => by
        have hF0 : F_mod w.1 = v - 3 * ε / 2 := by
          have hw_eq : w = (φ i).symm z := ((φ i).left_inv hsrc).symm
          rw [hw_eq, hF_mod_in_chart i z (Metric.ball_subset_closedBall hz_ball0), h0]
          have hq0 : morseQuad k.1 5 0 = 0 := by simp [morseQuad]
          have hlam0 : lamFn 0 = 0 := by simp [lamFn, negNormSq, posNormSq]
          rw [hq0, hlam0, add_zero, hμ_le0 0 le_rfl]
        linarith
      have hnorm_pos : 0 < ‖z‖ ^ 2 := by have := norm_pos_iff.mpr hz_ne0; positivity
      have hXm_coeff_pos : 0 < 2 * (1 + deriv μ (lamFn z)) * negNormSq k.1 5 z +
          2 * (1 - 2 * deriv μ (lamFn z)) * posNormSq k.1 5 z := by
        have hd1 : 0 < 1 + deriv μ (lamFn z) := by linarith [(hμ_deriv (lamFn z)).1]
        have hd2 : 1 ≤ 1 - 2 * deriv μ (lamFn z) := by linarith [(hμ_deriv (lamFn z)).2]
        have hnn1 : 0 ≤ negNormSq k.1 5 z := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hnn2 : 0 ≤ posNormSq k.1 5 z := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hsum : negNormSq k.1 5 z + posNormSq k.1 5 z = ‖z‖ ^ 2 := negNormSq_add_posNormSq k.1 5 z
        rcases eq_or_lt_of_le hnn1 with h1 | h1
        · have h2 : 0 < posNormSq k.1 5 z := by linarith
          nlinarith
        · nlinarith
      rw [hXm_val]
      by_cases hmem1 : w ∈ (φ i).symm '' Metric.closedBall (0 : Euc 5) r₁
      · have hψ1 : ψ i w = 1 := (hψ_data i).2.2.2.1 w hmem1
        rw [hψ1]; linarith
      · -- Outside `closedBall 0 r₁`, `F_mod = F_self` on a neighborhood of `w`, and `w ≠ p i`, so
        -- `S.X_self.lieDeriv (F_mod ∘ Subtype.val) w = S.X_self.lieDeriv (S.F_self ∘ Subtype.val) w > 0`!
        have hw_ne_pi : w ≠ p i := fun h => hz_ne0 (by dsimp only [z]; rw [h, hφ_zero i])
        have hFmod_eq_ev : (F_mod ∘ Subtype.val : CappedInterior U → ℝ) =ᶠ[𝓝 w] (S.F_self ∘ Subtype.val) := by
          have hnot_all : ∀ j : Fin N, w ∉ (φ j).symm '' Metric.closedBall (0 : Euc 5) r₁ := fun j =>
            if hji : j = i then hji ▸ hmem1
            else fun hmj => hout_other j hji (Set.image_mono (Metric.closedBall_subset_closedBall hr₁_lt₂.le) hmj)
          have hopen_out : IsOpen (⋂ j : Fin N, ((φ j).symm '' Metric.closedBall (0 : Euc 5) r₁)ᶜ) :=
            isOpen_iInter_of_finite fun j => (hcb1_cpt j).isClosed.isOpen_compl
          filter_upwards [hopen_out.mem_nhds (Set.mem_iInter.mpr hnot_all)] with u hu
          change S.F_self u.1 - ∑ j : Fin N, bumpCyl j u.1 = S.F_self u.1
          have h0 : ∑ j : Fin N, bumpCyl j u.1 = 0 := Finset.sum_eq_zero fun j _ => by
            simp only [bumpCyl, u.2, ↓reduceDIte]
            exact hbumpInt_van j u (Set.mem_iInter.mp hu j)
          rw [h0, sub_zero]
        have hXself_eq : S.X_self.lieDeriv (F_mod ∘ Subtype.val) w = S.X_self.lieDeriv (S.F_self ∘ Subtype.val) w :=
          congrArg (fun L => L (S.X_self.toFun w)) (mfderivReal_congr_of_eventuallyEq hFmod_eq_ev)
        have hXself_pos : 0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) w :=
          (S.X_self_pos w).mpr (not_isCriticalPt_of_mem_morse_chart_ne S (hφ_src i) (hφ_zero i)
            (hφ_sm i) (hφs_sm i) (by intro y hy; rw [hp_val i]; exact hφ_quad i y hy) hsrc hw_ne_pi)
        rw [hXself_eq]
        have hψ_Icc : ψ i w ∈ Set.Icc 0 1 := (hψ_data i).2.2.1 w
        rcases eq_or_lt_of_le hψ_Icc.1 with h0 | hpos
        · rw [← h0]; linarith
        · nlinarith [hψ_Icc.2, hXself_pos, hXm_coeff_pos]
    · push Not at hhit
      -- Outside ALL `closedBall 0 r₂`: `X_mod = S.X_self` and `F_mod = F_self` on a neighborhood of `w`!
      rw [hX_mod_outside w hhit]
      have hnot_all1 : ∀ j : Fin N, w ∉ (φ j).symm '' Metric.closedBall (0 : Euc 5) r₁ := fun j hmem =>
        hhit j (Set.image_mono (Metric.closedBall_subset_closedBall hr₁_lt₂.le) hmem)
      have hFmod_eq_ev : (F_mod ∘ Subtype.val : CappedInterior U → ℝ) =ᶠ[𝓝 w] (S.F_self ∘ Subtype.val) := by
        have hopen_out : IsOpen (⋂ j : Fin N, ((φ j).symm '' Metric.closedBall (0 : Euc 5) r₁)ᶜ) :=
          isOpen_iInter_of_finite fun j => (hcb1_cpt j).isClosed.isOpen_compl
        filter_upwards [hopen_out.mem_nhds (Set.mem_iInter.mpr hnot_all1)] with u hu
        change S.F_self u.1 - ∑ j : Fin N, bumpCyl j u.1 = S.F_self u.1
        have h0 : ∑ j : Fin N, bumpCyl j u.1 = 0 := Finset.sum_eq_zero fun j _ => by
          simp only [bumpCyl, u.2, ↓reduceDIte]
          exact hbumpInt_van j u (Set.mem_iInter.mp hu j)
        rw [h0, sub_zero]
      have hFmod_eq_w : F_mod w.1 = S.F_self w.1 := hFmod_eq_ev.eq_of_nhds
      have hXself_eq : S.X_self.lieDeriv (F_mod ∘ Subtype.val) w = S.X_self.lieDeriv (S.F_self ∘ Subtype.val) w :=
        congrArg (fun L => L (S.X_self.toFun w)) (mfderivReal_congr_of_eventuallyEq hFmod_eq_ev)
      rw [hXself_eq]
      refine (S.X_self_pos w).mpr fun hcrit => ?_
      have hw_crit : w ∈ Crit := ⟨hcrit, hwin, by linarith, by linarith⟩
      rw [← hp_range] at hw_crit
      rcases hw_crit with ⟨i, rfl⟩
      exact hhit i ⟨0, Metric.mem_closedBall_self (by positivity), by rw [← hφ_zero i, (φ i).left_inv (hφ_src i)]⟩
  -- Step 5: Define the intermediate subsets `A ⊆ A' ⊆ B_core ⊆ M_mod ⊆ X_hi`!
  let A : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ v - ε}
  let M_mod : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ F_mod w ≤ v - ε}
  let Core : Fin N → Set (CappedCylinder U) := fun i =>
    Subtype.val '' ((φ i).symm '' {z : Euc 5 | ‖(eSplit z).1‖ ≤ sε ∧ (eSplit z).2 = 0})
  let Ann : Fin N → Set (CappedCylinder U) := fun i =>
    Subtype.val '' ((φ i).symm '' {z : Euc 5 | sε / 2 ≤ ‖(eSplit z).1‖ ∧ ‖(eSplit z).1‖ ≤ sε ∧ (eSplit z).2 = 0})
  let B_core : Set (CappedCylinder U) := A ∪ ⋃ i : Fin N, Core i
  let A' : Set (CappedCylinder U) := A ∪ ⋃ i : Fin N, Ann i
  have hXlo_A : X_lo ⊆ A := fun _ hw => ⟨hw.1, by linarith [hw.2]⟩
  have hA_A' : A ⊆ A' := Set.subset_union_left
  have hA'_B : A' ⊆ B_core := Set.union_subset_union_right A (Set.iUnion_mono fun i =>
    Set.image_mono (Set.image_mono (by exact fun z hz => ⟨hz.2.1, hz.2.2⟩)))
  have hCore_in_cb1 : ∀ i : Fin N, ∀ z : Euc 5, ‖(eSplit z).1‖ ≤ sε → (eSplit z).2 = 0 →
      z ∈ Metric.closedBall (0 : Euc 5) r₁ := fun i z hx hy => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 ≤ r₁ ^ 2 := by
      rw [euc5SplitEquiv_norm_sq hk5, hy, norm_zero, zero_pow two_ne_zero, add_zero]
      have h1 : ‖(eSplit z).1‖ ^ 2 ≤ sε ^ 2 := sq_le_sq' (by linarith [norm_nonneg (eSplit z).1]) hx
      rw [hsε_sq] at h1; linarith
    nlinarith [norm_nonneg z]
  -- Check `Core i ⊆ M_mod`: for `(x, 0)`, `F_mod(x, 0) = v - (‖x‖² + μ(‖x‖²)) ≤ v - 3ε/2 < v - ε`!
  have hMono_t_plus_μ : Monotone (fun t : ℝ => t + μ t) :=
    monotone_of_deriv_nonneg (fun t => (differentiableAt_id.add ((hμ_sm.differentiable (by simp)).differentiableAt)))
      fun t => by
        have h1 : HasDerivAt (fun u => u + μ u) (1 + deriv μ t) t :=
          (hasDerivAt_id t).add ((hμ_sm.differentiable (by simp)).differentiableAt.hasDerivAt)
        rw [h1.deriv]; linarith [(hμ_deriv t).1]
  have hB_M : B_core ⊆ M_mod := by
    rintro w (hwA | hwC)
    · exact ⟨hwA.1, (hF_mod_le w).trans hwA.2⟩
    · rcases Set.mem_iUnion.mp hwC with ⟨i, _, ⟨z, ⟨hx, hy⟩, rfl⟩, rfl⟩
      have hz1 : z ∈ Metric.closedBall (0 : Euc 5) r₁ := hCore_in_cb1 i z hx hy
      have hz0 : z ∈ Metric.closedBall (0 : Euc 5) r₀ := Metric.closedBall_subset_closedBall hr₁_lt.le hz1
      refine ⟨(mem_slabWindow_iff_mem_closedWallWindow S n R _).mpr
        (openWallWindow_subset_closed S.r_sm S.slabCut _ _ (hcb_safe i ⟨z, hz0, rfl⟩).1.1), ?_⟩
      rw [hF_mod_in_chart i z hz0, morseQuad_eq_pos_sub_neg]
      have hp0 : posNormSq k.1 5 z = 0 := by rw [← euc5SplitEquiv_snd_norm_sq hk5, hy, norm_zero, zero_pow two_ne_zero]
      have hn_nn : 0 ≤ negNormSq k.1 5 z := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hge := hMono_t_plus_μ hn_nn
      dsimp only [lamFn]; rw [hp0, mul_zero, add_zero, zero_sub]
      dsimp only at hge
      rw [zero_add, hμ_le0 0 le_rfl] at hge
      linarith
  have hM_Xhi : M_mod ⊆ X_hi := fun w hw => ⟨hw.1, (hF_mod_eq_b w).mp (by linarith [hw.2])⟩
  -- Step 5A: `(X_lo ⊆ A)` has `IsZero` by Milnor Thm. 3.1 (no critical points in `[a, v - ε]`!)
  have hZ_Xlo_A : ∀ j : ℕ, IsZero (relHomology hXlo_A j) :=
    (exists_wallTrapped_regular_sublevel_deformationRetract S heven ha (by linarith) (by linarith)
      fun w hwin ha' hle hc => by linarith [hsingle w hc hwin ha' (by linarith)]).2
  -- Step 5B: `(M_mod ⊆ X_hi)` has `IsZero` by general Milnor Thm. 3.1 for `(F_mod, X_mod)` on `[v - ε, b]`!
  have hZ_M_Xhi : ∀ j : ℕ, IsZero (relHomology hM_Xhi j) := by
    have hEqXhi : X_hi = {w | w ∈ slabWindow S n R ∧ F_mod w ≤ b} := by
      ext w; simp only [X_hi, Set.mem_ofPred_eq, hF_mod_eq_b]
    have hZ := (exists_wallTrapped_regular_sublevel_deformationRetract_general S heven
      hF_mod_cont hF_mod_sm hF_mod_bot hF_mod_top X_mod hX_mod_walls
      (by linarith : -(1 / 2 : ℝ) < v - ε) (by linarith : v - ε ≤ b) hb hX_mod_pos).2
    intro j
    have haux : ∀ {B₁ B₂ : Set (CappedCylinder U)} (hB : B₁ = B₂) (h₁ : M_mod ⊆ B₁) (h₂ : M_mod ⊆ B₂),
        IsZero (relHomology h₂ j) → IsZero (relHomology h₁ j) := by
      intro B₁ B₂ hB h₁ h₂ hZ'; subst hB; exact hZ'
    exact haux hEqXhi hM_Xhi _ (hZ j)
  -- Compact pairwise-disjoint chart closed balls `K_cb1 i ⊆ CappedCylinder U`:
  let K_cb1 : Fin N → Set (CappedCylinder U) := fun i =>
    Subtype.val '' ((φ i).symm '' Metric.closedBall (0 : Euc 5) r₁)
  have hK_cb1_cpt : ∀ i, IsCompact (K_cb1 i) := fun i => (hcb1_cpt i).image continuous_subtype_val
  have hK_cb1_disj : Pairwise fun i j : Fin N => Disjoint (K_cb1 i) (K_cb1 j) := fun i j hij =>
    Set.disjoint_left.mpr fun _ ⟨w₁, hw₁, hEq₁⟩ ⟨w₂, hw₂, hEq₂⟩ =>
      Set.disjoint_left.mp (hcb_disj hij)
        (Set.image_mono (Metric.closedBall_subset_closedBall hr₁_lt.le) hw₁)
        (by
          have hww : w₁ = w₂ := Subtype.ext (hEq₁.trans hEq₂.symm)
          rw [hww]
          exact Set.image_mono (Metric.closedBall_subset_closedBall hr₁_lt.le) hw₂)
  -- Step 5C: `(B_core ⊆ M_mod)` has `IsZero` via explicit radial `y`-retraction inside each `φ i`!
  have hZ_B_M : ∀ j : ℕ, IsZero (relHomology hB_M j) := by
    -- Helper: `u ↦ u - μ (c + 2 * u)` is monotone for any fixed `c`!
    have hMono_y : ∀ c : ℝ, Monotone (fun u : ℝ => u - μ (c + 2 * u)) := fun c =>
      monotone_of_deriv_nonneg
        (fun u => differentiableAt_id.sub
          (((hμ_sm.differentiable (by simp)).differentiableAt).comp u (differentiableAt_const c |>.add (differentiableAt_id.const_mul 2))))
        fun u => by
          have h1 : HasDerivAt (fun s => c + 2 * s) 2 u := by
            have h := (hasDerivAt_const u c).add ((hasDerivAt_id u).const_mul 2)
            rw [zero_add, mul_one] at h
            exact h
          have h2 : HasDerivAt (fun s => μ (c + 2 * s)) (deriv μ (c + 2 * u) * 2) u :=
            ((hμ_sm.differentiable (by simp)).differentiableAt.hasDerivAt).comp u h1
          have h3 : HasDerivAt (fun s => s - μ (c + 2 * s)) (1 - deriv μ (c + 2 * u) * 2) u :=
            (hasDerivAt_id u).sub h2
          rw [h3.deriv]
          linarith [(hμ_deriv (c + 2 * u)).2]
    let yEnd (z : Euc 5) : Euc (5 - k.1) :=
      let xy := eSplit z
      if ‖xy.2‖ ^ 2 ≤ max 0 (‖xy.1‖ ^ 2 - ε) then xy.2
      else (Real.sqrt (max 0 (‖xy.1‖ ^ 2 - ε)) / ‖xy.2‖) • xy.2
    have hyEnd_scale : ∀ z : Euc 5, ∃ s ∈ Set.Icc (0 : ℝ) 1, yEnd z = s • (eSplit z).2 := fun z => by
      dsimp only [yEnd]
      by_cases h : ‖(eSplit z).2‖ ^ 2 ≤ max 0 (‖(eSplit z).1‖ ^ 2 - ε)
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [h]⟩
      · have hgt : max 0 (‖(eSplit z).1‖ ^ 2 - ε) < ‖(eSplit z).2‖ ^ 2 := lt_of_not_ge h
        have hy_pos : 0 < ‖(eSplit z).2‖ := by
          by_contra hle; push Not at hle
          have hy0 : ‖(eSplit z).2‖ = 0 := le_antisymm hle (norm_nonneg _)
          rw [hy0, zero_pow two_ne_zero] at hgt
          linarith [le_max_left (0 : ℝ) (‖(eSplit z).1‖ ^ 2 - ε)]
        refine ⟨Real.sqrt (max 0 (‖(eSplit z).1‖ ^ 2 - ε)) / ‖(eSplit z).2‖, ⟨by positivity, ?_⟩, by simp [h]⟩
        rw [div_le_one hy_pos]
        have hsq : Real.sqrt (max 0 (‖(eSplit z).1‖ ^ 2 - ε)) ^ 2 ≤ ‖(eSplit z).2‖ ^ 2 := by
          rw [Real.sq_sqrt (le_max_left _ _)]; exact hgt.le
        nlinarith [Real.sqrt_nonneg (max 0 (‖(eSplit z).1‖ ^ 2 - ε))]
    have hyEnd_cont : Continuous yEnd := by
      rw [continuous_iff_continuousAt]
      intro z₀
      by_cases hy0 : (eSplit z₀).2 = 0
      · rw [Metric.continuousAt_iff]
        intro η hη
        have hcont2 : Continuous (fun z : Euc 5 => (eSplit z).2) := continuous_snd.comp eSplit.continuous
        obtain ⟨δ', hδ', hsub⟩ := Metric.continuousAt_iff.mp (hcont2.continuousAt (x := z₀)) η hη
        refine ⟨δ', hδ', fun z hz => ?_⟩
        have hyEnd0 : yEnd z₀ = 0 := by
          rcases hyEnd_scale z₀ with ⟨s, _, hs⟩; rw [hs, hy0, smul_zero]
        rw [hyEnd0, dist_zero_right]
        rcases hyEnd_scale z with ⟨s, hsIcc, hs⟩
        rw [hs, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsIcc.1]
        have hdist := hsub hz; rw [hy0, dist_zero_right] at hdist
        calc s * ‖(eSplit z).2‖ ≤ 1 * ‖(eSplit z).2‖ := mul_le_mul_of_nonneg_right hsIcc.2 (norm_nonneg _)
          _ = ‖(eSplit z).2‖ := one_mul _
          _ < η := hdist
      · have hy_pos : 0 < ‖(eSplit z₀).2‖ := norm_pos_iff.mpr hy0
        let O : Set (Euc 5) := {z | 0 < ‖(eSplit z).2‖}
        have hO_open : IsOpen O := isOpen_lt continuous_const (continuous_norm.comp (continuous_snd.comp eSplit.continuous))
        have hEqO : ∀ z ∈ O, yEnd z =
            min 1 (Real.sqrt (max 0 (‖(eSplit z).1‖ ^ 2 - ε)) / ‖(eSplit z).2‖) • (eSplit z).2 := fun z hz => by
          have hy_p : 0 < ‖(eSplit z).2‖ := hz
          dsimp only [yEnd]
          by_cases h : ‖(eSplit z).2‖ ^ 2 ≤ max 0 (‖(eSplit z).1‖ ^ 2 - ε)
          · simp only [h, ↓reduceIte]
            have hge1 : 1 ≤ Real.sqrt (max 0 (‖(eSplit z).1‖ ^ 2 - ε)) / ‖(eSplit z).2‖ := by
              rw [one_le_div hy_p]
              have hsq : ‖(eSplit z).2‖ ^ 2 ≤ Real.sqrt (max 0 (‖(eSplit z).1‖ ^ 2 - ε)) ^ 2 := by
                rw [Real.sq_sqrt (le_max_left _ _)]; exact h
              nlinarith [Real.sqrt_nonneg (max 0 (‖(eSplit z).1‖ ^ 2 - ε))]
            rw [min_eq_left hge1, one_smul]
          · simp only [h, ↓reduceIte]
            have hlt1 : Real.sqrt (max 0 (‖(eSplit z).1‖ ^ 2 - ε)) / ‖(eSplit z).2‖ ≤ 1 := by
              rw [div_le_one hy_p]
              have hsq : Real.sqrt (max 0 (‖(eSplit z).1‖ ^ 2 - ε)) ^ 2 ≤ ‖(eSplit z).2‖ ^ 2 := by
                rw [Real.sq_sqrt (le_max_left _ _)]; exact le_of_not_ge h
              nlinarith [Real.sqrt_nonneg (max 0 (‖(eSplit z).1‖ ^ 2 - ε))]
            rw [min_eq_right hlt1]
        have hf_cont : ContinuousOn (fun z : Euc 5 =>
            min 1 (Real.sqrt (max 0 (‖(eSplit z).1‖ ^ 2 - ε)) / ‖(eSplit z).2‖) • (eSplit z).2) O := by
          have h1 : Continuous (fun z : Euc 5 => Real.sqrt (max 0 (‖(eSplit z).1‖ ^ 2 - ε))) :=
            Real.continuous_sqrt.comp (continuous_const.max (((continuous_norm.comp (continuous_fst.comp eSplit.continuous)).pow 2).sub continuous_const))
          have h2 : Continuous (fun z : Euc 5 => ‖(eSplit z).2‖) :=
            continuous_norm.comp (continuous_snd.comp eSplit.continuous)
          exact ((continuous_fst.min continuous_snd).comp_continuousOn
              ((continuousOn_const (c := (1 : ℝ))).prodMk
                (h1.continuousOn.div h2.continuousOn fun z hz => ne_of_gt hz))).smul
            (continuous_snd.comp eSplit.continuous).continuousOn
        exact (hf_cont.congr hEqO).continuousAt (hO_open.mem_nhds hy_pos)
    let retZ (t : unitInterval) (z : Euc 5) : Euc 5 :=
      eSplit.symm ((eSplit z).1, (1 - (t : ℝ)) • (eSplit z).2 + (t : ℝ) • yEnd z)
    have hretZ_cont : Continuous (Function.uncurry retZ) :=
      eSplit.symm.continuous.comp
        ((continuous_fst.comp (eSplit.continuous.comp continuous_snd)).prodMk
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
              (continuous_snd.comp (eSplit.continuous.comp continuous_snd))).add
            ((continuous_subtype_val.comp continuous_fst).smul (hyEnd_cont.comp continuous_snd))))
    have hretZ_props : ∀ (t : unitInterval) (z : Euc 5),
        negNormSq k.1 5 (retZ t z) = negNormSq k.1 5 z ∧
        posNormSq k.1 5 (retZ t z) ≤ posNormSq k.1 5 z ∧
        ‖retZ t z‖ ≤ ‖z‖ := fun t z => by
      rcases hyEnd_scale z with ⟨s, hsIcc, hs⟩
      have h1 : eSplit (retZ t z) = ((eSplit z).1, ((1 - (t : ℝ)) + (t : ℝ) * s) • (eSplit z).2) := by
        dsimp only [retZ]; rw [eSplit.apply_symm_apply, hs, smul_smul, ← add_smul]
      have hsc_Icc : (1 - (t : ℝ)) + (t : ℝ) * s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [t.2.1, t.2.2, hsIcc.1], by nlinarith [t.2.1, t.2.2, hsIcc.2]⟩
      have hneg : negNormSq k.1 5 (retZ t z) = negNormSq k.1 5 z := by
        rw [← euc5SplitEquiv_fst_norm_sq hk5, ← euc5SplitEquiv_fst_norm_sq hk5, h1]
      have hpos : posNormSq k.1 5 (retZ t z) ≤ posNormSq k.1 5 z := by
        rw [← euc5SplitEquiv_snd_norm_sq hk5, ← euc5SplitEquiv_snd_norm_sq hk5, h1]
        dsimp only
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsc_Icc.1, mul_pow]
        have hsq1 : ((1 - (t : ℝ)) + (t : ℝ) * s) ^ 2 ≤ 1 := by nlinarith [hsc_Icc.1, hsc_Icc.2]
        nlinarith [sq_nonneg ‖(eSplit z).2‖]
      have hnorm : ‖retZ t z‖ ≤ ‖z‖ := by
        have hsq : ‖retZ t z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [← negNormSq_add_posNormSq k.1 5, ← negNormSq_add_posNormSq k.1 5]; linarith
        nlinarith [norm_nonneg (retZ t z), norm_nonneg z]
      exact ⟨hneg, hpos, hnorm⟩
    have hretZ_fix_A : ∀ (t : unitInterval) (z : Euc 5), morseQuad k.1 5 z ≤ -ε → retZ t z = z := fun t z hq => by
      rw [euc5SplitEquiv_morseQuad hk5] at hq
      have hle : ‖(eSplit z).2‖ ^ 2 ≤ max 0 (‖(eSplit z).1‖ ^ 2 - ε) :=
        le_trans (by linarith) (le_max_right 0 _)
      have hyE : yEnd z = (eSplit z).2 := by dsimp only [yEnd]; simp [hle]
      dsimp only [retZ]
      rw [hyE, ← add_smul, sub_add_cancel, one_smul]
      exact eSplit.symm_apply_apply z
    have hretZ_fix_core : ∀ (t : unitInterval) (z : Euc 5), (eSplit z).2 = 0 → retZ t z = z := fun t z hy => by
      rcases hyEnd_scale z with ⟨s, _, hs⟩
      dsimp only [retZ]
      rw [hs, hy, smul_zero, smul_zero, smul_zero, add_zero, ← hy]
      exact eSplit.symm_apply_apply z
    -- Global retraction `H_core : unitInterval × M_mod → M_mod`!
    have hret_mem_M : ∀ (i : Fin N) (t : unitInterval) (w : M_mod) (hw : w.1 ∈ K_cb1 i),
        let wInt : CappedInterior U := ⟨w.1, by rcases hw with ⟨u, _, hEq⟩; exact hEq ▸ u.2⟩
        let z' : Euc 5 := retZ t (φ i wInt)
        ((φ i).symm z').1 ∈ M_mod := by
      intro i t w hw wInt z'
      rcases hw with ⟨u, ⟨z, hz1, rfl⟩, hEq⟩
      have hu_eq : wInt = (φ i).symm z := Subtype.ext hEq.symm
      have hφ_eq : φ i wInt = z := by
        rw [hu_eq, (φ i).right_inv (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le hz1))]
      have hz'_1 : z' ∈ Metric.closedBall (0 : Euc 5) r₁ := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖z'‖ ≤ ‖φ i wInt‖ := (hretZ_props t (φ i wInt)).2.2
          _ = ‖z‖ := by rw [hφ_eq]
          _ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz1
      have hz'_0 : z' ∈ Metric.closedBall (0 : Euc 5) r₀ := Metric.closedBall_subset_closedBall hr₁_lt.le hz'_1
      refine ⟨(mem_slabWindow_iff_mem_closedWallWindow S n R _).mpr
        (openWallWindow_subset_closed S.r_sm S.slabCut _ _ (hcb_safe i ⟨z', hz'_0, rfl⟩).1.1), ?_⟩
      have hF1 : F_mod ((φ i).symm z').1 =
          v - negNormSq k.1 5 z' + (posNormSq k.1 5 z' - μ (negNormSq k.1 5 z' + 2 * posNormSq k.1 5 z')) := by
        rw [hF_mod_in_chart i z' hz'_0, morseQuad_eq_pos_sub_neg]; dsimp only [lamFn]; ring
      have hF0 : F_mod w.1 =
          v - negNormSq k.1 5 z + (posNormSq k.1 5 z - μ (negNormSq k.1 5 z + 2 * posNormSq k.1 5 z)) := by
        rw [← hEq, hF_mod_in_chart i z (Metric.closedBall_subset_closedBall hr₁_lt.le hz1),
          morseQuad_eq_pos_sub_neg]; dsimp only [lamFn]; ring
      have hp_eq := hretZ_props t (φ i wInt)
      rw [hφ_eq] at hp_eq
      have hneg_eq : negNormSq k.1 5 z' = negNormSq k.1 5 z := by dsimp only [z']; rw [hφ_eq]; exact hp_eq.1
      have hpos_le : posNormSq k.1 5 z' ≤ posNormSq k.1 5 z := by dsimp only [z']; rw [hφ_eq]; exact hp_eq.2.1
      have hle_y : posNormSq k.1 5 z' - μ (negNormSq k.1 5 z + 2 * posNormSq k.1 5 z') ≤
          posNormSq k.1 5 z - μ (negNormSq k.1 5 z + 2 * posNormSq k.1 5 z) :=
        hMono_y (negNormSq k.1 5 z) hpos_le
      rw [hF1, hneg_eq]
      linarith [w.2.2, hF0, hle_y]
    let HcFun : unitInterval × M_mod → M_mod := fun q =>
      if h : ∃ i : Fin N, q.2.1 ∈ K_cb1 i then
        let i := h.choose
        let hw : q.2.1 ∈ K_cb1 i := h.choose_spec
        let wInt : CappedInterior U := ⟨q.2.1, by rcases hw with ⟨u, _, hEq⟩; exact hEq ▸ u.2⟩
        ⟨((φ i).symm (retZ q.1 (φ i wInt))).1, hret_mem_M i q.1 q.2 hw⟩
      else q.2
    have hHc_eq_i : ∀ (i : Fin N) (q : unitInterval × M_mod) (hw : q.2.1 ∈ K_cb1 i),
        (HcFun q).1 = ((φ i).symm (retZ q.1 (φ i ⟨q.2.1, by rcases hw with ⟨u, _, hEq⟩; exact hEq ▸ u.2⟩))).1 := by
      intro i q hw
      have hex : ∃ j : Fin N, q.2.1 ∈ K_cb1 j := ⟨i, hw⟩
      dsimp only [HcFun]
      rw [dite_eq_left hex]
      have hij : hex.choose = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hK_cb1_disj hne) hex.choose_spec hw
      subst hij; rfl
    have hHc_eq_out : ∀ (q : unitInterval × M_mod),
        (∀ i : Fin N, q.2.1 ∉ Subtype.val '' ((φ i).symm '' Metric.ball (0 : Euc 5) r₁)) →
        HcFun q = q.2 := by
      intro q hout
      dsimp only [HcFun]
      split_ifs with hex
      · let i := hex.choose
        have hw : q.2.1 ∈ K_cb1 i := hex.choose_spec
        rcases hw with ⟨u, ⟨z, hz1, rfl⟩, hEq⟩
        have hnorm_ge : r₁ ≤ ‖z‖ := by
          by_contra hlt; push Not at hlt
          exact hout i ⟨(φ i).symm z, ⟨z, by rw [Metric.mem_ball, dist_zero_right]; exact hlt, rfl⟩, hEq⟩
        have hμ0 : μ (lamFn z) = 0 := by
          apply hμ_ge2
          have hpos_nn : 0 ≤ posNormSq k.1 5 z := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hsum : ‖z‖ ^ 2 = negNormSq k.1 5 z + posNormSq k.1 5 z := (negNormSq_add_posNormSq k.1 5 z).symm
          dsimp only [lamFn]; nlinarith
        have hq_le : morseQuad k.1 5 z ≤ -ε := by
          have hF := hF_mod_in_chart i z (Metric.closedBall_subset_closedBall hr₁_lt.le hz1)
          rw [hμ0, sub_zero] at hF
          linarith [q.2.2.2, hEq ▸ hF]
        have hφ_eq : φ i ⟨q.2.1, by rw [← hEq]; exact ((φ i).symm z).2⟩ = z := by
          have : (⟨q.2.1, by rw [← hEq]; exact ((φ i).symm z).2⟩ : CappedInterior U) = (φ i).symm z :=
            Subtype.ext hEq.symm
          rw [this, (φ i).right_inv (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le hz1))]
        apply Subtype.ext
        change ((φ i).symm (retZ q.1 _)).1 = q.2.1
        rw [hφ_eq, hretZ_fix_A q.1 z hq_le, hEq]
      · rfl
    have hHc_cont : Continuous HcFun := by
      -- Cover `unitInterval × M_mod` by `N + 1` closed sets: `C_out` (complement of open balls) and `C_i` (`K_cb1 i`)!
      let U_ball : Fin N → Set (CappedCylinder U) := fun i =>
        Subtype.val '' ((φ i).symm '' Metric.ball (0 : Euc 5) r₁)
      have hU_ball_open : ∀ i : Fin N, IsOpen (U_ball i) := fun i => by
        have h1 : IsOpen ((φ i).symm '' Metric.ball (0 : Euc 5) r₁) := by
          have hsub : Metric.ball (0 : Euc 5) r₁ ⊆ (φ i).target :=
            Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall hr₁_lt.le).trans (hcb_tgt i))
          have hEq : (φ i).symm '' Metric.ball (0 : Euc 5) r₁ = (φ i).source ∩ (φ i) ⁻¹' Metric.ball (0 : Euc 5) r₁ := by
            ext w; constructor
            · rintro ⟨z, hz, rfl⟩
              exact ⟨(φ i).map_target (hsub hz), by rw [Set.mem_preimage, (φ i).right_inv (hsub hz)]; exact hz⟩
            · rintro ⟨hw_src, hw_b⟩
              exact ⟨φ i w, hw_b, (φ i).left_inv hw_src⟩
          rw [hEq]
          exact (φ i).continuousOn.isOpen_inter_preimage (φ i).open_source Metric.isOpen_ball
        exact (isOpen_cappedInterior U).isOpenEmbedding_subtypeVal.isOpenMap _ h1
      let C_cover : Fin (N + 1) → Set (unitInterval × M_mod) :=
        Fin.cons {q | ∀ i : Fin N, q.2.1 ∉ U_ball i} (fun i => {q | q.2.1 ∈ K_cb1 i})
      have hC_closed : ∀ idx : Fin (N + 1), IsClosed (C_cover idx) :=
        Fin.cases (by
          change IsClosed {q : unitInterval × M_mod | ∀ i : Fin N, q.2.1 ∉ U_ball i}
          have hEq : {q : unitInterval × M_mod | ∀ i : Fin N, q.2.1 ∉ U_ball i} =
              ⋂ i : Fin N, (fun q : unitInterval × M_mod => q.2.1) ⁻¹' (U_ball i)ᶜ := by ext q; simp
          rw [hEq]
          exact isClosed_iInter fun i =>
            (hU_ball_open i).isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd))
          (fun i => (hK_cb1_cpt i).isClosed.preimage (continuous_subtype_val.comp continuous_snd))
      have hC_cov : (⋃ idx : Fin (N + 1), C_cover idx) = Set.univ := by
        ext q; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases h : ∃ i : Fin N, q.2.1 ∈ U_ball i
        · rcases h with ⟨i, hi⟩
          refine ⟨i.succ, ?_⟩
          rcases hi with ⟨u, ⟨z, hz, rfl⟩, hEq⟩
          exact ⟨(φ i).symm z, ⟨z, Metric.ball_subset_closedBall hz, rfl⟩, hEq⟩
        · push Not at h; exact ⟨0, h⟩
      refine continuous_of_fin_closed_cover hC_closed hC_cov (Fin.cases ?_ fun i => ?_)
      · exact continuous_snd.continuousOn.congr fun q hq => hHc_eq_out q hq
      · rw [continuousOn_iff_continuous_domRestrict]
        apply continuous_induced_rng.mpr
        let dom_i := C_cover i.succ
        let toInt : dom_i → CappedInterior U := fun q =>
          ⟨q.1.2.1, by rcases q.2 with ⟨u, _, hEq⟩; exact hEq ▸ u.2⟩
        have htoInt_cont : Continuous toInt :=
          continuous_induced_rng.mpr (show Continuous (fun q : dom_i => q.1.2.1) from
            continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
        have hφ_cont : Continuous (fun q : dom_i => φ i (toInt q)) :=
          (φ i).continuousOn.comp_continuous htoInt_cont fun q => by
            rcases q.2 with ⟨u, hu, hEq⟩
            have : toInt q = u := Subtype.ext hEq.symm
            rw [this]
            exact hcb_src i (Set.image_mono (Metric.closedBall_subset_closedBall hr₁_lt.le) hu)
        have hret_cont : Continuous (fun q : dom_i => retZ q.1.1 (φ i (toInt q))) :=
          hretZ_cont.comp ((continuous_fst.comp continuous_subtype_val).prodMk hφ_cont)
        have hsymm_cont : Continuous (fun q : dom_i => ((φ i).symm (retZ q.1.1 (φ i (toInt q)))).1) :=
          continuous_subtype_val.comp ((φ i).continuousOn_symm.comp_continuous hret_cont fun q => by
            rcases q.2 with ⟨u, ⟨z, hz1, rfl⟩, hEq⟩
            have h1 : toInt q = (φ i).symm z := Subtype.ext hEq.symm
            have h2 : φ i (toInt q) = z := by
              rw [h1, (φ i).right_inv (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le hz1))]
            have hle : ‖retZ q.1.1 (φ i (toInt q))‖ ≤ r₀ := by
              calc ‖retZ q.1.1 (φ i (toInt q))‖ ≤ ‖φ i (toInt q)‖ := (hretZ_props _ _).2.2
                _ = ‖z‖ := by rw [h2]
                _ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz1
                _ ≤ r₀ := hr₁_lt.le
            exact hcb_tgt i (by rw [Metric.mem_closedBall, dist_zero_right]; exact hle))
        exact hsymm_cont.congr fun q => (hHc_eq_i i q.1 q.2).symm
    let Hc : C(unitInterval × M_mod, M_mod) := ⟨HcFun, hHc_cont⟩
    have hHc0 : ∀ x : M_mod, Hc (0, x) = x := fun x => by
      apply Subtype.ext
      by_cases h : ∃ i : Fin N, x.1 ∈ K_cb1 i
      · rcases h with ⟨i, hw⟩
        rw [show (Hc (0, x)).1 = (HcFun (0, x)).1 from rfl, hHc_eq_i i (0, x) hw]
        rcases hw with ⟨u, ⟨z, hz1, rfl⟩, hEq⟩
        have h1 : (⟨x.1, by rw [← hEq]; exact ((φ i).symm z).2⟩ : CappedInterior U) = (φ i).symm z :=
          Subtype.ext hEq.symm
        have h2 : φ i ⟨x.1, by rw [← hEq]; exact ((φ i).symm z).2⟩ = z := by
          rw [h1, (φ i).right_inv (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le hz1))]
        rw [h2]
        have hret0 : retZ 0 z = z := by
          dsimp only [retZ]
          change eSplit.symm ((eSplit z).1, (1 - (0 : ℝ)) • (eSplit z).2 + (0 : ℝ) • yEnd z) = z
          rw [sub_zero, one_smul, zero_smul, add_zero]
          exact eSplit.symm_apply_apply z
        rw [hret0, hEq]
      · change (HcFun (0, x)).1 = x.1; dsimp only [HcFun]; rw [dite_eq_right h]
    have hHc1 : ∀ x : M_mod, (Hc (1, x)).1 ∈ B_core := fun x => by
      by_cases h : ∃ i : Fin N, x.1 ∈ K_cb1 i
      · rcases h with ⟨i, hw⟩
        rw [show (Hc (1, x)).1 = (HcFun (1, x)).1 from rfl, hHc_eq_i i (1, x) hw]
        rcases hw with ⟨u, ⟨z, hz1, rfl⟩, hEq⟩
        have h1 : (⟨x.1, by rw [← hEq]; exact ((φ i).symm z).2⟩ : CappedInterior U) = (φ i).symm z :=
          Subtype.ext hEq.symm
        have h2 : φ i ⟨x.1, by rw [← hEq]; exact ((φ i).symm z).2⟩ = z := by
          rw [h1, (φ i).right_inv (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le hz1))]
        rw [h2]
        let z1 : Euc 5 := retZ 1 z
        have hz1_eq : eSplit z1 = ((eSplit z).1, yEnd z) := by
          dsimp only [z1, retZ]
          change eSplit (eSplit.symm ((eSplit z).1, (1 - (1 : ℝ)) • (eSplit z).2 + (1 : ℝ) • yEnd z)) = _
          rw [eSplit.apply_symm_apply, sub_self, zero_smul, zero_add, one_smul]
        by_cases hx_le : ‖(eSplit z).1‖ ^ 2 ≤ ε
        · -- Lands in `Core i`!
          right; refine Set.mem_iUnion.mpr ⟨i, (φ i).symm z1, ⟨z1, ⟨?_, ?_⟩, rfl⟩, rfl⟩
          · rw [hz1_eq]; dsimp only
            have : ‖(eSplit z).1‖ ^ 2 ≤ sε ^ 2 := by rw [hsε_sq]; exact hx_le
            nlinarith [norm_nonneg (eSplit z).1]
          · rw [hz1_eq]; dsimp only [yEnd]
            have hm : max 0 (‖(eSplit z).1‖ ^ 2 - ε) = 0 := max_eq_left (by linarith)
            rw [hm, Real.sqrt_zero, zero_div, zero_smul]
            split_ifs with hle
            · exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (eSplit z).2]) (norm_nonneg _))
            · rfl
        · -- `‖x‖² > ε`: lands in `A` (`F_self ≤ v - ε`)!
          left
          have hz1_0 : z1 ∈ Metric.closedBall (0 : Euc 5) r₀ := by
            rw [Metric.mem_closedBall, dist_zero_right]
            calc ‖z1‖ ≤ ‖z‖ := (hretZ_props 1 z).2.2
              _ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz1
              _ ≤ r₀ := hr₁_lt.le
          refine ⟨(mem_slabWindow_iff_mem_closedWallWindow S n R _).mpr
            (openWallWindow_subset_closed S.r_sm S.slabCut _ _ (hcb_safe i ⟨z1, hz1_0, rfl⟩).1.1), ?_⟩
          rw [hφ_quad i z1 (hcb_tgt i hz1_0), euc5SplitEquiv_morseQuad hk5, hz1_eq]
          dsimp only
          have hm : max 0 (‖(eSplit z).1‖ ^ 2 - ε) = ‖(eSplit z).1‖ ^ 2 - ε := max_eq_right (by linarith)
          have hy_sq : ‖yEnd z‖ ^ 2 ≤ ‖(eSplit z).1‖ ^ 2 - ε := by
            dsimp only [yEnd]; rw [hm]
            split_ifs with hle
            · exact hle
            · have hy_pos : 0 < ‖(eSplit z).2‖ := by
                by_contra h0; push Not at h0
                have : ‖(eSplit z).2‖ = 0 := le_antisymm h0 (norm_nonneg _)
                rw [this, zero_pow two_ne_zero] at hle; linarith
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, div_pow,
                Real.sq_sqrt (by linarith), div_mul_cancel₀ _ (pow_ne_zero 2 hy_pos.ne')]
          linarith
      · -- Outside `⋃ K_cb1`: `F_mod x = S.F_self x ≤ v - ε`, so `x ∈ A ⊆ B_core`!
        left
        have hEq_F : F_mod x.1 = S.F_self x.1 := by
          dsimp only [F_mod]
          have h0 : ∑ i : Fin N, bumpCyl i x.1 = 0 := Finset.sum_eq_zero fun i _ => by
            dsimp only [bumpCyl]; split_ifs with hint
            · exact hbumpInt_van i ⟨x.1, hint⟩ fun hmem => h ⟨i, ⟨x.1, hint⟩, hmem, rfl⟩
            · rfl
          rw [h0, sub_zero]
        have hfix : Hc (1, x) = x := by
          apply Subtype.ext; change (HcFun (1, x)).1 = x.1; dsimp only [HcFun]; rw [dite_eq_right h]
        rw [hfix]; exact ⟨x.2.1, by linarith [x.2.2]⟩
    have hHcfix : ∀ t (x : M_mod), x.1 ∈ B_core → Hc (t, x) = x := fun t x hxB => by
      apply Subtype.ext
      by_cases h : ∃ i : Fin N, x.1 ∈ K_cb1 i
      · rcases h with ⟨i, hw⟩
        rw [show (Hc (t, x)).1 = (HcFun (t, x)).1 from rfl, hHc_eq_i i (t, x) hw]
        rcases hw with ⟨u, ⟨z, hz1, rfl⟩, hEq⟩
        have h1 : (⟨x.1, by rw [← hEq]; exact ((φ i).symm z).2⟩ : CappedInterior U) = (φ i).symm z :=
          Subtype.ext hEq.symm
        have h2 : φ i ⟨x.1, by rw [← hEq]; exact ((φ i).symm z).2⟩ = z := by
          rw [h1, (φ i).right_inv (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le hz1))]
        rw [h2]
        rcases hxB with hxA | hxC
        · have hq : morseQuad k.1 5 z ≤ -ε := by
            have hF := hφ_quad i z (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le hz1))
            linarith [hxA.2, hEq ▸ hF]
          rw [hretZ_fix_A t z hq, hEq]
        · rcases Set.mem_iUnion.mp hxC with ⟨j, _, ⟨z', ⟨hx', hy'⟩, rfl⟩, hEq'⟩
          have hji : j = i := by
            by_contra hne
            have hmj : ((φ j).symm z').1 ∈ K_cb1 j := ⟨(φ j).symm z', ⟨z', hCore_in_cb1 j z' hx' hy', rfl⟩, rfl⟩
            have hmi : ((φ i).symm z).1 ∈ K_cb1 i := ⟨(φ i).symm z, ⟨z, hz1, rfl⟩, rfl⟩
            rw [hEq', ← hEq] at hmj
            exact Set.disjoint_left.mp (hK_cb1_disj hne) hmj hmi
          subst hji
          have hzz : z' = z := by
            have hu : (φ j).symm z' = (φ j).symm z := Subtype.ext (hEq'.trans hEq.symm)
            exact (φ j).symm.injOn (hcb_tgt j (Metric.closedBall_subset_closedBall hr₁_lt.le (hCore_in_cb1 j z' hx' hy')))
              (hcb_tgt j (Metric.closedBall_subset_closedBall hr₁_lt.le hz1)) hu
          rw [← hzz, hretZ_fix_core t z' hy', hzz, hEq]
      · change (HcFun (t, x)).1 = x.1; dsimp only [HcFun]; rw [dite_eq_right h]
    exact isZero_relHomology_of_strongDeformationRetract hB_M Hc hHc0 hHc1
      (fun t y => hHcfix t ⟨y.1, hB_M y.2⟩ y.2)
  -- Step 5D: `(A ⊆ A')` has `IsZero` via radial outward annulus retraction `Ann i ↘ ∂Core i ⊆ A`!
  have hAnn_cpt : ∀ i : Fin N, IsCompact (Ann i) := fun i => by
    have hcl : IsClosed {z : Euc 5 | sε / 2 ≤ ‖(eSplit z).1‖ ∧ ‖(eSplit z).1‖ ≤ sε ∧ (eSplit z).2 = 0} :=
      (isClosed_le continuous_const (continuous_norm.comp (continuous_fst.comp eSplit.continuous))).inter
        ((isClosed_le (continuous_norm.comp (continuous_fst.comp eSplit.continuous)) continuous_const).inter
          (isClosed_eq (continuous_snd.comp eSplit.continuous) continuous_const))
    have hcpt_z : IsCompact {z : Euc 5 | sε / 2 ≤ ‖(eSplit z).1‖ ∧ ‖(eSplit z).1‖ ≤ sε ∧ (eSplit z).2 = 0} :=
      (isCompact_closedBall (0 : Euc 5) r₁).of_isClosed_subset hcl fun z hz => hCore_in_cb1 i z hz.2.1 hz.2.2
    exact (hcpt_z.image_of_continuousOn
      ((φ i).continuousOn_symm.mono fun z hz =>
        hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le (hCore_in_cb1 i z hz.2.1 hz.2.2)))).image
      continuous_subtype_val
  have hAnn_disj : Pairwise fun i j : Fin N => Disjoint (Ann i) (Ann j) := fun i j hij =>
    (hK_cb1_disj hij).mono
      (Set.image_mono (Set.image_mono (by exact fun z hz => hCore_in_cb1 i z hz.2.1 hz.2.2)))
      (Set.image_mono (Set.image_mono (by exact fun z hz => hCore_in_cb1 j z hz.2.1 hz.2.2)))
  have hZ_A_A' : ∀ j : ℕ, IsZero (relHomology hA_A' j) := by
    let outZ (t : unitInterval) (z : Euc 5) : Euc 5 :=
      let x := (eSplit z).1
      eSplit.symm (((1 - (t : ℝ)) + (t : ℝ) * (sε / ‖x‖)) • x, 0)
    have hout_mem : ∀ (i : Fin N) (t : unitInterval) (z : Euc 5),
        sε / 2 ≤ ‖(eSplit z).1‖ → ‖(eSplit z).1‖ ≤ sε → (eSplit z).2 = 0 →
        sε / 2 ≤ ‖(eSplit (outZ t z)).1‖ ∧ ‖(eSplit (outZ t z)).1‖ ≤ sε ∧ (eSplit (outZ t z)).2 = 0 := by
      intro i t z hlo hhi hy0
      have hx_pos : 0 < ‖(eSplit z).1‖ := by linarith
      have hsc_pos : 0 < (1 - (t : ℝ)) + (t : ℝ) * (sε / ‖(eSplit z).1‖) := by
        have h1 : 1 ≤ sε / ‖(eSplit z).1‖ := (one_le_div hx_pos).mpr hhi
        nlinarith [t.2.1, t.2.2]
      have hnorm : ‖(eSplit (outZ t z)).1‖ = ((1 - (t : ℝ)) + (t : ℝ) * (sε / ‖(eSplit z).1‖)) * ‖(eSplit z).1‖ := by
        dsimp only [outZ]; rw [eSplit.apply_symm_apply]
        dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsc_pos]
      have hnorm_eq : ‖(eSplit (outZ t z)).1‖ = (1 - (t : ℝ)) * ‖(eSplit z).1‖ + (t : ℝ) * sε := by
        rw [hnorm, add_mul, mul_assoc, div_mul_cancel₀ _ hx_pos.ne']
      refine ⟨by rw [hnorm_eq]; nlinarith [t.2.1, t.2.2],
        by rw [hnorm_eq]; nlinarith [t.2.1, t.2.2],
        by dsimp only [outZ]; rw [eSplit.apply_symm_apply]⟩
    let HannFun : unitInterval × A' → A' := fun q =>
      if h : ∃ i : Fin N, q.2.1 ∈ Ann i then
        let i := h.choose
        let hw := h.choose_spec
        let wInt : CappedInterior U := ⟨q.2.1, by rcases hw with ⟨u, _, hEq⟩; exact hEq ▸ u.2⟩
        ⟨((φ i).symm (outZ q.1 (φ i wInt))).1, Or.inr (Set.mem_iUnion.mpr ⟨i, by
          rcases hw with ⟨u, ⟨z, ⟨hlo, hhi, hy0⟩, rfl⟩, hEq⟩
          have hφ_eq : φ i wInt = z := by
            have : wInt = (φ i).symm z := Subtype.ext hEq.symm
            rw [this, (φ i).right_inv (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le (hCore_in_cb1 i z hhi hy0)))]
          rw [hφ_eq]
          exact ⟨(φ i).symm (outZ q.1 z), ⟨outZ q.1 z, hout_mem i q.1 z hlo hhi hy0, rfl⟩, rfl⟩⟩)⟩
      else q.2
    have hHann_eq_i : ∀ (i : Fin N) (q : unitInterval × A') (hw : q.2.1 ∈ Ann i),
        (HannFun q).1 = ((φ i).symm (outZ q.1 (φ i ⟨q.2.1, by rcases hw with ⟨u, _, hEq⟩; exact hEq ▸ u.2⟩))).1 := by
      intro i q hw
      have hex : ∃ j : Fin N, q.2.1 ∈ Ann j := ⟨i, hw⟩
      dsimp only [HannFun]; rw [dite_eq_left hex]
      have hij : hex.choose = i := by
        by_contra hne; exact Set.disjoint_left.mp (hAnn_disj hne) hex.choose_spec hw
      subst hij; rfl
    have hHann_eq_A : ∀ (q : unitInterval × A'), q.2.1 ∈ A → HannFun q = q.2 := by
      intro q hqA
      apply Subtype.ext
      by_cases h : ∃ i : Fin N, q.2.1 ∈ Ann i
      · rcases h with ⟨i, hw⟩
        rw [hHann_eq_i i q hw]
        rcases hw with ⟨u, ⟨z, ⟨hlo, hhi, hy0⟩, rfl⟩, hEq⟩
        have hφ_eq : φ i ⟨q.2.1, by rw [← hEq]; exact ((φ i).symm z).2⟩ = z := by
          have : (⟨q.2.1, by rw [← hEq]; exact ((φ i).symm z).2⟩ : CappedInterior U) = (φ i).symm z :=
            Subtype.ext hEq.symm
          rw [this, (φ i).right_inv (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le (hCore_in_cb1 i z hhi hy0)))]
        rw [hφ_eq]
        -- Since `q.2.1 ∈ A` (`F_self ≤ v - ε`) and `y = 0`, `‖x‖ = sε`!
        have hF := hφ_quad i z (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le (hCore_in_cb1 i z hhi hy0)))
        rw [euc5SplitEquiv_morseQuad hk5, hy0, norm_zero, zero_pow two_ne_zero, zero_sub] at hF
        have hge : sε ^ 2 ≤ ‖(eSplit z).1‖ ^ 2 := by rw [hsε_sq]; linarith [hqA.2, hEq ▸ hF]
        have hx_eq : ‖(eSplit z).1‖ = sε := le_antisymm hhi (by nlinarith [norm_nonneg (eSplit z).1])
        have hout_id : outZ q.1 z = z := by
          dsimp only [outZ]; rw [hx_eq, div_self hsε_pos.ne', mul_one, sub_add_cancel, one_smul, ← hy0]
          exact eSplit.symm_apply_apply z
        rw [hout_id, hEq]
      · dsimp only [HannFun]; rw [dite_eq_right h]
    have hHann_cont : Continuous HannFun := by
      let C_cov : Fin (N + 1) → Set (unitInterval × A') :=
        Fin.cons {q | q.2.1 ∈ A} (fun i => {q | q.2.1 ∈ Ann i})
      have hA_closed : IsClosed A :=
        (isClosed_slabWindow S n R).inter (isClosed_le S.F_self_continuous continuous_const)
      have hC_closed : ∀ idx : Fin (N + 1), IsClosed (C_cov idx) :=
        Fin.cases (hA_closed.preimage (continuous_subtype_val.comp continuous_snd))
          (fun i => (hAnn_cpt i).isClosed.preimage (continuous_subtype_val.comp continuous_snd))
      have hC_cov : (⋃ idx : Fin (N + 1), C_cov idx) = Set.univ := by
        ext q; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        rcases q.2.2 with hA | hAnn
        · exact ⟨0, hA⟩
        · rcases Set.mem_iUnion.mp hAnn with ⟨i, hi⟩; exact ⟨i.succ, hi⟩
      refine continuous_of_fin_closed_cover hC_closed hC_cov (Fin.cases ?_ fun i => ?_)
      · exact continuous_snd.continuousOn.congr fun q hq => hHann_eq_A q hq
      · rw [continuousOn_iff_continuous_domRestrict]
        apply continuous_induced_rng.mpr
        let dom_i := C_cov i.succ
        let toInt : dom_i → CappedInterior U := fun q =>
          ⟨q.1.2.1, by rcases q.2 with ⟨u, _, hEq⟩; exact hEq ▸ u.2⟩
        have htoInt_cont : Continuous toInt :=
          continuous_induced_rng.mpr (show Continuous (fun q : dom_i => q.1.2.1) from
            continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
        have hφ_cont : Continuous (fun q : dom_i => φ i (toInt q)) :=
          (φ i).continuousOn.comp_continuous htoInt_cont fun q => by
            rcases q.2 with ⟨u, ⟨z, hz, rfl⟩, hEq⟩
            have : toInt q = (φ i).symm z := Subtype.ext hEq.symm
            rw [this]
            exact hcb_src i ⟨z, Metric.closedBall_subset_closedBall hr₁_lt.le (hCore_in_cb1 i z hz.2.1 hz.2.2), rfl⟩
        have hx_ne : ∀ q : dom_i, ‖(eSplit (φ i (toInt q))).1‖ ≠ 0 := fun q => by
          rcases q.2 with ⟨u, ⟨z, hz, rfl⟩, hEq⟩
          have h1 : toInt q = (φ i).symm z := Subtype.ext hEq.symm
          have h2 : φ i (toInt q) = z := by
            rw [h1, (φ i).right_inv (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le (hCore_in_cb1 i z hz.2.1 hz.2.2)))]
          rw [h2]; linarith [hz.1]
        have hout_cont : Continuous (fun q : dom_i => outZ q.1.1 (φ i (toInt q))) := by
          have ht : Continuous (fun q : dom_i => (q.1.1 : ℝ)) :=
            continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
          have hx : Continuous (fun q : dom_i => (eSplit (φ i (toInt q))).1) :=
            continuous_fst.comp (eSplit.continuous.comp hφ_cont)
          exact eSplit.symm.continuous.comp
            (((((continuous_const.sub ht).add (ht.mul (continuous_const.div (continuous_norm.comp hx) hx_ne))).smul hx)).prodMk
              continuous_const)
        have hsymm_cont : Continuous (fun q : dom_i => ((φ i).symm (outZ q.1.1 (φ i (toInt q)))).1) :=
          continuous_subtype_val.comp ((φ i).continuousOn_symm.comp_continuous hout_cont fun q => by
            rcases q.2 with ⟨u, ⟨z, hz, rfl⟩, hEq⟩
            have h1 : toInt q = (φ i).symm z := Subtype.ext hEq.symm
            have h2 : φ i (toInt q) = z := by
              rw [h1, (φ i).right_inv (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le (hCore_in_cb1 i z hz.2.1 hz.2.2)))]
            rw [h2]
            have hm := hout_mem i q.1.1 z hz.1 hz.2.1 hz.2.2
            exact hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le (hCore_in_cb1 i _ hm.2.1 hm.2.2)))
        exact hsymm_cont.congr fun q => (hHann_eq_i i q.1 q.2).symm
    let Hann : C(unitInterval × A', A') := ⟨HannFun, hHann_cont⟩
    refine isZero_relHomology_of_strongDeformationRetract hA_A' Hann
      (fun x => by
        apply Subtype.ext
        by_cases h : ∃ i : Fin N, x.1 ∈ Ann i
        · rcases h with ⟨i, hw⟩
          rw [show (Hann (0, x)).1 = (HannFun (0, x)).1 from rfl, hHann_eq_i i (0, x) hw]
          rcases hw with ⟨u, ⟨z, hz, rfl⟩, hEq⟩
          have h1 : (⟨x.1, by rw [← hEq]; exact ((φ i).symm z).2⟩ : CappedInterior U) = (φ i).symm z :=
            Subtype.ext hEq.symm
          have h2 : φ i ⟨x.1, by rw [← hEq]; exact ((φ i).symm z).2⟩ = z := by
            rw [h1, (φ i).right_inv (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le (hCore_in_cb1 i z hz.2.1 hz.2.2)))]
          rw [h2]
          have h0 : outZ 0 z = z := by
            dsimp only [outZ]
            change eSplit.symm (((1 - (0 : ℝ)) + (0 : ℝ) * (sε / ‖(eSplit z).1‖)) • (eSplit z).1, 0) = z
            rw [sub_zero, zero_mul, add_zero, one_smul, ← hz.2.2]
            exact eSplit.symm_apply_apply z
          rw [h0, hEq]
        · change (HannFun (0, x)).1 = x.1; dsimp only [HannFun]; rw [dite_eq_right h])
      (fun x => by
        by_cases h : ∃ i : Fin N, x.1 ∈ Ann i
        · rcases h with ⟨i, hw⟩
          rw [show (Hann (1, x)).1 = (HannFun (1, x)).1 from rfl, hHann_eq_i i (1, x) hw]
          rcases hw with ⟨u, ⟨z, hz, rfl⟩, hEq⟩
          have h1 : (⟨x.1, by rw [← hEq]; exact ((φ i).symm z).2⟩ : CappedInterior U) = (φ i).symm z :=
            Subtype.ext hEq.symm
          have h2 : φ i ⟨x.1, by rw [← hEq]; exact ((φ i).symm z).2⟩ = z := by
            rw [h1, (φ i).right_inv (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le (hCore_in_cb1 i z hz.2.1 hz.2.2)))]
          rw [h2]
          have hm := hout_mem i 1 z hz.1 hz.2.1 hz.2.2
          have hz0 : outZ 1 z ∈ Metric.closedBall (0 : Euc 5) r₀ :=
            Metric.closedBall_subset_closedBall hr₁_lt.le (hCore_in_cb1 i _ hm.2.1 hm.2.2)
          refine ⟨(mem_slabWindow_iff_mem_closedWallWindow S n R _).mpr
            (openWallWindow_subset_closed S.r_sm S.slabCut _ _ (hcb_safe i ⟨outZ 1 z, hz0, rfl⟩).1.1), ?_⟩
          rw [hφ_quad i (outZ 1 z) (hcb_tgt i hz0), euc5SplitEquiv_morseQuad hk5, hm.2.2, norm_zero, zero_pow two_ne_zero]
          have hx_pos : 0 < ‖(eSplit z).1‖ := by linarith [hz.1]
          have hnorm1 : ‖(eSplit (outZ 1 z)).1‖ = sε := by
            dsimp only [outZ]; rw [eSplit.apply_symm_apply]
            change ‖((1 - (1 : ℝ)) + (1 : ℝ) * (sε / ‖(eSplit z).1‖)) • (eSplit z).1‖ = sε
            rw [sub_self, zero_add, one_mul, norm_smul, Real.norm_eq_abs,
              abs_of_pos (div_pos hsε_pos hx_pos), div_mul_cancel₀ _ hx_pos.ne']
          rw [hnorm1, hsε_sq]; linarith
        · rcases x.2 with hxA | hxAnn
          · change (HannFun (1, x)).1 ∈ A; rw [hHann_eq_A (1, x) hxA]; exact hxA
          · exact (h (Set.mem_iUnion.mp hxAnn)).elim)
      (fun t y => hHann_eq_A (t, ⟨y.1, hA_A' y.2⟩) y.2)
  -- Step 6: Singular Homology Excision of `Z := A` from `(A' ⊆ B_core)` via `isIso_relHomologyMap_excision`!
  have hExc_iso : ∀ j : ℕ, IsIso (relHomologyMap
      (Set.sdiff_subset_sdiff_left hA'_B : A' \ A ⊆ B_core \ A) hA'_B Set.sdiff_subset Set.sdiff_subset j) := by
    have hA_closed : IsClosed A :=
      (isClosed_slabWindow S n R).inter (isClosed_le S.F_self_continuous continuous_const)
    let K_inner : Set (CappedCylinder U) := ⋃ i : Fin N,
      Subtype.val '' ((φ i).symm '' {z : Euc 5 | ‖(eSplit z).1‖ ≤ sε / 2 ∧ (eSplit z).2 = 0})
    have hK_inner_cpt : IsCompact K_inner := isCompact_iUnion fun i => by
      have hcl : IsClosed {z : Euc 5 | ‖(eSplit z).1‖ ≤ sε / 2 ∧ (eSplit z).2 = 0} :=
        (isClosed_le (continuous_norm.comp (continuous_fst.comp eSplit.continuous)) continuous_const).inter
          (isClosed_eq (continuous_snd.comp eSplit.continuous) continuous_const)
      have hcpt_z : IsCompact {z : Euc 5 | ‖(eSplit z).1‖ ≤ sε / 2 ∧ (eSplit z).2 = 0} :=
        (isCompact_closedBall (0 : Euc 5) r₁).of_isClosed_subset hcl fun z hz =>
          hCore_in_cb1 i z (by linarith [hz.1]) hz.2
      exact (hcpt_z.image_of_continuousOn
        ((φ i).continuousOn_symm.mono fun z hz =>
          hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le (hCore_in_cb1 i z (by linarith [hz.1]) hz.2)))).image
        continuous_subtype_val
    have hdisj_AK : Disjoint A K_inner := Set.disjoint_left.mpr fun w hwA hwK => by
      rcases Set.mem_iUnion.mp hwK with ⟨i, _, ⟨z, ⟨hx, hy⟩, rfl⟩, rfl⟩
      have hF := hφ_quad i z (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le
        (hCore_in_cb1 i z (by linarith) hy)))
      rw [euc5SplitEquiv_morseQuad hk5, hy, norm_zero, zero_pow two_ne_zero, zero_sub] at hF
      have hsq : ‖(eSplit z).1‖ ^ 2 ≤ ε / 4 := by
        have h1 : ‖(eSplit z).1‖ ^ 2 ≤ (sε / 2) ^ 2 := sq_le_sq' (by linarith [norm_nonneg (eSplit z).1]) hx
        nlinarith [hsε_sq]
      linarith [hwA.2]
    have hcl_sub_int : closure ((Subtype.val : B_core → CappedCylinder U) ⁻¹' A) ⊆
        interior ((Subtype.val : B_core → CappedCylinder U) ⁻¹' A') := by
      have hclA : closure ((Subtype.val : B_core → CappedCylinder U) ⁻¹' A) =
          (Subtype.val : B_core → CappedCylinder U) ⁻¹' A :=
        (hA_closed.preimage continuous_subtype_val).closure_eq
      rw [hclA]
      let O_B : Set B_core := ((Subtype.val : B_core → CappedCylinder U) ⁻¹' K_inner)ᶜ
      have hO_open : IsOpen O_B := (hK_inner_cpt.isClosed.preimage continuous_subtype_val).isOpen_compl
      have hsub1 : (Subtype.val : B_core → CappedCylinder U) ⁻¹' A ⊆ O_B := fun x hx hK =>
        Set.disjoint_left.mp hdisj_AK hx hK
      have hsub2 : O_B ⊆ (Subtype.val : B_core → CappedCylinder U) ⁻¹' A' := fun x hx => by
        rcases x.2 with hxA | hxC
        · exact Or.inl hxA
        · rcases Set.mem_iUnion.mp hxC with ⟨i, _, ⟨z, ⟨hxle, hy0⟩, rfl⟩, hEq⟩
          have hgt : sε / 2 < ‖(eSplit z).1‖ := by
            by_contra hle; push Not at hle
            exact hx (Set.mem_iUnion.mpr ⟨i, (φ i).symm z, ⟨z, ⟨hle, hy0⟩, rfl⟩, hEq⟩)
          exact Or.inr (Set.mem_iUnion.mpr ⟨i, (φ i).symm z, ⟨z, ⟨hgt.le, hxle, hy0⟩, rfl⟩, hEq⟩)
      exact hsub1.trans (interior_maximal hsub2 hO_open)
    exact fun j => isIso_relHomologyMap_excision hA_A' hA'_B hcl_sub_int j
  -- Step 7: Split `(A' \ A ⊆ B_core \ A)` into `N` pairwise disjoint clopen open handle cores!
  let OpenCore : Fin N → Set (CappedCylinder U) := fun i =>
    Subtype.val '' ((φ i).symm '' {z : Euc 5 | ‖(eSplit z).1‖ < sε ∧ (eSplit z).2 = 0})
  have hBdiff_eq : B_core \ A = ⋃ i : Fin N, OpenCore i := by
    ext w
    constructor
    · rintro ⟨hwB, hnotA⟩
      rcases hwB with hwA | hwC
      · exact (hnotA hwA).elim
      · rcases Set.mem_iUnion.mp hwC with ⟨i, _, ⟨z, ⟨hxle, hy0⟩, rfl⟩, rfl⟩
        have hz0 : z ∈ Metric.closedBall (0 : Euc 5) r₀ :=
          Metric.closedBall_subset_closedBall hr₁_lt.le (hCore_in_cb1 i z hxle hy0)
        have hxlt : ‖(eSplit z).1‖ < sε := lt_of_le_of_ne hxle fun hEq => hnotA ⟨
          (mem_slabWindow_iff_mem_closedWallWindow S n R _).mpr
            (openWallWindow_subset_closed S.r_sm S.slabCut _ _ (hcb_safe i ⟨z, hz0, rfl⟩).1.1),
          by
            rw [hφ_quad i z (hcb_tgt i hz0), euc5SplitEquiv_morseQuad hk5, hy0, norm_zero,
              zero_pow two_ne_zero, hEq, hsε_sq]; linarith⟩
        exact Set.mem_iUnion.mpr ⟨i, (φ i).symm z, ⟨z, ⟨hxlt, hy0⟩, rfl⟩, rfl⟩
    · intro hw
      rcases Set.mem_iUnion.mp hw with ⟨i, _, ⟨z, ⟨hxlt, hy0⟩, rfl⟩, rfl⟩
      have hz0 : z ∈ Metric.closedBall (0 : Euc 5) r₀ :=
        Metric.closedBall_subset_closedBall hr₁_lt.le (hCore_in_cb1 i z hxlt.le hy0)
      refine ⟨Or.inr (Set.mem_iUnion.mpr ⟨i, (φ i).symm z, ⟨z, ⟨hxlt.le, hy0⟩, rfl⟩, rfl⟩), fun hwA => ?_⟩
      have hF := hφ_quad i z (hcb_tgt i hz0)
      rw [euc5SplitEquiv_morseQuad hk5, hy0, norm_zero, zero_pow two_ne_zero] at hF
      have hsq : ‖(eSplit z).1‖ ^ 2 < ε := by
        rw [← hsε_sq]; exact sq_lt_sq' (by linarith [norm_nonneg (eSplit z).1]) hxlt
      linarith [hwA.2]
  have hOpenCore_disj : Pairwise fun i j : Fin N => Disjoint (OpenCore i) (OpenCore j) := fun i j hij =>
    (hK_cb1_disj hij).mono
      (Set.image_mono (Set.image_mono (by exact fun z hz => hCore_in_cb1 i z hz.1.le hz.2)))
      (Set.image_mono (Set.image_mono (by exact fun z hz => hCore_in_cb1 j z hz.1.le hz.2)))
  have hOpenCore_open : ∀ i : Fin N, IsOpen ((Subtype.val : (B_core \ A : Set (CappedCylinder U)) → CappedCylinder U) ⁻¹' OpenCore i) := by
    intro i
    have hEq : (Subtype.val : (B_core \ A : Set (CappedCylinder U)) → CappedCylinder U) ⁻¹' OpenCore i =
        (Subtype.val : (B_core \ A : Set (CappedCylinder U)) → CappedCylinder U) ⁻¹' (Subtype.val '' (V i)) := by
      ext ⟨w, hw⟩
      simp only [Set.mem_preimage]
      constructor
      · intro hO
        rcases hO with ⟨u, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨(φ i).symm z, hcb_V i ⟨z, Metric.closedBall_subset_closedBall hr₁_lt.le (hCore_in_cb1 i z hz.1.le hz.2), rfl⟩, rfl⟩
      · rintro ⟨u, huV, hEq⟩
        rw [hBdiff_eq] at hw
        rcases Set.mem_iUnion.mp hw with ⟨j, v, ⟨z, hz, rfl⟩, hEqj⟩
        have hji : j = i := by
          by_contra hne
          have hvV : (φ j).symm z ∈ V j :=
            hcb_V j ⟨z, Metric.closedBall_subset_closedBall hr₁_lt.le (hCore_in_cb1 j z hz.1.le hz.2), rfl⟩
          have huv : u = (φ j).symm z := Subtype.ext (hEq.trans hEqj.symm)
          rw [huv] at huV
          exact Set.disjoint_left.mp (hV_disj hne) hvV huV
        subst hji; exact ⟨(φ j).symm z, ⟨z, hz, rfl⟩, hEqj⟩
    rw [hEq]
    exact ((isOpen_cappedInterior U).isOpenEmbedding_subtypeVal.isOpenMap (V i) (hV_props i).1).preimage
      continuous_subtype_val
  -- Identify each summand `((A' \ A) ∩ OpenCore i ⊆ OpenCore i)` with `(collar ⊆ ball(0, 1))`!
  have hpiece_hom : ∀ i : Fin N,
      (∀ j : ℕ, j ≠ k.1 → IsZero (relHomology (Set.inter_subset_right : (A' \ A) ∩ OpenCore i ⊆ OpenCore i) j)) ∧
      Nonempty (relHomology (Set.inter_subset_right : (A' \ A) ∩ OpenCore i ⊆ OpenCore i) k.1 ≅ ZAb) := by
    intro i
    let ballK : Set (Euc k.1) := Metric.ball (0 : Euc k.1) 1
    let colK : Set (Euc k.1) := {x | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ < 1}
    let eCore : ballK ≃ₜ OpenCore i :=
      { toFun := fun u =>
          let z : Euc 5 := eSplit.symm (sε • u.1, 0)
          ⟨((φ i).symm z).1, (φ i).symm z, ⟨z, ⟨by
            rw [eSplit.apply_symm_apply]; dsimp only
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsε_pos]
            have hu1 : ‖u.1‖ < 1 := by
              have h : u.1 ∈ Metric.ball (0 : Euc k.1) 1 := u.2
              rwa [Metric.mem_ball, dist_zero_right] at h
            nlinarith, by rw [eSplit.apply_symm_apply]⟩, rfl⟩, rfl⟩
        invFun := fun w =>
          let wInt : CappedInterior U := ⟨w.1, by rcases w.2 with ⟨u, _, hEq⟩; exact hEq ▸ u.2⟩
          ⟨sε⁻¹ • (eSplit (φ i wInt)).1, by
            rcases w.2 with ⟨u, ⟨z, ⟨hxlt, hy0⟩, rfl⟩, hEq⟩
            have h1 : wInt = (φ i).symm z := Subtype.ext hEq.symm
            have h2 : φ i wInt = z := by
              rw [h1, (φ i).right_inv (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le (hCore_in_cb1 i z hxlt.le hy0)))]
            rw [h2, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsε_pos]
            rw [inv_mul_lt_iff₀ hsε_pos, mul_one]; exact hxlt⟩
        left_inv := fun u => Subtype.ext (by
          let z : Euc 5 := eSplit.symm (sε • u.1, 0)
          have hu1 : ‖u.1‖ < 1 := by
            have h : u.1 ∈ Metric.ball (0 : Euc k.1) 1 := u.2
            rwa [Metric.mem_ball, dist_zero_right] at h
          have hz1 : z ∈ Metric.closedBall (0 : Euc 5) r₁ := hCore_in_cb1 i z
            (by rw [eSplit.apply_symm_apply]; dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsε_pos]; nlinarith)
            (by rw [eSplit.apply_symm_apply])
          change sε⁻¹ • (eSplit (φ i ((φ i).symm z))).1 = u.1
          rw [(φ i).right_inv (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le hz1)),
            eSplit.apply_symm_apply]
          dsimp only; rw [smul_smul, inv_mul_cancel₀ hsε_pos.ne', one_smul])
        right_inv := fun w => Subtype.ext (by
          rcases w.2 with ⟨u, ⟨z, ⟨hxlt, hy0⟩, rfl⟩, hEq⟩
          let wInt : CappedInterior U := ⟨w.1, by rw [← hEq]; exact ((φ i).symm z).2⟩
          have h1 : wInt = (φ i).symm z := Subtype.ext hEq.symm
          have h2 : φ i wInt = z := by
            rw [h1, (φ i).right_inv (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le (hCore_in_cb1 i z hxlt.le hy0)))]
          change ((φ i).symm (eSplit.symm (sε • (sε⁻¹ • (eSplit (φ i wInt)).1), 0))).1 = w.1
          rw [h2, smul_smul, mul_inv_cancel₀ hsε_pos.ne', one_smul, ← hy0, eSplit.symm_apply_apply, hEq])
        continuous_toFun := continuous_induced_rng.mpr (show Continuous (fun u : ballK =>
            ((φ i).symm (eSplit.symm (sε • u.1, 0))).1) from
          continuous_subtype_val.comp ((φ i).continuousOn_symm.comp_continuous
            (eSplit.symm.continuous.comp
              (((continuous_const_smul sε).comp continuous_subtype_val).prodMk continuous_const))
            fun u => by
              have hu1 : ‖u.1‖ < 1 := by
                have h : u.1 ∈ Metric.ball (0 : Euc k.1) 1 := u.2
                rwa [Metric.mem_ball, dist_zero_right] at h
              have hz1 : eSplit.symm (sε • u.1, 0) ∈ Metric.closedBall (0 : Euc 5) r₁ :=
                hCore_in_cb1 i _
                  (by rw [eSplit.apply_symm_apply]; dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsε_pos]; nlinarith)
                  (by rw [eSplit.apply_symm_apply])
              exact hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le hz1)))
        continuous_invFun := by
          let toIntOpen : OpenCore i → CappedInterior U := fun w =>
            ⟨w.1, by rcases w.2 with ⟨u, _, hEq⟩; exact hEq ▸ u.2⟩
          have htoIntOpen_cont : Continuous toIntOpen :=
            continuous_induced_rng.mpr (show Continuous (fun w : OpenCore i => w.1) from continuous_subtype_val)
          refine continuous_induced_rng.mpr (show Continuous (fun w : OpenCore i =>
              sε⁻¹ • (eSplit (φ i (toIntOpen w))).1) from
            (continuous_const_smul sε⁻¹).comp
              (continuous_fst.comp (eSplit.continuous.comp
                ((φ i).continuousOn.comp_continuous htoIntOpen_cont fun w => by
                  rcases w.2 with ⟨u, ⟨z, ⟨hxlt, hy0⟩, rfl⟩, hEq⟩
                  have h1 : toIntOpen w = (φ i).symm z := Subtype.ext hEq.symm
                  rw [h1]
                  exact hcb_src i ⟨z, Metric.closedBall_subset_closedBall hr₁_lt.le (hCore_in_cb1 i z hxlt.le hy0), rfl⟩)))) }
    -- Check `eCore` maps `colK` onto `(A' \ A) ∩ OpenCore i`:
    have heCore_col : ∀ u : ballK, (eCore u).1 ∈ (A' \ A) ∩ OpenCore i ↔ u.1 ∈ colK := fun u => by
      have hu1 : ‖u.1‖ < 1 := by
        have h : u.1 ∈ Metric.ball (0 : Euc k.1) 1 := u.2
        rwa [Metric.mem_ball, dist_zero_right] at h
      let z : Euc 5 := eSplit.symm (sε • u.1, 0)
      have hz_split : eSplit z = (sε • u.1, 0) := eSplit.apply_symm_apply _
      have hz1 : z ∈ Metric.closedBall (0 : Euc 5) r₁ := hCore_in_cb1 i z
        (by rw [hz_split]; dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsε_pos]; nlinarith)
        (by rw [hz_split])
      have hnotA : ((φ i).symm z).1 ∉ A := fun hA => by
        have hF := hφ_quad i z (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le hz1))
        rw [euc5SplitEquiv_morseQuad hk5, hz_split] at hF
        dsimp only at hF
        rw [norm_zero, zero_pow two_ne_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hsε_pos, mul_pow, hsε_sq] at hF
        have hlt1 : ‖u.1‖ ^ 2 < 1 := by nlinarith [norm_nonneg u.1]
        nlinarith [hA.2, hε_pos, hlt1]
      constructor
      · rintro ⟨⟨hA', _⟩, _⟩
        rcases hA' with hA | hAnn
        · exact (hnotA hA).elim
        · rcases Set.mem_iUnion.mp hAnn with ⟨j, _, ⟨z', ⟨hlo', hhi', hy0'⟩, rfl⟩, hEq⟩
          have hji : j = i := by
            by_contra hne
            exact Set.disjoint_left.mp (hK_cb1_disj hne)
              ⟨(φ j).symm z', ⟨z', hCore_in_cb1 j z' hhi' hy0', rfl⟩, rfl⟩
              ⟨(φ i).symm z, ⟨z, hz1, rfl⟩, hEq.symm⟩
          subst hji
          have hzz : z' = z := (φ j).symm.injOn
            (hcb_tgt j (Metric.closedBall_subset_closedBall hr₁_lt.le (hCore_in_cb1 j z' hhi' hy0')))
            (hcb_tgt j (Metric.closedBall_subset_closedBall hr₁_lt.le hz1)) (Subtype.ext hEq)
          rw [hzz, hz_split] at hlo'
          dsimp only at hlo'
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsε_pos] at hlo'
          exact ⟨by nlinarith, hu1⟩
      · intro hucol
        refine ⟨⟨Or.inr (Set.mem_iUnion.mpr ⟨i, (φ i).symm z, ⟨z, ⟨?_, ?_, ?_⟩, rfl⟩, rfl⟩), hnotA⟩, (eCore u).2⟩
        · rw [hz_split]; dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsε_pos]; nlinarith [hucol.1]
        · rw [hz_split]; dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsε_pos]; nlinarith [hucol.2]
        · rw [hz_split]
    -- Transport relative homology along `(ballK ×ˢ D⁰, colK ×ˢ D⁰) ≃ₜ (OpenCore i, (A' \ A) ∩ OpenCore i)`!
    let ballK0 : Set (Euc k.1 × Euc 0) := Metric.ball (0 : Euc k.1) 1 ×ˢ DiffTop.unitDisk 0
    let colK0 : Set (Euc k.1 × Euc 0) := {x : Euc k.1 | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ < 1} ×ˢ DiffTop.unitDisk 0
    have hcol0_sub : colK0 ⊆ ballK0 :=
      Set.prod_mono (by exact fun _ hx => by rw [Metric.mem_ball, dist_zero_right]; exact hx.2) Set.Subset.rfl
    let eProd : ballK0 ≃ₜ ballK :=
      { toFun := fun p => ⟨p.1.1, p.2.1⟩
        invFun := fun u => ⟨(u.1, 0), ⟨u.2, Metric.mem_closedBall_self zero_le_one⟩⟩
        left_inv := fun p => Subtype.ext (Prod.ext rfl (by ext j; exact Fin.elim0 j))
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _ }
    let eCore0 : ballK0 ≃ₜ OpenCore i := eProd.trans eCore
    have heCore0_col : ∀ p : ballK0, p.1 ∈ colK0 ↔ (eCore0 p).1 ∈ (A' \ A) ∩ OpenCore i := fun p => by
      have h1 : p.1 ∈ colK0 ↔ (eProd p).1 ∈ colK :=
        ⟨fun hp => hp.1, fun hp => ⟨hp, p.2.2⟩⟩
      exact h1.trans (heCore_col (eProd p)).symm
    let eRel : ∀ j : ℕ, relHomology hcol0_sub j ≅
        relHomology (Set.inter_subset_right : (A' \ A) ∩ OpenCore i ⊆ OpenCore i) j := fun j =>
      relHomologyIso_of_pairHomeo hcol0_sub Set.inter_subset_right eCore0 heCore0_col j
    have hDiskCol : ∀ j : ℕ, relHomology hcol0_sub j ≅ relHomology (unitSphere_subset_unitDisk k.1) j :=
      relHomology_handleInterior_collar_iso_diskPair k.1 0
    have hDiskSph := relHomology_unitDisk_sphere k.1
    exact ⟨fun j hj => IsZero.of_iso (IsZero.of_iso (hDiskSph.1 j hj) (hDiskCol j)) (eRel j).symm,
      ⟨(eRel k.1).symm.trans ((hDiskCol k.1).trans hDiskSph.2.some)⟩⟩
  -- Combine all `N` pieces via `relHomology_clopen_fin_zero_and_free`!
  have hDiff_zero : ∀ j : ℕ, j ≠ k.1 →
      IsZero (relHomology (Set.sdiff_subset_sdiff_left hA'_B : A' \ A ⊆ B_core \ A) j) := fun j hj =>
    (relHomology_clopen_fin_zero_and_free N
      (Set.sdiff_subset_sdiff_left hA'_B : A' \ A ⊆ B_core \ A) OpenCore
      hOpenCore_open hBdiff_eq.symm hOpenCore_disj j).1 fun i => (hpiece_hom i).1 j hj
  have hDiff_free : Nonempty (relHomology (Set.sdiff_subset_sdiff_left hA'_B : A' \ A ⊆ B_core \ A) k.1 ≅
      AddCommGrpCat.of (Fin N → ℤ)) :=
    (relHomology_clopen_fin_zero_and_free N
      (Set.sdiff_subset_sdiff_left hA'_B : A' \ A ⊆ B_core \ A) OpenCore
      hOpenCore_open hBdiff_eq.symm hOpenCore_disj k.1).2 fun i => (hpiece_hom i).2
  -- Step 8: Chain all isomorphisms `(X_lo, X_hi) ≅ (A, X_hi) ≅ (A, M_mod) ≅ (A, B_core) ≅ (A', B_core) ≅ (A' \ A, B_core \ A)`!
  have hFinal_iso : ∀ j : ℕ, relHomology hsub j ≅
      relHomology (Set.sdiff_subset_sdiff_left hA'_B : A' \ A ⊆ B_core \ A) j := fun j =>
    have h1 : IsIso (relHomologyMap hsub (hA_A'.trans (hA'_B.trans (hB_M.trans hM_Xhi))) hXlo_A Set.Subset.rfl j) :=
      isIso_relHomologyMap_of_isZero_lower hXlo_A (hA_A'.trans (hA'_B.trans (hB_M.trans hM_Xhi))) hZ_Xlo_A j
    have h2 : IsIso (relHomologyMap (hA_A'.trans (hA'_B.trans hB_M))
        (hA_A'.trans (hA'_B.trans (hB_M.trans hM_Xhi))) Set.Subset.rfl hM_Xhi j) :=
      isIso_relHomologyMap_of_isZero_upper (hA_A'.trans (hA'_B.trans hB_M)) hM_Xhi hZ_M_Xhi j
    have h3 : IsIso (relHomologyMap (hA_A'.trans hA'_B) (hA_A'.trans (hA'_B.trans hB_M)) Set.Subset.rfl hB_M j) :=
      isIso_relHomologyMap_of_isZero_upper (hA_A'.trans hA'_B) hB_M hZ_B_M j
    have h4 : IsIso (relHomologyMap (hA_A'.trans hA'_B) hA'_B hA_A' Set.Subset.rfl j) :=
      isIso_relHomologyMap_of_isZero_lower hA_A' hA'_B hZ_A_A' j
    have h5 : IsIso (relHomologyMap (Set.sdiff_subset_sdiff_left hA'_B : A' \ A ⊆ B_core \ A) hA'_B
        Set.sdiff_subset Set.sdiff_subset j) := hExc_iso j
    ((@asIso _ _ _ _ _ h1).trans ((@asIso _ _ _ _ _ h2).symm.trans
      ((@asIso _ _ _ _ _ h3).symm.trans ((@asIso _ _ _ _ _ h4).trans (@asIso _ _ _ _ _ h5).symm))))
  exact ⟨⟨ε, handleMap, hε_pos, by linarith, by linarith,
      hhandle_emb, hhandle_disj, hhandle_win, hhandle_centers⟩,
    fun j hj => IsZero.of_iso (hDiff_zero j hj) (hFinal_iso j),
    ⟨(hFinal_iso k.1).trans hDiff_free.some⟩⟩

omit [SecondCountableTopology P] in
/-- **Multi-Critical-Value Wall-Trapped Handle Band Homology (`wallTrapped_morseWindow_band_homology_concentrated_and_free`)**:
For ANY downward self-trapping slab window `slabWindow S n R` (`Even (n + R)`), ANY index `k : Fin 6`,
and ANY interior height band `[a, b]` (`-1/2 < a ≤ b < 11/2`) whose critical points of `S.F_self` in
`slabWindow S n R` all lie strictly inside `(a, b) ∩ (k - 1/4, k + 1/4)`:
- `∀ j ≠ k.1, IsZero (relHomology (X_a ⊆ X_b) j)`, AND
- `Nonempty (relHomology (X_a ⊆ X_b) k.1 ≅ AddCommGrpCat.of (Fin N → ℤ))`
where `N` is the exact finite number of index-`k` critical points in `slabWindow S n R ∩ [a, b]`! -/
theorem wallTrapped_morseWindow_band_homology_concentrated_and_free
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n R : ℕ} (heven : Even (n + R)) (k : Fin 6) :
    ∀ (M : ℕ) {a b : ℝ}, -(1 / 2 : ℝ) < a → ∀ (hab : a ≤ b), b < 11 / 2 →
      (∀ p : CappedInterior U,
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) p → p.1 ∈ slabWindow S n R →
        a ≤ S.F_self p.1 → S.F_self p.1 ≤ b →
        a < S.F_self p.1 ∧ S.F_self p.1 < b ∧
        S.F_self p.1 ∈ Set.Ioo ((k.1 : ℝ) - 1 / 4) ((k.1 : ℝ) + 1 / 4)) →
      let Crit : Set (CappedInterior U) :=
        {p | IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ p.1 ∈ slabWindow S n R ∧
          a ≤ S.F_self p.1 ∧ S.F_self p.1 ≤ b}
      have hCrit_fin : Crit.Finite :=
        (S.crit_in_sublevel_finite (n + R)).subset fun _ hp => ⟨hp.1, hp.2.1.2⟩
      ((hCrit_fin.toFinset.image (fun p => S.F_self p.1)).card ≤ M) →
      let N : ℕ := hCrit_fin.toFinset.card
      let X_a : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ a}
      let X_b : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ b}
      let hsub : X_a ⊆ X_b := fun _ hw => ⟨hw.1, hw.2.trans hab⟩
      (∀ j : ℕ, j ≠ k.1 → IsZero (relHomology hsub j)) ∧
      Nonempty (relHomology hsub k.1 ≅ AddCommGrpCat.of (Fin N → ℤ)) := by
  classical
  intro M
  induction M with
  | zero =>
    intro a b ha hab hb hcrit_band Crit hCrit_fin hcard N X_a X_b hsub
    have hImg_empty : hCrit_fin.toFinset.image (fun p => S.F_self p.1) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hFin_empty : hCrit_fin.toFinset = ∅ := Finset.image_eq_empty.mp hImg_empty
    have hN0 : N = 0 := by dsimp only [N]; rw [hFin_empty]; rfl
    have hno_crit : ∀ p : CappedInterior U, p.1 ∈ slabWindow S n R → a ≤ S.F_self p.1 → S.F_self p.1 ≤ b →
        ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) p := fun p h1 h2 h3 hc => by
      have hm : p ∈ hCrit_fin.toFinset := hCrit_fin.mem_toFinset.mpr ⟨hc, h1, h2, h3⟩
      rw [hFin_empty] at hm; exact Finset.notMem_empty p hm
    have hZ := (exists_wallTrapped_regular_sublevel_deformationRetract S heven ha hab hb hno_crit).2
    have hfin0_zero : IsZero (AddCommGrpCat.of (Fin N → ℤ)) := by
      rw [IsZero.iff_id_eq_zero]; ext f i; exact absurd (show i.1 < 0 by omega) (Nat.not_lt_zero _)
    exact ⟨fun j _ => hZ j, ⟨(hZ k.1).iso hfin0_zero⟩⟩
  | succ m ih =>
    intro a b ha hab hb hcrit_band Crit hCrit_fin hcard N X_a X_b hsub
    let vals : Finset ℝ := hCrit_fin.toFinset.image (fun p => S.F_self p.1)
    by_cases hle_m : vals.card ≤ m
    · exact ih ha hab hb hcrit_band hle_m
    · have hcard_le : vals.card ≤ m + 1 := hcard
      have hcard_eq : vals.card = m + 1 := by omega
      have hvals_ne : vals.Nonempty := Finset.card_pos.mp (by omega)
      let v_max : ℝ := vals.max' hvals_ne
      have hv_mem : v_max ∈ vals := Finset.max'_mem vals hvals_ne
      obtain ⟨p_max, hp_max_mem, hp_max_val⟩ := Finset.mem_image.mp hv_mem
      have hp_max_crit := hCrit_fin.mem_toFinset.mp hp_max_mem
      have hv_props := hcrit_band p_max hp_max_crit.1 hp_max_crit.2.1 hp_max_crit.2.2.1 hp_max_crit.2.2.2
      rw [hp_max_val] at hv_props
      let rest : Finset ℝ := vals.erase v_max
      by_cases hrest_empty : rest = ∅
      · -- Single critical value `v_max`! Apply `exists_wallTrapped_singleLevel_handle_attachment_and_excision`!
        have hsingle : ∀ p : CappedInterior U,
            IsCriticalPt 5 (S.F_self ∘ Subtype.val) p → p.1 ∈ slabWindow S n R →
            a ≤ S.F_self p.1 → S.F_self p.1 ≤ b → S.F_self p.1 = v_max := fun p hc h1 h2 h3 => by
          have hm : S.F_self p.1 ∈ vals := Finset.mem_image.mpr ⟨p, hCrit_fin.mem_toFinset.mpr ⟨hc, h1, h2, h3⟩, rfl⟩
          by_contra hne
          have hmr : S.F_self p.1 ∈ rest := Finset.mem_erase.mpr ⟨hne, hm⟩
          rw [hrest_empty] at hmr; exact Finset.notMem_empty _ hmr
        have hres := exists_wallTrapped_singleLevel_handle_attachment_and_excision S heven k
          hv_props.2.2 ha hv_props.1 hv_props.2.1 hb hsingle
        exact ⟨hres.2.1, hres.2.2⟩
      · -- `rest` is nonempty: pick `c = (v_prev + v_max) / 2` strictly between `rest.max'` and `v_max`!
        have hrest_ne : rest.Nonempty := Finset.nonempty_iff_ne_empty.mpr hrest_empty
        let v_prev : ℝ := rest.max' hrest_ne
        have hv_prev_mem : v_prev ∈ rest := Finset.max'_mem rest hrest_ne
        have hv_prev_lt : v_prev < v_max := lt_of_le_of_ne
          (Finset.le_max' vals v_prev (Finset.mem_of_mem_erase hv_prev_mem))
          (Finset.ne_of_mem_erase hv_prev_mem)
        obtain ⟨p_prev, hp_prev_mem, hp_prev_val⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hv_prev_mem)
        have hp_prev_crit := hCrit_fin.mem_toFinset.mp hp_prev_mem
        have hv_prev_gt_a : a < v_prev := by
          have := (hcrit_band p_prev hp_prev_crit.1 hp_prev_crit.2.1 hp_prev_crit.2.2.1 hp_prev_crit.2.2.2).1
          linarith
        let c : ℝ := (v_prev + v_max) / 2
        have hac : a < c := by dsimp only [c]; linarith
        have hcv : c < v_max := by dsimp only [c]; linarith
        have hcb : c < b := lt_trans hcv hv_props.2.1
        -- Lower half `[a, c]` has `≤ m` critical values → apply IH!
        have hband_lo : ∀ p : CappedInterior U,
            IsCriticalPt 5 (S.F_self ∘ Subtype.val) p → p.1 ∈ slabWindow S n R →
            a ≤ S.F_self p.1 → S.F_self p.1 ≤ c →
            a < S.F_self p.1 ∧ S.F_self p.1 < c ∧
            S.F_self p.1 ∈ Set.Ioo ((k.1 : ℝ) - 1 / 4) ((k.1 : ℝ) + 1 / 4) := fun p hc h1 h2 h3 => by
          have hp_all := hcrit_band p hc h1 h2 (h3.trans hcb.le)
          have hmem_v : S.F_self p.1 ∈ vals :=
            Finset.mem_image.mpr ⟨p, hCrit_fin.mem_toFinset.mpr ⟨hc, h1, h2, h3.trans hcb.le⟩, rfl⟩
          have hne_max : S.F_self p.1 ≠ v_max := by linarith
          have hle_prev : S.F_self p.1 ≤ v_prev :=
            Finset.le_max' rest _ (Finset.mem_erase.mpr ⟨hne_max, hmem_v⟩)
          exact ⟨hp_all.1, by dsimp only [c]; linarith, hp_all.2.2⟩
        let Crit_lo : Set (CappedInterior U) :=
          {p | IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ p.1 ∈ slabWindow S n R ∧
            a ≤ S.F_self p.1 ∧ S.F_self p.1 ≤ c}
        have hCrit_lo_fin : Crit_lo.Finite :=
          (S.crit_in_sublevel_finite (n + R)).subset fun p hp => ⟨hp.1, hp.2.1.2⟩
        have hvals_lo_sub : hCrit_lo_fin.toFinset.image (fun p => S.F_self p.1) ⊆ rest := by
          intro y hy
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
          have hpc := hCrit_lo_fin.mem_toFinset.mp hp
          exact Finset.mem_erase.mpr ⟨by linarith [hpc.2.2.2],
            Finset.mem_image.mpr ⟨p, hCrit_fin.mem_toFinset.mpr ⟨hpc.1, hpc.2.1, hpc.2.2.1, hpc.2.2.2.trans hcb.le⟩, rfl⟩⟩
        have hvals_lo_card : (hCrit_lo_fin.toFinset.image (fun p => S.F_self p.1)).card ≤ m := by
          have h1 : (hCrit_lo_fin.toFinset.image (fun p => S.F_self p.1)).card ≤ rest.card :=
            Finset.card_le_card hvals_lo_sub
          have h2 : rest.card = m := by rw [Finset.card_erase_of_mem hv_mem, hcard_eq]; omega
          omega
        have hLo := ih ha hac.le (hcb.trans hb) hband_lo hvals_lo_card
        -- Upper half `[c, b]` has the single critical value `v_max` → apply single-level Thm. 3.2!
        have hsingle_hi : ∀ p : CappedInterior U,
            IsCriticalPt 5 (S.F_self ∘ Subtype.val) p → p.1 ∈ slabWindow S n R →
            c ≤ S.F_self p.1 → S.F_self p.1 ≤ b → S.F_self p.1 = v_max := fun p hc h1 h2 h3 => by
          have hmem_v : S.F_self p.1 ∈ vals :=
            Finset.mem_image.mpr ⟨p, hCrit_fin.mem_toFinset.mpr ⟨hc, h1, hac.le.trans h2, h3⟩, rfl⟩
          by_contra hne
          have hle_prev : S.F_self p.1 ≤ v_prev :=
            Finset.le_max' rest _ (Finset.mem_erase.mpr ⟨hne, hmem_v⟩)
          dsimp only [c] at h2; linarith
        let Crit_hi : Set (CappedInterior U) :=
          {p | IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ p.1 ∈ slabWindow S n R ∧
            c ≤ S.F_self p.1 ∧ S.F_self p.1 ≤ b}
        have hCrit_hi_fin : Crit_hi.Finite :=
          (S.crit_in_sublevel_finite (n + R)).subset fun p hp => ⟨hp.1, hp.2.1.2⟩
        have hHi := exists_wallTrapped_singleLevel_handle_attachment_and_excision S heven k
          hv_props.2.2 (ha.trans hac) hcv hv_props.2.1 hb hsingle_hi
        -- Exact cardinality partition `N = N_lo + N_hi`:
        have hDisj_crit : Disjoint hCrit_lo_fin.toFinset hCrit_hi_fin.toFinset :=
          Finset.disjoint_left.mpr fun p h1 h2 => by
            have hp1 := hCrit_lo_fin.mem_toFinset.mp h1
            have hp2 := hCrit_hi_fin.mem_toFinset.mp h2
            have hlt := (hband_lo p hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2).2.1
            linarith [hp2.2.2.1]
        have hUnion_crit : hCrit_lo_fin.toFinset ∪ hCrit_hi_fin.toFinset = hCrit_fin.toFinset := by
          ext p
          simp only [Finset.mem_union, Set.Finite.mem_toFinset]
          constructor
          · rintro (h1 | h2)
            · exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.trans hcb.le⟩
            · exact ⟨h2.1, h2.2.1, hac.le.trans h2.2.2.1, h2.2.2.2⟩
          · intro hp
            by_cases hle : S.F_self p.1 ≤ c
            · exact Or.inl ⟨hp.1, hp.2.1, hp.2.2.1, hle⟩
            · exact Or.inr ⟨hp.1, hp.2.1, le_of_not_ge hle, hp.2.2.2⟩
        have hN_eq : hCrit_lo_fin.toFinset.card + hCrit_hi_fin.toFinset.card = N := by
          dsimp only [N]
          rw [← hUnion_crit, Finset.card_union_of_disjoint hDisj_crit]
        -- Combine `(X_a, X_c)` and `(X_c, X_b)` via the triple exact sequence of `X_a ⊆ X_c ⊆ X_b`!
        let X_c : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ c}
        have hAc : X_a ⊆ X_c := fun _ hw => ⟨hw.1, hw.2.trans hac.le⟩
        have hCb : X_c ⊆ X_b := fun _ hw => ⟨hw.1, hw.2.trans hcb.le⟩
        refine ⟨fun j hj => ?_, ?_⟩
        · have hEx := triple_exact₂ hAc hCb j
          rw [IsZero.iff_id_eq_zero]
          ext x
          have hx0 : relHomologyMap hsub hCb hAc Set.Subset.rfl j x = 0 :=
            eq_zero_of_isZero (hHi.2.1 j hj) _
          obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).mp hEx x hx0
          rw [eq_zero_of_isZero (hLo.1 j hj) y, map_zero] at hy
          exact hy.symm
        · -- Short exact sequence `0 → H_k(X_c, X_a) → H_k(X_b, X_a) → H_k(X_b, X_c) → 0` splits!
          let f : relHomology hAc k.1 ⟶ relHomology hsub k.1 :=
            relHomologyMap hAc hsub Set.Subset.rfl hCb k.1
          let g : relHomology hsub k.1 ⟶ relHomology hCb k.1 :=
            relHomologyMap hsub hCb hAc Set.Subset.rfl k.1
          have hfg : f ≫ g = 0 := by
            dsimp only [f, g]; unfold relHomologyMap
            rw [← HomologicalComplex.homologyMap_comp, tripleShortComplex_zero hAc hCb,
              HomologicalComplex.homologyMap_zero]
          have hf_inj : Function.Injective f := by
            intro x₁ x₂ hEq
            have hsub0 : f (x₁ - x₂) = 0 := by rw [map_sub, hEq, sub_self]
            obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).mp (triple_exact₁ hAc hCb (k.1 + 1) k.1 rfl) (x₁ - x₂) hsub0
            rw [eq_zero_of_isZero (hHi.2.1 (k.1 + 1) (by omega)) y, map_zero] at hy
            exact sub_eq_zero.mp hy.symm
          have hg_surj : Function.Surjective g := by
            have hg_aux : ∀ (j0 : ℕ), j0 = k.1 → Function.Surjective (relHomologyMap hsub hCb hAc Set.Subset.rfl j0) := by
              intro j0 hj0 z
              cases j0 with
              | zero =>
                have hfac : (topSSetPair hsub).homologyπ ZAb 0 ≫ relHomologyMap hsub hCb hAc Set.Subset.rfl 0 =
                    (topSSetPair hCb).homologyπ ZAb 0 := by
                  have hch := chainComplexπ_comp_relChainComplexMap hsub hCb hAc Set.Subset.rfl
                  have hid : topSubIncl (Set.Subset.rfl : X_b ⊆ X_b) = 𝟙 (TopCat.of X_b) := by ext x <;> rfl
                  rw [hid, TopCat.toSSet.map_id] at hch
                  have h1 : SSet.chainComplexMap (𝟙 (TopCat.toSSet.obj (TopCat.of X_b))) ZAb =
                      𝟙 ((topSSetPair hCb).right.chainComplex ZAb) :=
                    ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj ZAb).map_id _
                  rw [h1] at hch
                  have hhom := congrArg (fun φ => HomologicalComplex.homologyMap φ 0) (hch.trans (Category.id_comp _))
                  rw [HomologicalComplex.homologyMap_comp] at hhom
                  exact hhom
                have hEpiG : Epi (relHomologyMap hsub hCb hAc Set.Subset.rfl 0) :=
                  @epi_of_epi_fac _ _ _ _ _ _ _ _ (inferInstance : Epi ((topSSetPair hCb).homologyπ ZAb 0)) hfac
                exact (AddCommGrpCat.epi_iff_surjective _).mp hEpiG z
              | succ k' =>
                have hδ0 : tripleδ hAc hCb (k' + 1) k' rfl z = 0 :=
                  eq_zero_of_isZero (hLo.1 k' (by omega)) _
                exact (ShortComplex.ab_exact_iff _).mp (triple_exact₃ hAc hCb (k' + 1) k' rfl) z hδ0
            exact hg_aux k.1 rfl
          have hSE : (ShortComplex.mk f g hfg).ShortExact :=
            { mono_f := (AddCommGrpCat.mono_iff_injective f).mpr hf_inj
              epi_g := (AddCommGrpCat.epi_iff_surjective g).mpr hg_surj
              exact := triple_exact₂ hAc hCb k.1 }
          have eSplit := (shortExact_split_free_fin hfg hSE.mono_f hSE.epi_g hSE.exact
            hLo.2.some hHi.2.2.some).some
          let eCast : AddCommGrpCat.of (Fin (hCrit_lo_fin.toFinset.card + hCrit_hi_fin.toFinset.card) → ℤ) ≅
              AddCommGrpCat.of (Fin N → ℤ) :=
            eqToIso (by rw [hN_eq])
          exact ⟨eSplit.trans eCast⟩

omit [SecondCountableTopology P] in
/-- **Exact Handle-Count Equality on `slabWindow S n R`**:
For every `S`, `k : Fin 6`, `n R : ℕ`, the finite number of index-`k` critical points of `S.F_self`
in `slabWindow S n R` equals `∑ m ∈ Finset.Icc (n - R) (n + R), S.slabCount k m`! -/
lemma card_slabWindow_crit_eq_sum_slabCount
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (k : Fin 6) (n R : ℕ) :
    let Crit : Set (CappedInterior U) :=
      {p | IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ S.critIdx p = k ∧ p.1 ∈ slabWindow S n R}
    have hFin : Crit.Finite :=
      (S.crit_in_sublevel_finite (n + R)).subset fun _ hp => ⟨hp.1, hp.2.2.2⟩
    hFin.toFinset.card = ∑ m ∈ Finset.Icc (n - R) (n + R), S.slabCount k m := by
  classical
  intro Crit hFin
  have hPart : hFin.toFinset = (Finset.Icc (n - R) (n + R)).biUnion fun m => (S.slabCritSet_finite k m).toFinset := by
    ext p
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hc, hidx, hlo, hhi⟩
      -- Find the unique slab `m` containing `S.r_sm p.1`:
      have hEx : ∃ m ≤ n + R, p ∈ S.slabCritSet k m := by
        -- Let `m` be the smallest index with `S.r_sm p.1 ≤ S.slabCut m`:
        have hex0 : ∃ m : ℕ, S.r_sm p.1 ≤ S.slabCut m := ⟨n + R, hhi⟩
        let m := Nat.find hex0
        have hm_le : S.r_sm p.1 ≤ S.slabCut m := Nat.find_spec hex0
        have hm_le_hi : m ≤ n + R := Nat.find_min' hex0 hhi
        refine ⟨m, hm_le_hi, ?_⟩
        cases hm : m with
        | zero => exact ⟨hc, hidx, by rwa [hm] at hm_le⟩
        | succ m' =>
          have hgt : S.slabCut m' < S.r_sm p.1 := by
            have hmin := Nat.find_min hex0 (show m' < m by omega)
            exact lt_of_not_ge hmin
          exact ⟨hc, hidx, hgt, by rwa [hm] at hm_le⟩
      rcases hEx with ⟨m, hm_hi, hpm⟩
      refine ⟨m, ⟨?_, hm_hi⟩, hpm⟩
      rcases hlo with hle | hge
      · omega
      · by_contra hlt; push Not at hlt
        have hm_le_cut : m ≤ n - R - 1 := by omega
        have hpm_le : S.r_sm p.1 ≤ S.slabCut m := by
          cases m with
          | zero => exact hpm.2.2
          | succ m' => exact hpm.2.2.2
        have hle_wall : S.r_sm p.1 ≤ S.slabCut (n - R - 1) :=
          hpm_le.trans (S.slabCut_strictMono.monotone hm_le_cut)
        have hEq : S.r_sm p.1 = S.slabCut (n - R - 1) := le_antisymm hle_wall hge
        have hno := S.crit_no_wall p hc (n - R - 1)
        rw [hEq, sub_self, abs_zero] at hno
        linarith [(S.δ_wall_bounds (n - R - 1)).1]
    · rintro ⟨m, ⟨hm_lo, hm_hi⟩, hpm⟩
      cases m with
      | zero =>
        refine ⟨hpm.1, hpm.2.1, ?_, hpm.2.2.trans (S.slabCut_strictMono.monotone hm_hi)⟩
        exact Or.inl (by omega)
      | succ m' =>
        refine ⟨hpm.1, hpm.2.1, ?_, hpm.2.2.2.trans (S.slabCut_strictMono.monotone hm_hi)⟩
        by_cases hle : n ≤ R
        · exact Or.inl hle
        · right
          exact (S.slabCut_strictMono.monotone (by omega : n - R - 1 ≤ m')).trans hpm.2.2.1.le
  have hDisj : Set.PairwiseDisjoint (Finset.Icc (n - R) (n + R) : Set ℕ)
      fun m => (S.slabCritSet_finite k m).toFinset := by
    intro m₁ _ m₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Set.Finite.mem_toFinset] at hp1 hp2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : S.r_sm p.1 ≤ S.slabCut m₁ := by cases m₁ with | zero => exact hp1.2.2 | succ _ => exact hp1.2.2.2
      obtain ⟨m₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₂ ≠ 0)
      have h2 : S.slabCut m₂' < S.r_sm p.1 := hp2.2.2.1
      have h3 : S.slabCut m₁ ≤ S.slabCut m₂' := S.slabCut_strictMono.monotone (by omega)
      linarith
    · have h2 : S.r_sm p.1 ≤ S.slabCut m₂ := by cases m₂ with | zero => exact hp2.2.2 | succ _ => exact hp2.2.2.2
      obtain ⟨m₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₁ ≠ 0)
      have h1 : S.slabCut m₁' < S.r_sm p.1 := hp1.2.2.1
      have h3 : S.slabCut m₂ ≤ S.slabCut m₁' := S.slabCut_strictMono.monotone (by omega)
      linarith
  rw [hPart, Finset.card_biUnion hDisj]
  rfl

omit [SecondCountableTopology P] in
/-- **UNCONDITIONAL HANDLE EXCISION ON `morseWindowFiltration S n R` FOR INTERIOR INDICES `k ∈ {1, 2, 3, 4}`**:
For EVERY `WallTrappedSelfIndexedStructure S`, EVERY downward self-trapping window `Even (n + R)`,
and EVERY interior handle index `k : Fin 6` (`1 ≤ k.1 ∧ k.1 ≤ 4`):
1. `∀ j ≠ k.1, IsZero (relHomology ((morseWindowFiltration S n R).mono ⟨k.1, _⟩ ⟨k.1 + 1, _⟩ _) j)`, AND
2. `Nonempty ((morseWindowFiltration S n R).handleGroup k ≅ AddCommGrpCat.of (Fin (∑ m ∈ Finset.Icc (n - R) (n + R), S.slabCount k m) → ℤ))`! -/
theorem morseWindowFiltration_interior_handle_homology_concentrated_and_free
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n R : ℕ} (heven : Even (n + R)) (k : Fin 6) (hk_lo : 1 ≤ k.1) (hk_hi : k.1 ≤ 4) :
    (∀ j : ℕ, j ≠ k.1 →
      IsZero (relHomology ((morseWindowFiltration S n R).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (by simp [Fin.le_iff_val_le_val])) j)) ∧
    Nonempty ((morseWindowFiltration S n R).handleGroup k ≅
      AddCommGrpCat.of (Fin (∑ m ∈ Finset.Icc (n - R) (n + R), S.slabCount k m) → ℤ)) := by
  classical
  let a : ℝ := (k.1 : ℝ) - 1 / 2
  let b : ℝ := (k.1 : ℝ) + 1 / 2
  have ha : -(1 / 2 : ℝ) < a := by
    have hk1 : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast hk_lo
    dsimp only [a]; linarith
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hb : b < 11 / 2 := by
    have hk4 : (k.1 : ℝ) ≤ 4 := by exact_mod_cast hk_hi
    dsimp only [b]; linarith
  have hcrit_band : ∀ p : CappedInterior U,
      IsCriticalPt 5 (S.F_self ∘ Subtype.val) p → p.1 ∈ slabWindow S n R →
      a ≤ S.F_self p.1 → S.F_self p.1 ≤ b →
      a < S.F_self p.1 ∧ S.F_self p.1 < b ∧
      S.F_self p.1 ∈ Set.Ioo ((k.1 : ℝ) - 1 / 4) ((k.1 : ℝ) + 1 / 4) := fun p hc _ hlo hhi => by
    have hself := S.self_indexed p hc
    have hidx_eq : (S.critIdx p).1 = k.1 := by
      have h1 : ((S.critIdx p).1 : ℝ) - 1 / 4 < (k.1 : ℝ) + 1 / 2 := lt_of_lt_of_le hself.1 hhi
      have h2 : (k.1 : ℝ) - 1 / 2 < ((S.critIdx p).1 : ℝ) + 1 / 4 := lt_of_le_of_lt hlo hself.2
      have hlt1 : (S.critIdx p).1 < k.1 + 1 := by exact_mod_cast (by linarith : ((S.critIdx p).1 : ℝ) < (k.1 : ℝ) + 1)
      have hlt2 : k.1 < (S.critIdx p).1 + 1 := by exact_mod_cast (by linarith : (k.1 : ℝ) < ((S.critIdx p).1 : ℝ) + 1)
      omega
    rw [hidx_eq] at hself
    exact ⟨by dsimp only [a]; linarith [hself.1], by dsimp only [b]; linarith [hself.2], hself⟩
  let Crit : Set (CappedInterior U) :=
    {p | IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ p.1 ∈ slabWindow S n R ∧
      a ≤ S.F_self p.1 ∧ S.F_self p.1 ≤ b}
  have hCrit_fin : Crit.Finite :=
    (S.crit_in_sublevel_finite (n + R)).subset fun p hp => ⟨hp.1, hp.2.1.2⟩
  have hres := wallTrapped_morseWindow_band_homology_concentrated_and_free S heven k
    (hCrit_fin.toFinset.image (fun p => S.F_self p.1)).card ha hab hb hcrit_band le_rfl
  -- Identify `stage k` with `X_a` and `stage (k + 1)` with `X_b`!
  have hst_a : (morseWindowFiltration S n R).stage ⟨k.1, by omega⟩ =
      {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ a} := by
    simp only [morseWindowFiltration, show k.1 ≠ 0 by omega, show k.1 ≠ 6 by omega, ↓reduceIte, a]
  have hst_b : (morseWindowFiltration S n R).stage ⟨k.1 + 1, by omega⟩ =
      {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ b} := by
    have hval : ((k.1 + 1 : ℕ) : ℝ) - 1 / 2 = b := by push_cast; dsimp only [b]; ring
    simp only [morseWindowFiltration, show k.1 + 1 ≠ 0 by omega, show k.1 + 1 ≠ 6 by omega, ↓reduceIte, hval]
  -- Identify `Crit` with `{p | IsCriticalPt ∧ critIdx p = k ∧ p.1 ∈ slabWindow S n R}`!
  have hCrit_eq : Crit = {p : CappedInterior U | IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧
      S.critIdx p = k ∧ p.1 ∈ slabWindow S n R} := by
    ext p; constructor
    · rintro ⟨hc, hwin, hlo, hhi⟩
      have hself := S.self_indexed p hc
      have hidx_eq : (S.critIdx p).1 = k.1 := by
        have h1 : ((S.critIdx p).1 : ℝ) - 1 / 4 < (k.1 : ℝ) + 1 / 2 := lt_of_lt_of_le hself.1 hhi
        have h2 : (k.1 : ℝ) - 1 / 2 < ((S.critIdx p).1 : ℝ) + 1 / 4 := lt_of_le_of_lt hlo hself.2
        have hlt1 : (S.critIdx p).1 < k.1 + 1 := by exact_mod_cast (by linarith : ((S.critIdx p).1 : ℝ) < (k.1 : ℝ) + 1)
        have hlt2 : k.1 < (S.critIdx p).1 + 1 := by exact_mod_cast (by linarith : (k.1 : ℝ) < ((S.critIdx p).1 : ℝ) + 1)
        omega
      exact ⟨hc, Fin.ext hidx_eq, hwin⟩
    · rintro ⟨hc, hidx, hwin⟩
      have hself := S.self_indexed p hc
      rw [hidx] at hself
      exact ⟨hc, hwin, by dsimp only [a]; linarith [hself.1], by dsimp only [b]; linarith [hself.2]⟩
  have hCard_eq : hCrit_fin.toFinset.card = ∑ m ∈ Finset.Icc (n - R) (n + R), S.slabCount k m := by
    let Crit' : Set (CappedInterior U) :=
      {p | IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ S.critIdx p = k ∧ p.1 ∈ slabWindow S n R}
    have hFin' : Crit'.Finite :=
      (S.crit_in_sublevel_finite (n + R)).subset fun _ hp => ⟨hp.1, hp.2.2.2⟩
    have h2 : hCrit_fin.toFinset = hFin'.toFinset := by
      ext p
      rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, hCrit_eq]
    rw [h2]
    exact card_slabWindow_crit_eq_sum_slabCount S k n R
  have hsub_eq : ∀ j : ℕ,
      relHomology ((morseWindowFiltration S n R).mono ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (by simp [Fin.le_iff_val_le_val])) j ≅
      relHomology (show {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ a} ⊆
        {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ b} from
        fun _ (hw : _ ∈ {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ a}) =>
        ⟨hw.1, hw.2.trans hab⟩) j := fun j => by
    have haux : ∀ {A₁ B₁ A₂ B₂ : Set (CappedCylinder U)} (hA : A₁ = A₂) (hB : B₁ = B₂)
        (h₁ : A₁ ⊆ B₁) (h₂ : A₂ ⊆ B₂), relHomology h₁ j ≅ relHomology h₂ j := by
      intro A₁ B₁ A₂ B₂ hA hB h₁ h₂
      subst hA; subst hB; exact Iso.refl _
    exact haux hst_a hst_b _ _
  exact ⟨fun j hj => IsZero.of_iso (hres.1 j hj) (hsub_eq j),
    ⟨(hsub_eq k.1).trans (hres.2.some.trans (eqToIso (by rw [hCard_eq])))⟩⟩

end WallTrappedMilnorHandleExcision

end Poincare4DModern.Outer
