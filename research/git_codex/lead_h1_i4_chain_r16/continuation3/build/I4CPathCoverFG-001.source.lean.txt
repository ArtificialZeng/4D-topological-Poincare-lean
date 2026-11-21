import I4CBridge
import I4CTriple
import Poincare4D.HurewiczOneCompat
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeEmpty
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Subpath

/-!
# Finite generation of `π₁` and `H₁(-; ℤ)` for compact locally path-connected SLSC spaces (`I4CPathCoverFG`)

Generalizes the finite path-cover generator argument (`I5XCompactCover`/`I5XCoverGenerators`)
from locally simply connected spaces to semilocally simply connected spaces (`PathsHomotopicIn A V`),
pushes `π₁` finite generation to `Module.Finite ℤ (H₁)` via `hurewiczOne_surjective`, and assembles
across finitely many clopen components via clopen excision (`I4CBridge`) and `I4CTriple`.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped unitInterval ContinuousMap
namespace Poincare4D.H1.Handle.I4C
open DifferentialGeometry.Topology Poincare4D.CircleHomologyWinding.HurewiczCompat

/-- Every two paths in `A` with the same endpoints whose ranges lie in `V` are homotopic in `A`. -/
def PathsHomotopicIn (A : Type) [TopologicalSpace A] (V : Set A) : Prop :=
  ∀ {x y : A} (p q : Path x y), range p ⊆ V → range q ⊆ V → p.Homotopic q

/-- Finite open path-connected cover whose pairwise overlaps sit inside null-homotopic neighborhoods. -/
structure FiniteNullCover (A : Type) [TopologicalSpace A] where
  count : ℕ
  sets : Fin count → Set A
  open_sets : ∀ i, IsOpen (sets i)
  path_sets : ∀ i, IsPathConnected (sets i)
  covers : ∀ x, ∃ i, x ∈ sets i
  overlap : ∀ i j, (sets i ∩ sets j).Nonempty →
    ∃ V : Set A, PathsHomotopicIn A V ∧ sets i ∪ sets j ⊆ V

theorem nonempty_finiteNullCover_of_compact {A : Type} [TopologicalSpace A]
    [RegularSpace A] [CompactSpace A] [LocallyPathConnectedSpace A]
    (hSLSC : ∀ x : A, ∃ U : Set A, IsOpen U ∧ x ∈ U ∧ PathsHomotopicIn A U) :
    Nonempty (FiniteNullCover A) := by
  classical
  choose U hU hxU hnull using hSLSC
  have hs (x : A) : ∃ V : Set A, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U x := by
    obtain ⟨V, hV, hx, hu⟩ := (isCompact_singleton (x := x)).exists_isOpen_closure_subset
      (by rw [nhdsSet_singleton]; exact (hU x).mem_nhds (hxU x))
    exact ⟨V, hV, singleton_subset_iff.mp hx, hu⟩
  choose V hV hxV hclV using hs
  obtain ⟨c, hc⟩ := isCompact_univ.elim_finite_subcover V hV
    (fun x _ => mem_iUnion.mpr ⟨x, hxV x⟩)
  have hc₁ (x : A) : ∃ i : c, x ∈ V i.val := by
    have hx := hc (mem_univ x); simp only [mem_iUnion] at hx
    obtain ⟨i, hi, hxi⟩ := hx; exact ⟨⟨i, hi⟩, hxi⟩
  let test (x : A) (i : c) : Set A := if x ∈ U i.val then U i.val else (closure (V i.val))ᶜ
  have hopen (x : A) (i : c) : IsOpen (test x i) := by
    dsimp [test]
    split_ifs
    · exact hU i.val
    · exact isClosed_closure.isOpen_compl
  have hself (x : A) (i : c) : x ∈ test x i := by
    dsimp [test]
    split_ifs with h
    · exact h
    · exact fun hv => h (hclV i.val hv)
  have hw (x : A) : ∃ W : Set A, IsOpen W ∧ IsPathConnected W ∧ x ∈ W ∧
      (∃ i : c, W ⊆ V i.val) ∧ ∀ i : c, W ⊆ test x i := by
    obtain ⟨i, hi⟩ := hc₁ x
    let O := V i.val ∩ ⋂ k : c, test x k
    have hO : IsOpen O := (hV _).inter (isOpen_iInter_of_finite (hopen x))
    have hx : x ∈ O := ⟨hi, mem_iInter.mpr (hself x)⟩
    let W := pathComponentIn O x
    have hsub : W ⊆ O := pathComponentIn_subset
    exact ⟨W, hO.pathComponentIn x, isPathConnected_pathComponentIn hx,
      mem_pathComponentIn_self hx, ⟨i, hsub.trans inter_subset_left⟩,
      fun k => hsub.trans (inter_subset_right.trans (iInter_subset _ k))⟩
  choose W hW hpW hxW hWV hWT using hw
  obtain ⟨d, hd⟩ := isCompact_univ.elim_finite_subcover W hW
    (fun x _ => mem_iUnion.mpr ⟨x, hxW x⟩)
  let e : Fin (Fintype.card d) ≃ d := (Fintype.equivFin d).symm
  let sets : Fin (Fintype.card d) → Set A := fun i => W (e i).val
  refine ⟨⟨Fintype.card d, sets, fun i => hW _, fun i => hpW _, ?_, ?_⟩⟩
  · intro x
    have hx := hd (mem_univ x); simp only [mem_iUnion] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    exact ⟨e.symm ⟨i, hi⟩, by simpa [sets] using hxi⟩
  · intro i j ⟨z, hi, hj⟩
    let a := (e i).val; let b := (e j).val
    obtain ⟨k, hak⟩ := hWV a
    have hbU : b ∈ U k.val := by
      by_contra hn
      have hz := hWT b k hj; simp only [test, ite_eq_right hn] at hz
      exact hz (subset_closure (hak hi))
    refine ⟨U k.val, hnull k.val, union_subset (hak.trans (subset_closure.trans (hclV k.val))) ?_⟩
    simpa only [test, ite_eq_left hbU] using hWT b k

section Pi1Generators
variable {A : Type} [TopologicalSpace A]
local notation "Q" => Path.Homotopic.Quotient
local notation "qmk" => Path.Homotopic.Quotient.mk

private lemma inverse_concat {a b c : A} (p : Q a b) (q : Q b c) :
    (p.trans q).symm = q.symm.trans p.symm := by
  induction p using Quotient.ind; rename_i p
  induction q using Quotient.ind; rename_i q
  exact congrArg Path.Homotopic.Quotient.mk (Path.trans_symm p q)

private lemma inverse_cancel {a b c : A} (p : Q a b) (q : Q b c) :
    p.symm.trans (p.trans q) = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

private def basedThrough {x a b : A} (p : Q x a) (δ : Q a b) (q : Q x b) :
    FundamentalGroup A x := .fromPath (p.trans (δ.trans q.symm))

private lemma basedThrough_concat {x a b c : A}
    (p : Q x a) (q : Q x b) (r : Q x c) (δ : Q a b) (η : Q b c) :
    basedThrough p (δ.trans η) r = basedThrough q η r * basedThrough p δ q := by
  apply congrArg FundamentalGroup.fromPath
  change p.trans ((δ.trans η).trans r.symm) =
    (p.trans (δ.trans q.symm)).trans (q.trans (η.trans r.symm))
  simp only [Path.Homotopic.Quotient.trans_assoc]; rw [inverse_cancel q (η.trans r.symm)]

theorem fundamentalGroup_fg_of_finiteNullCover [PathConnectedSpace A]
    (D : FiniteNullCover A) (x : A) :
    ∃ g : Finset (FundamentalGroup A x),
      Subgroup.closure (g : Set (FundamentalGroup A x)) = ⊤ := by
  classical
  let center (i : Fin D.count) : A := (D.path_sets i).nonempty.choose
  have hcenter (i : Fin D.count) : center i ∈ D.sets i := (D.path_sets i).nonempty.choose_spec
  have hconn (i : Fin D.count) (y : D.sets i) :
      ∃ p : Path (center i) y.val, range p ⊆ D.sets i := by
    obtain ⟨p, hp⟩ := (D.path_sets i).joinedIn (center i) (hcenter i) y.val y.property
    exact ⟨p, range_subset_iff.mpr hp⟩
  choose walk hwalk using hconn
  let stem (i : Fin D.count) : Q x (center i) := qmk (PathConnectedSpace.somePath x (center i))
  let patch (y : A) : Fin D.count := (D.covers y).choose
  have hpatch (y : A) : y ∈ D.sets (patch y) := (D.covers y).choose_spec
  let visit (y : A) : Q x y := (stem (patch y)).trans (qmk (walk (patch y) ⟨y, hpatch y⟩))
  let cross (i j : Fin D.count) (y : (D.sets i ∩ D.sets j : Set A)) : Path (center i) (center j) :=
    (walk i ⟨y.val, y.property.1⟩).trans (walk j ⟨y.val, y.property.2⟩).symm
  have hcross (i j : Fin D.count) (y : (D.sets i ∩ D.sets j : Set A)) :
      range (cross i j y) ⊆ D.sets i ∪ D.sets j := by
    change range ((walk i ⟨y.val, y.property.1⟩).trans (walk j ⟨y.val, y.property.2⟩).symm) ⊆ _
    rw [Path.trans_range, Path.symm_range]; exact union_subset_union (hwalk _ _) (hwalk _ _)
  let edge (i j : Fin D.count) : FundamentalGroup A x :=
    if h : (D.sets i ∩ D.sets j).Nonempty then
      basedThrough (stem i) (qmk (cross i j ⟨h.choose, h.choose_spec⟩)) (stem j)
    else 1
  let baseLoop : FundamentalGroup A x := .fromPath (visit x)
  let generators : Finset (FundamentalGroup A x) :=
    insert baseLoop (Finset.univ.image (fun ij : Fin D.count × Fin D.count => edge ij.1 ij.2))
  let K := Subgroup.closure (generators : Set (FundamentalGroup A x))
  have hbase : baseLoop ∈ K := Subgroup.subset_closure (Finset.mem_insert_self _ _)
  have hedge (i j : Fin D.count) (y : (D.sets i ∩ D.sets j : Set A)) :
      basedThrough (stem i) (qmk (cross i j y)) (stem j) ∈ K := by
    have ho : (D.sets i ∩ D.sets j).Nonempty := ⟨y.val, y.property⟩
    obtain ⟨V, hV, hsub⟩ := D.overlap i j ho
    have hp := hV (cross i j y) (cross i j ⟨ho.choose, ho.choose_spec⟩)
      ((hcross i j y).trans hsub) ((hcross i j _).trans hsub)
    rw [Path.Homotopic.Quotient.eq.mpr hp]
    have he : edge i j = basedThrough (stem i)
        (qmk (cross i j ⟨ho.choose, ho.choose_spec⟩)) (stem j) := by simp [edge, ho]
    rw [← he]
    exact Subgroup.subset_closure
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
  have hsegment {y z : A} (δ : Path y z) (k : Fin D.count)
      (hy : y ∈ D.sets k) (hz : z ∈ D.sets k) (hδ : range δ ⊆ D.sets k) :
      basedThrough (visit y) (qmk δ) (visit z) ∈ K := by
    let a := walk k ⟨y, hy⟩; let b := walk k ⟨z, hz⟩
    obtain ⟨V, hV, hsub⟩ := D.overlap k k ⟨y, hy, hy⟩
    have hKV : D.sets k ⊆ V := subset_union_left.trans hsub
    have hc : range (a.symm.trans b) ⊆ D.sets k := by
      rw [Path.trans_range, Path.symm_range]; exact union_subset (hwalk _ _) (hwalk _ _)
    have hp := hV δ (a.symm.trans b) (hδ.trans hKV) (hc.trans hKV)
    rw [Path.Homotopic.Quotient.eq.mpr hp, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, basedThrough_concat (visit y) (stem k) (visit z)]
    apply K.mul_mem
    · have hh := hedge k (patch z) ⟨z, hz, hpatch z⟩
      change basedThrough (stem k) (qmk (b.trans (walk (patch z) ⟨z, hpatch z⟩).symm))
        (stem (patch z)) ∈ K at hh
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hh
      simpa only [basedThrough, visit, inverse_concat, Path.Homotopic.Quotient.trans_assoc] using hh
    · have hh := hedge (patch y) k ⟨y, hpatch y, hy⟩
      change basedThrough (stem (patch y)) (qmk ((walk (patch y) ⟨y, hpatch y⟩).trans a.symm))
        (stem k) ∈ K at hh
      simpa only [basedThrough, visit, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc] using hh
  refine ⟨generators, eq_top_iff.mpr ?_⟩
  intro g _
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep g.toPath
  have hcov : (univ : Set I) ⊆ ⋃ i, γ ⁻¹' D.sets i :=
    fun t _ => mem_iUnion.mpr ⟨patch (γ t), hpatch (γ t)⟩
  obtain ⟨t, ht0, htMono, ⟨n, hn⟩, htSub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i => (D.open_sets i).preimage γ.continuous) hcov
  have hprefix (j : ℕ) : basedThrough (visit (γ 0)) (qmk (γ.subpath 0 (t j))) (visit (γ (t j))) ∈ K := by
    induction j with
    | zero =>
      have hstart (s : I) (hs : s = 0) :
          basedThrough (visit (γ 0)) (qmk (γ.subpath 0 s)) (visit (γ s)) ∈ K := by
        subst s; rw [Path.subpath_self]
        change FundamentalGroup.fromPath ((visit (γ 0)).trans
          ((Path.Homotopic.Quotient.refl _).trans (visit (γ 0)).symm)) ∈ K
        rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm]; exact K.one_mem
      exact hstart (t 0) ht0
    | succ j ih =>
      obtain ⟨k, hk⟩ := htSub j
      have hle : t j ≤ t (j + 1) := htMono (Nat.le_succ j)
      have hs := hsegment (γ.subpath (t j) (t (j + 1))) k (hk ⟨le_rfl, hle⟩) (hk ⟨hle, le_rfl⟩) (by
        rw [Path.range_subpath_of_le γ _ _ hle]; rintro _ ⟨u, hu, rfl⟩; exact hk hu)
      rw [← Path.Homotopic.mk_subpath_trans_mk_subpath γ 0 (t j) (t (j + 1)),
        basedThrough_concat (visit (γ 0)) (visit (γ (t j))) (visit (γ (t (j + 1))))]
      exact K.mul_mem hs ih
  have hcast (y z : A) (hy : y = x) (hz : z = x) (p : Q y z) :
      basedThrough (visit y) p (visit z) =
        basedThrough (visit x) (p.cast hy.symm hz.symm) (visit x) := by subst y; subst z; simp
  have hloop : basedThrough (visit x) (qmk γ) (visit x) ∈ K := by
    have hfin (s : I) (hs : s = 1)
        (hp : basedThrough (visit (γ 0)) (qmk (γ.subpath 0 s)) (visit (γ s)) ∈ K) :
        basedThrough (visit (γ 0)) (qmk (γ.subpath 0 1)) (visit (γ 1)) ∈ K := by subst s; exact hp
    have hp := hfin (t n) (hn n le_rfl) (hprefix n)
    rw [hcast _ _ γ.source γ.target, Path.subpath_zero_one,
      Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.cast_cast] at hp
    exact hp
  have hout := K.mul_mem (K.mul_mem hbase hloop) (K.inv_mem hbase)
  have hprod : (baseLoop * basedThrough (visit x) (qmk γ) (visit x)) * baseLoop⁻¹ = g := by
    apply congrArg FundamentalGroup.fromPath
    change (visit x).symm.trans (((visit x).trans ((qmk γ).trans (visit x).symm)).trans (visit x)) = g.toPath
    rw [← hγ, Path.Homotopic.Quotient.trans_assoc, inverse_cancel (visit x)]; simp
  rwa [hprod] at hout

end Pi1Generators

/-- Degree-1 Hurewicz turns finite generation of `π₁(A, x)` into `Module.Finite ℤ (H₁(A; ℤ))`. -/
theorem module_finite_h1_of_pi1_fg {A : Type} [TopologicalSpace A] [PathConnectedSpace A]
    (x : A) (hfg : ∃ g : Finset (FundamentalGroup A x), Subgroup.closure (g : Set (FundamentalGroup A x)) = ⊤) :
    Module.Finite ℤ (integralSingularHomology 1 A) := by
  classical
  obtain ⟨g, hg⟩ := hfg
  rw [Module.finite_def]
  refine ⟨g.image (fun α => (hurewiczOne x α).toAdd), ?_⟩
  apply top_unique
  intro z _
  obtain ⟨α, hα⟩ := hurewiczOne_surjective x (Multiplicative.ofAdd z)
  have hz : z = (hurewiczOne x α).toAdd := by
    simpa using congrArg Multiplicative.toAdd hα.symm
  rw [hz]
  have hmem : α ∈ Subgroup.closure (g : Set (FundamentalGroup A x)) := by rw [hg]; trivial
  refine Subgroup.closure_induction
    (p := fun β _ => (hurewiczOne x β).toAdd ∈ Submodule.span ℤ ((g.image (fun γ => (hurewiczOne x γ).toAdd)) : Set _))
    (fun β hβ => Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hβ)))
    (by rw [map_one]; exact Submodule.zero_mem _)
    (fun β₁ β₂ _ _ h1 h2 => by rw [map_mul, toAdd_mul]; exact Submodule.add_mem _ h1 h2)
    (fun β _ h1 => by rw [map_inv, toAdd_inv]; exact Submodule.neg_mem _ h1) hmem

/-- Clopen splitting of `Module.Finite ℤ` on `H₁`: `H₁(C)` and `H₁(Cᶜ)` FG implies `H₁(A)` FG. -/
theorem module_finite_h1_of_clopen_split {A : Type} [TopologicalSpace A] {C : Set A}
    (hC : IsClopen C)
    (h1 : Module.Finite ℤ (integralSingularHomology 1 C))
    (h2 : Module.Finite ℤ (integralSingularHomology 1 (Cᶜ : Set A))) :
    Module.Finite ℤ (integralSingularHomology 1 A) := by
  have hcov : interior (Cᶜ : Set A) ∪ interior C = univ := by
    rw [hC.isClosed.isOpen_compl.interior_eq, hC.isOpen.interior_eq, compl_union_self]
  have hexc := integralRelativeHomologyMap_bijective_of_interior_cover (Cᶜ : Set A) C hcov 1
  have hempty : ({x : (Cᶜ : Set A) | x.val ∈ C} : Set (Cᶜ : Set A)) = ∅ := by
    ext x; exact ⟨fun hx => x.property hx, False.elim⟩
  have hrel2 : Module.Finite ℤ (integralRelativeHomology 1 C) := by
    have hbij : Function.Bijective (integralRelativeHomologyMap 1
        (singularSubspaceInclusion (Cᶜ : Set A)) (mapsTo_preimage _ _)) := hexc
    let e1 : integralRelativeHomology 1 ({x : (Cᶜ : Set A) | x.val ∈ C} : Set (Cᶜ : Set A)) ≃ₗ[ℤ]
        integralRelativeHomology 1 C := LinearEquiv.ofBijective _ hbij
    let e0 : integralSingularHomology 1 (Cᶜ : Set A) ≃ₗ[ℤ]
        integralRelativeHomology 1 (∅ : Set (Cᶜ : Set A)) := integralAbsoluteToRelativeEmptyEquiv 1 (Cᶜ : Set A)
    have hfg0 : Module.Finite ℤ (integralRelativeHomology 1 (∅ : Set (Cᶜ : Set A))) :=
      Module.Finite.equiv e0
    rw [← hempty] at hfg0
    exact Module.Finite.equiv e1
  rw [Module.finite_def]
  apply Submodule.fg_of_fg_map_of_fg_inf_ker (integralAbsoluteToRelative 1 C)
  · have : IsNoetherian ℤ (integralRelativeHomology 1 C) :=
      isNoetherian_of_isNoetherianRing_of_finite ℤ _
    exact IsNoetherian.noetherian _
  · rw [top_inf_eq, LinearMap.exact_iff.mp (integralRelative_exact_absolute 1 C),
      ← Submodule.map_top]
    exact (Module.finite_def.mp h1).map _

end Poincare4D.H1.Handle.I4C
