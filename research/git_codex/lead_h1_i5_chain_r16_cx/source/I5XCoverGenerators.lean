import I5XCompactCover
import Mathlib.Topology.Subpath

noncomputable section
set_option autoImplicit false

open Set Function Topology TopologicalSpace
open scoped unitInterval ContinuousMap

namespace Poincare4D.H1.Handle.I5X

variable {A : Type} [TopologicalSpace A]

local notation "Q" => Path.Homotopic.Quotient
local notation "qmk" => Path.Homotopic.Quotient.mk

private theorem homotopic_in_simplyConnected {S : Set A} (hS : SimplyConnectedSpace S)
    {x y : A} (p q : Path x y) (hp : range p ⊆ S) (hq : range q ⊆ S) :
    p.Homotopic q := by
  have hx : x ∈ S := hp ⟨0, p.source⟩
  have hy : y ∈ S := hp ⟨1, p.target⟩
  let p' : Path (⟨x, hx⟩ : S) ⟨y, hy⟩ :=
    ⟨⟨fun t => ⟨p t, hp (mem_range_self t)⟩, p.continuous.subtype_mk _⟩,
      Subtype.ext p.source, Subtype.ext p.target⟩
  let q' : Path (⟨x, hx⟩ : S) ⟨y, hy⟩ :=
    ⟨⟨fun t => ⟨q t, hq (mem_range_self t)⟩, q.continuous.subtype_mk _⟩,
      Subtype.ext q.source, Subtype.ext q.target⟩
  let f : C(S, A) := ⟨Subtype.val, continuous_subtype_val⟩
  exact (SimplyConnectedSpace.paths_homotopic p' q').map f

private theorem inverse_concat {a b c : A} (p : Q a b) (q : Q b c) :
    (p.trans q).symm = q.symm.trans p.symm := by
  induction p using Quotient.ind
  rename_i p
  induction q using Quotient.ind
  rename_i q
  change qmk (p.trans q).symm = qmk (q.symm.trans p.symm)
  exact congrArg Path.Homotopic.Quotient.mk (Path.trans_symm p q)

private theorem inverse_cancel {a b c : A} (p : Q a b) (q : Q b c) :
    p.symm.trans (p.trans q) = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

private def basedThrough {x a b : A} (p : Q x a) (δ : Q a b) (q : Q x b) :
    FundamentalGroup A x := .fromPath (p.trans (δ.trans q.symm))

private theorem basedThrough_concat {x a b c : A}
    (p : Q x a) (q : Q x b) (r : Q x c) (δ : Q a b) (η : Q b c) :
    basedThrough p (δ.trans η) r = basedThrough q η r * basedThrough p δ q := by
  apply congrArg FundamentalGroup.fromPath
  change p.trans ((δ.trans η).trans r.symm) =
    (p.trans (δ.trans q.symm)).trans (q.trans (η.trans r.symm))
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [inverse_cancel q (η.trans r.symm)]

/-- With a finite cover and simply connected overlap neighborhoods, the
finite set of changes between neighboring patches generates π₁. -/
theorem fundamentalGroup_generators_of_finitePathCover [PathConnectedSpace A]
    (D : FinitePathCover A) (x : A) :
    ∃ g : Finset (FundamentalGroup A x),
      Subgroup.closure (g : Set (FundamentalGroup A x)) = ⊤ := by
  classical
  let center (i : Fin D.count) : A := (D.path_sets i).nonempty.choose
  have hcenter (i : Fin D.count) : center i ∈ D.sets i :=
    (D.path_sets i).nonempty.choose_spec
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
    rw [Path.trans_range, Path.symm_range]
    exact union_subset_union (hwalk _ _) (hwalk _ _)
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
    have hp : (cross i j y).Homotopic (cross i j ⟨ho.choose, ho.choose_spec⟩) :=
      homotopic_in_simplyConnected hV _ _ ((hcross i j y).trans hsub)
        ((hcross i j _).trans hsub)
    rw [Path.Homotopic.Quotient.eq.mpr hp]
    have he : edge i j = basedThrough (stem i)
        (qmk (cross i j ⟨ho.choose, ho.choose_spec⟩)) (stem j) := by simp [edge, ho]
    rw [← he]
    exact Subgroup.subset_closure
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
  have hsegment {y z : A} (δ : Path y z) (k : Fin D.count)
      (hy : y ∈ D.sets k) (hz : z ∈ D.sets k) (hδ : range δ ⊆ D.sets k) :
      basedThrough (visit y) (qmk δ) (visit z) ∈ K := by
    let a := walk k ⟨y, hy⟩
    let b := walk k ⟨z, hz⟩
    obtain ⟨V, hV, hsub⟩ := D.overlap k k ⟨y, hy, hy⟩
    have hKV : D.sets k ⊆ V := subset_union_left.trans hsub
    have hc : range (a.symm.trans b) ⊆ D.sets k := by
      rw [Path.trans_range, Path.symm_range]
      exact union_subset (hwalk _ _) (hwalk _ _)
    have hp := homotopic_in_simplyConnected hV δ (a.symm.trans b)
      (hδ.trans hKV) (hc.trans hKV)
    rw [Path.Homotopic.Quotient.eq.mpr hp, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, basedThrough_concat (visit y) (stem k) (visit z)]
    apply K.mul_mem
    · have hh := hedge k (patch z) ⟨z, hz, hpatch z⟩
      change basedThrough (stem k)
        (qmk (b.trans (walk (patch z) ⟨z, hpatch z⟩).symm)) (stem (patch z)) ∈ K at hh
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hh
      simpa only [basedThrough, visit, inverse_concat, Path.Homotopic.Quotient.trans_assoc] using hh
    · have hh := hedge (patch y) k ⟨y, hpatch y, hy⟩
      change basedThrough (stem (patch y))
        (qmk ((walk (patch y) ⟨y, hpatch y⟩).trans a.symm)) (stem k) ∈ K at hh
      simpa only [basedThrough, visit, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc] using hh
  refine ⟨generators, eq_top_iff.mpr ?_⟩
  intro g _
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep g.toPath
  let c (i : Fin D.count) : Set I := γ ⁻¹' D.sets i
  have hcov : (univ : Set I) ⊆ ⋃ i, c i := by
    intro t _
    exact mem_iUnion.mpr ⟨patch (γ t), hpatch (γ t)⟩
  obtain ⟨t, ht0, htMono, ⟨n, hn⟩, htSub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i => (D.open_sets i).preimage γ.continuous) hcov
  let visitPrefix (j : ℕ) : FundamentalGroup A x :=
    basedThrough (visit (γ 0)) (qmk (γ.subpath 0 (t j))) (visit (γ (t j)))
  have hprefix (j : ℕ) : visitPrefix j ∈ K := by
    induction j with
    | zero =>
      have hstart (s : I) (hs : s = 0) :
          basedThrough (visit (γ 0)) (qmk (γ.subpath 0 s)) (visit (γ s)) ∈ K := by
        subst s
        rw [Path.subpath_self]
        change FundamentalGroup.fromPath ((visit (γ 0)).trans
          ((Path.Homotopic.Quotient.refl _).trans (visit (γ 0)).symm)) ∈ K
        rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm]
        exact K.one_mem
      exact hstart (t 0) ht0
    | succ j ih =>
      obtain ⟨k, hk⟩ := htSub j
      have hle : t j ≤ t (j+1) := htMono (Nat.le_succ j)
      have hs := hsegment (γ.subpath (t j) (t (j+1))) k
        (hk ⟨le_rfl, hle⟩) (hk ⟨hle, le_rfl⟩) (by
          rw [Path.range_subpath_of_le γ _ _ hle]
          rintro _ ⟨u, hu, rfl⟩
          exact hk hu)
      change basedThrough (visit (γ 0)) (qmk (γ.subpath 0 (t (j+1)))) (visit (γ (t (j+1)))) ∈ K
      rw [← Path.Homotopic.mk_subpath_trans_mk_subpath γ 0 (t j) (t (j+1)),
        basedThrough_concat (visit (γ 0)) (visit (γ (t j))) (visit (γ (t (j+1))))]
      exact K.mul_mem hs ih
  have hlast := hprefix n
  have hcast (y z : A) (hy : y = x) (hz : z = x) (p : Q y z) :
      basedThrough (visit y) p (visit z) =
        basedThrough (visit x) (p.cast hy.symm hz.symm) (visit x) := by
    subst y
    subst z
    simp
  have hloop : basedThrough (visit x) (qmk γ) (visit x) ∈ K := by
    have hfinish (s : I) (hs : s = 1)
        (hp : basedThrough (visit (γ 0)) (qmk (γ.subpath 0 s)) (visit (γ s)) ∈ K) :
        basedThrough (visit (γ 0)) (qmk (γ.subpath 0 1)) (visit (γ 1)) ∈ K := by
      subst s
      exact hp
    have hp := hfinish (t n) (hn n le_rfl) hlast
    rw [hcast _ _ γ.source γ.target, Path.subpath_zero_one,
      Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.cast_cast] at hp
    exact hp

  have hout := K.mul_mem (K.mul_mem hbase hloop) (K.inv_mem hbase)
  have hprod : (baseLoop * basedThrough (visit x) (qmk γ) (visit x)) * baseLoop⁻¹ = g := by
    apply congrArg FundamentalGroup.fromPath
    have he : qmk γ = g.toPath := hγ
    change (visit x).symm.trans (((visit x).trans ((qmk γ).trans (visit x).symm)).trans (visit x)) =
      g.toPath
    rw [← he, Path.Homotopic.Quotient.trans_assoc, inverse_cancel (visit x)]
    simp
  rw [hprod] at hout
  exact hout

end Poincare4D.H1.Handle.I5X
