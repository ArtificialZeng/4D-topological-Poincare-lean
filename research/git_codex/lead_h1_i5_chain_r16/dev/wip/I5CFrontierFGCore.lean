import DifferentialGeometry.Topology.VanKampen.CoveredPath
import Mathlib.GroupTheory.Finiteness
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# §10 H1 Improvement 5 (`I5C`) — Finite Generation of `π₁` for Semi-Locally SC Compact Metrics

Proves `groupFG_of_semilocally_sc_metric`: any compact path-connected metric space that is locally
path-connected and semi-locally simply connected has a finitely generated fundamental group.
Uses compiled `DifferentialGeometry.Topology.VanKampen.CoveredPath` and `Subdivision`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric CategoryTheory
open scoped unitInterval
namespace Poincare4D.H1.Handle.I5C
open DifferentialGeometry.Topology VanKampen

variable {Y : Type*} [TopologicalSpace Y]

private theorem exists_indexed_subdivision {ι : Type*} (V : ι → Set Y) (hopen : ∀ i, IsOpen (V i))
    (hcover : (⋃ i, V i) = univ) {a b : Y} (p : _root_.Path a b) :
    ∃ n : ℕ, 0 < n ∧ ∀ j : Fin n, ∃ i, range (standardSubpath p j) ⊆ V i := by
  have hc : (univ : Set unitInterval) ⊆ ⋃ i, p ⁻¹' V i := fun t _ => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ mem_univ (p t))
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i => (hopen i).preimage p.continuous) hc
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (K := ℝ) hδ
  refine ⟨m + 1, Nat.succ_pos m, fun j => ?_⟩
  obtain ⟨i, hi⟩ := hball (standardTime (m + 1) j.castSucc) (mem_univ _)
  refine ⟨i, ?_⟩
  rw [standardSubpath, _root_.Path.range_subpath_of_le _ _ _ (standardTime_castSucc_le_succ (Nat.succ_pos m) j)]
  rintro _ ⟨t, ht, rfl⟩
  apply hi; rw [mem_ball]
  have hmesh : 1 / ((m + 1 : ℕ) : ℝ) < δ := by simpa using hm
  simpa [dist_comm] using (VanKampen.Path.dist_standardTime_le (Nat.succ_pos m) j t ht).trans_lt hmesh

private def conjFunctor (y₀ : Y) (g : ∀ x : Y, FundamentalGroupoid.mk y₀ ⟶ FundamentalGroupoid.mk x) :
    FundamentalGroupoid Y ⥤ SingleObj (FundamentalGroup Y y₀) where
  obj _ := PUnit.unit
  map {a b} p := g a.as ≫ p ≫ Groupoid.inv (g b.as)
  map_id a := by simp
  map_comp {a b c} p q := by
    change g a.as ≫ (p ≫ q) ≫ Groupoid.inv (g c.as) =
      (g a.as ≫ p ≫ Groupoid.inv (g b.as)) ≫ (g b.as ≫ q ≫ Groupoid.inv (g c.as))
    simp [Category.assoc]

private theorem functor_concat_mem {G : Type*} [Group G]
    (F : FundamentalGroupoid Y ⥤ SingleObj G) (S : Subgroup G)
    {n : ℕ} (x : Fin (n + 1) → Y) (p : ∀ i : Fin n, _root_.Path (x i.castSucc) (x i.succ))
    (hp : ∀ i, F.map (show FundamentalGroupoid.mk (x i.castSucc) ⟶ FundamentalGroupoid.mk (x i.succ) from ⟦p i⟧) ∈ S) :
    F.map (show FundamentalGroupoid.mk (x 0) ⟶ FundamentalGroupoid.mk (x (Fin.last n)) from ⟦_root_.Path.concat x p⟧) ∈ S := by
  induction n with
  | zero =>
    simp only [_root_.Path.concat_zero]
    change F.map (𝟙 (FundamentalGroupoid.mk (x 0))) ∈ S
    rw [CategoryTheory.Functor.map_id]; exact S.one_mem
  | succ n ih =>
    rw [_root_.Path.concat_succ]
    change F.map ((show FundamentalGroupoid.mk (x 0) ⟶ FundamentalGroupoid.mk (x (Fin.last n).castSucc)
      from ⟦_root_.Path.concat (x ∘ Fin.castSucc) (fun i => p i.castSucc)⟧) ≫
      (show FundamentalGroupoid.mk (x (Fin.last n).castSucc) ⟶ FundamentalGroupoid.mk (x (Fin.last (n + 1)))
        from ⟦p (Fin.last n)⟧)) ∈ S
    rw [Functor.map_comp]
    exact S.mul_mem (hp (Fin.last n)) (ih (x ∘ Fin.castSucc) (fun i => p i.castSucc) (fun i => hp i.castSucc))

private theorem functor_map_pathCast {G : Type*} [Group G]
    (F : FundamentalGroupoid Y ⥤ SingleObj G) {a b a' b' : Y} (p : _root_.Path a b)
    (ha : a' = a) (hb : b' = b) :
    F.map (show FundamentalGroupoid.mk a' ⟶ FundamentalGroupoid.mk b' from ⟦p.cast ha hb⟧) =
    F.map (show FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b from ⟦p⟧) := by
  subst a'; subst b'; rfl

theorem groupFG_of_semilocally_sc_metric [MetricSpace Y] [CompactSpace Y]
    [LocallyPathConnectedSpace Y] [PathConnectedSpace Y]
    (hsc : ∀ a : Y, ∃ A : Set Y, A ∈ 𝓝 a ∧
      ∀ {x y : Y} (p q : _root_.Path x y), range p ⊆ A → range q ⊆ A → p.Homotopic q)
    (y₀ : Y) : Group.FG (FundamentalGroup Y y₀) := by
  classical
  choose A hA_nhds hA_triv using hsc
  have hcovA : (univ : Set Y) ⊆ ⋃ a, interior (A a) := fun a _ =>
    mem_iUnion.mpr ⟨a, mem_interior_iff_mem_nhds.mpr (hA_nhds a)⟩
  obtain ⟨r, hr, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun a => isOpen_interior (s := A a)) hcovA
  have hv : ∀ x : Y, ∃ V : Set Y, (IsOpen V ∧ x ∈ V ∧ IsPathConnected V) ∧ V ⊆ ball x (r / 4) := fun x =>
    (isOpen_isPathConnected_basis x).mem_iff.mp (ball_mem_nhds x (by positivity))
  choose V0 hV0 hsmall using hv
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V0 (fun x => (hV0 x).1)
    (fun x _ => mem_iUnion.mpr ⟨x, (hV0 x).2.1⟩)
  let ι := ↥t
  let V : ι → Set Y := fun i => V0 i.val
  have hVopen : ∀ i, IsOpen (V i) := fun i => (hV0 i.val).1
  have hVpc : ∀ i, IsPathConnected (V i) := fun i => (hV0 i.val).2.2
  have hVcov : (⋃ i, V i) = univ := eq_univ_of_forall fun x => by
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, hxa⟩
  have hpair : ∀ i j : ι, (V i ∩ V j).Nonempty →
      ∀ {x y : Y} (p q : _root_.Path x y), range p ⊆ V i ∪ V j → range q ⊆ V i ∪ V j → p.Homotopic q := by
    intro i j ⟨z, hzi, hzj⟩ x y p q hp hq
    obtain ⟨a, ha⟩ := hball i.val (mem_univ _)
    have hsub : V i ∪ V j ⊆ A a := by
      apply Subset.trans _ (ha.trans interior_subset)
      rintro w (hwi | hwj)
      · have hw := hsmall i.val hwi; rw [mem_ball] at hw ⊢; linarith
      · have hw := hsmall j.val hwj; have hzj' := hsmall j.val hzj; have hzi' := hsmall i.val hzi
        rw [mem_ball] at hw hzj' hzi' ⊢
        have htri := (dist_triangle w j.val i.val).trans (add_le_add_right (dist_triangle j.val z i.val) _)
        rw [dist_comm j.val z] at htri; linarith
    exact hA_triv a p q (hp.trans hsub) (hq.trans hsub)
  haveI : ∀ i : ι, PathConnectedSpace (V i) := fun i => isPathConnected_iff_pathConnectedSpace.mp (hVpc i)
  let c : ι → Y := fun i => (Classical.choice (inferInstance : Nonempty (V i))).val
  have hcV : ∀ i, c i ∈ V i := fun i => (Classical.choice (inferInstance : Nonempty (V i))).property
  let anchor : ∀ i : ι, FundamentalGroupoid.mk y₀ ⟶ FundamentalGroupoid.mk (c i) :=
    fun i => ⟦PathConnectedSpace.somePath y₀ (c i)⟧
  let inner : ∀ i (x : V i), _root_.Path (c i) x.val := fun i x =>
    (PathConnectedSpace.somePath (⟨c i, hcV i⟩ : V i) x).map continuous_subtype_val
  have hinner_rng : ∀ i (x : V i), range (inner i x) ⊆ V i := fun i x => by
    rintro _ ⟨s, rfl⟩; exact (PathConnectedSpace.somePath (⟨c i, hcV i⟩ : V i) x s).property
  let cpath : ∀ i (x : V i), FundamentalGroupoid.mk y₀ ⟶ FundamentalGroupoid.mk x.val :=
    fun i x => anchor i ≫ ⟦inner i x⟧
  have hcoh : ∀ i {a b : Y} (ha : a ∈ V i) (hb : b ∈ V i) (p : _root_.Path a b),
      range p ⊆ V i → cpath i ⟨a, ha⟩ ≫ ⟦p⟧ = cpath i ⟨b, hb⟩ := by
    intro i a b ha hb p hp
    have heq : ((inner i ⟨a, ha⟩).trans p).Homotopic (inner i ⟨b, hb⟩) := by
      refine hpair i i ⟨c i, hcV i, hcV i⟩ _ _ ?_ ((hinner_rng i ⟨b, hb⟩).trans subset_union_left)
      rintro _ ⟨s, rfl⟩; unfold _root_.Path.trans; dsimp; split_ifs
      · exact Or.inl (hinner_rng i ⟨a, ha⟩ ⟨_, rfl⟩)
      · exact Or.inl (hp ⟨_, rfl⟩)
    have hq : (⟦inner i ⟨a, ha⟩⟧ : FundamentalGroupoid.mk (c i) ⟶ FundamentalGroupoid.mk a) ≫ ⟦p⟧ =
        ⟦inner i ⟨b, hb⟩⟧ := Path.Homotopic.Quotient.eq.mpr heq
    dsimp [cpath]; rw [Category.assoc, hq]
  have hov : ∀ i j (x y : ↥(V i ∩ V j)),
      (cpath i ⟨x.val, x.property.1⟩ ≫ Groupoid.inv (cpath j ⟨x.val, x.property.2⟩) : FundamentalGroup Y y₀) =
      (cpath i ⟨y.val, y.property.1⟩ ≫ Groupoid.inv (cpath j ⟨y.val, y.property.2⟩) : FundamentalGroup Y y₀) := by
    intro i j x y
    have hmid : ((inner i ⟨x.val, x.property.1⟩).trans (inner j ⟨x.val, x.property.2⟩).symm).Homotopic
        ((inner i ⟨y.val, y.property.1⟩).trans (inner j ⟨y.val, y.property.2⟩).symm) := by
      refine hpair i j ⟨x.val, x.property⟩ _ _ ?_ ?_ <;>
        (rintro _ ⟨s, rfl⟩; unfold _root_.Path.trans; dsimp; split_ifs)
      · exact Or.inl (hinner_rng i _ ⟨_, rfl⟩)
      · exact Or.inr (hinner_rng j _ ⟨_, rfl⟩)
      · exact Or.inl (hinner_rng i _ ⟨_, rfl⟩)
      · exact Or.inr (hinner_rng j _ ⟨_, rfl⟩)
    have hq : (⟦inner i ⟨x.val, x.property.1⟩⟧ ≫ Groupoid.inv ⟦inner j ⟨x.val, x.property.2⟩⟧ :
        FundamentalGroupoid.mk (c i) ⟶ FundamentalGroupoid.mk (c j)) =
        ⟦inner i ⟨y.val, y.property.1⟩⟧ ≫ Groupoid.inv ⟦inner j ⟨y.val, y.property.2⟩⟧ :=
      Path.Homotopic.Quotient.eq.mpr hmid
    have hh := congrArg (fun f => anchor i ≫ f ≫ Groupoid.inv (anchor j)) hq
    simpa [cpath, Groupoid.inv_eq_inv, Category.assoc] using hh
  let idx : Y → ι := fun x => (mem_iUnion.mp (hVcov.symm ▸ mem_univ x)).choose
  have hidx : ∀ x, x ∈ V (idx x) := fun x => (mem_iUnion.mp (hVcov.symm ▸ mem_univ x)).choose_spec
  let gp : ∀ x : Y, FundamentalGroupoid.mk y₀ ⟶ FundamentalGroupoid.mk x := fun x => cpath (idx x) ⟨x, hidx x⟩
  let sw (i j : ι) (x : ↥(V i ∩ V j)) : FundamentalGroup Y y₀ :=
    cpath i ⟨x.val, x.property.1⟩ ≫ Groupoid.inv (cpath j ⟨x.val, x.property.2⟩)
  let gen (i j : ι) : FundamentalGroup Y y₀ :=
    if h : (V i ∩ V j).Nonempty then sw i j ⟨h.choose, h.choose_spec⟩ else 1
  let R := range (fun k : ι × ι => gen k.1 k.2)
  let S := Subgroup.closure R
  have hsw : ∀ i j x, sw i j x ∈ S := fun i j x => by
    have h : (V i ∩ V j).Nonempty := ⟨x.val, x.property⟩
    have he : gen i j = sw i j x := by simp only [gen, dif_pos h]; exact hov i j _ x
    rw [← he]; exact Subgroup.subset_closure (mem_range_self (i, j))
  let F := conjFunctor y₀ gp
  have hloc : ∀ i {a b : Y} (p : _root_.Path a b), range p ⊆ V i →
      F.map (show FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b from ⟦p⟧) ∈ S := by
    intro i a b p hp
    have ha : a ∈ V i := hp ⟨0, p.source⟩
    have hb : b ∈ V i := hp ⟨1, p.target⟩
    have hq := hcoh i ha hb p hp
    let dx : FundamentalGroup Y y₀ := sw i (idx a) ⟨a, ha, hidx a⟩
    let dy : FundamentalGroup Y y₀ := sw i (idx b) ⟨b, hb, hidx b⟩
    have he : F.map (show FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b from ⟦p⟧) = dy * dx⁻¹ := by
      change gp a ≫ ⟦p⟧ ≫ Groupoid.inv (gp b) =
        Groupoid.inv (cpath i ⟨a, ha⟩ ≫ Groupoid.inv (gp a)) ≫ (cpath i ⟨b, hb⟩ ≫ Groupoid.inv (gp b))
      rw [← hq]; simp [Category.assoc]
    exact he.symm ▸ S.mul_mem (hsw i (idx b) _) (S.inv_mem (hsw i (idx a) _))
  apply Group.fg_iff.mpr
  refine ⟨R, top_unique fun g _ => ?_, finite_range _⟩
  let d : FundamentalGroup Y y₀ := gp y₀
  let q : FundamentalGroup Y y₀ := Groupoid.inv d ≫ g ≫ d
  obtain ⟨n, hn, hsub⟩ := exists_indexed_subdivision V hVopen hVcov q.out
  have hch := functor_concat_mem F S (q.out ∘ standardTime n) (standardSubpath q.out)
    (fun j => by obtain ⟨i, hi⟩ := hsub j; exact hloc i _ hi)
  have hstd : F.map (show FundamentalGroupoid.mk y₀ ⟶ FundamentalGroupoid.mk y₀ from ⟦standardConcat q.out hn⟧) ∈ S := by
    have hc := functor_map_pathCast F (_root_.Path.concat (q.out ∘ standardTime n) (standardSubpath q.out))
      (show y₀ = q.out (standardTime n 0) from by simp)
      (show y₀ = q.out (standardTime n (Fin.last n)) from by simp [standardTime_last hn])
    exact hc.symm ▸ hch
  have hqmem : F.map (show FundamentalGroupoid.mk y₀ ⟶ FundamentalGroupoid.mk y₀ from ⟦q.out⟧) ∈ S :=
    (congrArg (fun f : FundamentalGroupoid.mk y₀ ⟶ FundamentalGroupoid.mk y₀ => F.map f)
      (standardConcat_quotient_eq q.out hn)) ▸ hstd
  have he : F.map (show FundamentalGroupoid.mk y₀ ⟶ FundamentalGroupoid.mk y₀ from ⟦q.out⟧) = g := by
    rw [Quotient.out_eq]; change d ≫ (Groupoid.inv d ≫ g ≫ d) ≫ Groupoid.inv d = g; simp [Category.assoc]
  exact he ▸ hqmem

end Poincare4D.H1.Handle.I5C
