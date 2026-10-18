import LocalNormalComplementSurjectivity
import DifferentialGeometry.Topology.FundamentalGroup.HomotopyEquiv

/-! Kernel control for the same actual finite chart inclusions. Local loop
nullity will be supplied by the geometric-dual meridian calculation; it is
not being asserted here as the full immersed complement theorem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology CategoryTheory

namespace Poincare4D.ComplementMeridians.FiniteNormalChartKernel
open FiniteNormalChartSurjectivity
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem injective_at_other_basepoint (f : C(X, Y)) {x y : X} (p : Path x y)
    (hi : Function.Injective (FundamentalGroup.map f x)) :
    Function.Injective (FundamentalGroup.map f y) := by
  intro a b hab
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  have ha := basepoint_naturality f p (e.symm a)
  have hb := basepoint_naturality f p (e.symm b)
  have he : FundamentalGroup.map f x (e.symm a) = FundamentalGroup.map f x (e.symm b) := by
    apply (FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)).injective
    exact ha.symm.trans (by simpa only [e, MulEquiv.apply_symm_apply] using hab) |>.trans hb
  exact e.symm.injective (hi he)

theorem homeomorph_map_bijective (e : X ≃ₜ Y) (x : X) :
    Function.Bijective (FundamentalGroup.map (⟨e, e.continuous⟩ : C(X, Y)) x) := by
  have h := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv e.toHomotopyEquiv x (e x) rfl
  change Function.Bijective (FundamentalGroup.mapOfEq (⟨e, e.continuous⟩ : C(X, Y)) rfl) at h
  rwa [mapOfEq_rfl] at h

theorem openCover_left_bijective (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) [PathConnectedSpace U] [SimplyConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))]
    (hkill : ∀ (y : ↑(U ∩ V)) (g : FundamentalGroup (↑(U ∩ V)) y),
      FundamentalGroup.map (interToLeft U V) y g = 1) (x : U) :
    Function.Bijective (FundamentalGroup.map (subsetToAmbient U) x) := by
  let y : ↑(U ∩ V) := Classical.choice inferInstance
  have hb : Function.Bijective (fundamentalGroupLeftToAmbient U y.val y.property.1) := by
    apply pushout_bijective_of_subsingleton_right _ _ _ _
      (fundamentalGroup_isPushout U V hU hV hcover y.val y.property)
    intro g
    change FundamentalGroup.mapOfEq (interToLeft U V) rfl g = 1
    rw [mapOfEq_rfl]
    exact hkill y g
  change Function.Bijective (FundamentalGroup.mapOfEq (subsetToAmbient U) rfl) at hb
  rw [mapOfEq_rfl] at hb
  let p := PathConnectedSpace.somePath (⟨y.val, y.property.1⟩ : U) x
  exact ⟨injective_at_other_basepoint _ p hb.1, surjective_at_other_basepoint _ p hb.2⟩

private def nestedHomeomorph {U V : Set X} (h : U ⊆ V) :
    {x : V | x.val ∈ U} ≃ₜ U where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, h x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Kernel computation for one actual union, valid at an arbitrary old
basepoint. The only nullity input is the local overlap, not the global kernel. -/
theorem union_step_bijective {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    [PathConnectedSpace U] [SimplyConnectedSpace V] (hover : IsPathConnected (U ∩ V))
    (hkill : ∀ (y : ↑(U ∩ V)) (g : FundamentalGroup (↑(U ∩ V)) y),
      FundamentalGroup.map (interToLeft U V) y g = 1) (x : U) :
    Function.Bijective (FundamentalGroup.map (FiniteNormalChartSurjectivity.inclusion (subset_union_left : U ⊆ U ∪ V)) x) := by
  let A : Set (↑(U ∪ V)) := Subtype.val ⁻¹' U
  let B : Set (↑(U ∪ V)) := Subtype.val ⁻¹' V
  let eA : A ≃ₜ U := nestedHomeomorph subset_union_left
  let eB : B ≃ₜ V := nestedHomeomorph subset_union_right
  let eAB : (↑(A ∩ B)) ≃ₜ (↑(U ∩ V)) :=
    nestedHomeomorph (inter_subset_left.trans subset_union_left)
  let fA : C(A, U) := ⟨eA, eA.continuous⟩
  let fAB : C(↑(A ∩ B), ↑(U ∩ V)) := ⟨eAB, eAB.continuous⟩
  let : PathConnectedSpace A := eA.symm.surjective.pathConnectedSpace eA.symm.continuous
  let : SimplyConnectedSpace B := eB.toHomotopyEquiv.simplyConnectedSpace
  let : PathConnectedSpace (↑(U ∩ V)) := isPathConnected_iff_pathConnectedSpace.mp hover
  let : PathConnectedSpace (↑(A ∩ B)) := eAB.symm.surjective.pathConnectedSpace eAB.symm.continuous
  have hcover : A ∪ B = univ := by
    ext p
    simp only [mem_union, mem_univ, iff_true]
    exact p.property
  have hkill' : ∀ (y : ↑(A ∩ B)) (g : FundamentalGroup (↑(A ∩ B)) y),
      FundamentalGroup.map (interToLeft A B) y g = 1 := by
    intro y g
    apply (homeomorph_map_bijective eA (interToLeft A B y)).injective
    rw [map_one]
    have he := congrArg (fun h => h g) (map_comp (interToLeft A B) fA y)
    have he' := congrArg (fun h => h g) (map_comp fAB (interToLeft U V) y)
    exact he.symm.trans (he'.trans (hkill (eAB y) (FundamentalGroup.map fAB y g)))
  have hb := openCover_left_bijective A B (hU.preimage continuous_subtype_val)
    (hV.preimage continuous_subtype_val) hcover hkill' (eA.symm x)
  refine ⟨?_, union_step hU hV hover x⟩
  intro a b hab
  obtain ⟨a', rfl⟩ := (homeomorph_map_bijective eA (eA.symm x)).surjective a
  obtain ⟨b', rfl⟩ := (homeomorph_map_bijective eA (eA.symm x)).surjective b
  apply congrArg (FundamentalGroup.map fA (eA.symm x))
  apply hb.injective
  have he := map_comp fA (FiniteNormalChartSurjectivity.inclusion (subset_union_left : U ⊆ U ∪ V)) (eA.symm x)
  exact (congrArg (fun h => h a') he).trans (hab.trans (congrArg (fun h => h b') he).symm)

theorem trivial_at_other_basepoint (f : C(X, Y)) {x y : X} (p : Path x y)
    (hkill : ∀ g : FundamentalGroup X x, FundamentalGroup.map f x g = 1) :
    ∀ g : FundamentalGroup X y, FundamentalGroup.map f y g = 1 := by
  intro g
  have h := basepoint_naturality f p
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm g)
  simpa only [MulEquiv.apply_symm_apply, hkill, map_one] using h

variable [LocallyPathConnectedSpace X]

/-- A loop in an enlarged chart overlap can be moved off the surface in
that actual open overlap. Its image then dies by the original local
meridian calculation. No global kernel hypothesis is used. -/
theorem enlarged_overlap_nullity {S W V : Set X}
    (hS : IsClosed S) (hb : LocalComplement.ChartBasis S)
    (hW : IsOpen W) (hV : IsOpen V) (hUW : Sᶜ ⊆ W)
    (hpc : IsPathConnected (Sᶜ ∩ V))
    (hkill : ∀ (z : ↑(Sᶜ ∩ V)) (g : FundamentalGroup (↑(Sᶜ ∩ V)) z),
      FundamentalGroup.map (interToLeft Sᶜ V) z g = 1) :
    ∀ (y : ↑(W ∩ V)) (g : FundamentalGroup (↑(W ∩ V)) y),
      FundamentalGroup.map (interToLeft W V) y g = 1 := by
  have hover := CoreReembedding.ConnectedComplementFromCharts.pathConnected_enlarged_overlap
    hb.dense_complement hV hW hUW hpc
  let : PathConnectedSpace (↑(W ∩ V)) := isPathConnected_iff_pathConnectedSpace.mp hover
  obtain ⟨z, hz⟩ := hpc.nonempty
  let zU : ↑(Sᶜ ∩ V) := ⟨z, hz⟩
  let zO : ↑(W ∩ V) := ⟨z, hUW hz.1, hz.2⟩
  let A : Set (↑(W ∩ V)) := (Subtype.val ⁻¹' S)ᶜ
  let zA : A := ⟨zO, hz.1⟩
  let a : C(A, ↑(Sᶜ ∩ V)) :=
    ⟨fun p => ⟨p.val.val, p.property, p.val.property.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let b := FiniteNormalChartSurjectivity.inclusion hUW
  have hlocal : ∀ g : FundamentalGroup (↑(W ∩ V)) zO,
      FundamentalGroup.map (interToLeft W V) zO g = 1 := by
    intro g
    obtain ⟨q, rfl⟩ := LocalComplement.connected_open_subspace_surjective
      hS hb (hW.inter hV) zA g
    have he := congrArg (fun k => k q)
      (map_comp (subsetToAmbient A) (interToLeft W V) zA)
    have he' := congrArg (fun k => k q)
      (map_comp a (b.comp (interToLeft Sᶜ V)) zA)
    exact he.symm.trans (he'.trans (by
      change FundamentalGroup.map (b.comp (interToLeft Sᶜ V)) zU
        (FundamentalGroup.map a zA q) = 1
      rw [map_comp]
      change FundamentalGroup.map b _
        (FundamentalGroup.map (interToLeft Sᶜ V) zU (FundamentalGroup.map a zA q)) = 1
      rw [hkill, map_one]))
  intro y
  exact trivial_at_other_basepoint (interToLeft W V)
    (PathConnectedSpace.somePath zO y) hlocal

/-- Finite normal-chart gluing is an isomorphism once the actual local
complement loops die. Enlarged overlaps are handled by the independently
proved open-subspace surjectivity theorem. -/
theorem finite_region_bijective [ConnectedSpace X] {S : Set X} {V : ℕ → Set X}
    (hS : IsClosed S) (hb : LocalComplement.ChartBasis S) (n : ℕ)
    (hV : ∀ i < n, IsOpen (V i) ∧ IsSimplyConnected (V i) ∧ IsPathConnected (Sᶜ ∩ V i))
    (hkill : ∀ i < n, ∀ (z : ↑(Sᶜ ∩ V i)) (g : FundamentalGroup (↑(Sᶜ ∩ V i)) z),
      FundamentalGroup.map (interToLeft Sᶜ (V i)) z g = 1)
    (x : ↥(Sᶜ : Set X)) :
    Function.Bijective (FundamentalGroup.map (FiniteNormalChartSurjectivity.inclusion (subset_region Sᶜ V n)) x) := by
  induction n with
  | zero =>
      refine ⟨?_, ?_⟩
      · intro a b hab
        change FundamentalGroup.map (ContinuousMap.id _) x a =
          FundamentalGroup.map (ContinuousMap.id _) x b at hab
        simpa only [map_id_apply] using hab
      · intro g
        exact ⟨g, map_id_apply x g⟩
  | succ n hn =>
      have hnV := hV n (by omega)
      have hprior := hn (fun i hi => hV i (by omega)) (fun i hi => hkill i (by omega))
      have hopen := isOpen_region hS.isOpen_compl n (fun i hi => (hV i (by omega)).1)
      have hpc := hb.pathConnected_complement hS
      have hover := CoreReembedding.ConnectedComplementFromCharts.pathConnected_enlarged_overlap
        hb.dense_complement hnV.1 hopen (subset_region Sᶜ V n) hnV.2.2
      let : PathConnectedSpace (region Sᶜ V n) := isPathConnected_iff_pathConnectedSpace.mp
        (pathConnected_region hb.dense_complement hS.isOpen_compl hpc n
          (fun i hi => hV i (by omega)))
      let : SimplyConnectedSpace (V n) := hnV.2.1.simplyConnectedSpace
      have hkn := enlarged_overlap_nullity hS hb hopen hnV.1
        (subset_region Sᶜ V n) hnV.2.2 (hkill n (by omega))
      have hstep := union_step_bijective hopen hnV.1 hover hkn
        (FiniteNormalChartSurjectivity.inclusion (subset_region Sᶜ V n) x)
      have he : (FiniteNormalChartSurjectivity.inclusion (subset_union_left : region Sᶜ V n ⊆ region Sᶜ V (n + 1))).comp
          (FiniteNormalChartSurjectivity.inclusion (subset_region Sᶜ V n)) = FiniteNormalChartSurjectivity.inclusion (subset_region Sᶜ V (n + 1)) := rfl
      rw [← he, map_comp]
      exact hstep.comp hprior

/-- The actual inclusion into the ambient space is an isomorphism after
a finite chart cover. This consumes local nullity, not global kernel data. -/
theorem finite_cover_bijective [ConnectedSpace X] {S : Set X} {V : ℕ → Set X}
    (hS : IsClosed S) (hb : LocalComplement.ChartBasis S) (n : ℕ)
    (hV : ∀ i < n, IsOpen (V i) ∧ IsSimplyConnected (V i) ∧ IsPathConnected (Sᶜ ∩ V i))
    (hkill : ∀ i < n, ∀ (z : ↑(Sᶜ ∩ V i)) (g : FundamentalGroup (↑(Sᶜ ∩ V i)) z),
      FundamentalGroup.map (interToLeft Sᶜ (V i)) z g = 1)
    (hcover : region Sᶜ V n = univ) (x : ↥(Sᶜ : Set X)) :
    Function.Bijective (FundamentalGroup.map (subsetToAmbient Sᶜ) x) := by
  let e : region Sᶜ V n ≃ₜ X :=
    { toFun := Subtype.val
      invFun := fun z => ⟨z, by rw [hcover]; trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk (fun z => by rw [hcover]; trivial) }
  let i := FiniteNormalChartSurjectivity.inclusion (subset_region Sᶜ V n)
  change Function.Bijective (FundamentalGroup.map ((⟨e, e.continuous⟩ : C(region Sᶜ V n, X)).comp i) x)
  rw [map_comp]
  exact (homeomorph_map_bijective e (i x)).comp (finite_region_bijective hS hb n hV hkill x)

/-- Compact surface version: a local normal atlas and geometrically
proved nullity of its local meridians imply that removing the entire
surface preserves pi-one. No global surjectivity or kernel premise. -/
theorem complement_bijective_of_local_nullity [ConnectedSpace X] {S : Set X}
    (hS : IsClosed S) (hcompact : IsCompact S) (hb : LocalComplement.ChartBasis S)
    (hlocal : ∀ p ∈ S, ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ IsSimplyConnected V ∧
      IsPathConnected (Sᶜ ∩ V) ∧
      ∀ (z : ↑(Sᶜ ∩ V)) (g : FundamentalGroup (↑(Sᶜ ∩ V)) z),
        FundamentalGroup.map (interToLeft Sᶜ V) z g = 1)
    (x : ↥(Sᶜ : Set X)) :
    Function.Bijective (FundamentalGroup.map (subsetToAmbient Sᶜ) x) := by
  classical
  choose V hV hxV hSC hPC hkill using (fun p : S => hlocal p.val p.property)
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover V hV (by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hxV ⟨p, hp⟩⟩)
  let n := Fintype.card t
  let e : Fin n ≃ t := (Fintype.equivFin t).symm
  let C : ℕ → Set X := fun i => if hi : i < n then V (e ⟨i, hi⟩).val else ∅
  have hC : ∀ i < n, IsOpen (C i) ∧ IsSimplyConnected (C i) ∧ IsPathConnected (Sᶜ ∩ C i) := by
    intro i hi
    simpa only [C, dite_eq_left hi] using
      ⟨hV (e ⟨i, hi⟩).val, hSC (e ⟨i, hi⟩).val, hPC (e ⟨i, hi⟩).val⟩
  have hK : ∀ i < n, ∀ (z : ↑(Sᶜ ∩ C i)) (g : FundamentalGroup (↑(Sᶜ ∩ C i)) z),
      FundamentalGroup.map (interToLeft Sᶜ (C i)) z g = 1 := by
    intro i hi
    have he : C i = V (e ⟨i, hi⟩).val := dite_eq_left hi
    rw [he]
    exact hkill (e ⟨i, hi⟩).val
  have hcover : region Sᶜ C n = univ := by
    apply eq_univ_of_forall
    intro p
    rw [LocalComplement.mem_region_iff]
    by_cases hp : p ∈ S
    · obtain ⟨q, hqt, hpq⟩ := mem_iUnion₂.mp (ht hp)
      obtain ⟨j, hj⟩ := e.surjective ⟨q, hqt⟩
      refine Or.inr ⟨j.val, j.isLt, ?_⟩
      simpa only [C, dite_eq_left j.isLt, hj] using hpq
    · exact Or.inl hp
  exact finite_cover_bijective hS hb n hC hK hcover x

end Poincare4D.ComplementMeridians.FiniteNormalChartKernel


