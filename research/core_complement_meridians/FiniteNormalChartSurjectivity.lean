import VanKampenKernel
import ConnectedComplementFromCharts
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Surjectivity on fundamental groups by adding actual simply connected
normal charts. No surjectivity or normal-generation assertion is a geometric
input. The overlap condition is ordinary path connectedness. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology CategoryTheory

namespace Poincare4D.ComplementMeridians.FiniteNormalChartSurjectivity
open DifferentialGeometry.Topology.VanKampen

universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem map_comp (f : C(X, Y)) (g : C(Y, Z)) (x : X) :
    FundamentalGroup.map (g.comp f) x =
      (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) := by
  ext p
  exact Path.Homotopic.Quotient.map_comp

theorem mapOfEq_rfl (f : C(X, Y)) (x : X) :
    FundamentalGroup.mapOfEq f (rfl : f x = f x) = FundamentalGroup.map f x := by
  ext p
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

theorem basepoint_naturality (f : C(X, Y)) {x y : X} (p : Path x y)
    (g : FundamentalGroup X x) :
    FundamentalGroup.map f y (FundamentalGroup.fundamentalGroupMulEquivOfPath p g) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)
        (FundamentalGroup.map f x g) := by
  apply End.ext
  let a : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦p⟧
  let F := FundamentalGroupoid.map f
  change F.map (Groupoid.inv a ≫ g.asHom ≫ a) =
    Groupoid.inv (F.map a) ≫ F.map g.asHom ≫ F.map a
  simp

theorem surjective_at_other_basepoint (f : C(X, Y)) {x y : X} (p : Path x y)
    (hs : Function.Surjective (FundamentalGroup.map f x)) :
    Function.Surjective (FundamentalGroup.map f y) := by
  intro g
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)
  obtain ⟨a, ha⟩ := hs (e.symm g)
  refine ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath p a, ?_⟩
  rw [basepoint_naturality, ha]
  exact e.apply_symm_apply g

/-- The basepoint may be anywhere in the old region, not just in the
overlap. This is needed when successively adding different normal charts. -/
theorem openCover_left_surjective (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) [PathConnectedSpace U] [SimplyConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))] (x : U) :
    Function.Surjective (FundamentalGroup.map (DifferentialGeometry.Topology.VanKampen.subsetToAmbient U) x) := by
  let y : ↑(U ∩ V) := Classical.choice inferInstance
  have hs := (openCover_surjective_and_kernel U V hU hV hcover y.val y.property
    (fun g => ⟨1, Subsingleton.elim _ g⟩)).1
  change Function.Surjective (FundamentalGroup.mapOfEq (DifferentialGeometry.Topology.VanKampen.subsetToAmbient U) rfl) at hs
  rw [mapOfEq_rfl] at hs
  exact surjective_at_other_basepoint (DifferentialGeometry.Topology.VanKampen.subsetToAmbient U)
    (PathConnectedSpace.somePath ⟨y.val, y.property.1⟩ x) hs

def inclusion {U V : Set X} (h : U ⊆ V) : C(U, V) :=
  ⟨fun x => ⟨x.val, h x.property⟩, continuous_subtype_val.subtype_mk _⟩

private def nestedHomeomorph {U V : Set X} (h : U ⊆ V) :
    {x : V | x.val ∈ U} ≃ₜ U where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, h x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Adding one simply connected open chart adds no fundamental-group
generator. Only a nonempty path-connected overlap is required. -/
theorem union_step {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    [PathConnectedSpace U] [SimplyConnectedSpace V]
    (hover : IsPathConnected (U ∩ V)) (x : U) :
    Function.Surjective (FundamentalGroup.map (inclusion (subset_union_left : U ⊆ U ∪ V)) x) := by
  let A : Set (↑(U ∪ V)) := Subtype.val ⁻¹' U
  let B : Set (↑(U ∪ V)) := Subtype.val ⁻¹' V
  let eA : A ≃ₜ U := nestedHomeomorph subset_union_left
  let eB : B ≃ₜ V := nestedHomeomorph subset_union_right
  let eAB : (↑(A ∩ B)) ≃ₜ (↑(U ∩ V)) :=
    nestedHomeomorph (inter_subset_left.trans subset_union_left)
  let : PathConnectedSpace A := eA.symm.surjective.pathConnectedSpace eA.symm.continuous
  let : SimplyConnectedSpace B := eB.toHomotopyEquiv.simplyConnectedSpace
  let : PathConnectedSpace (↑(U ∩ V)) := isPathConnected_iff_pathConnectedSpace.mp hover
  let : PathConnectedSpace (↑(A ∩ B)) :=
    eAB.symm.surjective.pathConnectedSpace eAB.symm.continuous
  have hcover : A ∪ B = univ := by
    ext p
    simp only [mem_union, mem_univ, iff_true]
    exact p.property
  have hs := openCover_left_surjective A B (hU.preimage continuous_subtype_val)
    (hV.preimage continuous_subtype_val) hcover (eA.symm x)
  intro g
  obtain ⟨q, hq⟩ := hs g
  refine ⟨FundamentalGroup.map (⟨eA, eA.continuous⟩ : C(A, U)) (eA.symm x) q, ?_⟩
  have hc := congrArg (fun h => h q)
    (map_comp (⟨eA, eA.continuous⟩ : C(A, U)) (inclusion (subset_union_left : U ⊆ U ∪ V)) (eA.symm x))
  exact hc.symm.trans hq

theorem map_id_apply (x : X) (g : FundamentalGroup X x) :
    FundamentalGroup.map (ContinuousMap.id X) x g = g := by
  rcases g with ⟨g⟩
  induction g using Path.Homotopic.Quotient.ind with
  | mk p => rfl

def region (U : Set X) (V : ℕ → Set X) : ℕ → Set X
  | 0 => U
  | n + 1 => region U V n ∪ V n

omit [TopologicalSpace X] in
theorem subset_region (U : Set X) (V : ℕ → Set X) (n : ℕ) : U ⊆ region U V n := by
  induction n with
  | zero => exact subset_rfl
  | succ n hn => exact hn.trans subset_union_left

theorem isOpen_region {U : Set X} {V : ℕ → Set X} (hU : IsOpen U) (n : ℕ)
    (hV : ∀ i < n, IsOpen (V i)) : IsOpen (region U V n) := by
  induction n with
  | zero => exact hU
  | succ n hn => exact (hn (fun i hi => hV i (by omega))).union (hV n (by omega))

variable [LocallyPathConnectedSpace X]

theorem pathConnected_region {U : Set X} {V : ℕ → Set X}
    (hdense : Dense U) (hU : IsOpen U) (hpc : IsPathConnected U) (n : ℕ)
    (hV : ∀ i < n, IsOpen (V i) ∧ IsSimplyConnected (V i) ∧ IsPathConnected (U ∩ V i)) :
    IsPathConnected (region U V n) := by
  induction n with
  | zero => exact hpc
  | succ n hn =>
      have hnV := hV n (by omega)
      have hover := CoreReembedding.ConnectedComplementFromCharts.pathConnected_enlarged_overlap
        hdense hnV.1 (isOpen_region hU n (fun i hi => (hV i (by omega)).1))
        (subset_region U V n) hnV.2.2
      exact (hn (fun i hi => hV i (by omega))).union hnV.2.1.isPathConnected hover.nonempty

/-- Finite normal-chart attachment proves surjectivity for the actual
inclusion. The hypotheses involve open sets and local path connectedness,
not a presentation or a surjectivity certificate. -/
theorem finite_region_surjective {U : Set X} {V : ℕ → Set X}
    (hdense : Dense U) (hU : IsOpen U) (hpc : IsPathConnected U) (n : ℕ)
    (hV : ∀ i < n, IsOpen (V i) ∧ IsSimplyConnected (V i) ∧ IsPathConnected (U ∩ V i))
    (x : U) :
    Function.Surjective (FundamentalGroup.map (inclusion (subset_region U V n)) x) := by
  induction n with
  | zero =>
      intro g
      exact ⟨g, map_id_apply x g⟩
  | succ n hn =>
      have hnV := hV n (by omega)
      have hprior := hn (fun i hi => hV i (by omega))
      have hopen := isOpen_region hU n (fun i hi => (hV i (by omega)).1)
      have hover := CoreReembedding.ConnectedComplementFromCharts.pathConnected_enlarged_overlap
        hdense hnV.1 hopen (subset_region U V n) hnV.2.2
      let : PathConnectedSpace (region U V n) := isPathConnected_iff_pathConnectedSpace.mp
        (pathConnected_region hdense hU hpc n (fun i hi => hV i (by omega)))
      let : SimplyConnectedSpace (V n) := hnV.2.1.simplyConnectedSpace
      have hstep := union_step hopen hnV.1 hover (inclusion (subset_region U V n) x)
      have he : (inclusion (subset_union_left : region U V n ⊆ region U V (n + 1))).comp
          (inclusion (subset_region U V n)) = inclusion (subset_region U V (n + 1)) := rfl
      rw [← he, map_comp]
      exact hstep.comp hprior

/-- Covering the surface by finitely many such actual normal charts gives
surjectivity onto the ambient fundamental group, at every complement point. -/
theorem finite_cover_surjective {U : Set X} {V : ℕ → Set X}
    (hdense : Dense U) (hU : IsOpen U) (hpc : IsPathConnected U) (n : ℕ)
    (hV : ∀ i < n, IsOpen (V i) ∧ IsSimplyConnected (V i) ∧ IsPathConnected (U ∩ V i))
    (hcover : region U V n = univ) (x : U) :
    Function.Surjective (FundamentalGroup.map (DifferentialGeometry.Topology.VanKampen.subsetToAmbient U) x) := by
  let j : C(region U V n, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let k : C(X, region U V n) := ⟨fun z => ⟨z, by rw [hcover]; trivial⟩,
    continuous_id.subtype_mk (fun z => by rw [hcover]; trivial)⟩
  let i := inclusion (subset_region U V n)
  intro g
  obtain ⟨q, hq⟩ := finite_region_surjective hdense hU hpc n hV x
    (FundamentalGroup.map k x.val g)
  refine ⟨q, ?_⟩
  change FundamentalGroup.map (j.comp i) x q = g
  rw [map_comp]
  change FundamentalGroup.map j (i x) (FundamentalGroup.map i x q) = g
  rw [hq]
  have he := congrArg (fun h => h g) (map_comp k j x.val)
  exact he.symm.trans (map_id_apply x.val g)

end Poincare4D.ComplementMeridians.FiniteNormalChartSurjectivity
