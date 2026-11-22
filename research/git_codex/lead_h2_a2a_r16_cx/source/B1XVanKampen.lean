import DifferentialGeometry.Topology.VanKampen.FullGroupoid
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.CategoryTheory.SingleObj

/-! The thin-overlap injection from the supplied differential-geometry source
`Topology/VanKampen/TorsionFreeCover.lean`, ported under the lane prefix because
its object is absent from the pinned path. It uses the compiled full groupoid
van Kampen pushout, with the original two cover maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Set
open scoped ContinuousMap

namespace Poincare4D.B1X

open DifferentialGeometry.Topology.VanKampen

private theorem exists_coherent_connectors
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] (f : C(Y, X)) (x₀ : X)
    (hY : ∀ y z : Y, Subsingleton (Path.Homotopic.Quotient y z)) :
    ∃ q : ∀ y : Y, FundamentalGroupoid.mk x₀ ⟶
        (FundamentalGroupoid.map f).obj (FundamentalGroupoid.mk y),
      ∀ (y z : Y) (p : Path.Homotopic.Quotient y z),
        q y ≫ (FundamentalGroupoid.map f).map
          (X := FundamentalGroupoid.mk y) (Y := FundamentalGroupoid.mk z) p = q z := by
  classical
  let r : ZerothHomotopy Y → Y := Quotient.out
  have hr (y : Y) : Joined (r (ZerothHomotopy.mk y)) y :=
    Quotient.exact (Quotient.out_eq (ZerothHomotopy.mk y))
  let a (y : Y) : FundamentalGroupoid.mk (r (ZerothHomotopy.mk y)) ⟶
      FundamentalGroupoid.mk y :=
    ⟦(hr y).somePath⟧
  let b (c : ZerothHomotopy Y) :
      FundamentalGroupoid.mk x₀ ⟶
        (FundamentalGroupoid.map f).obj (FundamentalGroupoid.mk (r c)) :=
    ⟦PathConnectedSpace.somePath x₀ (f (r c))⟧
  refine ⟨fun y ↦ b (ZerothHomotopy.mk y) ≫ (FundamentalGroupoid.map f).map (a y), ?_⟩
  intro y z p
  have hc : ZerothHomotopy.mk y = ZerothHomotopy.mk z :=
    ZerothHomotopy.sound p.out
  let e := congrArg (fun c ↦ FundamentalGroupoid.mk (r c)) hc
  have ha : a y ≫ (show FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk z from p) =
      eqToHom e ≫ a z := (hY _ _).elim _ _
  have hb : b (ZerothHomotopy.mk y) ≫ (FundamentalGroupoid.map f).map (eqToHom e) =
      b (ZerothHomotopy.mk z) := by
    have transport {c d : ZerothHomotopy Y} (h : c = d) :
        b c ≫ (FundamentalGroupoid.map f).map
          (eqToHom (congrArg (fun t ↦ FundamentalGroupoid.mk (r t)) h)) = b d := by
      cases h
      change b c ≫ (FundamentalGroupoid.map f).map
        (𝟙 (FundamentalGroupoid.mk (r c))) = b c
      rw [(FundamentalGroupoid.map f).map_id, Category.comp_id]
    exact transport hc
  dsimp only
  rw [Category.assoc, ← Functor.map_comp, ha, Functor.map_comp, ← Category.assoc, hb]

private def conjugationFunctor
    {C : Type*} [Groupoid C] (b : C) (q : ∀ x : C, b ⟶ x) :
    C ⥤ SingleObj (End b) where
  obj _ := SingleObj.star _
  map {x y} f := End.of (q x ≫ f ≫ Groupoid.inv (q y))
  map_id x := by
    apply End.homEquiv.injective
    change q x ≫ 𝟙 x ≫ Groupoid.inv (q x) = 𝟙 b
    simp
  map_comp {x y z} f g := by
    apply End.homEquiv.injective
    change q x ≫ (f ≫ g) ≫ Groupoid.inv (q z) =
      (q x ≫ f ≫ Groupoid.inv (q y)) ≫ (q y ≫ g ≫ Groupoid.inv (q z))
    simp [Category.assoc]

private def coboundaryFunctor
    {C G : Type*} [Category C] [Group G] (d : C → G) : C ⥤ SingleObj G where
  obj _ := SingleObj.star _
  map {x y} _ := (d y)⁻¹ * d x
  map_id x := by simp; rfl
  map_comp {x y z} f g := by
    change (d z)⁻¹ * d x = ((d z)⁻¹ * d y) * ((d y)⁻¹ * d x)
    simp [mul_assoc]


private def overlapRetractionWeight
    {X : Type*} [TopologicalSpace X] {U V : Set X} (x₀ : U)
    (q : ∀ x : FundamentalGroupoid U, FundamentalGroupoid.mk x₀ ⟶ x)
    (k : ∀ x : ↑(U ∩ V), FundamentalGroupoid.mk x₀ ⟶
      FundamentalGroupoid.mk (⟨x.val, x.property.1⟩ : U))
    (y : FundamentalGroupoid V) : FundamentalGroup U x₀ := by
  classical
  exact if hy : y.as.val ∈ U then
    End.of (q (FundamentalGroupoid.mk ⟨y.as.val, hy⟩) ≫
      Groupoid.inv (k ⟨y.as.val, hy, y.as.property⟩))
  else 1

private def overlapRetractionData
    {X : Type*} [TopologicalSpace X] {U V : Set X} (x₀ : U)
    (q : ∀ x : FundamentalGroupoid U, FundamentalGroupoid.mk x₀ ⟶ x)
    (k : ∀ x : ↑(U ∩ V), FundamentalGroupoid.mk x₀ ⟶
      FundamentalGroupoid.mk (⟨x.val, x.property.1⟩ : U))
    (hk : ∀ (x y : ↑(U ∩ V)) (p : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y),
      k x ≫ (FundamentalGroupoid.map (interToLeft U V)).map p = k y) :
    LocalFunctorData U V (SingleObj (FundamentalGroup U x₀)) where
  left := conjugationFunctor (FundamentalGroupoid.mk x₀) q
  right := coboundaryFunctor (overlapRetractionWeight x₀ q k)
  compatibility := by
    classical
    apply Functor.hext
    · intro x; rfl
    · intro x y p
      apply heq_of_eq
      apply End.homEquiv.injective
      change q ((FundamentalGroupoid.map (interToLeft U V)).obj x) ≫
          (FundamentalGroupoid.map (interToLeft U V)).map p ≫
            Groupoid.inv (q ((FundamentalGroupoid.map (interToLeft U V)).obj y)) =
        (((overlapRetractionWeight x₀ q k
          ((FundamentalGroupoid.map (interToRight U V)).obj y))⁻¹) *
        overlapRetractionWeight x₀ q k
          ((FundamentalGroupoid.map (interToRight U V)).obj x)).toArrow
      have hx : x.as.val ∈ U := x.as.property.1
      have hy : y.as.val ∈ U := y.as.property.1
      simp only [overlapRetractionWeight, FundamentalGroupoid.map, interToRight,
        ContinuousMap.coe_mk, hy, hx, ↓reduceDIte]
      change q (FundamentalGroupoid.mk (⟨x.as.val, hx⟩ : U)) ≫
          (FundamentalGroupoid.map (interToLeft U V)).map p ≫
            Groupoid.inv (q (FundamentalGroupoid.mk (⟨y.as.val, hy⟩ : U))) =
        (q (FundamentalGroupoid.mk (⟨x.as.val, hx⟩ : U)) ≫ Groupoid.inv (k x.as)) ≫
          Groupoid.inv
            (q (FundamentalGroupoid.mk (⟨y.as.val, hy⟩ : U)) ≫ Groupoid.inv (k y.as))
      rw [← hk x.as y.as p]
      simp [Category.assoc]

theorem injective_fundamentalGroup_map_of_open_cover_of_overlap_components
    {X : Type*} [TopologicalSpace X] (U V : Set X) [PathConnectedSpace U]
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hsc : ∀ x y : ↑(U ∩ V), Subsingleton (Path.Homotopic.Quotient x y)) (x₀ : U) :
    Function.Injective (FundamentalGroup.map (subsetToAmbient U) x₀) := by
  obtain ⟨k, hk⟩ := exists_coherent_connectors (interToLeft U V) x₀ hsc
  let q (x : FundamentalGroupoid U) : FundamentalGroupoid.mk x₀ ⟶ x :=
    ⟦PathConnectedSpace.somePath x₀ x.as⟧
  let F := overlapRetractionData x₀ q k hk
  let L := F.extension hU hV hcover
  have hL (p : FundamentalGroup U x₀) :
      (L.map ((FundamentalGroupoid.map (subsetToAmbient U)).map p.toArrow)).toArrow =
        q (FundamentalGroupoid.mk x₀) ≫ p.toArrow ≫
          Groupoid.inv (q (FundamentalGroupoid.mk x₀)) := by
    have he := eq_of_heq
      (Functor.hcongr_hom (F.extension_comp_left hU hV hcover) p.toArrow)
    exact congrArg (fun a : FundamentalGroup U x₀ => a.toArrow) he
  intro p r h
  have he := congrArg
    (fun a : FundamentalGroup X x₀.val => (L.map a.toArrow).toArrow) h
  change (L.map ((FundamentalGroupoid.map (subsetToAmbient U)).map p.toArrow)).toArrow =
    (L.map ((FundamentalGroupoid.map (subsetToAmbient U)).map r.toArrow)).toArrow at he
  rw [hL, hL] at he
  have he' := congrArg
    (fun s : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x₀ =>
      Groupoid.inv (q (FundamentalGroupoid.mk x₀)) ≫ s ≫ q (FundamentalGroupoid.mk x₀)) he
  apply End.homEquiv.injective
  simpa [Category.assoc] using he'

end Poincare4D.B1X
