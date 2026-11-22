import I4XDrillingCover
import I4XCavityCut
import DifferentialGeometry.Topology.FundamentalGroup.Product
import DifferentialGeometry.Topology.FundamentalGroup.HomotopyEquiv

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open DifferentialGeometry.Topology.VanKampen

/-- In a connected locally path-connected space, the exterior in a two-open
cover is path connected if the overlap is path connected and inhabited. -/
theorem cover_left_pathConnected {Z : Type} [TopologicalSpace Z] [PreconnectedSpace Z]
    [LocallyPathConnectedSpace Z] (A B : Set Z) (hA : IsOpen A) (hB : IsOpen B)
    (hu : A ∪ B = univ) (z : Z) (hz : z ∈ A ∩ B)
    [PathConnectedSpace (↑(A ∩ B))] : PathConnectedSpace A := by
  let : LocallyPathConnectedSpace A := hA.locallyPathConnectedSpace
  let a : A := ⟨z, hz.1⟩
  let C := connectedComponent a
  let C' : Set Z := Subtype.val '' C
  let D : Set Z := Subtype.val '' Cᶜ
  have hC' : IsOpen C' := hA.isOpenMap_subtype_val C isOpen_connectedComponent
  have hD : IsOpen D := hA.isOpenMap_subtype_val _ isClosed_connectedComponent.isOpen_compl
  have hs : A ∩ B ⊆ C' := by
    intro x hx
    let i := inc (A ∩ B) A inter_subset_left
    have hp := (PathConnectedSpace.joined (⟨z, hz⟩ : (↑(A ∩ B))) ⟨x, hx⟩).map i.continuous
    exact ⟨⟨x, hx.1⟩, pathComponent_subset_component a hp, rfl⟩
  have hDc : (C' ∪ B)ᶜ = D := by
    ext x
    constructor
    · intro hx
      have hxsplit : x ∈ A ∪ B := hu.symm.subset (mem_univ x)
      have hxA := hxsplit.resolve_right (fun hb => hx (Or.inr hb))
      exact ⟨⟨x, hxA⟩, fun hc => hx (Or.inl ⟨_, hc, rfl⟩), rfl⟩
    · rintro ⟨y, hy, rfl⟩ h
      have hn : y.val ∉ C' := by
        rintro ⟨w, hw, he⟩
        exact hy (Subtype.ext he ▸ hw)
      exact h.elim hn (fun hb => hn (hs ⟨y.property, hb⟩))
  have hcl : IsClopen (C' ∪ B) := ⟨isOpen_compl_iff.mp (hDc ▸ hD), hC'.union hB⟩
  have hall := hcl.eq_univ (⟨z, Or.inr hz.2⟩ : (C' ∪ B).Nonempty)
  have hmem (y : A) : y ∈ C := by
    have hh : y.val ∈ C' ∪ B := hall.symm.subset (mem_univ y.val)
    have hy : y.val ∈ C' := hh.elim id (fun hb => hs ⟨y.property, hb⟩)
    obtain ⟨w, hw, he⟩ := hy
    exact Subtype.ext he ▸ hw
  exact ⟨⟨a⟩, fun p q =>
    ((connectedComponent_eq_iff_joined a p).mp (connectedComponent_eq (hmem p))).symm.trans
      ((connectedComponent_eq_iff_joined a q).mp (connectedComponent_eq (hmem q)))⟩

private theorem pi1_map_comp {A B C : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (g : C(B,C)) (f : C(A,B)) (a : A) :
    FundamentalGroup.map (g.comp f) a =
      (FundamentalGroup.map g (f a)).comp (FundamentalGroup.map f a) := by
  ext p
  exact Path.Homotopic.Quotient.map_comp

/-- Projection to the longitudinal coordinate of a product chart induces an
isomorphism when the normal fiber is simply connected. -/
theorem pi1_bijective_longitudinal_projection {A F L : Type}
    [TopologicalSpace A] [TopologicalSpace F] [TopologicalSpace L] [SimplyConnectedSpace F]
    (e : A ≃ₜ F × L) (a : A) :
    Bijective (FundamentalGroup.map (ContinuousMap.snd.comp e.toHomotopyEquiv.toFun) a) := by
  let f := e.toHomotopyEquiv.toFun
  have he := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv e.toHomotopyEquiv a (e a) rfl
  have heq : (FundamentalGroup.mapOfEq f (rfl : f a = e a) :
        FundamentalGroup A a → FundamentalGroup (F × L) (e a)) = FundamentalGroup.map f a := by
    funext p
    exact eq_of_heq (fundamentalGroup_mapOfEq_heq_map f a (e a) rfl p)
  have hf : Bijective (FundamentalGroup.map f a) := heq ▸ he
  have hg : Bijective (FundamentalGroup.map (ContinuousMap.snd : C(F × L,L)) (f a)) :=
    (fundamentalGroupProdRightEquivOfSimplyConnected (e a).1 (e a).2).bijective
  rw [pi1_map_comp]
  exact hg.comp hf

theorem overlap_right_iso_of_product_charts {Z F G L : Type}
    [TopologicalSpace Z] [TopologicalSpace F] [TopologicalSpace G] [TopologicalSpace L]
    [SimplyConnectedSpace F] [SimplyConnectedSpace G] {A B : Set Z}
    (z : Z) (hz : z ∈ A ∩ B) (e : (↑(A ∩ B)) ≃ₜ F × L) (f : B ≃ₜ G × L)
    (h : ∀ x : (↑(A ∩ B)), (e x).2 = (f (interToRight A B x)).2) :
    Bijective (fundamentalGroupInterToRight A B z hz) := by
  let a := overlapBasepoint A B z hz
  let i := interToRight A B
  let p := ContinuousMap.snd.comp f.toHomotopyEquiv.toFun
  let q := ContinuousMap.snd.comp e.toHomotopyEquiv.toFun
  have hq : p.comp i = q := ContinuousMap.ext (fun x => (h x).symm)
  have hcomp : Bijective (FundamentalGroup.map (p.comp i) a) := by
    rw [hq]
    exact pi1_bijective_longitudinal_projection e a
  rw [pi1_map_comp] at hcomp
  have hp := pi1_bijective_longitudinal_projection f (i a)
  have hi : Bijective (FundamentalGroup.map i a) := by
    refine ⟨fun _ _ he => hcomp.1 (congrArg (FundamentalGroup.map p (i a)) he), ?_⟩
    intro y
    obtain ⟨x, hx⟩ := hcomp.2 (FundamentalGroup.map p (i a) y)
    exact ⟨x, hp.1 hx⟩
  let j := fundamentalGroupInterToRight A B z hz
  have heq : (j : FundamentalGroup (↑(A ∩ B)) a → FundamentalGroup B (i a)) =
      FundamentalGroup.map i a := by
    funext c
    change FundamentalGroup.mapOfEq i (interToRight_overlapBasepoint A B z hz) c = _
    exact eq_of_heq (fundamentalGroup_mapOfEq_heq_map i a
      (rightBasepoint B z hz.2) (interToRight_overlapBasepoint A B z hz) c)
  exact heq.symm ▸ hi

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

theorem admissibleObstructedTail_of_detected_cut_cover (R : OriginalRealization U)
    {d m n h : ℕ} {X : Set (W U)} (N : NeatFrontier U X) (ht : TailInput R d m n h X)
    (g : W U → ℝ) (H : InteriorCutFunction X g) (hK : IsCompact {x | g x ≤ 0})
    (D : DrillingOpenCover (cutTail X g) X inter_subset_left)
    {L : Type} [TopologicalSpace L] [Nonempty L] (map : C(L, X)) (hmap : ∀ a, g (map a).val = 0)
    (a : integralSingularHomology 1 L) (ha : integralSingularHomologyMap 1 map a ≠ 0) :
    AdmissibleObstructedTail R d :=
  admissibleObstructedTail_of_detected_cut R N ht g H hK
    (fun y z _ => drillingCover_joined D y z) (drillingCover_reflectsPathHomotopy D) map hmap a ha

end Poincare4D.H1.Handle.I4X
