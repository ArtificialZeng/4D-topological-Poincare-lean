import I3CLoopPresentation
import H1I2LocalNeat
import Mathlib.Analysis.Convex.Contractible

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- Two paths lying in the indicated set are homotopic in the whole ambient
space. The homotopy is allowed to leave the small set. -/
def PathsAgreeIn {A : Type*} [TopologicalSpace A] (V : Set A) : Prop :=
  ∀ {a b : A} (p q : Path a b), range p ⊆ V → range q ⊆ V → p.Homotopic q

theorem PathsAgreeIn.mono {A : Type*} [TopologicalSpace A] {V Q : Set A}
    (h : PathsAgreeIn Q) (hV : V ⊆ Q) : PathsAgreeIn V :=
  fun p q hp hq => h p q (hp.trans hV) (hq.trans hV)

theorem capped_contractible_neighborhood (x : W U) {B : Set (W U)} (hB : IsOpen B) (hxB : x ∈ B) :
    ∃ O : Set (W U), IsOpen O ∧ x ∈ O ∧ O ⊆ B ∧ ContractibleSpace O := by
  let H := ModelProd Euclidean4 (EuclideanHalfSpace 1)
  let E := Euclidean4 × EuclideanSpace ℝ (Fin 1)
  let p : H → E := Prod.map id Subtype.val
  let S : Set E := univ ×ˢ {z | 0 ≤ z 0}
  let φ := chartAt H x
  have hx : x ∈ φ.source := mem_chart_source H x
  let Q := φ.target ∩ φ.symm ⁻¹' B
  have hQ : IsOpen Q := φ.isOpen_inter_preimage_symm hB
  have hxQ : φ x ∈ Q :=
    ⟨φ.map_source hx, by change φ.symm (φ x) ∈ B; rwa [φ.left_inv hx]⟩
  have hp : IsInducing p := IsInducing.id.prodMap IsInducing.subtypeVal
  obtain ⟨G, hG, hGQ⟩ := hp.isOpen_iff.mp hQ
  have hxG : p (φ x) ∈ G := by change φ x ∈ p ⁻¹' G; rwa [hGQ]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hG (p (φ x)) hxG
  let K := ball (p (φ x)) ε
  let V : Set H := p ⁻¹' K
  have hV : IsOpen V := isOpen_ball.preimage hp.continuous
  have hVQ : V ⊆ Q := hGQ ▸ preimage_mono hball
  have hVT : V ⊆ φ.target := hVQ.trans inter_subset_left
  have hxV : φ x ∈ V := mem_ball_self hε
  let O := φ.source ∩ φ ⁻¹' V
  have hO : IsOpen O := φ.isOpen_inter_preimage hV
  have hOB : O ⊆ B := by
    intro y hy
    have h := (hVQ hy.2).2
    change φ.symm (φ y) ∈ B at h
    rwa [φ.left_inv hy.1] at h
  let e : O ≃ₜ V := {
    toFun := fun y => ⟨φ y.val, y.property.2⟩
    invFun := fun y => ⟨φ.symm y.val, φ.map_target (hVT y.property),
      by
        change φ (φ.symm y.val) ∈ V
        rw [φ.right_inv (hVT y.property)]
        exact y.property⟩
    left_inv := fun y => Subtype.ext (φ.left_inv y.property.1)
    right_inv := fun y => Subtype.ext (φ.right_inv (hVT y.property))
    continuous_toFun := (φ.continuousOn.comp_continuous continuous_subtype_val
      (fun y => y.property.1)).subtype_mk _
    continuous_invFun := (φ.symm.continuousOn.comp_continuous continuous_subtype_val
      (fun y => hVT y.property)).subtype_mk _ }
  let e' : V ≃ₜ ↥(S ∩ K) := {
    toFun := fun y => ⟨p y.val, ⟨mem_univ _, y.val.2.property⟩, y.property⟩
    invFun := fun y => ⟨(y.val.1,⟨y.val.2,y.property.1.2⟩), y.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (hp.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun :=
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)).subtype_mk _ }
  have hS : Convex ℝ S := convex_univ.prod EuclideanHalfSpace.convex
  let : ContractibleSpace ↥(S ∩ K) :=
    (hS.inter (convex_ball _ _)).contractibleSpace ⟨p (φ x), ⟨mem_univ _, (φ x).2.property⟩, hxV⟩
  exact ⟨O,hO,⟨hx,hxV⟩,hOB,(e.trans e').contractibleSpace⟩

theorem neat_open_paths_agree {X : Set (W U)} (N : NeatFrontier U X) (x : X)
    {G : Set X} (hG : IsOpen G) (hxG : x ∈ G) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ G ∧ PathsAgreeIn V := by
  obtain ⟨B,hB,hGB⟩ := isOpen_induced_iff.mp hG
  have hxB : x.val ∈ B := by change x ∈ Subtype.val ⁻¹' B; rwa [hGB]
  obtain ⟨O,hO,hxO,r,hr,hfix⟩ := H1I2.neat_hasLocalRetraction N x
  obtain ⟨D,hD,hxD,hDO,hCtr⟩ := capped_contractible_neighborhood x.val (hO.inter hB) ⟨hxO,hxB⟩
  let V : Set X := Subtype.val ⁻¹' D
  refine ⟨V,hD.preimage continuous_subtype_val,hxD,?_,?_⟩
  · intro y hy
    rw [← hGB]
    exact (hDO hy).2
  · intro a b p q hp hq
    have ha : a.val ∈ D := hp ⟨0,p.source⟩
    have hb : b.val ∈ D := hp ⟨1,p.target⟩
    let p' : Path (⟨a.val,ha⟩ : D) ⟨b.val,hb⟩ :=
      ⟨⟨fun t => ⟨(p t).val,hp (mem_range_self t)⟩,
        (continuous_subtype_val.comp p.continuous).subtype_mk _⟩,
        Subtype.ext (congrArg (fun x : X => x.val) p.source),
        Subtype.ext (congrArg (fun x : X => x.val) p.target)⟩
    let q' : Path (⟨a.val,ha⟩ : D) ⟨b.val,hb⟩ :=
      ⟨⟨fun t => ⟨(q t).val,hq (mem_range_self t)⟩,
        (continuous_subtype_val.comp q.continuous).subtype_mk _⟩,
        Subtype.ext (congrArg (fun x : X => x.val) q.source),
        Subtype.ext (congrArg (fun x : X => x.val) q.target)⟩
    let f : C(D,X) := ⟨fun d => r ⟨d.val,(hDO d.property).1⟩,
      hr.comp (continuous_subtype_val.subtype_mk _)⟩
    let := hCtr
    have ea : a = f ⟨a.val,ha⟩ := Subtype.ext (hfix ⟨a.val,(hDO ha).1⟩ a.property).symm
    have eb : b = f ⟨b.val,hb⟩ := Subtype.ext (hfix ⟨b.val,(hDO hb).1⟩ b.property).symm
    obtain ⟨h⟩ := (SimplyConnectedSpace.paths_homotopic p' q').map f
    refine ⟨(h.pathCast ea eb).cast ?_ ?_⟩
    · apply Path.ext
      funext t
      exact Subtype.ext (hfix ⟨(p t).val,(hDO (hp (mem_range_self t))).1⟩ (p t).property)
    · apply Path.ext
      funext t
      exact Subtype.ext (hfix ⟨(q t).val,(hDO (hq (mem_range_self t))).1⟩ (q t).property)

end Poincare4D.H1.Handle.I3C
