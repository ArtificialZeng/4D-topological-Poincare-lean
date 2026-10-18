import Poincare4D.Freedman.Smoothing.Microbundle.RelativeInitialTransport
import Poincare4D.Freedman.Smoothing.Microbundle.InitialFaceHomotopyLift

/-! The actual prescribed-family consumer. Controlled inversion of the
normalized transport, together with initial fibre injectivity, recovers the
given local whole family, with actual domains and the initial germ retained. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle

open Set Topology TopologicalSpace
open scoped ContinuousMap

variable {E A T₀ T : Type*}
  [TopologicalSpace A] [TopologicalSpace T₀] [TopologicalSpace T]

section Topological

variable [TopologicalSpace E] [Zero E]

/-- The literal restriction point of a constant family, retaining its entire
original physical point and all base coordinates. -/
def localConstantFamilyPoint (ξ : Microbundle E A T₀) (V : Opens A)
    (z : PullbackTotal ξ (ContinuousMap.fst : C(A × unitInterval, A)))
    (hz : z.val.1.1 ∈ V) :
    PullbackTotal (pullback ξ (⟨Subtype.val, continuous_subtype_val⟩ : C(V, A)))
      (ContinuousMap.fst : C(V × unitInterval, V)) :=
  ⟨((⟨z.val.1.1, hz⟩, z.val.1.2), ⟨(⟨z.val.1.1, hz⟩, z.val.2), z.property⟩), rfl⟩

end Topological

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Lift an initial microbundle map to the given family, retaining a prescribed
local whole family on a produced neighbourhood of C. The initial compatibility
is on actual local representative sources at time zero. The output includes
both exact whole-source initial agreement and a common open neighbourhood of
the entire original section; it does not assert containment of all F0.source.
This is the one-parameter neighbourhood-relative result, not the full horn
version of Lees' Theorem A. -/
theorem exists_relative_map_homotopyLift [T2Space A] [ParacompactSpace A]
    (ξ : Microbundle E A T₀) (η : Microbundle E (A × unitInterval) T)
    (F₀ : BundleMapRepresentative ξ η
      (⟨fun a ↦ (a, 0), continuous_id.prodMk continuous_const⟩ : C(A, A × unitInterval)))
    (C : Set A) (hC : IsClosed C) (V : Opens A) (hCV : C ⊆ V)
    (e : GermEquiv
      (pullback (pullback ξ (⟨Subtype.val, continuous_subtype_val⟩ : C(V, A)))
        (ContinuousMap.fst : C(V × unitInterval, V)))
      (pullback η (intervalNeighbourhoodInclusion V)))
    (hcompat : ∀ p ∈ e.chart.source, p.val.1.2 = 0 →
      p.val.2.val.2 ∈ F₀.source ∧ (e.chart p).val.2 = F₀.toFun p.val.2.val.2) :
    ∃ F : BundleMapRepresentative
        (pullback ξ (ContinuousMap.fst : C(A × unitInterval, A))) η
        (ContinuousMap.id (A × unitInterval)),
      (∀ z ∈ F.source, z.val.1.2 = 0 → F.toFun z = F₀.toFun z.val.2) ∧
      (∃ W : Set T₀, IsOpen W ∧ (∀ a, ξ.sectionMap a ∈ W) ∧ W ⊆ F₀.source ∧
        ∀ x ∈ W, initialTotalMap ξ x ∈ F.source ∧
          F.toFun (initialTotalMap ξ x) = F₀.toFun x) ∧
      ∃ U : Set A, IsOpen U ∧ C ⊆ U ∧ ∃ hUV : U ⊆ V,
        ∀ z ∈ F.source, ∀ hz : z.val.1.1 ∈ U,
          localConstantFamilyPoint ξ V z (hUV hz) ∈ e.chart.source ∧
          F.toFun z = (e.chart (localConstantFamilyPoint ξ V z (hUV hz))).val.2 := by
  let pr : C(A × unitInterval, A) := ContinuousMap.fst
  let Δ := pullback ξ pr
  let zero : C(A × unitInterval, A × unitInterval) :=
    initialFamily (ContinuousMap.id (A × unitInterval))
  let ξV := pullback ξ (⟨Subtype.val, continuous_subtype_val⟩ : C(V, A))
  obtain ⟨R, hfix, U, hU, hCU, hUV, hrel⟩ :=
    exists_relative_fixedZero_transport η C hC V hCV ξV e
  let i := pullbackIdentityGermEquiv η
  let P : BundleMapRepresentative η (pullback η zero)
      (ContinuousMap.id (A × unitInterval)) :=
    (R.pullback (ContinuousMap.id _) zero (fun _ ↦ rfl)).comp
      i.symm.toBundleMapRepresentative
  obtain ⟨g, hsource, happly⟩ := P.exists_controlled_germEquiv
  let J := F₀.pullback pr zero (fun _ ↦ rfl)
  let F : BundleMapRepresentative Δ η (ContinuousMap.id (A × unitInterval)) :=
    g.symm.toBundleMapRepresentative.comp J
  have hgraph (z : PullbackTotal ξ pr) (hz : z ∈ F.source) :
      F.toFun z ∈ R.source ∧ R.toFun (F.toFun z) = F₀.toFun z.val.2 := by
    let w := F.toFun z
    have hw : w ∈ g.chart.source := g.chart.map_target hz.2
    have hwR : w ∈ R.source := (hsource hw).2
    have hgw : g.chart w = J.toFun z := g.chart.right_inv hz.2
    have hP : (P.toFun w).val.2 = R.toFun w := by
      exact congrArg Prod.snd
        (R.pullback_apply (ContinuousMap.id _) zero (fun _ ↦ rfl) (i.chart.symm w) hwR)
    have hJ : (J.toFun z).val.2 = F₀.toFun z.val.2 :=
      congrArg Prod.snd (F₀.pullback_apply pr zero (fun _ ↦ rfl) z hz.1)
    exact ⟨hwR, hP.symm.trans
      ((congrArg (fun p : PullbackTotal η zero ↦ p.val.2)
        ((happly w hw).symm.trans hgw)).trans hJ)⟩
  have hface (z : PullbackTotal ξ pr) (hz : z ∈ F.source) (ht : z.val.1.2 = 0) :
      F.toFun z = F₀.toFun z.val.2 := by
    obtain ⟨hw, heq⟩ := hgraph z hz
    have htime : (η.projection (F.toFun z)).2 = 0 :=
      (congrArg (fun p : A × unitInterval ↦ p.2) (F.projection_eq z hz)).trans ht
    exact (hfix (F.toFun z) hw htime).symm.trans heq
  let W : Set T₀ := F₀.source ∩ initialTotalMap ξ ⁻¹' F.source
  have hW : IsOpen W := F₀.open_source.inter
    (F.open_source.preimage (initialTotalMap ξ).continuous)
  have hsW (a : A) : ξ.sectionMap a ∈ W := by
    have hi : initialTotalMap ξ (ξ.sectionMap a) = Δ.sectionMap (a, 0) := by
      apply Subtype.ext
      change ((ξ.projection (ξ.sectionMap a), (0 : unitInterval)), ξ.sectionMap a) =
        ((a, 0), ξ.sectionMap a)
      rw [ξ.projection_section]
    refine ⟨F₀.section_mem_source a, ?_⟩
    change initialTotalMap ξ (ξ.sectionMap a) ∈ F.source
    rw [hi]
    exact F.section_mem_source (a, 0)
  refine ⟨F, hface, ⟨W, hW, hsW, inter_subset_left, ?_⟩,
    U, hU, hCU, hUV, ?_⟩
  · intro x hx
    exact ⟨hx.2, hface (initialTotalMap ξ x) hx.2 rfl⟩
  · intro z hz hUz
    let w := F.toFun z
    have hp : η.projection w = z.val.1 := F.projection_eq z hz
    have hUw : (η.projection w).1 ∈ U :=
      (congrArg (fun p : A × unitInterval ↦ p.1) hp).symm ▸ hUz
    obtain ⟨hwR, hRw⟩ := hgraph z hz
    obtain ⟨het, hes, hval⟩ := hrel w hwR hUw
    let p := localFamilyPoint η V w (hUV hUw)
    let q := e.chart.symm p
    let q₀ := constantFamilyAtTime ξV 0 q
    have hq : q ∈ e.chart.source := e.chart.map_target het
    have hq₀ : q₀ ∈ e.chart.source := hes
    obtain ⟨huF₀, hcomp⟩ := hcompat q₀ hq₀ rfl
    have hbase : q.val.1 = p.val.1 := e.symm.projection_eq p het
    let u : T₀ := q.val.2.val.2
    have hqu : q.val.1.1 = q.val.2.val.1 := q.property
    have hup : ξ.projection u = z.val.1.1 := by
      have hu : (q.val.2.val.1 : A) = ξ.projection u := q.val.2.property
      exact hu.symm.trans ((congrArg Subtype.val hqu.symm).trans
        ((congrArg (fun p : V × unitInterval ↦ p.1.val) hbase).trans
          (congrArg (fun p : A × unitInterval ↦ p.1) hp)))
    have huf : F₀.toFun u = F₀.toFun z.val.2 := hcomp.symm.trans (hval.symm.trans hRw)
    have hux : u = z.val.2 := F₀.fibre_injective z.val.1.1
      ⟨huF₀, hup⟩ ⟨hz.1, z.property.symm⟩ huf
    let l := localConstantFamilyPoint ξ V z (hUV hUz)
    have hpl : p.val.1 = l.val.1 := by
      apply Prod.ext
      · exact Subtype.ext (congrArg (fun p : A × unitInterval ↦ p.1) hp)
      · exact congrArg (fun p : A × unitInterval ↦ p.2) hp
    have hql : q = l := by
      apply Subtype.ext
      apply Prod.ext
      · exact hbase.trans hpl
      · apply Subtype.ext
        exact Prod.ext (hqu.symm.trans (congrArg Prod.fst (hbase.trans hpl))) hux
    have hls : l ∈ e.chart.source := hql ▸ hq
    refine ⟨hls, ?_⟩
    have hv := congrArg
      (fun p : PullbackTotal η (intervalNeighbourhoodInclusion V) ↦ p.val.2)
      (e.chart.right_inv het)
    change (e.chart q).val.2 = w at hv
    rw [hql] at hv
    exact hv.symm

end PunctureSmoothing.Microbundle
