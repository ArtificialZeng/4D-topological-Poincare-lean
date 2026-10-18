import Poincare4D.Freedman.Smoothing.Microbundle.RelativeMapHomotopyLift
import Poincare4D.Freedman.Smoothing.OpenImmersion.FormalImmersionReverse

/-! A genuine stationary-neighbourhood consumer. Its local whole family is
constructed from the initial map and actual stationarity of the same H; no
local germ equivalence or relative lift is an input. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle

open Set Topology TopologicalSpace
open scoped ContinuousMap

variable {E A B T₀ T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace T₀] [TopologicalSpace T]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem exists_initialFamilyRepresentative
    (ξ : Microbundle E A T₀) (ζ : Microbundle E B T)
    (H : C(A × unitInterval, B)) (f₀ : C(A, B))
    (h₀ : ∀ a, H (a, 0) = f₀ a) (F₀ : BundleMapRepresentative ξ ζ f₀) :
    ∃ L : BundleMapRepresentative ξ (pullback ζ H)
        (⟨fun a ↦ (a, 0), continuous_id.prodMk continuous_const⟩ : C(A, A × unitInterval)),
      L.source = F₀.source ∧ ∀ x ∈ F₀.source, (L.toFun x).val.2 = F₀.toFun x := by
  let Ξ := pullback ζ H
  let i₀ : C(A, A × unitInterval) := ⟨fun a ↦ (a, 0), continuous_id.prodMk continuous_const⟩
  let J : BundleMapRepresentative (pullback ζ f₀) Ξ i₀ :=
    { source := univ
      open_source := isOpen_univ
      section_mem_source := fun _ ↦ mem_univ _
      toFun := fun z ↦ ⟨((z.val.1, 0), z.val.2), (h₀ z.val.1).trans z.property⟩
      continuousOn_toFun := (((continuous_fst.comp continuous_subtype_val).prodMk
        continuous_const).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk
        _ |>.continuousOn
      map_section := fun a ↦ by
        apply Subtype.ext
        exact Prod.ext rfl (congrArg ζ.sectionMap (h₀ a).symm)
      projection_eq := fun _ _ ↦ rfl
      fibre_injective := fun _ ↦ by
        intro x _ y _ heq
        apply Subtype.ext
        exact Prod.ext
          (congrArg (fun p : PullbackTotal ζ H ↦ p.val.1.1) heq)
          (congrArg (fun p : PullbackTotal ζ H ↦ p.val.2) heq) }
  let i := pullbackIdentityGermEquiv ξ
  let P := (F₀.pullback (ContinuousMap.id A) f₀ (fun _ ↦ rfl)).comp
    i.symm.toBundleMapRepresentative
  let Q : BundleMapRepresentative ξ Ξ i₀ := J.comp P
  let L := Q.restrict F₀.source F₀.open_source
    (fun x hx ↦ ⟨⟨mem_univ _, hx⟩, mem_univ _⟩) F₀.section_mem_source
  refine ⟨L, rfl, ?_⟩
  intro x hx
  exact congrArg Prod.snd
    (F₀.pullback_apply (ContinuousMap.id A) f₀ (fun _ ↦ rfl) (i.chart.symm x) hx)

private theorem exists_stationary_local_family
    (ξ : Microbundle E A T₀) (ζ : Microbundle E B T)
    (H : C(A × unitInterval, B)) (f₀ : C(A, B))
    (F₀ : BundleMapRepresentative ξ ζ f₀) (V : Opens A)
    (hstat : ∀ a ∈ V, ∀ t, H (a, t) = f₀ a) :
    ∃ e : GermEquiv
        (pullback (pullback ξ (⟨Subtype.val, continuous_subtype_val⟩ : C(V, A)))
          (ContinuousMap.fst : C(V × unitInterval, V)))
        (pullback (pullback ζ H) (intervalNeighbourhoodInclusion V)),
      ∀ p ∈ e.chart.source, p.val.2.val.2 ∈ F₀.source ∧
        (e.chart p).val.2.val.2 = F₀.toFun p.val.2.val.2 := by
  let k : C(V, A) := ⟨Subtype.val, continuous_subtype_val⟩
  let b : C(V × unitInterval, A) := k.comp ContinuousMap.fst
  let h : C(V × unitInterval, B) := H.comp (intervalNeighbourhoodInclusion V)
  have square (p : V × unitInterval) : f₀ (b p) = h p :=
    (hstat p.1.val p.1.property p.2).symm
  let L := F₀.pullback b h square
  obtain ⟨g, hsource, happly⟩ := L.exists_controlled_germEquiv
  let S := pullbackCompositionGermEquiv ξ k (ContinuousMap.fst : C(V × unitInterval, V))
  let D := pullbackCompositionGermEquiv ζ H (intervalNeighbourhoodInclusion V)
  let e := S.trans (g.trans D.symm)
  refine ⟨e, ?_⟩
  intro p hp
  have hg : S.chart p ∈ g.chart.source := hp.2.1
  have hF₀ : p.val.2.val.2 ∈ F₀.source := hsource hg
  refine ⟨hF₀, ?_⟩
  change (g.chart (S.chart p)).val.2 = F₀.toFun p.val.2.val.2
  exact (congrArg (fun z : PullbackTotal ζ h ↦ z.val.2) (happly _ hg)).trans
    (congrArg Prod.snd (F₀.pullback_apply b h square (S.chart p) hF₀))

/-- A fixed base homotopy lifts from F0 and is stationary near C whenever H is
stationary on an actual open V containing C. The local family and all its
domains are produced; no equivalence on V or desired relative output is input.
This is one-parameter stationary-neighbourhood lifting, not full Lees A. -/
theorem exists_stationary_neighbourhood_homotopyLift [T2Space A] [ParacompactSpace A]
    (ξ : Microbundle E A T₀) (ζ : Microbundle E B T)
    (H : C(A × unitInterval, B)) (f₀ : C(A, B))
    (h₀ : ∀ a, H (a, 0) = f₀ a) (F₀ : BundleMapRepresentative ξ ζ f₀)
    (C : Set A) (hC : IsClosed C) (V : Opens A) (hCV : C ⊆ V)
    (hstat : ∀ a ∈ V, ∀ t, H (a, t) = f₀ a) :
    ∃ F : BundleMapRepresentative
        (pullback ξ (ContinuousMap.fst : C(A × unitInterval, A))) ζ H,
      (∀ z ∈ F.source, z.val.1.2 = 0 → F.toFun z = F₀.toFun z.val.2) ∧
      (∃ W : Set T₀, IsOpen W ∧ (∀ a, ξ.sectionMap a ∈ W) ∧ W ⊆ F₀.source ∧
        ∀ x ∈ W, initialTotalMap ξ x ∈ F.source ∧
          F.toFun (initialTotalMap ξ x) = F₀.toFun x) ∧
      ∃ U : Set A, IsOpen U ∧ C ⊆ U ∧ U ⊆ V ∧
        ∀ z ∈ F.source, z.val.1.1 ∈ U →
          z.val.2 ∈ F₀.source ∧ F.toFun z = F₀.toFun z.val.2 := by
  let Ξ := pullback ζ H
  let i₀ : C(A, A × unitInterval) := ⟨fun a ↦ (a, 0), continuous_id.prodMk continuous_const⟩
  obtain ⟨L, hLs, hLv⟩ := exists_initialFamilyRepresentative ξ ζ H f₀ h₀ F₀
  obtain ⟨e, he⟩ := exists_stationary_local_family ξ ζ H f₀ F₀ V hstat
  have hcompat (p) (hp : p ∈ e.chart.source) (ht : p.val.1.2 = 0) :
      p.val.2.val.2 ∈ L.source ∧ (e.chart p).val.2 = L.toFun p.val.2.val.2 := by
    obtain ⟨hF₀, hval⟩ := he p hp
    have hL : p.val.2.val.2 ∈ L.source := hLs.symm ▸ hF₀
    have hξ : ξ.projection p.val.2.val.2 = p.val.1.1.val :=
      p.val.2.property.symm.trans (congrArg Subtype.val p.property.symm)
    have hpbase : (e.chart p).val.2.val.1 = (p.val.1.1.val, p.val.1.2) :=
      (e.chart p).property.symm.trans
        (congrArg (intervalNeighbourhoodInclusion V) (e.projection_eq p hp))
    refine ⟨hL, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · calc
        (e.chart p).val.2.val.1 = (p.val.1.1.val, 0) := by rw [hpbase, ht]
        _ = (ξ.projection p.val.2.val.2, 0) := by rw [hξ]
        _ = (L.toFun p.val.2.val.2).val.1 := (L.projection_eq _ hL).symm
    · exact hval.trans (hLv _ hF₀).symm
  obtain ⟨Ff, hface, ⟨W, hW, hsW, hWL, hWv⟩, U, hU, hCU, hUV, hlocal⟩ :=
    exists_relative_map_homotopyLift ξ Ξ L C hC V hCV e hcompat
  let P := (pullbackProjectionRepresentative ζ H).comp Ff
  let S := Ff.source ∩ {z | z.val.2 ∈ F₀.source}
  have hS : IsOpen S := Ff.open_source.inter
    (F₀.open_source.preimage (continuous_snd.comp continuous_subtype_val))
  let F : BundleMapRepresentative (pullback ξ ContinuousMap.fst) ζ H :=
    P.restrict S hS (fun _ hz ↦ ⟨hz.1, mem_univ _⟩)
      (fun p ↦ ⟨Ff.section_mem_source p, F₀.section_mem_source p.1⟩)
  have hv (z) (hz : z ∈ F.source) : z.val.2 ∈ F₀.source := hz.2
  have hfv (z) (hz : z ∈ F.source) (ht : z.val.1.2 = 0) :
      F.toFun z = F₀.toFun z.val.2 :=
    (congrArg (fun p : PullbackTotal ζ H ↦ p.val.2) (hface z hz.1 ht)).trans
      (hLv _ (hv z hz))
  refine ⟨F, hfv, ⟨W, hW, hsW, ?_, ?_⟩, U, hU, hCU, hUV, ?_⟩
  · exact fun x hx ↦ hLs ▸ hWL hx
  · intro x hx
    have hF₀ : x ∈ F₀.source := hLs ▸ hWL hx
    have hmem : initialTotalMap ξ x ∈ F.source := ⟨(hWv x hx).1, hF₀⟩
    exact ⟨hmem, hfv _ hmem rfl⟩
  · intro z hz hUz
    obtain ⟨hs, hval⟩ := hlocal z hz.1 hUz
    exact ⟨hv z hz, (congrArg (fun p : PullbackTotal ζ H ↦ p.val.2) hval).trans
      (he _ hs).2⟩

end PunctureSmoothing.Microbundle
