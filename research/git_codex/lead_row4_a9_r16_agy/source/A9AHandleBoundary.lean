import R3v2GeometryCharts
import DifferentialGeometry.Topology.InvarianceOfDomainManifold
import Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions

/-!
# A9AHandleBoundary: Boundary invariance-of-domain lemmas for `CompactHandle`

Proves that no point on `∂(CompactHandle q)` belongs to any Euclidean open chart
`OpenPartialHomeomorph (CompactHandle q) FourSpace`, and that `ActualTreeRegions.cap`
sends every unglued point of the child normal boundary `‖y.2‖ = normalRadius` to the
parent boundary `∂(CompactHandle n)`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.A9A
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CassonDesignRealization.ArbitraryFinite (CompactHandle finitePair)
open CassonDesignRealization.ArbitraryTree (cap capCoordinates isClosedEmbedding_cap)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open Poincare4D.Thm51Rows34.R2

def handleCoords (q : ℕ) (y : CompactHandle q) : ℂ × ℂ := ((y.1 : ℂ), (y.2 : ℂ))

theorem handleCoords_injective (q : ℕ) : Injective (handleCoords q) := by
  intro x y h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

theorem handleCoords_continuous (q : ℕ) : Continuous (handleCoords q) :=
  continuous_subtype_val.prodMap continuous_subtype_val

def handleInteriorChart (q : ℕ) : OpenPartialHomeomorph (CompactHandle q) FourSpace :=
  (r2_diskChart (outerRadius q) (outerRadius_pos q)).prod
    (r2_diskChart normalRadius (by norm_num [normalRadius]))

theorem mem_handleInteriorChart_source {q : ℕ} (x : CompactHandle q) :
    x ∈ (handleInteriorChart q).source ↔ ‖(x.1 : ℂ)‖ < outerRadius q ∧ ‖(x.2 : ℂ)‖ < normalRadius :=
  and_congr (r2_diskChart_source _ _ _) (r2_diskChart_source _ _ _)

/-- No boundary point of `CompactHandle q` lies in the source of any 4D Euclidean chart. -/
theorem handle_no_open_chart_at_boundary (q : ℕ) (x : CompactHandle q)
    (hb : ‖(x.1 : ℂ)‖ = outerRadius q ∨ ‖(x.2 : ℂ)‖ = normalRadius)
    (c : OpenPartialHomeomorph (CompactHandle q) FourSpace) : x ∉ c.source := by
  intro hx
  let U := c.target
  let g : ℂ × ℂ → ℂ × ℂ := handleCoords q ∘ c.symm
  have hg : ContinuousOn g U := (handleCoords_continuous q).comp_continuousOn c.continuousOn_symm
  have hi : InjOn g U := fun u hu v hv h =>
    c.symm.injOn hu hv (handleCoords_injective q h)
  have hopen : IsOpen (g '' U) :=
    invariance_of_domain_isOpen_image_of_finrank_eq rfl c.open_target hg hi
  have hmem : handleCoords q x ∈ g '' U := ⟨c x, c.map_source hx, by simp [g, c.left_inv hx]⟩
  have hsub : g '' U ⊆ closedBall (0 : ℂ) (outerRadius q) ×ˢ closedBall (0 : ℂ) normalRadius := by
    rintro _ ⟨u, -, rfl⟩
    exact ⟨(c.symm u).1.property, (c.symm u).2.property⟩
  have hint : handleCoords q x ∈ interior (closedBall (0 : ℂ) (outerRadius q) ×ˢ
      closedBall (0 : ℂ) normalRadius) :=
    interior_mono hsub (hopen.interior_eq.symm ▸ hmem)
  rw [interior_prod_eq, interior_closedBall _ (outerRadius_pos q).ne',
    interior_closedBall _ (by norm_num [normalRadius] : normalRadius ≠ 0)] at hint
  have h1 : ‖(x.1 : ℂ)‖ < outerRadius q := mem_ball_zero_iff.mp hint.1
  have h2 : ‖(x.2 : ℂ)‖ < normalRadius := mem_ball_zero_iff.mp hint.2
  rcases hb with h | h <;> linarith

private theorem isOpen_adjunctionCell_image {A B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
    (i : A → B) (φ : A → X) {T : Set B} (hT : IsOpen T) (hTi : Disjoint T (range i)) :
    IsOpen (adjunctionCell i φ '' T) := by
  rw [← (isQuotientMap_adjunctionMk i φ).isOpen_preimage]
  have hsat : ∀ a b, adjunctionRel i φ a b → a ∉ Sum.inl '' T ∧ b ∉ Sum.inl '' T := by
    rintro a b ⟨x, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · refine ⟨?_, fun ⟨_, _, h⟩ => Sum.inl_ne_inr h⟩
      rintro ⟨t, ht, he⟩
      exact disjoint_left.1 hTi ht ⟨x, (Sum.inl_injective he).symm⟩
    · refine ⟨fun ⟨_, _, h⟩ => Sum.inl_ne_inr h, ?_⟩
      rintro ⟨t, ht, he⟩
      exact disjoint_left.1 hTi ht ⟨x, (Sum.inl_injective he).symm⟩
  have key : ∀ a b, Relation.EqvGen (adjunctionRel i φ) a b →
      (a ∈ Sum.inl '' T ↔ b ∈ Sum.inl '' T) := by
    intro a b hab
    induction hab with
    | rel a b h => exact ⟨fun ha => absurd ha (hsat a b h).1, fun hb => absurd hb (hsat a b h).2⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hpre : adjunctionMk i φ ⁻¹' (adjunctionCell i φ '' T) = Sum.inl '' T := by
    ext z
    constructor
    · rintro ⟨t, ht, he⟩
      exact (key _ _ (Quot.eqvGen_exact he)).1 ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, rfl⟩
  rw [hpre]
  exact isOpenMap_inl _ hT

private theorem capCoordinates_outer (q : ℕ) (a : FiniteKinkPorts.OuterTorus q) :
    capCoordinates q (⟨a.1, sphere_subset_closedBall a.1.property⟩, a.2) =
      FiniteCorrectedOuterMark.correctedMark Fin.elim0
        (CassonMarkedFamily.Arbitrary.traceRescale q a) := by
  apply (CassonDesignRealization.ArbitraryFinite.zeroParentCoordinates Fin.elim0).injective
  change CassonDesignRealization.ArbitraryFinite.zeroParentCoordinates Fin.elim0
    ((CassonDesignRealization.ArbitraryFinite.zeroParentCoordinates Fin.elim0).symm
      (CassonMarkedFamily.Arbitrary.baseRescale q
        (⟨a.1, sphere_subset_closedBall a.1.property⟩, a.2))) = _
  rw [Homeomorph.apply_symm_apply,
    CassonDesignRealization.ArbitraryFinite.zeroParentCoordinates_outer,
    CassonMarkedFamily.Arbitrary.baseRescale_boundary]

/-- Every unglued point of the child normal boundary `‖y.2‖ = normalRadius` maps under `cap`
to the parent handle's topological boundary. -/
theorem cap_mem_boundary_of_normal {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (q : ℕ)
    {y : CompactHandle q} (hy1 : ‖(y.1 : ℂ)‖ < outerRadius q) (hy2 : ‖(y.2 : ℂ)‖ = normalRadius) :
    ‖((cap sign k q y).1 : ℂ)‖ = outerRadius n ∨ ‖((cap sign k q y).2 : ℂ)‖ = normalRadius := by
  by_contra hnot
  push_neg at hnot
  have hz1 : ‖((cap sign k q y).1 : ℂ)‖ < outerRadius n :=
    lt_of_le_of_ne (mem_closedBall_zero_iff.mp (cap sign k q y).1.property) hnot.1
  have hz2 : ‖((cap sign k q y).2 : ℂ)‖ < normalRadius :=
    lt_of_le_of_ne (mem_closedBall_zero_iff.mp (cap sign k q y).2.property) hnot.2
  let unglued : Set (CompactHandle q) := {x | ‖(x.1 : ℂ)‖ < outerRadius q}
  have hung : IsOpen unglued :=
    isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const
  have hT : IsOpen (Sigma.mk k '' (capCoordinates q '' unglued) :
      Set (FiniteKinkMarkedAttachment.Children (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)))) :=
    isOpenMap_sigmaMk _ ((capCoordinates q).isOpenMap _ hung)
  have hTi : Disjoint (Sigma.mk k '' (capCoordinates q '' unglued) :
      Set (FiniteKinkMarkedAttachment.Children (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool))))
      (range (CoreFramedTubeBridge.correctedChildMark (count := fun _ : Fin n => 0)
        (fun _ => (Fin.elim0 : Fin 0 → Bool)))) := by
    rw [disjoint_left]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨⟨l, b⟩, hb⟩
    have hl : l = k := congrArg Sigma.fst hb
    subst hl
    have hb2 : FiniteCorrectedOuterMark.correctedMark Fin.elim0 b = capCoordinates q x :=
      eq_of_heq (Sigma.mk.inj hb).2
    let a := (CassonMarkedFamily.Arbitrary.traceRescale q).symm b
    have h2 : capCoordinates q x =
        capCoordinates q (⟨a.1, sphere_subset_closedBall a.1.property⟩, a.2) := by
      rw [← hb2, capCoordinates_outer, Homeomorph.apply_symm_apply]
    have h3 := (capCoordinates q).injective h2
    have hnorm : ‖(x.1 : ℂ)‖ = outerRadius q := by
      rw [h3]; exact mem_sphere_zero_iff_norm.mp a.1.property
    exact absurd hnorm (ne_of_lt hx)
  have hV : IsOpen (cap sign k q '' unglued) := by
    have himg : cap sign k q '' unglued =
        finitePair sign '' (adjunctionCell
          (CoreFramedTubeBridge.correctedChildMark (count := fun _ : Fin n => 0)
            (fun _ => (Fin.elim0 : Fin 0 → Bool)))
          (FiniteKinkMarkedAttachment.parentMark (CoreFramedTubeBridge.explicitAttachMap sign (fun _ => 0))) ''
          (Sigma.mk k '' (capCoordinates q '' unglued))) := by
      ext z; simp only [mem_image, cap, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    rw [himg]
    exact (finitePair sign).isOpenMap _ (isOpen_adjunctionCell_image _ _ hT hTi)
  let e := handleInteriorChart n
  let U : Set FourSpace := e.target ∩ e.symm ⁻¹' (cap sign k q '' unglued)
  have hU : IsOpen U := e.symm.isOpen_inter_preimage hV
  let invCap := (isClosedEmbedding_cap sign k q).isEmbedding.toHomeomorph.symm
  have hUsub : ∀ u ∈ U, e.symm u ∈ range (cap sign k q) := by
    intro u hu; obtain ⟨x, -, hx⟩ := hu.2; exact ⟨x, hx⟩
  classical
  let g : FourSpace → FourSpace := fun u =>
    if h : u ∈ U then handleCoords q (invCap ⟨e.symm u, hUsub u h⟩) else 0
  have hg_eq : ∀ u (hu : u ∈ U), g u = handleCoords q (invCap ⟨e.symm u, hUsub u hu⟩) :=
    fun u hu => dif_pos hu
  have hg : ContinuousOn g U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun u : U => handleCoords q (invCap ⟨e.symm u.val, hUsub u.val u.property⟩)) :=
      (handleCoords_continuous q).comp (invCap.continuous.comp
        (((e.continuousOn_symm.mono inter_subset_left).domRestrict).subtype_mk _))
    exact hc.congr fun u => (hg_eq u.val u.property).symm
  have hi : InjOn g U := by
    intro u hu v hv h
    rw [hg_eq u hu, hg_eq v hv] at h
    exact e.symm.injOn hu.1 hv.1 (congrArg Subtype.val (invCap.injective (handleCoords_injective q h)))
  have hopen : IsOpen (g '' U) :=
    invariance_of_domain_isOpen_image_of_finrank_eq rfl hU hg hi
  have hs : cap sign k q y ∈ e.source := (mem_handleInteriorChart_source _).mpr ⟨hz1, hz2⟩
  have hmemU : e (cap sign k q y) ∈ U := ⟨e.map_source hs, by
    change e.symm (e (cap sign k q y)) ∈ cap sign k q '' unglued
    rw [e.left_inv hs]; exact ⟨y, hy1, rfl⟩⟩
  have hmem : handleCoords q y ∈ g '' U := by
    refine ⟨e (cap sign k q y), hmemU, ?_⟩
    rw [hg_eq _ hmemU]
    have heq : (⟨e.symm (e (cap sign k q y)), hUsub _ hmemU⟩ : range (cap sign k q)) =
        (isClosedEmbedding_cap sign k q).isEmbedding.toHomeomorph y := Subtype.ext (e.left_inv hs)
    rw [heq, Homeomorph.symm_apply_apply]
  have hsub : g '' U ⊆ closedBall (0 : ℂ) (outerRadius q) ×ˢ closedBall (0 : ℂ) normalRadius := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hg_eq u hu]
    exact ⟨(invCap ⟨e.symm u, hUsub u hu⟩).1.property, (invCap ⟨e.symm u, hUsub u hu⟩).2.property⟩
  have hint : handleCoords q y ∈ interior (closedBall (0 : ℂ) (outerRadius q) ×ˢ
      closedBall (0 : ℂ) normalRadius) :=
    interior_mono hsub (hopen.interior_eq.symm ▸ hmem)
  rw [interior_prod_eq, interior_closedBall _ (outerRadius_pos q).ne',
    interior_closedBall _ (by norm_num [normalRadius] : normalRadius ≠ 0)] at hint
  have hlt : ‖(y.2 : ℂ)‖ < normalRadius := mem_ball_zero_iff.mp hint.2
  linarith

end Poincare4D.A9A
