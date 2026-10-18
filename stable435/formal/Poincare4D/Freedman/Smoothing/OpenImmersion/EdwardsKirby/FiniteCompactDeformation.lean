import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.AmbientCellSelection
import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.OrderedCellProtection
import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.PhysicalProtectedChart
import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.UniformHandleLocalOperator

noncomputable section
open Set Metric Topology Function
open scoped ContinuousMap
open DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyCellSelection EdwardsKirbyExpandedDerivedChart
open EdwardsKirbyDerivedHandlePair EdwardsKirbyUniformHandle EdwardsKirbyFiniteGluing
open EdwardsKirbyFiniteComposition

namespace EdwardsKirbyFiniteDeformation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem exists_identity_operator (U V : TopologicalSpace.Opens E) (J : Set U)
    (Q : TopologicalSpace.Opens C(U,E)) (hQ : (originalInclusion U V).val ∈ Q) :
    ∃ F : LocalDeformation (originalMapForget U V) (originalMapForget U V)
      (originalInclusion U V) (originalInclusion U V),
      F.Controlled (uniformHandleControl Q) (protectedValues J) := by
  let P : TopologicalSpace.Opens (OriginalEmbeddings U V) :=
    ⟨(originalMapForget U V) ⁻¹' Q,
      Q.isOpen.preimage (originalMapForget U V).continuous⟩
  let e : C(P,OriginalEmbeddings U V) := ⟨Subtype.val,continuous_subtype_val⟩
  let F : LocalDeformation (originalMapForget U V) (originalMapForget U V)
      (originalInclusion U V) (originalInclusion U V) :=
    { domain := P
      base_mem := hQ
      endpoint := e
      endpoint_base := rfl
      homotopy := ContinuousMap.Homotopy.refl ((originalMapForget U V).comp e)
      stationary := fun _ => rfl }
  refine ⟨F, ?_⟩
  intro p t
  exact ⟨⟨p.val.property.1, p.property⟩, fun _ _ => rfl⟩

variable [FiniteDimensional ℝ E] [LocallyCompactSpace E]

open Classical in
theorem exists_ordered_cell_operator
    (h4 : Module.finrank ℝ E = 4)
    (R S L : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hRm : IsCombinatorialManifoldWithBoundary 4 R)
    (hSR : S.faces ⊆ R.faces) (hLS : L.faces ⊆ S.faces)
    {n : ℕ} (e : Fin n ≃ ↥(S.faces \ L.faces))
    (he : Monotone fun i => (e i).val.card) (i : Fin n)
    (U W V : TopologicalSpace.Opens E) (hWU : (W : Set E) ⊆ U)
    (T D : Set E) (hWT : (W : Set E) ⊆ T) (hD : IsClosed D)
    (hAU : cell R (e i).val ⊆ W)
    (hAD : Disjoint (cell R (e i).val) D)
    (hsB : (e i).val ∉ (boundaryComplex 4 R).faces)
    (hcardlo : 1 ≤ (e i).val.card) (hcardhi : (e i).val.card ≤ 5)
    (hfixed : ∀ x ∈ protectedCarrier S L e R D i.val, x ∈ U → x ∈ V)
    (Q : TopologicalSpace.Opens C(U,E)) (hQ : (originalInclusion U V).val ∈ Q) :
    ∃ Vplus : TopologicalSpace.Opens E,
      (∀ x ∈ protectedCarrier S L e R D (i.val + 1), x ∈ U → x ∈ Vplus) ∧
      ∃ F : LocalDeformation (originalMapForget U V) (originalMapForget U Vplus)
        (originalInclusion U V) (originalInclusion U Vplus),
        F.Controlled (uniformHandleControl Q)
          (protectedValues {x : U | x.val ∈ D ∨ x.val ∉ T}) := by
  classical
  let s := (e i).val
  have hs : s ∈ R.faces := hSR (e i).property.1
  let k : Index := ⟨s.card - 1, by dsimp [s]; omega⟩
  have hk : s.card = k.val + 1 := by dsimp [k, s]; omega
  let P := protectedCarrier S L e R D i.val
  let Ffaces := previousFaces S L e i.val
  have hFfaces : Ffaces ⊆ R.faces :=
    (previousFaces_subset S L e hLS i.val).trans hSR
  have hBV : lowerTrace R s ⊆ V := by
    intro x hx
    apply hfixed x
    · apply Or.inr
      obtain ⟨t, ⟨ht, hts⟩, hxt⟩ := mem_iUnion₂.mp hx.2
      exact mem_iUnion₂.mpr ⟨t, proper_faces_previous S L e he i ht hts, hxt⟩
    · exact hWU (hAU hx.1)
  obtain ⟨c, hc, hcW, _, hwhole, hattach, _, _, _, hboundary, hannulus, hcore⟩ :=
    exists_physical_protected_chart R hs k h4 hRm hsB hk W V D V.isOpen hD
      hAU hAD hBV Ffaces hFfaces (previousFaces_no_coface S L e he i) P
      (show P ⊆ D ∪ faceCarrier R Ffaces from subset_rfl)
  have hcU : MapsTo c (closedBall (0 : E4) 5) U := fun x hx => hWU (hcW hx)
  let Ds : Set U := Subtype.val ⁻¹' D
  let Ps : Set U := Subtype.val ⁻¹' P
  let As : Set U := Subtype.val ⁻¹' cell R s
  have hDs : Ds ⊆ Ps := fun x hx => Or.inl hx
  have hPboundary : ∀ x, domainHandle k c hc U hcU x ∈ Ps → x ∈ sourceBoundary k :=
    fun x hx => hboundary x hx
  have hPV : ∀ x ∈ Ps, (x : E) ∈ V := fun x hx => hfixed x.val hx x.property
  have hPA : Disjoint ((Subtype.val : U → E) '' Ps) (handleAnnulus k c hc) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨y, hy, rfl⟩ hx
    exact Set.disjoint_left.mp hannulus hy hx
  have hAs : ∀ x ∈ As, ∃ y : Source k,
      domainHandle k c hc U hcU y = x ∧ freeSize k y.val < 1 := by
    intro x hx
    obtain ⟨y, hy, hfree⟩ := hcore x.val hx
    exact ⟨y, Subtype.ext hy, hfree.trans_lt (by norm_num)⟩
  obtain ⟨Vplus, hcover, G, hG, _, hout, _⟩ :=
    exists_uniform_handle_local_operator k c hc U hcU V V.isOpen hattach
      Ds Ps As hDs hPboundary hPV hPA hAs Q hQ
  refine ⟨Vplus, ?_, G, ?_⟩
  · intro x hx hxU
    rw [protectedCarrier_succ S L e R D i] at hx
    exact hcover ⟨x, hxU⟩ hx
  · intro p t
    refine ⟨(hG p t).1, ?_⟩
    intro x hx
    rcases hx with hxD | hxT
    · exact (hG p t).2 hxD
    · apply hout p t x
      intro hxint
      obtain ⟨y, hy⟩ := interior_subset hxint
      have hxy : c y.val = x.val := congrArg Subtype.val hy
      have hxW : x.val ∈ W := hxy ▸ (hwhole y.val).1
      exact hxT (hWT hxW)

/-- An actual compact-set deformation in four-dimensional Euclidean space.
The finite subdivision, cell order, expanded charts, attaching collars and
each local deformation are constructed from the displayed original data.
All times retain original values on D and outside one compact subset of U. -/
theorem exists_finite_compact_deformation
    (h4 : Module.finrank ℝ E = 4)
    (U V : TopologicalSpace.Opens E) (C D : Set E)
    (hC : IsCompact C) (hCU : C ⊆ U) (hD : IsClosed D) (hDV : D ⊆ V)
    (Q : TopologicalSpace.Opens C(U,E)) (hQ : (originalInclusion U V).val ∈ Q) :
    ∃ T : Set E, IsCompact T ∧ T ⊆ U ∧
      ∃ Vplus : TopologicalSpace.Opens E,
        C ⊆ Vplus ∧ (∀ x ∈ D, x ∈ U → x ∈ Vplus) ∧
        ∃ F : LocalDeformation (originalMapForget U V) (originalMapForget U Vplus)
          (originalInclusion U V) (originalInclusion U Vplus),
          F.Controlled (uniformHandleControl Q)
            (protectedValues {x : U | x.val ∈ D ∨ x.val ∉ T}) := by
  classical
  obtain ⟨T, hT, hCT, hTU⟩ := exists_compact_between hC U.isOpen hCU
  let W : TopologicalSpace.Opens E := ⟨interior T, isOpen_interior⟩
  have hWT : (W : Set E) ⊆ T := interior_subset
  have hWU : (W : Set E) ⊆ U := hWT.trans hTU
  obtain ⟨K, R, S, L, _, _, _, _, hRf, _, hRm, hSR, hLS, hcover,
      _, hLV, havoid, hfaces⟩ :=
    exists_ambient_protected_cell_selection h4 hC W.isOpen hD V.isOpen hCT hDV
  let _ : Finite R.faces := hRf.to_subtype
  let _ : Finite S.faces := (hRf.subset hSR).to_subtype
  obtain ⟨n, e, he, _⟩ := exists_relative_face_order S L
  have hinclusion (V' : TopologicalSpace.Opens E) : (originalInclusion U V').val ∈ Q := hQ
  have hsteps : ∀ m, m ≤ n → ∃ V' : TopologicalSpace.Opens E,
      (∀ x ∈ protectedCarrier S L e R D m, x ∈ U → x ∈ V') ∧
      ∃ F : LocalDeformation (originalMapForget U V) (originalMapForget U V')
        (originalInclusion U V) (originalInclusion U V'),
        F.Controlled (uniformHandleControl Q)
          (protectedValues {x : U | x.val ∈ D ∨ x.val ∉ T}) := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨F, hF⟩ := exists_identity_operator U V
        {x : U | x.val ∈ D ∨ x.val ∉ T} Q hQ
      exact ⟨V, fun x hx _ =>
        protectedCarrier_zero_subset S L e R hDV (hLS.trans hSR) hLV hx, F, hF⟩
    | succ m ih =>
      intro hm
      obtain ⟨Vi, hVi, F, hF⟩ := ih (Nat.le_of_succ_le hm)
      let i : Fin n := ⟨m, Nat.lt_of_succ_le hm⟩
      have hs := hfaces (e i).val (e i).property.1
      obtain ⟨Vnext, hnext, G, hG⟩ :=
        exists_ordered_cell_operator h4 R S L hRm hSR hLS e he i U W Vi hWU
          T D hWT hD (fun _ hx => (hs.2.1 hx).1)
          (havoid (e i).val (e i).property.1 (e i).property.2)
          hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 hVi Q (hinclusion Vi)
      exact ⟨Vnext, hnext, F.trans G,
        F.controlled_trans G (protectedValues_trans _) hF hG⟩
  obtain ⟨Vplus, hfixed, F, hF⟩ := hsteps n le_rfl
  refine ⟨T, hT, hTU, Vplus, ?_, ?_, F, hF⟩
  · intro x hx
    exact hfixed x (final_protectedCarrier_covers S L e R D hLS hcover hx) (hCU hx)
  · intro x hx hxU
    exact hfixed x (original_subset_protectedCarrier S L e R D n hx) hxU

end EdwardsKirbyFiniteDeformation
