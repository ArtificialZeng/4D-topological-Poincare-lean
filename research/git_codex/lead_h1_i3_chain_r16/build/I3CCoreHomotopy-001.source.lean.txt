import I3CComponents
import DifferentialGeometry.Topology.Homotopy.SquareBoundary

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3StrictLower
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- Glue the entire given trace homotopy to the identity on the old tail. -/
theorem global_stratum_core_homotopy {X Y D : Set (W U)} (hX : IsClosed X) (hY : IsClosed Y)
    (hCY : X ∪ D ⊆ Y)
    (hRetract : StratRetract U (Y \ interior X) (frontier X ∪ D)) :
    ∃ (r : C(Y, ↥(X ∪ D))) (H : C(unitInterval × Y, Y)),
      (∀ y, H (0,y) = y) ∧
      (∀ y, H (1,y) = inc (X ∪ D) Y hCY (r y)) ∧
      (∀ s : Side, ∀ t y, y.val ∈ sideSet U s → (H (t,y)).val ∈ sideSet U s) := by
  classical
  obtain ⟨_, G, h0, hstay, h1, hfix, hBottom, hTop⟩ := hRetract
  let H (z : unitInterval × Y) : W U := if hx : z.2.val ∈ X then z.2.val else
    G (z.1, ⟨z.2.val, z.2.property, fun hi => hx (interior_subset hi)⟩)
  let A : Set (unitInterval × Y) := (Subtype.val ∘ Prod.snd) ⁻¹' X
  let B : Set (unitInterval × Y) := (Subtype.val ∘ Prod.snd) ⁻¹' (Y \ interior X)
  have hAeq (z : unitInterval × Y) (hz : z ∈ A) : H z = z.2.val := dite_eq_left hz
  have hBeq (z : unitInterval × Y) (hz : z ∈ B) :
      H z = G (z.1, ⟨z.2.val, hz⟩) := by
    dsimp [H]
    split_ifs with hx
    · exact (hfix _ ⟨_, hz⟩ (Or.inl ⟨subset_closure hx, hz.2⟩)).symm
    · rfl
  have hVal : Continuous (Subtype.val ∘ Prod.snd : unitInterval × Y → W U) :=
    continuous_subtype_val.comp continuous_snd
  have hA : IsClosed A := hX.preimage hVal
  have hB : IsClosed B := (hY.inter isOpen_interior.isClosed_compl).preimage hVal
  have hAll : A ∪ B = univ := by
    ext z
    simp only [mem_union, mem_univ, iff_true]
    by_cases hx : z.2.val ∈ X
    · exact Or.inl hx
    · exact Or.inr ⟨z.2.property, fun hi => hx (interior_subset hi)⟩
  have hHA : ContinuousOn H A := hVal.continuousOn.congr hAeq
  have hHB : ContinuousOn H B := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h := G.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((hVal.comp continuous_subtype_val).subtype_mk
          (fun z : B => z.property)))
    exact h.congr (fun z => (hBeq z.val z.property).symm)
  have hH : Continuous H := by
    rw [← continuousOn_univ, ← hAll]
    exact hHA.union_of_isClosed hHB hA hB
  have hIn (z : unitInterval × Y) : H z ∈ Y := by
    by_cases hz : z ∈ A
    · rw [hAeq _ hz]
      exact z.2.property
    · have hb : z ∈ B := ⟨z.2.property, fun hi => hz (show z.2.val ∈ X from interior_subset hi)⟩
      rw [hBeq _ hb]
      exact (hstay _ ⟨_, hb⟩).1
  have hOne (y : Y) : H (1,y) ∈ X ∪ D := by
    by_cases hy : y.val ∈ X
    · rw [hAeq _ hy]
      exact Or.inl hy
    · have hb : (1,y) ∈ B := ⟨y.property, fun hi => hy (interior_subset hi)⟩
      rw [hBeq _ hb]
      rcases h1 ⟨y.val, hb⟩ with hc | hd
      · exact Or.inl (hX.frontier_subset hc)
      · exact Or.inr hd
  let r : C(Y, ↥(X ∪ D)) :=
    ⟨fun y => ⟨H (1,y), hOne y⟩,
      (hH.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨r, ⟨fun z => ⟨H z, hIn z⟩, hH.subtype_mk _⟩, ?_, fun _ => rfl, ?_⟩
  · intro y
    apply Subtype.ext
    change H (0,y) = y.val
    by_cases hy : y.val ∈ X
    · exact hAeq _ hy
    · have hb : (0,y) ∈ B := ⟨y.property, fun hi => hy (interior_subset hi)⟩
      rw [hBeq _ hb]
      exact h0 ⟨_, hb⟩
  · intro s t y hy
    change H (t,y) ∈ sideSet U s
    by_cases hx : y.val ∈ X
    · rw [hAeq _ hx]
      exact hy
    · have hb : (t,y) ∈ B := ⟨y.property, fun hi => hx (interior_subset hi)⟩
      rw [hBeq _ hb]
      cases s
      · exact hBottom _ ⟨_, hb⟩ hy
      · exact hTop _ ⟨_, hb⟩ hy

variable (U) in
/-- Endpoint-relative surjectivity for the literal two-cell attachment.
This is a closed-core statement before the handle trace is glued. -/
def InteriorCorePathLiftLeaf : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) {j : ℕ}
    (S : Fin j → HandleSiteR2 X N .attach),
    Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) →
    (∀ i, (S i).k = 2 ∧ (S i).placement = .interior) →
    ∀ (p q : X) (γ : Path (inc X (coreUnion S) subset_union_left p)
      (inc X (coreUnion S) subset_union_left q)),
      ∃ δ : Path p q, γ.Homotopic (δ.map (inc X (coreUnion S) subset_union_left).continuous)

theorem batchPathLift_of_corePathLift (hLift : InteriorCorePathLiftLeaf U)
    {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    (S : Fin j → HandleSiteR2 X N .attach) {O : Set (W U)}
    (hD : Pairwise (fun i i' => Disjoint (S i).disk (S i').disk))
    (hS : ∀ i, (S i).k = 2 ∧ (S i).placement = .interior)
    (Res : HandleResultR2 X N .attach S O) :
    BatchPathLift (show X ⊆ Res.tail from Res.nested) := by
  let Y := Res.tail
  let C := coreUnion S
  have hXY : X ⊆ Y := Res.nested
  have hXC : X ⊆ C := subset_union_left
  have hCY : C ⊆ Y := coreUnion_subset_result S Res
  obtain ⟨r, H, h0, h1, hStr⟩ := global_stratum_core_homotopy
    (neat_isClosed N) Res.closed hCY Res.retract_core
  have hOld (s : Side) (z : C) (hz : z.val ∈ sideSet U s) : z.val ∈ X := by
    rcases z.property with hx | hd
    · exact hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hd
    have hi' := (interior_two_core_data (S i) (hS i).1 (hS i).2).2.2.2 hi
    exact (Set.disjoint_left.mp (interiorStratum_disjoint_side s) hi' hz).elim
  intro s p q γ
  let jY := intoTail s Y
  have hrSide (a : SidePart s Y) : (r (jY a)).val ∈ sideSet U s := by
    have he := hStr s 1 (jY a) a.property.2
    rw [h1] at he
    exact he
  let old (a : SidePart s Y) : SidePart s X :=
    ⟨(r (jY a)).val, hOld s _ (hrSide a), hrSide a⟩
  let track (a : SidePart s Y) : Path a (intoSide s hXY (old a)) := {
    toFun := fun t => ⟨(H (t,jY a)).val, (H (t,jY a)).property, hStr s t (jY a) a.property.2⟩
    continuous_toFun := ((continuous_subtype_val.comp H.continuous).comp
      (continuous_id.prodMk continuous_const)).subtype_mk _
    source' := Subtype.ext (congrArg (fun y : Y => y.val) (h0 (jY a)))
    target' := Subtype.ext (congrArg (fun y : Y => y.val) (h1 (jY a))) }
  let τ := γ.map r.continuous
  obtain ⟨δ, hδ⟩ := hLift X N S hD hS (intoTail s X (old p)) (intoTail s X (old q)) τ
  let a := (track p).map jY.continuous
  let b := (track q).map jY.continuous
  let e := inc C Y hCY
  let F : C(unitInterval × unitInterval, Y) :=
    H.comp ⟨fun z => (z.1, γ z.2), continuous_fst.prodMk (γ.continuous.comp continuous_snd)⟩
  have hf0 (t : unitInterval) : F (0,t) = γ t := h0 _
  have hf1 (t : unitInterval) : F (1,t) = (τ.map e.continuous) t := h1 _
  have hfl (t : unitInterval) : F (t,0) = a t := by
    change H (t,γ 0) = H (t,jY p)
    rw [γ.source]
  have hfr (t : unitInterval) : F (t,1) = b t := by
    change H (t,γ 1) = H (t,jY q)
    rw [γ.target]
  have hSquare := square_boundary_homotopic γ (τ.map e.continuous) a b F hf0 hf1 hfl hfr
  have hCancel := (Path.Homotopic.trans_assoc γ b b.symm).trans
    (((Path.Homotopic.refl γ).hcomp (Path.Homotopic.trans_symm b)).trans
      (Path.Homotopic.trans_refl γ))
  have hStart := hCancel.symm.trans (hSquare.hcomp (Path.Homotopic.refl b.symm))
  refine ⟨old p, old q, track p, (track q).symm, δ, hStart.trans ?_⟩
  rw [← Path.map_symm (track q) jY.continuous]
  exact ((Path.Homotopic.refl a).hcomp (hδ.map e)).hcomp (Path.Homotopic.refl b.symm)

theorem interiorTwoBatchEffect_of_corePathLift (h : InteriorCorePathLiftLeaf U) :
    InteriorTwoBatchEffectLeaf U := by
  intro n X N j S O hD hS Res hInv
  exact ⟨interior_two_preserves_invUpTo_two n S O hD hS Res hInv,
    batchPathLift_of_corePathLift h S hD hS Res⟩

end Poincare4D.H1.Handle.I3C
