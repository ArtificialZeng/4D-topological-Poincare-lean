import OriginalCollaredFootprintTarget
import CollarCore

/-!
# CL-ACTUAL-OPEN-COLLARED-FOOTPRINT: the neighborhood of the SAME closed union (CP3)

`exists_levelFaceNeighborhood` takes:
- two actual open tubes in the level whose closed unit parts ARE the actual whole faces `a₂`, `a₃`;
- the seam reparametrizations on the closed seam, read through the SAME caps `Kc₂`/`Kc₃` and handle maps;
- the closed-union `Q` with its two whole-face pointwise laws.

It builds a `LevelFaceNeighborhood`:
- the domain is an open set of the four-dimensional level (`T.Om ε`);
- the codomain is an open set of the literal intermediate frontier (`gauge < 1 + ε`);
- it agrees with `Q` pointwise on the whole union.

**Rim and core of `Q`.** These are DERIVED, not assumed.
- An outgoing rim point off the open cap goes to a model rim point. If its cylinder coordinates were `(0, v)`,
  `‖v‖ < 1`, the cap law `Kc₂⁻¹(cylinderCap v) = ξ⁻¹(ell v)` would put it ON the open cap.
- The same argument for the cone, through `coneCap` and `R`.
- Open-face points have model gauge `< 1`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Poincare4D.ActualOpenCollaredFootprint
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open Poincare4D.Geometric23Cancellation Poincare4D.Geometric23Cancellation.StandardPair
open Poincare4D.Geometric23Cancellation.ReferencePair
open Poincare4D.ActualSignedBeltDisk (signedParameter)
open Poincare4D.ActualSignedReferencePairNextSpec (referenceCapLaws wholeHandleCapLaws cylinderCap coneCap
  signedClosedParameter)
open Poincare4D.ActualReferenceRelativeAdjunction (referenceMarkedFaces ReferenceOutgoingFace ReferenceIncomingFace)
open Poincare4D.ActualRelativeFaceFootprint (LevelFaceNeighborhood referenceIntermediateFrontier)
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 1600000 in
/-- **CP3 (original faces).** Two actual open tubes in the level whose closed parts ARE the actual whole faces
`a₂`, `a₃`, with the seam reparametrizations read through the SAME caps: the SAME closed-union `Q` extends to a
`LevelFaceNeighborhood`, an open set of the four-dimensional level onto an open set of the literal intermediate
frontier. -/
theorem exists_levelFaceNeighborhood {Y : Type} [TopologicalSpace Y] [T2Space Y] (g : Y → ℝ) (s : ℝ)
    (a₂ : C(ReferenceOutgoingFace, Y)) (a₃ : C(ReferenceIncomingFace, Y))
    (Q : (Set.range a₂ ∪ Set.range a₃ : Set Y) ≃ₜ referenceMarkedFaces)
    (T : TwoTubes {x : Y | g x = s} (CellBoundary 3) (CellBoundary 3))
    (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞) {D : Opens (CellBoundary 3)}
    (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) D E2 ∞) (ell e₂ : ℝ) (negative : Bool)
    (Kc₂ Kc₃ : CellBoundary 3 ≃ₜ CellBoundary 3) (Ec₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3)
    (Ec₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2)
    (hcap : referenceCapLaws D ξ R ell e₂ Kc₂ Kc₃) (hwh : wholeHandleCapLaws Kc₂ Kc₃ Ec₂ Ec₃)
    (h₂ : ∀ p : ReferenceOutgoingFace, a₂ p = (T.α₂ p.1 p.2).val)
    (h₃ : ∀ p : ReferenceIncomingFace, a₃ p = (T.α₃ p.1 p.2).val)
    (hκ : ∀ w : E2, ‖w‖ ≤ 1 → T.κ w = ξ.symm (ell • signedParameter negative w))
    (hρ : ∀ N : E2, ‖N‖ ≤ 1 → T.ρ N = (R.symm (e₂ • N)).val)
    (hQ₂ : ∀ p : ReferenceOutgoingFace,
      (Q ⟨a₂ p, Or.inl ⟨p, rfl⟩⟩).val = (φ2 (Ec₂ (p.1, cellBoundaryInclusion 3 p.2)) : Pt))
    (hQ₃ : ∀ p : ReferenceIncomingFace,
      (Q ⟨a₃ p, Or.inr ⟨p, rfl⟩⟩).val =
        (φ3 (Ec₃ (cellBoundaryInclusion 3 p.1, signedClosedParameter negative p.2)) : Pt)) :
    Nonempty (LevelFaceNeighborhood g s a₂ a₃ Q) := by
  obtain ⟨_, _, h2s, h3s, _, _, _, _⟩ := hwh
  have hone := T.one_lt
  have hεpos := T.eps_pos
  -- the actual union lies in the level, and IS the closed tube union `X`
  have lev : ∀ z : Y, z ∈ Set.range a₂ ∪ Set.range a₃ → g z = s := by
    rintro z (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · rw [h₂]; exact (T.α₂ p.1 p.2).2
    · rw [h₃]; exact (T.α₃ p.1 p.2).2
  have toU : ∀ x : {x : Y | g x = s}, x ∈ T.X → x.val ∈ Set.range a₂ ∪ Set.range a₃ := by
    rintro x (⟨N, y, hN, rfl⟩ | ⟨m, w, hw, rfl⟩)
    · exact Or.inl ⟨(⟨N, hN⟩, y), h₂ _⟩
    · exact Or.inr ⟨(m, ⟨w, hw⟩), h₃ _⟩
  have toX : ∀ z : Y, (hz : z ∈ Set.range a₂ ∪ Set.range a₃) → (⟨z, lev z hz⟩ : {x : Y | g x = s}) ∈ T.X := by
    rintro z (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · refine Or.inl ⟨p.1.val, p.2, p.1.2, Subtype.ext (h₂ p).symm⟩
    · refine Or.inr ⟨p.1, p.2.val, p.2.2, Subtype.ext (h₃ p).symm⟩
  let e₀ : T.X ≃ₜ (Set.range a₂ ∪ Set.range a₃ : Set Y) :=
    { toFun := fun x => ⟨x.val.val, toU x.val x.2⟩
      invFun := fun z => ⟨⟨z.val, lev z.val z.2⟩, toX z.val z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let Q' : T.X ≃ₜ modelFaces := (e₀.trans Q).trans (Homeomorph.setCongr rfl)
  -- the values of `Q'` on the two faces, through the SAME caps
  have val₂ : ∀ (x : T.X) (p : ReferenceOutgoingFace), x.val.val = a₂ p →
      (Q' x : Pt) = (φ2 ((p.1, cellBoundaryInclusion 3 (Kc₂ p.2)) : StandardHandle 2 3) : Pt) := by
    intro x p hx
    have h1 : e₀ x = ⟨a₂ p, Or.inl ⟨p, rfl⟩⟩ := Subtype.ext hx
    show (Q (e₀ x) : Pt) = _
    rw [h1, hQ₂ p, (h2s p.1 p.2).1]
  have val₃ : ∀ (x : T.X) (p : ReferenceIncomingFace), x.val.val = a₃ p →
      (Q' x : Pt) = (φ3 ((cellBoundaryInclusion 3 (Kc₃ p.1), signedClosedParameter negative p.2) :
        StandardHandle 3 2) : Pt) := by
    intro x p hx
    have h1 : e₀ x = ⟨a₃ p, Or.inr ⟨p, rfl⟩⟩ := Subtype.ext hx
    show (Q (e₀ x) : Pt) = _
    rw [h1, hQ₃ p, (h3s p.1 _).1]
  -- outgoing rim: off the open cap, the face point is a model rim point
  have rim₂ : ∀ (N : E2) (y : CellBoundary 3) (hx : T.α₂ N y ∈ T.X), ‖N‖ = 1 →
      (∀ v : E2, ‖v‖ < 1 → y ≠ T.κ v) → (Q' ⟨T.α₂ N y, hx⟩ : Pt) ∈ modelRim := by
    intro N y hx hN hoff
    have hNc : ‖N‖ ≤ 1 := hN.le
    rw [val₂ ⟨T.α₂ N y, hx⟩ (⟨N, hNc⟩, y) (h₂ (⟨N, hNc⟩, y)).symm]
    refine φ2_rim (N := ⟨N, hNc⟩) hN (Kc₂ y) ?_
    rintro ⟨h0, hv⟩
    set c := cylBall.symm (cellBoundaryInclusion 3 (Kc₂ y)) with hc
    let w : ClosedCell 2 := ⟨(c : ℝ × E2).2, hv.le⟩
    have hcw : (⟨(0, (w : E2)), le_rfl, by norm_num, w.property⟩ : cyl) = c :=
      Subtype.ext (Prod.ext h0.symm rfl)
    have hcap' : cylinderCap w = Kc₂ y := by
      apply Subtype.ext
      show ((cylBall ⟨(0, (w : E2)), le_rfl, by norm_num, w.property⟩ : ClosedCell 3) : EuclideanSpace ℝ (Fin 3)) = _
      rw [hcw, hc, Homeomorph.apply_symm_apply]
      rfl
    have hy : y = ξ.symm (ell • (w : E2)) := by
      rw [← (hcap.1 w).2, hcap', Homeomorph.symm_apply_apply]
    refine hoff (signedParameter negative (w : E2)) ?_ ?_
    · rw [Poincare4D.ActualSignedBeltDiskProof.norm_signedParameter]; exact hv
    · rw [hκ _ (by rw [Poincare4D.ActualSignedBeltDiskProof.norm_signedParameter]; exact hv.le),
        Poincare4D.ActualReferenceFaceUnionProof.signedParameter_invol]
      exact hy
  -- incoming rim: off the open cone cap, the face point is a model rim point
  have rim₃ : ∀ (m : CellBoundary 3) (w : E2) (hx : T.α₃ m w ∈ T.X), ‖w‖ = 1 →
      (∀ v : E2, ‖v‖ < 1 → m ≠ T.ρ v) → (Q' ⟨T.α₃ m w, hx⟩ : Pt) ∈ modelRim := by
    intro m w hx hw hoff
    have hwc : ‖w‖ ≤ 1 := hw.le
    rw [val₃ ⟨T.α₃ m w, hx⟩ (m, ⟨w, hwc⟩) (h₃ (m, ⟨w, hwc⟩)).symm]
    refine φ3_rim (Kc₃ m) (w := signedClosedParameter negative ⟨w, hwc⟩) ?_ ?_
    · show ‖signedParameter negative w‖ = 1
      rw [Poincare4D.ActualSignedBeltDiskProof.norm_signedParameter]; exact hw
    rintro ⟨h1, h2⟩
    set z := coneBall.symm (cellBoundaryInclusion 3 (Kc₃ m)) with hz
    have hN1 : ‖(z : E2 × ℝ).1‖ ≤ 1 := by linarith
    let N : ClosedCell 2 := ⟨(z : E2 × ℝ).1, hN1⟩
    have hzN : (⟨((N : E2), 1 - ‖(N : E2)‖), sub_nonneg.mpr N.property, by linarith⟩ : cone3) = z :=
      Subtype.ext (Prod.ext rfl (by show 1 - ‖(z : E2 × ℝ).1‖ = (z : E2 × ℝ).2; linarith))
    have hcap' : coneCap N = Kc₃ m := by
      apply Subtype.ext
      show ((coneBall ⟨((N : E2), 1 - ‖(N : E2)‖), sub_nonneg.mpr N.property, by linarith⟩ : ClosedCell 3) :
        EuclideanSpace ℝ (Fin 3)) = _
      rw [hzN, hz, Homeomorph.apply_symm_apply]
      rfl
    have hm : m = (R.symm (e₂ • (N : E2))).val := by
      rw [← (hcap.2 N).2, hcap', Homeomorph.symm_apply_apply]
    exact hoff (N : E2) (by show ‖(z : E2 × ℝ).1‖ < 1; linarith) (by rw [hρ _ N.property]; exact hm)
  -- the four rim pieces of the collar parameter space
  have hQrim : ∀ q : T.QQ, (Q' ⟨T.base q, T.base_mem_X q⟩ : Pt) ∈ modelRim := by
    rintro ((q | q) | (q | q))
    · obtain ⟨⟨hN, hw1, hw2⟩, _, _⟩ := q.2
      refine rim₂ _ _ _ hN (fun v hv h => ?_)
      have := T.κ_inj (by linarith [T.one_add_ell_lt]) (by linarith) h
      rw [this] at hw1; linarith
    · obtain ⟨⟨hN, hoff⟩, _, _⟩ := q.2
      exact rim₂ _ _ _ hN (fun v hv => hoff v (by linarith [T.ell_pos]))
    · obtain ⟨⟨hN1, hN2, hw⟩, _, _⟩ := q.2
      refine rim₃ _ _ _ hw (fun v hv h => ?_)
      have := T.ρ_inj (by linarith [T.one_add_ell_lt]) (by linarith) h
      rw [this] at hN1; linarith
    · obtain ⟨⟨hoff, hw⟩, _, _⟩ := q.2
      exact rim₃ _ _ _ hw (fun v hv => hoff v (by linarith [T.ell_pos]))
  -- the open core maps into the open model faces
  have hQcore : ∀ x : T.X, (Q' x : Pt) ∈ modelRim → x.val ∉ T.Xo := by
    intro x hrim hxo
    rcases hxo with ⟨N, y, hN, hxN⟩ | ⟨m, w, hw, hxw⟩
    · have hNc : ‖N‖ ≤ 1 := hN.le
      rw [val₂ x (⟨N, hNc⟩, y) (by rw [h₂, ← hxN])] at hrim
      exact (φ2_gauge_lt (N := ⟨N, hNc⟩) hN (Kc₂ y)).ne hrim.2
    · have hwc : ‖w‖ ≤ 1 := hw.le
      rw [val₃ x (m, ⟨w, hwc⟩) (by rw [h₃, ← hxw])] at hrim
      refine (φ3_gauge_lt (Kc₃ m) (w := signedClosedParameter negative ⟨w, hwc⟩) ?_).ne hrim.2
      show ‖signedParameter negative w‖ < 1
      rw [Poincare4D.ActualSignedBeltDiskProof.norm_signedParameter]; exact hw
  -- the glued neighborhood homeomorphism
  obtain ⟨e, he⟩ := T.exists_glue Q' hQrim hQcore
  have hOm : IsOpen (T.Om T.eps) := T.isOpen_Om (by unfold TwoTubes.eps; linarith)
  let actualOpen : Opens ({x : Y | g x = s} : Set Y) := ⟨T.Om T.eps, hOm⟩
  let modelOpen : Opens referenceIntermediateFrontier :=
    ⟨{q | gauge q.val < 1 + T.eps}, isOpen_lt (continuous_gauge.comp continuous_subtype_val) continuous_const⟩
  let hA : actualOpen ≃ₜ T.Om T.eps :=
    { toFun := fun x => ⟨x.val, x.2⟩
      invFun := fun x => ⟨x.val, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let hM : modelNbhd T.eps ≃ₜ modelOpen :=
    { toFun := fun z => ⟨⟨z.val, z.2.1⟩, z.2.2⟩
      invFun := fun q => ⟨q.val.val, q.val.2, q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨{ actual_level := fun x => lev x.val x.2
            model_frontier := modelFaces_subset
            actualOpen := actualOpen
            modelOpen := modelOpen
            actual_contains := fun x => T.X_subset_Om (toX x.val x.2)
            model_contains := fun x => (gauge_le_one_of_faces x.2).trans_lt (by linarith)
            equiv := hA.trans (e.trans hM)
            whole_union_pointwise := fun x => ?_ }⟩
  have h := he ⟨x.val, lev x.val x.2⟩ (toX x.val x.2)
  exact h.trans rfl

end Poincare4D.ActualOpenCollaredFootprint
