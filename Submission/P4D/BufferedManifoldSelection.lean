import Submission.P4D.Port436
import Submission.P4D.AmbientCellSelection
import Submission.P4D.RelativeFaceOrder
import Submission.P4D.Poincare4D.BasicTopology

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Poincare4D
open DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyCellSelection

namespace DS055BufferedManifoldSelection

/-- The actual buffered chart selection: the protected selection is run on the
compact buffer preimage of the original closed set and the open preimage of the
manifold neighborhood, and the resulting selected cells are read back through
the original chart. -/
theorem exists_buffered_manifold_cell_selection
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (c : OpenPartialHomeomorph Euclidean4 M)
    (D VM : Set M) (B C U : Set Euclidean4)
    (hD : IsClosed D) (hVM : IsOpen VM) (hDV : D ⊆ VM)
    (hB : IsCompact B) (hBS : B ⊆ c.source)
    (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) (hUB : U ⊆ B) :
    ∃ R S L : Geometry.SimplicialComplex ℝ Euclidean4,
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 4 R ∧
      S.faces ⊆ R.faces ∧ L.faces ⊆ S.faces ∧
      C ⊆ ⋃ s ∈ S.faces, cell R s ∧
      (∀ s ∈ S.faces, cell R s ⊆ c.source ∩ B ∧
        s ∉ (boundaryComplex 4 R).faces ∧ 1 ≤ s.card ∧ s.card ≤ 5) ∧
      c '' (⋃ s ∈ L.faces, cell R s) ⊆ VM ∧
      (∀ s ∈ S.faces, s ∉ L.faces → Disjoint (c '' cell R s) D) ∧
      c '' C ⊆ c '' (⋃ s ∈ S.faces, cell R s) ∧
      ∃ (n : ℕ) (order : Fin n ≃ ↥(S.faces \ L.faces)),
        Monotone (fun i => (order i).val.card) := by
  classical
  -- the closed buffer preimage of the original closed set
  have hDE : IsClosed (B ∩ c ⁻¹' D) :=
    ContinuousOn.preimage_isClosed_of_isClosed (c.continuousOn.mono hBS) hB.isClosed hD
  -- the open chart preimage of the manifold neighborhood
  have hVE : IsOpen (c.source ∩ c ⁻¹' VM) :=
    ContinuousOn.isOpen_inter_preimage c.continuousOn c.open_source hVM
  have hDEsub : B ∩ c ⁻¹' D ⊆ c.source ∩ c ⁻¹' VM := by
    rintro x ⟨hxB, hxD⟩
    exact ⟨hBS hxB, hDV hxD⟩
  have h4 : Module.finrank ℝ Euclidean4 = 4 := by
    simp [Euclidean4]
  obtain ⟨K, R, S, L, hKfin, hKball, hCK, hRK, hRfin, hRball, hRman, hSR, hLS, hCS,
    hSU, hLV, hSD, hsel⟩ :=
    exists_ambient_protected_cell_selection h4 hC hU hDE hVE hCU hDEsub
  have hCellSub : ∀ s ∈ S.faces, cell R s ⊆ c.source ∩ B := by
    intro s hs
    obtain ⟨-, hcellU, -, -, -⟩ := hsel s hs
    exact fun x hx => ⟨hBS (hUB (hcellU hx).1), hUB (hcellU hx).1⟩
  have hSfin : S.faces.Finite := hRfin.subset hSR
  refine ⟨R, S, L, hRfin, hRman, hSR, hLS, hCS, ?_, ?_, ?_, ?_, ?_⟩
  · -- every selected cell is inside the chart source and the buffer, non-boundary, low cardinality
    intro s hs
    obtain ⟨-, hcellU, hnotb, h1, h5⟩ := hsel s hs
    have hbc : (@boundaryComplex Euclidean4 _ _ (Classical.decEq Euclidean4) 4 R) =
        (boundaryComplex 4 R) := by
      exact congrArg (fun i : DecidableEq Euclidean4 =>
        @boundaryComplex Euclidean4 _ _ i 4 R)
        (funext fun a => funext fun b => Subsingleton.elim (α := Decidable (a = b)) _ _)
    have hnotb' : s ∉ (boundaryComplex 4 R).faces := by
      rw [← hbc]
      exact hnotb
    exact ⟨hCellSub s hs, hnotb', h1, h5⟩
  · -- the initial L-cells map into the manifold neighborhood
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨s, hsL, hxs⟩ := mem_iUnion₂.mp hx
    have hstar : stars R s ⊆ c.source ∩ c ⁻¹' VM := hLV s hsL
    have hxcell : x ∈ cell R s := hxs
    have hxstar : x ∈ stars R s := cell_subset_stars R (hSR (hLS hsL)) hxcell
    exact (hstar hxstar).2
  · -- every new selected cell is chart-disjoint from the original D
    intro s hs hsL
    rw [Set.disjoint_left]
    rintro y ⟨x, hxcell, rfl⟩ hyD
    have hx' := hCellSub s hs hxcell
    have hxB : x ∈ B := hx'.2
    have hxDE : x ∈ B ∩ c ⁻¹' D := ⟨hxB, hyD⟩
    exact (Set.disjoint_left.mp (hSD s hs hsL)) hxcell hxDE
  · -- the actual core is covered by the selected whole cells
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, hCS hx, rfl⟩
  · -- the actual finite relative order is monotone in cardinality
    obtain ⟨n, order, hmono, -⟩ :=
      @exists_relative_face_order ℝ Euclidean4 _ _ _ _ S L hSfin.to_subtype
    exact ⟨n, order, hmono⟩

end DS055BufferedManifoldSelection
#print axioms DS055BufferedManifoldSelection.exists_buffered_manifold_cell_selection
