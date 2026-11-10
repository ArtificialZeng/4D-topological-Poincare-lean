import ChunkBlockChartsTarget

noncomputable section
set_option autoImplicit false
open Set Topology

namespace Poincare4D.ChunkBlockCharts
universe u v w

/-- Local finiteness and a pointwise cover supply the stronger finite-union
interior cover required by the consumer. -/
theorem finiteStageCover {X : Type u} [TopologicalSpace X] (B : ℕ → Set X)
    (hlf : LocallyFinite B) (hcov : ∀ x, ∃ i, x ∈ B i) :
    ∀ x, ∃ n, x ∈ interior (CompactBlockStage.stageUnion B n) := by
  intro x
  obtain ⟨U, hU, hfin⟩ := hlf x
  obtain ⟨n, hn⟩ := hfin.bddAbove
  refine ⟨n, mem_interior_iff_mem_nhds.mpr ?_⟩
  apply Filter.mem_of_superset hU
  intro y hy
  obtain ⟨i, hi⟩ := hcov y
  exact ⟨i, hn ⟨y, hi, hy⟩, hi⟩

/-- Transfer an actual locally finite compact cover along a proved global
homeomorphism. This lemma does not take any local target charts as input. -/
def blocksOfHomeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (E : X ≃ₜ Y)
    (B : ℕ → Set X) (hc : ∀ i, IsCompact (B i))
    (hlf : LocallyFinite B) (hcov : ∀ x, ∃ i, x ∈ B i) :
    CompactBlockStage.CompactBlockCharts X Y where
  B := B
  C := fun i => E '' B i
  compactB := hc
  compactC := fun i => (hc i).image E.continuous
  chart := fun i => E.image (B i)
  overlap := by intros; rfl
  incidence := by
    intro i j x
    change E (x : X) ∈ E '' B j ↔ (x : X) ∈ B j
    exact E.injective.mem_set_image
  coverB := finiteStageCover B hlf hcov
  coverC := by
    intro y
    obtain ⟨n, hn⟩ := finiteStageCover B hlf hcov (E.symm y)
    have heq : E '' CompactBlockStage.stageUnion B n =
        CompactBlockStage.stageUnion (fun i => E '' B i) n := by
      ext z
      constructor
      · rintro ⟨x, ⟨i, hi, hx⟩, rfl⟩
        exact ⟨i, hi, x, hx, rfl⟩
      · rintro ⟨i, hi, x, hx, rfl⟩
        exact ⟨x, ⟨i, hi, hx⟩, rfl⟩
    refine ⟨n, ?_⟩
    rw [← heq, ← E.image_interior]
    exact ⟨E.symm y, hn, E.apply_symm_apply y⟩

variable {W : Type u} [TopologicalSpace W]
variable {F : ℕ → Type v} [∀ i, TopologicalSpace (F i)]

/-- Interpret a point of a raw prism in the original space. -/
def rawPoint (D : ChunkProducts W F) (a : Σ i, F i × unitInterval) : W :=
  ((D.product a.1).symm a.2 : W)

/-- Evaluation on the quotient is well-defined by the exact seam normal form. -/
def evaluation (D : ChunkProducts W F) : GluedProducts D → W :=
  Quotient.lift (rawPoint D) (fun a b h =>
    (D.normalForm a.1 b.1 a.2 b.2).mp h)

/-- Choose a chunk containing the original point, then take its quotient class.
The choice disappears in `coordinate_class`. -/
def coordinateClass (D : ChunkProducts W F) (x : W) : GluedProducts D :=
  let i := (D.cover x).choose
  Quotient.mk D.seam ⟨i, D.product i ⟨x, (D.cover x).choose_spec⟩⟩

theorem evaluation_coordinate (D : ChunkProducts W F) (x : W) :
    evaluation D (coordinateClass D x) = x := by
  change (((D.product (D.cover x).choose).symm
    ((D.product (D.cover x).choose) ⟨x, (D.cover x).choose_spec⟩)) : W) = x
  simp

theorem coordinate_class (D : ChunkProducts W F) (i : ℕ) (a : F i × unitInterval) :
    coordinateClass D ((D.product i).symm a : W) = Quotient.mk D.seam ⟨i, a⟩ := by
  apply Quotient.sound
  apply (D.normalForm _ _ _ _).mpr
  simp

theorem continuous_coordinate [T2Space W] (D : ChunkProducts W F) : Continuous (coordinateClass D) := by
  apply D.locallyFinite.continuous
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    exact D.cover x
  · exact fun i => (D.compact i).isClosed
  · intro i
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (D.Z i).domRestrict (coordinateClass D) =
        fun x : D.Z i => Quotient.mk D.seam ⟨i, D.product i x⟩ := by
      funext x
      have h := coordinate_class D i (D.product i x)
      simpa using h
    rw [heq]
    exact continuous_quotient_mk'.comp (continuous_sigmaMk.comp (D.product i).continuous)

theorem continuous_evaluation (D : ChunkProducts W F) : Continuous (evaluation D) := by
  apply Continuous.quotient_lift
  apply continuous_sigma
  intro i
  exact continuous_subtype_val.comp (D.product i).symm.continuous

/-- A faithful homeomorphism to the glued raw product model, constructed using
closed locally finite pasting in the original space and the quotient topology. -/
def quotientHomeomorph [T2Space W] (D : ChunkProducts W F) : W ≃ₜ GluedProducts D where
  toFun := coordinateClass D
  invFun := evaluation D
  left_inv := evaluation_coordinate D
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h a => exact coordinate_class D a.1 a.2
  continuous_toFun := continuous_coordinate D
  continuous_invFun := continuous_evaluation D

/-- The frozen fallback theorem. No identification with a marked P × I occurs. -/
theorem chunkBlockChartsTarget_holds : chunkBlockChartsTarget.{u,v} := by
  intro W _ _ F _ D
  let E := quotientHomeomorph D
  refine ⟨E, coordinate_class D, blocksOfHomeomorph E D.Z D.compact
    D.locallyFinite D.cover, rfl, ?_⟩
  intros
  rfl

/-- The incidence assumption bounds an entire line, not only seam classes.
This is separate from the quotient-pasting theorem, which does not need it. -/
theorem line_two_consecutive (D : ChunkProducts W F) (a : Σ i, F i) :
    ∃ n : ℕ, ∀ b, D.line.r a b → b.1 = n ∨ b.1 = n + 1 := by
  by_cases hp : ∃ c, D.line.r a c ∧ c.1 + 1 = a.1
  · obtain ⟨c, hc, hci⟩ := hp
    refine ⟨c.1, ?_⟩
    intro b hb
    have hab := D.consecutive a b hb
    have hcb := D.consecutive c b (D.line.trans (D.line.symm hc) hb)
    omega
  · refine ⟨a.1, ?_⟩
    intro b hb
    have hab := D.consecutive a b hb
    have hnot : ¬ b.1 + 1 = a.1 := fun h => hp ⟨b, hb, h⟩
    omega

end Poincare4D.ChunkBlockCharts

#print axioms Poincare4D.ChunkBlockCharts.chunkBlockChartsTarget_holds
#print axioms Poincare4D.ChunkBlockCharts.line_two_consecutive

namespace Poincare4D.ChunkBlockCharts
universe u v w
/-- Explicit residual adapter, not a producer of the marked model product. -/
def chartsOfMarkedModel {W : Type u} {P : Type w}
    [TopologicalSpace W] [T2Space W] [TopologicalSpace P]
    {F : ℕ → Type v} [∀ i, TopologicalSpace (F i)]
    (D : ChunkProducts W F) (H : GluedProducts D ≃ₜ (P × unitInterval)) :
    CompactBlockStage.CompactBlockCharts W (P × unitInterval) :=
  blocksOfHomeomorph ((quotientHomeomorph D).trans H) D.Z D.compact D.locallyFinite D.cover
end Poincare4D.ChunkBlockCharts
