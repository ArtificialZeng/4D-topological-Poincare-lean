import BentModelRead

/-! A genuine attaching quotient for the entire linear-normal boundary model.
The attachment is computed from the complete closed half-handle and its exact
lower intersection. No attachment/homeomorphism certificate is an input. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ProperMorseFullSlab
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment

private theorem continuous_boundaryValue {k:ℕ} (hk:k≤4) (c:ℝ) : Continuous (boundaryValue hk c) := by
  exact ((contDiff_morseNormalForm hk c : ContDiff ℝ ∞ (morseNormalForm hk c)).continuous.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd)

/-- The entire physical model half-handle is compact, including its normal
rim and zero-time face. It is not assumed compact as a certificate. -/
theorem isCompact_physicalHalfHandle {k:ℕ} (hk:k≤4) (ε r:ℝ) (hε:0<ε) (hr:r≠0) :
    IsCompact (physicalHalfHandle hk ε r) := by
  let hk5:k≤5 := hk.trans (by norm_num)
  have hM : IsCompact (modelHandle hk5 ε r) := by
    have heq : modelHandle hk5 ε r=range (modelHandleMap hk5 ε r) := by
      ext y
      exact mem_modelHandle hk5 ε r hε hr y
    rw [heq]
    exact isCompact_range (continuous_modelHandleMap hk5 ε r)
  let S := {y:MorseModel 5 | y∈modelHandle hk5 ε r ∧ 0≤y (Fin.last 4)}
  have hS:IsCompact S := hM.inter_right (isClosed_le continuous_const (continuous_apply (Fin.last 4)))
  have hcont : Continuous (fun y:S=>boundarySquareCoordinates ⟨y.val,y.property.2⟩) :=
    boundarySquareCoordinates.continuous.comp (continuous_subtype_val.subtype_mk _)
  have heq : (fun y:S=>boundarySquareCoordinates ⟨y.val,y.property.2⟩) '' (univ:Set S)=
      physicalHalfHandle hk ε r := by
    ext p
    constructor
    · rintro ⟨y,_,rfl⟩
      change squareLift (boundarySquareCoordinates ⟨y.val,y.property.2⟩)∈modelHandle hk5 ε r
      have he:=congrArg Subtype.val (boundarySquareCoordinates.symm_apply_apply ⟨y.val,y.property.2⟩)
      rw [show squareLift (boundarySquareCoordinates ⟨y.val,y.property.2⟩)=y.val from he]
      exact y.property.1
    · intro hp
      have hz:0≤squareLift p (Fin.last 4) := by
        rw [squareLift,Fin.snoc_last];exact Real.sqrt_nonneg _
      refine ⟨⟨squareLift p,hp,hz⟩,mem_univ _,?_⟩
      exact boundarySquareCoordinates.apply_symm_apply p
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  rw [←heq]
  exact isCompact_univ.image hcont

def halfAttachingInclusion {k:ℕ} (hk:k≤4) (c ε r:ℝ) :
    {p:physicalHalfHandle hk ε r // boundaryValue hk c p.val=c-ε}→physicalHalfHandle hk ε r :=
  Subtype.val

def halfAttachingMap {k:ℕ} (hk:k≤4) (c ε r:ℝ) :
    {p:physicalHalfHandle hk ε r // boundaryValue hk c p.val=c-ε}→
      {p:BoundaryPlane // boundaryValue hk c p≤c-ε} :=
  fun p=>⟨p.val.val,p.property.le⟩

private theorem handle_lower_bound {k:ℕ} (hk:k≤4) (c ε r:ℝ)
    (p:physicalHalfHandle hk ε r) : c-ε≤boundaryValue hk c p.val := by
  have h := (physicalHalfHandle_iff hk ε r p.val).mp p.property
  unfold boundaryValue
  rw [morseNormalForm_split]
  linarith [h.2]

/-- Full quotient attachment to the entire original lower model sublevel,
followed by a homeomorphism onto the entire ORIGINAL upper q+t sublevel.
The closed half-handle and its entire attaching face are constructed sets. -/
def boundaryHalfHandleAttachment {k:ℕ} (hk:k≤4) (c ε r δ:ℝ)
    (hε:0<ε) (hδ:0<δ) (hδr:δ<r^2) :
    DifferentialGeometry.Topology.AdjunctionSpace (halfAttachingInclusion hk c ε r)
      (halfAttachingMap hk c ε r) ≃ₜ
      {p:BoundaryPlane // boundaryValue hk c p≤c+r^2/2} := by
  have hr:r≠0 := by intro h;rw [h] at hδr;nlinarith
  letI : CompactSpace (physicalHalfHandle hk ε r) :=
    isCompact_iff_compactSpace.mp (isCompact_physicalHalfHandle hk ε r hε hr)
  let L := {p:BoundaryPlane | boundaryValue hk c p≤c-ε}
  let i := halfAttachingInclusion hk c ε r
  let φ := halfAttachingMap hk c ε r
  let d : physicalHalfHandle hk ε r→BoundaryPlane := Subtype.val
  have hf : ∀a,(φ a:BoundaryPlane)=d (i a) := fun _=>rfl
  have hmeet : ∀p:physicalHalfHandle hk ε r,d p∈L→p∈range i := by
    intro p hp
    exact ⟨⟨p,le_antisymm hp (handle_lower_bound hk c ε r p)⟩,rfl⟩
  let E := adjunctionHomeomorphUnionImage i φ d hf Subtype.val_injective
    continuous_subtype_val hmeet ((isClosed_Iic.preimage (continuous_boundaryValue hk c)))
  have heq : {p:BoundaryPlane | p∈L∪range d}=
      {p:BoundaryPlane | boundaryValue hk c p≤c-ε ∨ p∈physicalHalfHandle hk ε r} := by
    ext p
    change (boundaryValue hk c p≤c-ε ∨ p∈range d) ↔ _
    have hrange : p∈range d ↔ p∈physicalHalfHandle hk ε r := by
      constructor
      · rintro ⟨q,rfl⟩;exact q.property
      · exact fun hp=>⟨⟨p,hp⟩,rfl⟩
    rw [hrange]
    rfl
  exact E.trans ((Homeomorph.setCongr heq).trans (linearBoundaryModelCrossing hk c ε r δ hδ hδr))

/-- The complete lower branch marking of the attaching quotient. The crossing
moves it by the specified model homeomorphism; it is NOT asserted pointwise fixed. -/
theorem boundaryHalfHandleAttachment_lower {k:ℕ} (hk:k≤4) (c ε r δ:ℝ)
    (hε:0<ε) (hδ:0<δ) (hδr:δ<r^2)
    (p:{p:BoundaryPlane // boundaryValue hk c p≤c-ε}) :
    boundaryHalfHandleAttachment hk c ε r δ hε hδ hδr
      (adjunctionLower (i:=halfAttachingInclusion hk c ε r) (halfAttachingMap hk c ε r) p)=
      linearBoundaryModelCrossing hk c ε r δ hδ hδr ⟨p.val,Or.inl p.property⟩ := rfl

/-- The complete closed-half-handle branch marking, including all normal and
attaching-boundary points. -/
theorem boundaryHalfHandleAttachment_cell {k:ℕ} (hk:k≤4) (c ε r δ:ℝ)
    (hε:0<ε) (hδ:0<δ) (hδr:δ<r^2) (p:physicalHalfHandle hk ε r) :
    boundaryHalfHandleAttachment hk c ε r δ hε hδ hδr
      (adjunctionCell (halfAttachingInclusion hk c ε r) (halfAttachingMap hk c ε r) p)=
      linearBoundaryModelCrossing hk c ε r δ hδ hδr ⟨p.val,Or.inr p.property⟩ := rfl

end Poincare4D.ProperMorseFullSlab
