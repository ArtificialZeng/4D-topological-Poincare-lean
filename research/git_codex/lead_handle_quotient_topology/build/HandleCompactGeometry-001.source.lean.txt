import HandleEnds
noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set Topology Metric
open Poincare4D.IdealDesign
open Poincare4D.IdealWholeModel
open Poincare4D.BingShrinking.Whitehead (Ambient)

/-- The normal boundary is retained only in this auxiliary compactification. -/
def closedHandleSet : Set (ℂ × ℂ) := {z | ‖z.1‖ ≤ 4 ∧ ‖z.2‖ ≤ 4}
abbrev ClosedHandle := ↥closedHandleSet

theorem compact_closedHandleSet : IsCompact closedHandleSet := by
  have he : closedHandleSet = closedBall (0 : ℂ) 4 ×ˢ closedBall (0 : ℂ) 4 := by
    ext z; simp [closedHandleSet,mem_closedBall_zero_iff]
  rw [he]; exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
instance : CompactSpace ClosedHandle := isCompact_iff_compactSpace.1 compact_closedHandleSet

def centralClosed : Set ClosedHandle := {z | ‖(z : ℂ × ℂ).1‖ ≤ 3 ∧ ‖(z : ℂ × ℂ).2‖ ≤ 1}
def retainedClosed : Set ClosedHandle := {z | ‖(z : ℂ × ℂ).2‖ < 4}

theorem centralClosed_closed : IsClosed centralClosed :=
  (isClosed_le ((continuous_fst.comp continuous_subtype_val).norm) continuous_const).inter
    (isClosed_le ((continuous_snd.comp continuous_subtype_val).norm) continuous_const)

def endCylinder : Set Ambient := {X | X.2.1 ∈ Icc (0 : ℝ) 1 ∧ ‖X.2.2‖ ≤ 3}
abbrev EndCylinder := ↥endCylinder

theorem compact_endCylinder : IsCompact endCylinder := by
  have he : endCylinder = (univ : Set Real.Angle) ×ˢ (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 3) := by
    ext X; simp [endCylinder,mem_closedBall_zero_iff]
  rw [he]; exact isCompact_univ.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
instance : CompactSpace EndCylinder := isCompact_iff_compactSpace.1 compact_endCylinder

theorem endCylinder_radial (X : EndCylinder) : 0 < radial (X : Ambient).2.1 := by
  dsimp [radial]; linarith [X.2.1.1]

def closedChart (X : EndCylinder) : ClosedHandle := ⟨rawChart X, by
  constructor
  · exact X.2.2.trans (by norm_num)
  · rw [norm_rawChart (endCylinder_radial X)]; dsimp [radial]; linarith [X.2.1.2]⟩

theorem continuous_closedChart : Continuous closedChart :=
  (continuous_rawChart.comp continuous_subtype_val).subtype_mk _

theorem closedChart_injective : Function.Injective closedChart := by
  intro X Y he
  apply Subtype.ext
  exact polarChart.injOn (endCylinder_radial X) (endCylinder_radial Y) (congrArg Subtype.val he)

theorem closedChart_central (X : EndCylinder) : closedChart X ∈ centralClosed ↔ (X : Ambient).2.1 = 0 := by
  change (‖(X : Ambient).2.2‖ ≤ 3 ∧ ‖(rawChart X).2‖ ≤ 1) ↔ _
  rw [norm_rawChart (endCylinder_radial X)]
  dsimp [radial]
  constructor
  · intro h; linarith [X.2.1.1,h.2]
  · intro h; exact ⟨X.2.2,by linarith⟩

theorem closedChart_retained (X : EndCylinder) : closedChart X ∈ retainedClosed ↔ (X : Ambient).2.1 < 1 := by
  change ‖(rawChart X).2‖ < 4 ↔ _
  rw [norm_rawChart (endCylinder_radial X)]
  dsimp [radial]; constructor <;> intro h <;> linarith

/-- Closedness of the Ambient relation is independent of Step 3. -/
theorem ambientRelation_closed {P : List Bool → Set (List Step)}
    {θ : List Bool → List Step → ℝ × ℝ → ℝ} (hA : AdmissibleDesign P θ) :
    IsClosed {z : Ambient × Ambient | AmbientMinusRel P θ z.1 z.2} := by
  obtain ⟨hP,hn,ρ,eps,κ,W,hρ,hF,hS⟩ := hA
  obtain ⟨M⟩ := exists_alphaCoreModel hP hn hρ hF
  let q := ambientMinusProjection P θ
  have hq : IsAmbientMinusQuotient P θ q := canonical_minus_spec
  haveI : TopologicalSpace.MetrizableSpace (AmbientMinusQuotient P θ) :=
    supported_metrizable q hq.1 isCompact_coreK (M.compact_kernel hP hn hρ hF q hq)
      (minus_support hP hn hρ hF hq)
  have he : {z : Ambient × Ambient | AmbientMinusRel P θ z.1 z.2} =
      {z | q z.1 = q z.2} := by ext z; exact (hq.2 _ _).symm
  rw [he]
  exact isClosed_eq (hq.1.continuous.comp continuous_fst) (hq.1.continuous.comp continuous_snd)

def closedRayPair (P : List Bool → Set (List Step))
    (θ : List Bool → List Step → ℝ × ℝ → ℝ) (x y : ClosedHandle) : Prop :=
  ∃ X Y : EndCylinder, AmbientMinusRel P θ (X : Ambient) (Y : Ambient) ∧
    x = closedChart X ∧ y = closedChart Y

def compactHandleRel (P : List Bool → Set (List Step))
    (θ : List Bool → List Step → ℝ × ℝ → ℝ) (x y : ClosedHandle) : Prop :=
  x = y ∨ (x ∈ centralClosed ∧ y ∈ centralClosed) ∨ closedRayPair P θ x y

theorem compact_closedRayPair {P : List Bool → Set (List Step)}
    {θ : List Bool → List Step → ℝ × ℝ → ℝ} (hA : AdmissibleDesign P θ) :
    IsCompact {z : ClosedHandle × ClosedHandle | closedRayPair P θ z.1 z.2} := by
  have hc : IsCompact {z : EndCylinder × EndCylinder | AmbientMinusRel P θ (z.1 : Ambient) (z.2 : Ambient)} :=
    ((ambientRelation_closed hA).preimage (continuous_subtype_val.prodMap continuous_subtype_val)).isCompact
  have he : {z : ClosedHandle × ClosedHandle | closedRayPair P θ z.1 z.2} =
      Prod.map closedChart closedChart '' {z : EndCylinder × EndCylinder |
        AmbientMinusRel P θ (z.1 : Ambient) (z.2 : Ambient)} := by
    ext z
    constructor
    · rintro ⟨X,Y,h,hx,hy⟩; exact ⟨(X,Y),h,Prod.ext hx.symm hy.symm⟩
    · rintro ⟨⟨X,Y⟩,h,rfl⟩; exact ⟨X,Y,h,rfl,rfl⟩
  rw [he]
  exact hc.image (continuous_closedChart.prodMap continuous_closedChart)

theorem compact_compactHandleRel {P : List Bool → Set (List Step)}
    {θ : List Bool → List Step → ℝ × ℝ → ℝ} (hA : AdmissibleDesign P θ) :
    IsCompact {z : ClosedHandle × ClosedHandle | compactHandleRel P θ z.1 z.2} := by
  exact (isCompact_diagonal (X := ClosedHandle)).union
    ((centralClosed_closed.isCompact.prod centralClosed_closed.isCompact).union (compact_closedRayPair hA))
end Poincare4D.IdealHandleModel
