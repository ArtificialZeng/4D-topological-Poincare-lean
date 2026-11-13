import DisjointPieces
import IdealAmbientCore
import AnnularSaturation
import IdealHandleSanity
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AnnularLayers
open Set Topology
open Poincare4D.IdealDesign Poincare4D.IdealWholeModel Poincare4D.IdealHandleModel
open Poincare4D.BingShrinking (restrictPiece)
open Poincare4D.BingShrinking.Whitehead (Ambient)

def coreAnnulus : Set ↥coreK := Subtype.val ⁻¹' annularDomain
def coreFixed : Set ↥coreK := {x | (x : Ambient) ∉ coreU}
def firstMap {P θ} (M : AlphaCoreModel P θ) := restrictPiece M.π coreK
def firstOpen {P θ} (M : AlphaCoreModel P θ) := firstMap M '' coreAnnulus
def secondOpen {P θ} (M : AlphaCoreModel P θ) := M.α₂ '' firstOpen M

theorem coreAnnulus_open : IsOpen coreAnnulus := isOpen_annularDomain.preimage continuous_subtype_val
theorem coreFixed_closed : IsClosed coreFixed := isOpen_coreU.isClosed_compl.preimage continuous_subtype_val

theorem firstMap_continuous {P θ} (M : AlphaCoreModel P θ) : Continuous (firstMap M) :=
  (M.stepOne.1.comp continuous_subtype_val).subtype_mk _
theorem firstMap_surjective {P θ} (M : AlphaCoreModel P θ) : Function.Surjective (firstMap M) := imageRestriction_surj M.π coreK

theorem saturation_factors {X Y Z : Type} (f : X → Y) (g : Y → Z)
    (hs : Function.Surjective f) (U : Set X)
    (hU : (g ∘ f) ⁻¹' ((g ∘ f) '' U) = U) :
    f ⁻¹' (f '' U) = U ∧ g ⁻¹' (g '' (f '' U)) = f '' U := by
  constructor
  · ext x
    constructor
    · rintro ⟨z,hz,he⟩
      exact (Set.ext_iff.1 hU x).1 ⟨z,hz,congrArg g he⟩
    · exact fun hx => ⟨x,hx,rfl⟩
  · ext y
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,he⟩
      obtain ⟨z,rfl⟩ := hs y
      have hz : z ∈ U := (Set.ext_iff.1 hU z).1 ⟨x,hx,he⟩
      exact ⟨z,hz,rfl⟩
    · exact fun hy => ⟨y,hy,rfl⟩

theorem model_annular_saturated {P θ} (M : AlphaCoreModel P θ) (hA : AdmissibleDesign P θ) :
    M.F ⁻¹' (M.F '' coreAnnulus) = coreAnnulus := by
  obtain ⟨hP,hn,ρ,ε,κ,W,hρ,hF,hsep⟩ := hA
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    have hrel := (M.fibres hP hn hρ hF y x).1 he
    exact annularSaturation_holds P θ ⟨hP,hn,ρ,ε,κ,W,hρ,hF,hsep⟩ y x hy hrel
  · exact fun hx => ⟨x,hx,rfl⟩

theorem factor_saturations {P θ} (M : AlphaCoreModel P θ) (hA : AdmissibleDesign P θ) :
    (firstMap M) ⁻¹' ((firstMap M) '' coreAnnulus) = coreAnnulus ∧
    M.α₂ ⁻¹' (M.α₂ '' firstOpen M) = firstOpen M ∧
    M.α₃ ⁻¹' (M.α₃ '' secondOpen M) = secondOpen M := by
  have hf := saturation_factors (firstMap M) (M.α₃ ∘ M.α₂) (firstMap_surjective M)
    coreAnnulus (model_annular_saturated M hA)
  exact ⟨hf.1,saturation_factors M.α₂ M.α₃ M.disk.2.1 (firstOpen M) hf.2⟩

theorem firstOpen_open {P θ} (M : AlphaCoreModel P θ) (hA : AdmissibleDesign P θ) : IsOpen (firstOpen M) := by
  letI : CompactSpace ↥coreK := isCompact_iff_compactSpace.1 isCompact_coreK
  have hq := (firstMap_continuous M).isClosedMap.isQuotientMap (firstMap_continuous M) (firstMap_surjective M)
  exact hq.isOpen_preimage.mp (by change IsOpen ((firstMap M) ⁻¹' ((firstMap M) '' coreAnnulus)); rw [(factor_saturations M hA).1]; exact coreAnnulus_open)

theorem secondOpen_open {P θ} (M : AlphaCoreModel P θ) (hA : AdmissibleDesign P θ) : IsOpen (secondOpen M) := by
  letI : CompactSpace ↥(M.π '' coreK) := isCompact_iff_compactSpace.1 (isCompact_coreK.image M.stepOne.1)
  have hq := M.disk.1.isClosedMap.isQuotientMap M.disk.1 M.disk.2.1
  exact hq.isOpen_preimage.mp (by change IsOpen (M.α₂ ⁻¹' (M.α₂ '' firstOpen M)); rw [(factor_saturations M hA).2.1]; exact firstOpen_open M hA)

theorem model_compact_second {P θ} (M : AlphaCoreModel P θ) : CompactSpace M.X₂ := by
  letI : CompactSpace ↥(M.π '' coreK) := isCompact_iff_compactSpace.1 (isCompact_coreK.image M.stepOne.1)
  exact ⟨by rw [← M.disk.2.1.range_eq]; exact isCompact_range M.disk.1⟩

theorem model_compact_final {P θ} (M : AlphaCoreModel P θ) : CompactSpace M.Y := by
  letI := model_compact_second M
  exact ⟨by rw [← M.hole.2.1.range_eq]; exact isCompact_range M.hole.1⟩

theorem thirdOpen_open {P θ} (M : AlphaCoreModel P θ) (hA : AdmissibleDesign P θ) :
    IsOpen (M.α₃ '' secondOpen M) := by
  letI := model_compact_second M
  have hq := M.hole.1.isClosedMap.isQuotientMap M.hole.1 M.hole.2.1
  exact hq.isOpen_preimage.mp (by rw [(factor_saturations M hA).2.2]; exact secondOpen_open M hA)

theorem majorant_precompose {X Y X' : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace X']
    (q : X → Y) (s : X' ≃ₜ X) (A : Set X)
    (h : MajorantNearHomeomorphismRel q A) : MajorantNearHomeomorphismRel (q ∘ s) (s ⁻¹' A) := by
  intro η hη hp
  obtain ⟨e,he,hfix⟩ := h (η ∘ s.symm) (hη.comp s.symm.continuous) (fun x => hp _)
  refine ⟨s.trans e,fun x => ?_,fun x hx => hfix _ hx⟩
  simpa using he (s x)

theorem imageRestriction_countableNull {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] (q : X → Y) (hc : Continuous q) (hs : Function.Surjective q)
    (hn : ∀ δ : ℝ, 0 < δ → (Poincare4D.LargeFiberValues q δ).Finite)
    (hst : ∀ y, (q ⁻¹' {y}).Nontrivial → Nonempty (Poincare4D.BingShrinking.StarLikeChart (q ⁻¹' {y})))
    (U : Set X) (ho : IsOpen (q '' U)) (hsat : q ⁻¹' (q '' U) = U)
    (A : Set X) (hA : IsClosed A) (ha : ∀ y, (q ⁻¹' {y}).Nontrivial → Disjoint (q ⁻¹' {y}) A) :
    MajorantNearHomeomorphismRel (imageRestriction q U) (Subtype.val ⁻¹' A) := by
  exact majorant_precompose ((q '' U).restrictPreimage q) (Homeomorph.setCongr hsat.symm) _
    (countableNull_open q hc hs hn hst (q '' U) ho A hA ha)
end Poincare4D.AnnularLayers
