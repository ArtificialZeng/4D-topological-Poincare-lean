import CommonFiniteGapGeometry
import ActualNativeSlabProductsSupplier

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.FiniteCommonCriticalAttachments
open ProperCobordism ProperJointHandles OrderedInteriorSlabs
open DifferentialGeometry.Topology.Morse HCAllStrataCriticalValueContract
open NativeComparisonTransport ActualNativeRegularSlabProducts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- The entire finite original crossing/gap collection is actually produced:
all values, scalar buffers, complete original all-strata adjunctions, local
maps and actual regular flows are internal outputs. In particular hproducts
is discharged by the actual original-g supplier, not a remaining premise. -/
def actualCommonFiniteData
    (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (huv : u<v) (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀a : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤a})
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) : CommonFiniteData F u v := by
  let C : ∀i : valueIndex F, CommonCrossing F (value F i) (buffer F hends i) :=
    fun i => (exists_common_crossing F hends (value F i) (value_mem F i)
      (buffer F hends i) (buffer_pos hends i) hg hsub hbottom htop).some
  have hproducts := has_all_actual_native_regular_slab_products U g f₀ f₁ hg hsub hbottom htop
  have hgap (k : Fin ((allCriticalValues F).card+1)) :
      Nonempty (RegularTransport U g (commonGapStart u C k) (commonGapEnd v C k)) := by
    have hpositive := chosen_gap_positive hends C huv k
    obtain ⟨hgi,hbi,hti⟩ := chosen_gap_regular hends C k
    exact exists_regular_transport U g _ _ hg hpositive (hproducts _ _ hpositive hgi hbi hti)
  exact { n := (allCriticalValues F).card
          values := value F
          radii := buffer F hends
          crossing := C
          gap := fun k => (hgap k).some }

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- A real source-level resident whenever an actual critical value is present.
Both endpoint critical cases use the original baseline equalities; there is
no assumed nonempty quotient or silently dropped boundary stratum. -/
theorem finite_model_resident_of_critical_value
    (F : JointFamily U g f₀ f₁ u v N) (D : CommonFiniteData F u v)
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x)
    (c : ℝ) (hc : c∈allCriticalValues F) : Nonempty D.model := by
  rcases (exact_membership_checkpoint F c).mp hc with
    ⟨x,hx,-,he⟩|⟨x,hx,-,he⟩|⟨x,hx,-,he⟩
  · exact D.model_resident_from_original_upper x hx.2
  · apply D.model_resident_from_original_upper (bottom (U:Set P) x)
    rw [hbottom]
    exact hx.2
  · apply D.model_resident_from_original_upper (top (U:Set P) x)
    rw [htop]
    exact hx.2

/-- Actual arbitrary FINITE original all-three-stratum Morse attachment on
an original regular endpoint slab. The carrier is the recursively constructed
literal quotient, with every original complete cell and real endpoint
provenance at each value. No desired field/flow/map, hproducts, sequence,
rounding or crossing is supplied by the caller. This is not a countably
infinite proper decomposition, cancellation, product or DET theorem. -/
theorem exists_actual_finite_common_critical_attachments
    (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (huv : u<v) (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀a : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤a})
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) :
    ∃D : CommonFiniteData F u v,
      D.n=(allCriticalValues F).card ∧ range D.values=(allCriticalValues F : Set ℝ) ∧
      StrictMono D.values ∧
      ∃H : D.model≃ₜSublevelSpace g v, H=D.homeomorph ∧
        (∀z, ((H z).val∈range (bottom (U:Set P)) ↔ z∈D.bottomTrace) ∧
          ((H z).val∈range (top (U:Set P)) ↔ z∈D.topTrace)) ∧
        (Nonempty D.model ↔ Nonempty (SublevelSpace g v)) ∧
        ((allCriticalValues F).Nonempty → Nonempty D.model) ∧
        ((allCriticalValues F).card=0 → D.model=SublevelSpace g u) ∧
        ∃d : ℝ, d<u ∧
          (∀x : SublevelSpace g u, g x.val≤d → (H (D.originalLower x)).val=x.val) ∧
          (∀y : SublevelSpace g v, g y.val≤d →
            ∃hx : g y.val≤u, H.symm y=D.originalLower ⟨y.val,hx⟩) := by
  let D := actualCommonFiniteData F hends huv hg hsub hbottom htop
  have hn : D.n=(allCriticalValues F).card := rfl
  have hrange : range D.values=(allCriticalValues F : Set ℝ) := value_range F
  have hmono : StrictMono D.values := value_strictMono F
  refine ⟨D,hn,hrange,hmono,D.homeomorph,rfl,D.homeomorph_ends,D.model_nonempty_iff,?_,?_,
    D.terminal.depth,D.terminal.depth_lt,D.deep_fixed,D.inverse_deep⟩
  · rintro ⟨c,hc⟩
    exact finite_model_resident_of_critical_value F D hbottom htop c hc
  · intro h
    exact D.model_of_no_values (hn.trans h)
end Poincare4D.FiniteCommonCriticalAttachments
