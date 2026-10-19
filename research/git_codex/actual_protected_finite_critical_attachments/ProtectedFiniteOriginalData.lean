import ProtectedFiniteTraceGeometry

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ProtectedFiniteCriticalAttachments
open ProperCobordism ProperJointHandles OrderedInteriorSlabs
open DifferentialGeometry.Topology.Morse HCAllStrataCriticalValueContract
open NativeComparisonTransport FiniteCommonCriticalAttachments ProtectedRegularTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- Every crossing and every actual regular flow is produced internally,
with one and the same arbitrarily requested original protected cut d<u. -/
def actualProtectedFiniteData
    (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (d : ℝ) (hdu : d<u) (huv : u<v)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀a : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤a})
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) : ProtectedFiniteData F u v d := by
  have hC (i : valueIndex F) := exists_protected_common_crossing F hends d (value F i)
    (hdu.trans (value_interior F hends i).1) (value_mem F i)
    (buffer F hends i) (buffer_pos hends i) hg hsub hbottom htop
  let C : ∀i : valueIndex F, CommonCrossing F (value F i) (buffer F hends i) :=
    fun i => (hC i).choose
  have hClow (i : valueIndex F) : d≤value F i-(C i).scales.b := (hC i).choose_spec.1
  have hstart (k : Fin ((allCriticalValues F).card+1)) : d<commonGapStart u C k := by
    by_cases hz : k.val=0
    · rw [commonGapStart,dite_eq_left hz]
      exact hdu
    · rw [commonGapStart,dite_eq_right hz]
      have hi := value_interior F hends ⟨k.val-1,by have hk:=k.isLt; omega⟩
      change d<value F _+(C _).scales.b/4
      linarith [(C ⟨k.val-1,by have hk:=k.isLt; omega⟩).scales.positive,hi.1]
  have hgap (k : Fin ((allCriticalValues F).card+1)) :
      Nonempty (ProtectedTransport U g d (commonGapStart u C k) (commonGapEnd v C k)) := by
    have hp := chosen_gap_positive hends C huv k
    obtain ⟨hgi,hbi,hti⟩ := chosen_gap_regular hends C k
    exact exists_actual_protected_regular_transport U g f₀ f₁ hg hsub hbottom htop
      d _ _ (hstart k) hp hgi hbi hti
  let R := fun k => (hgap k).some
  exact {
    data := { n := (allCriticalValues F).card
              values := value F
              radii := buffer F hends
              crossing := C
              gap := fun k => (R k).transport }
    low_initial := hdu
    low_crossing := hClow
    low_gap := fun k => le_of_eq (R k).depth_eq.symm }

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- A real resident follows from any actual critical point, including either
endpoint stratum; nonemptiness is not assumed for the original quotient. -/
theorem protected_finite_resident_of_critical_value
    (F : JointFamily U g f₀ f₁ u v N) {d : ℝ} (D : ProtectedFiniteData F u v d)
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

/-- Original-data finite all-three-stratum attachment, now with an arbitrary
PREASSIGNED protected lower cut d. The source is the new literal recursive
complete adjunction, with original cells and actual endpoint provenance.
No desired maps, fields, flows, products, sequence or relative-fixing input
is present. This remains a FINITE theorem, not infinite proper gluing. -/
theorem exists_actual_protected_finite_critical_attachments
    (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (d : ℝ) (hdu : d<u) (huv : u<v)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀a : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤a})
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x) :
    ∃D : ProtectedFiniteData F u v d,
      D.data.n=(allCriticalValues F).card ∧
      range D.data.values=(allCriticalValues F : Set ℝ) ∧ StrictMono D.data.values ∧
      ∃H : D.model≃ₜSublevelSpace g v, H=D.homeomorph ∧
        (∀z, ((H z).val∈range (bottom (U:Set P)) ↔ z∈D.bottomTrace) ∧
          ((H z).val∈range (top (U:Set P)) ↔ z∈D.topTrace)) ∧
        (∀x : SublevelSpace g u, g x.val≤d → (H (D.originalLower x)).val=x.val) ∧
        (∀y : SublevelSpace g v, g y.val≤d →
          ∃hx : g y.val≤u, H.symm y=D.originalLower ⟨y.val,hx⟩) ∧
        (Nonempty D.model ↔ Nonempty (SublevelSpace g v)) ∧
        ((allCriticalValues F).Nonempty → Nonempty D.model) ∧
        ((allCriticalValues F).card=0 → D.model=SublevelSpace g u) := by
  let D := actualProtectedFiniteData F hends d hdu huv hg hsub hbottom htop
  refine ⟨D,rfl,value_range F,value_strictMono F,D.homeomorph,rfl,D.homeomorph_ends,
    D.deep_fixed,D.inverse_deep,D.model_nonempty_iff,?_,?_⟩
  · rintro ⟨c,hc⟩
    exact protected_finite_resident_of_critical_value F D hbottom htop c hc
  · intro h
    exact D.model_of_no_values (show D.data.n=0 from h)

end Poincare4D.ProtectedFiniteCriticalAttachments
