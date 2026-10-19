import ActualGloballyRegularSphereLevels
import ActualLevelTransport

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.RegularMorseSphereLevels
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ProperCobordism
open CountableMorseSupplier NativeComparisonTransport RegularCollarAttachment RegularLevelTransport
open ActualMorseLevelSpheres

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {k : ℕ} {hk : k≤5} {c : ℝ} {D₀ : MorseChart 5 k hk c fiveModel g}

theorem sphere_positive_band_regular (S : RegularSphereChart D₀) :
    ∀t∈Icc (c+(handleRadius S.chart)^2/2) (c+S.δ/2),
      RegularAt (g:=g) (f₀:=fun x : P=>g (bottom (U:Set P) x))
        (f₁:=fun x : U=>g (top (U:Set P) x)) t := by
  intro t ht
  have hc : c<t := (regularSphereChart_levels S).1.trans_le ht.1
  apply S.regular t _ (ne_of_gt hc)
  rw [abs_of_pos (sub_pos.mpr hc)]
  linarith [S.positive,ht.2]

theorem sphere_negative_band_regular (S : RegularSphereChart D₀) :
    ∀t∈Icc (c-S.δ/2) (c-handleHeight S.chart),
      RegularAt (g:=g) (f₀:=fun x : P=>g (bottom (U:Set P) x))
        (f₁:=fun x : U=>g (top (U:Set P) x)) t := by
  intro t ht
  have hc : t<c := ht.2.trans_lt (regularSphereChart_levels S).2.2.2
  apply S.regular t _ (ne_of_lt hc)
  rw [abs_of_neg (sub_neg.mpr hc)]
  linarith [S.positive,ht.1]

/-- Both collars are constructed from original g after the actual sphere
heights and regular bands have been internally certified. No field, flow,
collar, desired map or regular-band premise is an original-producer input. -/
structure SphereRegularCollars (S : RegularSphereChart D₀) where
  upper : NativeCollarData U g (c+(handleRadius S.chart)^2/2) (c+S.δ/2)
    (regularSphereChart_levels S).2.1.le
  lower : NativeCollarData U g (c-S.δ/2) (c-handleHeight S.chart)
    (regularSphereChart_levels S).2.2.1.le

theorem exists_original_sphere_regular_collars
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (D : OriginalMorseData U g f₀ f₁) (D₀ : MorseChart 5 k hk c fiveModel g) :
    ∃S : RegularSphereChart D₀, Nonempty (SphereRegularCollars S) := by
  obtain ⟨S⟩ := exists_original_regular_sphere_chart D D₀
  have hu := sphere_positive_band_regular S
  have hl := sphere_negative_band_regular S
  obtain ⟨Cu⟩ := exists_actual_regular_collar_attachment U g
    (c+(handleRadius S.chart)^2/2) (c+S.δ/2)
    (fun x : P=>g (bottom (U:Set P) x)) (fun x : U=>g (top (U:Set P) x))
    D.smooth D.sublevels (fun _=>rfl) (fun _=>rfl)
    (regularSphereChart_levels S).2.1
    (fun x hx=>(hu _ hx).1 x rfl)
    (fun x hx=>(hu _ hx).2.1 x rfl)
    (fun x hx=>(hu _ hx).2.2 x rfl)
  obtain ⟨Cl⟩ := exists_actual_regular_collar_attachment U g
    (c-S.δ/2) (c-handleHeight S.chart)
    (fun x : P=>g (bottom (U:Set P) x)) (fun x : U=>g (top (U:Set P) x))
    D.smooth D.sublevels (fun _=>rfl) (fun _=>rfl)
    (regularSphereChart_levels S).2.2.1
    (fun x hx=>(hl _ hx).1 x rfl)
    (fun x hx=>(hl _ hx).2.1 x rfl)
    (fun x hx=>(hl _ hx).2.2 x rfl)
  exact ⟨S,⟨⟨Cu,Cl⟩⟩⟩

variable {S : RegularSphereChart D₀}

/-- Move the actual upper sphere level to its genuinely regular upper anchor. -/
def upperAnchorHomeomorph (T : SphereRegularCollars S) :
    {x : CappedCylinder (U:Set P) // g x=c+(handleRadius S.chart)^2/2} ≃ₜ
      {x : CappedCylinder (U:Set P) // g x=c+S.δ/2} :=
  between T.upper.product _ ⟨le_rfl,(regularSphereChart_levels S).2.1.le⟩
    _ ⟨(regularSphereChart_levels S).2.1.le,le_rfl⟩

/-- Reverse the negative collar to move the actual attaching level down to
its genuinely regular lower anchor. Neither map crosses the critical value. -/
def lowerAnchorHomeomorph (T : SphereRegularCollars S) :
    {x : CappedCylinder (U:Set P) // g x=c-handleHeight S.chart} ≃ₜ
      {x : CappedCylinder (U:Set P) // g x=c-S.δ/2} :=
  between T.lower.product _ ⟨(regularSphereChart_levels S).2.2.1.le,le_rfl⟩
    _ ⟨le_rfl,(regularSphereChart_levels S).2.2.1.le⟩

def beltSphereAtUpperAnchor (T : SphereRegularCollars S) :=
  upperAnchorHomeomorph T ∘ beltSphereAt S.chart

def attachingSphereAtLowerAnchor (T : SphereRegularCollars S) :=
  lowerAnchorHomeomorph T ∘ attachingSphereAt S.chart

theorem beltSphereAtUpperAnchor_closedEmbedding [T2Space P] (T : SphereRegularCollars S) :
    IsClosedEmbedding (beltSphereAtUpperAnchor T) :=
  (upperAnchorHomeomorph T).isClosedEmbedding.comp (isClosedEmbedding_beltSphereAt _)

theorem attachingSphereAtLowerAnchor_closedEmbedding [T2Space P] (T : SphereRegularCollars S) :
    IsClosedEmbedding (attachingSphereAtLowerAnchor T) :=
  (lowerAnchorHomeomorph T).isClosedEmbedding.comp (isClosedEmbedding_attachingSphereAt _)

theorem upperAnchor_physical_ends (T : SphereRegularCollars S) (x) :
    ((upperAnchorHomeomorph T x).val∈range (bottom (U:Set P)) ↔
      x.val∈range (bottom (U:Set P))) ∧
    ((upperAnchorHomeomorph T x).val∈range (top (U:Set P)) ↔
      x.val∈range (top (U:Set P))) :=
  between_ends T.upper _ _ _ _ x

theorem lowerAnchor_physical_ends (T : SphereRegularCollars S) (x) :
    ((lowerAnchorHomeomorph T x).val∈range (bottom (U:Set P)) ↔
      x.val∈range (bottom (U:Set P))) ∧
    ((lowerAnchorHomeomorph T x).val∈range (top (U:Set P)) ↔
      x.val∈range (top (U:Set P))) :=
  between_ends T.lower _ _ _ _ x

end Poincare4D.RegularMorseSphereLevels
