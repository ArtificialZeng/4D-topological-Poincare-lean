import PrescribedLocalFieldGluing
import NativeOriginalLocalFields
import ActualRadialShellGeometry
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Same-original-chart radial/exterior patch

The original local end/interior right inverses are glued with homogeneous
linear constraints that force the actual radial field on a prescribed closed
part of its genuine open shell. Neither a patched field nor a flow is an
input. The safe compact set and its true native noncriticality are retained
geometric inputs; constructing the protected entire crossing flow is separate.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRadialExteriorPatch
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ActualGlobalSpatialFamilyField ActualUnconditionalSpatialFamilyField
open ActualCriticalShellField ProperMorseHandleCharts ActualSmoothMorseNormalProducts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {c : ℝ}

/-- Produced native field on the SAME original cobordism. Matching is an
output on A∩K, not a certificate assumed in the construction. -/
structure ActualRadialExteriorField
    (Dq : MorseChart 5 2 two_le_five c fiveModel g)
    (K A : Set (CappedCylinder (U:Set P))) where
  V : (x:CappedCylinder (U:Set P)) → TangentSpace nativeModel x
  smooth : ContMDiff nativeModel nativeModel.tangent ∞
    (fun x => (⟨x,V x⟩ : TangentBundle nativeModel _))
  compact : IsCompact (tsupport V)
  rate : ∀x∈K, (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V x) : ℝ) = 1
  bounds : ∀x, 0 ≤ NormedSpace.fromTangentSpace (g x)
      (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V x)) ∧
    NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V x)) ≤ 1
  tangent_ends : ∀x, x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)) →
    (mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) x (V x) : ℝ) = 0
  radial : ∀x∈A∩K, V x = chartRadialField Dq x
  radius_rate : ∀x∈A∩K,
    (mfderiv nativeModel 𝓘(ℝ,ℝ) (actualRadiusSq Dq) x (V x) : ℝ) = 0
  parallel : ∀x∈A, ∃s:ℝ, V x=s • chartRadialField Dq x
  radius_rate_shell : ∀x∈A,
    (mfderiv nativeModel 𝓘(ℝ,ℝ) (actualRadiusSq Dq) x (V x) : ℝ) = 0

/-- Actual original local fields + the actual original q chart produce a
compact native field, tangent to both physical ends, with dg=1 on K and exact
radial matching on A∩K, parallelism and zero radius rate on WHOLE A. The true entire-window end regularity is explicit;
no entire native regular band THROUGH q is assumed. -/
theorem exists_original_radial_exterior_field
    (D : OriginalMorseData U g f₀ f₁)
    (Dq : MorseChart 5 2 two_le_five c fiveModel g)
    {a b : ℝ} (K : Set (CappedCylinder (U:Set P))) (hK : IsCompact K)
    (hband : ∀x∈K, g x∈Icc a b)
    (hreg : ∀x∈K, ¬IsCriticalPointAt nativeModel g x)
    (hB : ∀x:P, f₀ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT : ∀x:U, f₁ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)
    (A : Set (CappedCylinder (U:Set P))) (hA : IsClosed A)
    (hAO : A ⊆ actualShell Dq)
    (hinterior : ∀x∈actualShell Dq, nativeModel.IsInteriorPoint x) :
    Nonempty (ActualRadialExteriorField Dq K A) := by
  let W := CappedCylinder (U:Set P)
  let : SigmaCompactSpace W := sigmaCompactSpace_of_compact_sublevels D.sublevels
  let rate : (x:W) → TangentSpace nativeModel x →L[ℝ] ℝ :=
    fun x => mfderiv nativeModel 𝓘(ℝ,ℝ) g x
  let height : Unit → (x:W) → TangentSpace nativeModel x →L[ℝ] ℝ :=
    fun _ x => mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) x
  let B : Unit → Set W := fun _ =>
    range (bottom (U:Set P)) ∪ range (top (U:Set P))
  let R : (x:W) → TangentSpace nativeModel x := fun x => -chartRadialField Dq x
  have hlocal : ∀x:K, ∃O:Set W, x.val∈O ∧ IsOpen O ∧
      ∃Z:(y:W) → TangentSpace nativeModel y,
        (∀y∈O,rate y (Z y)=-1) ∧
        ContMDiffOn nativeModel nativeModel.tangent ∞
          (fun y => (⟨y,Z y⟩ : TangentBundle nativeModel W)) O ∧
        ∀i y,y∈O→y∈B i→height i y (Z y)=0 := by
    intro x
    obtain ⟨O,hx,hO,Z,hZ,hr,he⟩ :=
      exists_original_native_local_fields D K hband hreg hB hT x.val x.property
    exact ⟨O,hx,hO,Z,hr,hZ,fun _ y hy hb => he y hy hb⟩
  have hRrate : ∀x∈actualShell Dq, rate x (R x)=-1 := by
    intro x hx
    change (mfderiv nativeModel 𝓘(ℝ,ℝ) g x) (-chartRadialField Dq x) = -1
    rw [map_neg,original_dg_actualRadialField D Dq hx]
  have hRsm : ContMDiffOn nativeModel nativeModel.tangent ∞
      (fun x => (⟨x,R x⟩ : TangentBundle nativeModel W)) (actualShell Dq) :=
    (contMDiffOn_actualRadialField Dq).neg_section
  have hRheight : ∀i x,x∈actualShell Dq→x∈B i→height i x (R x)=0 := by
    intro i x hx he
    have hbound : x ∈ nativeModel.boundary W := by
      change x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)) at he
      have hbdy : nativeModel.boundary W =
          range (bottom (U:Set P)) ∪ range (top (U:Set P)) :=
        CappedBoundary.boundary_eq_ends U
      rw [hbdy]
      exact he
    exact False.elim (Set.disjoint_left.mp nativeModel.disjoint_interior_boundary
      (hinterior x hx) hbound)
  obtain ⟨Z,hZ,hZc,hr,hbounds,he,hmatch,hparallel⟩ :=
    glue_compact_fields_with_prescribed_local_field nativeModel rate Unit height B K hK hlocal
      (actualShell Dq) A (isOpen_actualShell Dq) hA hAO R hRrate hRsm hRheight
  let V : (x:W) → TangentSpace nativeModel x := fun x => -Z x
  have hradial : ∀x∈A∩K, V x = chartRadialField Dq x := by
    intro x hx
    change -Z x = chartRadialField Dq x
    rw [hmatch x hx]
    exact neg_neg _
  have hparallelV : ∀x∈A, ∃s:ℝ, V x=s • chartRadialField Dq x := by
    intro x hx
    have hp := hparallel x hx
    change Z x + rate x (Z x) • (-chartRadialField Dq x)=0 at hp
    have hz : Z x=rate x (Z x) • chartRadialField Dq x := by
      simpa only [smul_neg,neg_neg] using eq_neg_of_add_eq_zero_left hp
    refine ⟨-rate x (Z x),?_⟩
    change -Z x=(-rate x (Z x)) • chartRadialField Dq x
    exact (congrArg Neg.neg hz).trans (neg_smul (rate x (Z x)) (chartRadialField Dq x)).symm
  refine ⟨{ V := V
            smooth := hZ.neg_section
            compact := ?_
            rate := ?_
            bounds := ?_
            tangent_ends := ?_
            radial := hradial
            radius_rate := ?_
            parallel := hparallelV
            radius_rate_shell := ?_ }⟩
  · have hs : Function.support V = Function.support Z := by
      ext x
      change (-Z x ≠ 0) ↔ Z x ≠ 0
      exact neg_ne_zero
    have ht : tsupport V = tsupport Z := congrArg closure hs
    exact ht.symm ▸ hZc
  · intro x hx
    change (rate x) (-Z x)=1
    rw [map_neg,hr x hx]
    norm_num
  · intro x
    have hb := hbounds x
    change 0 ≤ rate x (-Z x) ∧ rate x (-Z x) ≤ 1
    rw [map_neg]
    constructor <;> linarith [hb.1,hb.2]
  · intro x hx
    change (height () x) (-Z x)=0
    rw [map_neg,he () x hx,neg_zero]
  · intro x hx
    rw [hradial x hx]
    exact original_dRadiusSq_actualRadialField Dq (hAO hx.1)
  · intro x hx
    obtain ⟨s,hs⟩ := hparallelV x hx
    rw [hs,map_smul,original_dRadiusSq_actualRadialField Dq (hAO hx),smul_zero]

section OriginalJointFamily
open ProperJointHandles OriginalSmoothSphereTubes
variable {a₀ b₀ : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- In the actual original joint family the q-shell's native-interior
hypothesis is itself proved. No independently supplied shell field, matching,
complete flow or end-tangency certificate remains. -/
theorem exists_joint_radial_exterior_field
    (D : OriginalMorseData U g f₀ f₁)
    (F : JointFamily U g f₀ f₁ a₀ b₀ N)
    (q : {x : CappedCylinder (U:Set P) | g x∈Icc a₀ b₀ ∧ IsCriticalPointAt nativeModel g x})
    (hq : F.interior.k q = 2)
    {a b : ℝ} (K : Set (CappedCylinder (U:Set P))) (hK : IsCompact K)
    (hband : ∀x∈K, g x∈Icc a b)
    (hreg : ∀x∈K, ¬IsCriticalPointAt nativeModel g x)
    (hB : ∀x:P, f₀ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT : ∀x:U, f₁ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)
    (A : Set (CappedCylinder (U:Set P))) (hA : IsClosed A)
    (hAO : A ⊆ actualShell (indexTwoChart (F.interior.D q) hq)) :
    Nonempty (ActualRadialExteriorField (indexTwoChart (F.interior.D q) hq) K A) :=
  exists_original_radial_exterior_field D _ K hK hband hreg hB hT A hA hAO
    (fun _x hx => joint_actualShell_native_interior F q hq hx)

end OriginalJointFamily
end Poincare4D.ActualRadialExteriorPatch
