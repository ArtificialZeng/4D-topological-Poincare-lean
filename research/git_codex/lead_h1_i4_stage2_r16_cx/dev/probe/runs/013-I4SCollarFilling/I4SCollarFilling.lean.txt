import I5XCircleFamily
import I5XCollarGermApproximation
import I5XCollarSeedPaste

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
namespace Poincare4D.H1.Handle.I4S
open Poincare4D.H1 Poincare4D.H1.Handle I5X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

abbrev UnitDisk := closedBall (0 : Disk 2) 1

def sphereIntoDisk : C(CollarSphere, UnitDisk) :=
  ⟨fun z => ⟨z.val, sphere_subset_closedBall z.property⟩, continuous_subtype_val.subtype_mk _⟩

/-- Contraction of a disk boundary in any target, with the contracted point
fixed throughout. -/
def diskBoundaryContraction {T : Type*} [TopologicalSpace T]
    (F : C(UnitDisk,T)) (q : CollarSphere) :
    (F.comp sphereIntoDisk).Homotopy
      (ContinuousMap.const CollarSphere (F (sphereIntoDisk q))) := by
  let Z : unitInterval × CollarSphere → Disk 2 :=
    fun z => (1 - z.1.val) • z.2.val + z.1.val • q.val
  have hZ : Continuous Z := by
    apply Continuous.add
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd)
    · exact (continuous_subtype_val.comp continuous_fst).smul continuous_const
  have hZd (z : unitInterval × CollarSphere) : Z z ∈ UnitDisk := by
    apply (convex_closedBall (0 : Disk 2) 1) (sphere_subset_closedBall z.2.property)
      (sphere_subset_closedBall q.property) (sub_nonneg.mpr z.1.property.2) z.1.property.1
    exact sub_add_cancel 1 z.1.val
  refine ⟨⟨fun z => F ⟨Z z, hZd z⟩, F.continuous.comp (hZ.subtype_mk _)⟩, ?_, ?_⟩
  · intro z
    apply congrArg (fun w : UnitDisk => F w)
    apply Subtype.ext
    simp [Z, sphereIntoDisk]
  · intro z
    apply congrArg (fun w : UnitDisk => F w)
    apply Subtype.ext
    simp [Z, sphereIntoDisk]

def collarDiskBoundary {X : Set (W U)} (g : C(UnitDisk,X))
    (hgF : ∀ z : UnitDisk, z.val ∈ sphere (0 : Disk 2) 1 → (g z).val ∈ frontier X) :
    C(CollarSphere,frontier X) :=
  ⟨fun z => ⟨(g (sphereIntoDisk z)).val, hgF _ z.property⟩,
    (continuous_subtype_val.comp (g.continuous.comp sphereIntoDisk.continuous)).subtype_mk _⟩

/-- The I5 single-circle approximation gives a smooth marked circle, its
original frontier homotopy, and a disk in the original closed tail. -/
theorem marked_circle_and_filling {X O : Set (W U)} (N : NeatFrontier U X)
    (hX : IsClosed X) (hO : IsOpen O) (hOi : O ⊆ interiorStratum U)
    (g : C(UnitDisk,X)) (hgO : ∀ z, (g z).val ∈ O)
    (hgF : ∀ z : UnitDisk, z.val ∈ sphere (0 : Disk 2) 1 → (g z).val ∈ frontier X) :
    ∃ (A : I5MarkedRegularCircle X O) (F : C(UnitDisk, ↥(O ∩ X))),
      (collarDiskBoundary g hgF).Homotopic
        (A.frontierRead.comp ⟨collarCircleToSphere.symm,collarCircleToSphere.symm.continuous⟩) ∧
      ∀ q : CollarSphere, (F (sphereIntoDisk q)).val = A.circle.map q.val := by
  let e : C(CollarCircle, CollarSphere) := ⟨collarCircleToSphere, collarCircleToSphere.continuous⟩
  let e' : C(CollarSphere, CollarCircle) :=
    ⟨collarCircleToSphere.symm, collarCircleToSphere.symm.continuous⟩
  let f := collarDiskBoundary g hgF
  let f₀ := f.comp e
  obtain ⟨G, _, hTrack⟩ := finite_embedded_circles_with_band_tracks N hO
    (fun _ : Fin 1 => f₀) (fun _ q => ⟨hgO _, hOi (hgO _)⟩)
  let A := (G 0).germ
  obtain ⟨H, hHO⟩ := hTrack 0
  let F₀ : C(UnitDisk, ↥(O ∩ X)) :=
    ⟨fun z => ⟨(g z).val, hgO z, (g z).property⟩,
      (continuous_subtype_val.comp g.continuous).subtype_mk _⟩
  let A₀ : C(CollarSphere, ↥(O ∩ X)) :=
    ⟨fun z => ⟨(A.frontierRead (e' z)).val, by
        have h := hHO (1, e' z)
        rwa [H.apply_one] at h,
        hX.frontier_subset (A.frontierRead (e' z)).property⟩,
      (continuous_subtype_val.comp (A.frontierRead.continuous.comp e'.continuous)).subtype_mk _⟩
  have he (z : CollarSphere) : e (e' z) = z := collarCircleToSphere.apply_symm_apply z
  let H₀ : (F₀.comp sphereIntoDisk).Homotopy A₀ := {
    toFun := fun z => ⟨(H (z.1, e' z.2)).val, hHO (z.1,e' z.2),
      hX.frontier_subset (H (z.1,e' z.2)).property⟩
    continuous_toFun :=
      (continuous_subtype_val.comp (H.continuous.comp (continuous_fst.prodMk
        (e'.continuous.comp continuous_snd)))).subtype_mk _
    map_zero_left := fun z => Subtype.ext (by
      change (H (0,e' z)).val = (g (sphereIntoDisk z)).val
      rw [H.apply_zero]
      change (f (e (e' z))).val = _
      rw [he]
      rfl)
    map_one_left := fun z => Subtype.ext (by
      change (H (1,e' z)).val = (A.frontierRead (e' z)).val
      rw [H.apply_one]) }
  let q₀ : CollarSphere := e (collarTurn 0)
  obtain ⟨F, hF⟩ := fill_collar_sphere_of_homotopy
    (H₀.symm.trans (diskBoundaryContraction F₀ q₀))
  have hF' (q : CollarSphere) : F (sphereIntoDisk q) = A₀ q := hF q
  let HC₀ := diskBoundaryContraction F q₀
  let HC : A₀.Homotopy (ContinuousMap.const CollarSphere (F (sphereIntoDisk q₀))) := {
    toFun := HC₀
    continuous_toFun := HC₀.continuous
    map_zero_left := fun q => (HC₀.apply_zero q).trans (hF' q)
    map_one_left := HC₀.apply_one }
  let J : (ambientCollarLoop A.frontierRead).Homotopy (Path.refl (A.frontierRead (collarTurn 0)).val) := {
    toFun := fun z => (HC (z.1, e (collarTurn z.2))).val
    continuous_toFun := continuous_subtype_val.comp (HC.continuous.comp
      (continuous_fst.prodMk (e.continuous.comp (continuous_collarTurn.comp continuous_snd))))
    map_zero_left := fun t => by
      rw [HC.apply_zero]
      change (A.frontierRead (e' (e (collarTurn t)))).val = _
      rw [show e' (e (collarTurn t)) = collarTurn t from collarCircleToSphere.symm_apply_apply _]
      rfl
    map_one_left := fun t => by
      rw [HC.apply_one]
      change (F (sphereIntoDisk q₀)).val = (A.frontierRead (collarTurn 0)).val
      rw [hF']
      exact congrArg (fun u => (A.frontierRead u).val) (collarCircleToSphere.symm_apply_apply _)
    prop' := by
      intro v t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      have ht' : collarTurn t = collarTurn 0 := by
        rcases ht with rfl | rfl
        · rfl
        · exact collarTurn_one
      change (HC (v, e (collarTurn t))).val = _
      rw [ht']
      change (HC (v, q₀)).val = (A.frontierRead (collarTurn t)).val
      rw [ht']
      change (diskBoundaryContraction F q₀ (v, q₀)).val = _
      have hq : (1 - v.val) • q₀.val + v.val • q₀.val = q₀.val := by
        rw [← add_smul, sub_add_cancel, one_smul]
      change (F ⟨(1 - v.val) • q₀.val + v.val • q₀.val, _⟩).val = _
      rw [show (⟨(1 - v.val) • q₀.val + v.val • q₀.val, _⟩ : UnitDisk) =
        sphereIntoDisk q₀ from Subtype.ext hq, hF']
      exact congrArg (fun u => (A.frontierRead u).val) (collarCircleToSphere.symm_apply_apply _) }
  obtain ⟨M, hMA, hRead⟩ := marked_circle_of_null_germ A J
    (fun z => ⟨(HC (z.1,e (collarTurn z.2))).property.1,
      hOi (HC (z.1,e (collarTurn z.2))).property.1⟩)
  refine ⟨M,F,?_,?_⟩
  · rw [hRead]
    have H' := H.compContinuousMap e'
    have hleft : f₀.comp e' = f := ContinuousMap.ext (fun z => congrArg f (he z))
    change f.Homotopic (A.frontierRead.comp e')
    rw [← hleft]
    exact ⟨H'⟩
  · intro q
    rw [hF', hMA q.property]
    change A.read (collarCircleToSphere (collarCircleToSphere.symm q)).val = _
    rw [collarCircleToSphere.apply_symm_apply]

end Poincare4D.H1.Handle.I4S
