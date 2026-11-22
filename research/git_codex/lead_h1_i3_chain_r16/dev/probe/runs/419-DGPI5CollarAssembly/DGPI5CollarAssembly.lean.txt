import DGPAttachFill
import I3CDiskGeneralPosition

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.DGP
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

structure I5GeneratorBoundaryPacket {X : Set (W U)} (N : NeatFrontier U X) (B : Set (W U)) (k : ℕ) where
  generator : Fin k → I5C.EmbeddedFrontierCircle X B
  generates : I5C.GeneratesPi1Normal (fun i => (generator i).base) (fun i => (generator i).loop)
  radius : Fin k → ℝ
  positive : ∀ i, 0 < radius i
  below_one : ∀ i, radius i < 1
  germ : Fin k → Disk 2 → W U
  germ_smooth : ∀ i, ContMDiffOn 𝓘(ℝ,Disk 2) nativeModel ∞ (germ i) (shell (Disk 2) (radius i))
  germ_outside : ∀ i, ContMDiffOn 𝓘(ℝ,Disk 2) nativeModel ∞ (germ i) {z | radius i < ‖z‖}
  germ_inj : ∀ i, InjOn (germ i) (shell (Disk 2) (radius i))
  germ_rank : ∀ i, ∀ z ∈ shell (Disk 2) (radius i),
    Injective (mfderivWithin 𝓘(ℝ,Disk 2) nativeModel (germ i) (shell (Disk 2) (radius i)) z)
  germ_regular : ∀ i, ∀ z ∈ shell (Disk 2) (radius i), N.ρ (germ i z) = N.c →
    fderivWithin ℝ (N.ρ ∘ germ i) (shell (Disk 2) (radius i)) z ≠ 0
  germ_radial : ∀ i, ∀ z ∈ sphere (0 : Disk 2) 1, fderiv ℝ (N.ρ ∘ germ i) z z ≠ 0
  germ_map : ∀ i, MapsTo (germ i) (shell (Disk 2) (radius i)) (B ∩ interiorStratum U)
  germ_boundary : ∀ i, EqOn (germ i) (generator i).map (sphere 0 1)
  disjoint : Pairwise (fun i j => Disjoint (germ i '' shell (Disk 2) (radius i))
    (germ j '' shell (Disk 2) (radius j)))
  fill : Fin k → Disk 2 → W U
  fill_cont : ∀ i, ContinuousOn (fill i) (closedBall 0 1)
  fill_map : ∀ i, MapsTo (fill i) (closedBall 0 1) (B ∩ interiorStratum U)
  fill_boundary : ∀ i, EqOn (fill i) (generator i).map (sphere 0 1)

/-- Assemble independent exact germs and continuous fills into the input of
the common embedding theorem. -/
theorem collaredGenerators_of_boundaryPacket {X : Set (W U)} {N : NeatFrontier U X}
    {B : Set (W U)} {k : ℕ} (K : I5GeneratorBoundaryPacket N B k) :
    Nonempty (I5CollaredGenerators N B k) := by
  classical
  choose r f hrr hr hf hfV he using fun i => attach_shell_to_filling (K.positive i) (K.below_one i)
    (K.fill_cont i) (K.fill_map i) (K.germ_smooth i).continuousOn (K.germ_map i)
    (fun z hz => (K.fill_boundary i hz).trans (K.germ_boundary i hz).symm)
  have hsub (i : Fin k) : shell (Disk 2) (r i) ⊆ shell (Disk 2) (K.radius i) :=
    fun _ h => ⟨h.1,(hrr i).le.trans h.2⟩
  have hShell (i : Fin k) : EqOn (f i) (K.germ i) (shell (Disk 2) (r i)) := fun _ hz => he i hz.2
  have hRank (i : Fin k) (z : Disk 2) (hz : z ∈ shell (Disk 2) (r i)) :
      Injective (mfderivWithin 𝓘(ℝ,Disk 2) nativeModel (f i) (shell (Disk 2) (r i)) z) := by
    have hU := (shell_uniqueDiffOn ((K.positive i).trans (hrr i)) (hr i) z hz).uniqueMDiffWithinAt
    rw [mfderivWithin_congr (I := 𝓘(ℝ,Disk 2)) (I' := nativeModel) (hShell i) (hShell i hz)]
    rw [((K.germ_smooth i z (hsub i hz)).mdifferentiableWithinAt (by simp)).mfderivWithin_mono hU (hsub i)]
    exact K.germ_rank i z (hsub i hz)
  have hRegular (i : Fin k) (z : Disk 2) (hz : z ∈ shell (Disk 2) (r i)) (h : N.ρ (f i z) = N.c) :
      fderivWithin ℝ (N.ρ ∘ f i) (shell (Disk 2) (r i)) z ≠ 0 := by
    have hU := shell_uniqueDiffOn ((K.positive i).trans (hrr i)) (hr i) z hz
    have hEq : EqOn (N.ρ ∘ f i) (N.ρ ∘ K.germ i) (shell (Disk 2) (r i)) :=
      fun _ hz => congrArg N.ρ (hShell i hz)
    have hD := (contMDiffWithinAt_iff_contDiffWithinAt.mp
      ((N.smooth.comp_contMDiffOn (K.germ_smooth i)) z (hsub i hz))).differentiableWithinAt (by simp)
    rw [fderivWithin_congr (𝕜 := ℝ) hEq (hEq hz),(hD.hasFDerivWithinAt.mono (hsub i)).fderivWithin hU]
    exact K.germ_regular i z (hsub i hz) ((hEq hz).symm.trans h)
  let Q (i : Fin k) : AdmittedDisk N B (B ∩ interiorStratum U) (Disk 2) :=
    ⟨f i,hf i,fun z hz => (hfV i hz).1,fun z hz => hfV i (ball_subset_closedBall hz),
      r i,(K.positive i).trans (hrr i),hr i,((K.germ_smooth i).mono (hsub i)).congr (hShell i),
      ((K.germ_inj i).mono (hsub i)).congr (hShell i).symm,hRank i,hRegular i⟩
  have hIm (i : Fin k) : (Q i).seed '' shell (Disk 2) (Q i).r ⊆ K.germ i '' shell (Disk 2) (K.radius i) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,hsub i hz,(hShell i hz).symm⟩
  refine ⟨⟨Q,fun i j hij => (K.disjoint hij).mono (hIm i) (hIm j),K.generator,K.generates,?_,?_,?_⟩⟩
  · intro i z hz
    exact (he i ((hr i).le.trans (mem_sphere_zero_iff_norm.mp hz).symm.le)).trans (K.germ_boundary i hz)
  · intro i
    apply (K.germ_outside i).mono (fun z hz => (hrr i).trans (show r i < ‖z‖ from hz)) |>.congr
    exact fun z hz => he i (show r i < ‖z‖ from hz).le
  · intro i z hz
    have hR : r i < ‖z‖ := (hr i).trans_eq (mem_sphere_zero_iff_norm.mp hz).symm
    have ho : IsOpen {w : Disk 2 | r i < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hE : N.ρ ∘ (Q i).seed =ᶠ[𝓝 z] N.ρ ∘ K.germ i := by
      filter_upwards [ho.mem_nhds hR] with w hw
      exact congrArg N.ρ (he i (show r i < ‖w‖ from hw).le)
    rw [hE.fderiv_eq (𝕜 := ℝ)]
    exact K.germ_radial i z hz

variable (U) in
/-- The remaining I5 input consists of regular boundary data and independent
continuous disk fills. Insertion of the collars is handled separately. -/
def I5GeneratorBoundaryPacketLeaf : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    ∀ (B : Set (W U)), IsOpen B →
    ∀ (k : ℕ) (base : Fin k → frontier X) (loop : ∀ i, Path (base i) (base i)),
      I5C.GeneratesPi1Normal base loop →
      (∀ i, ∃ F : ((loop i).map continuous_subtype_val).Homotopy (Path.refl (base i).val),
        ∀ z, F z ∈ B) → Nonempty (I5GeneratorBoundaryPacket N B k)

theorem transverseDiskApproximationLeaf_of_boundaryPackets
    (h : I5GeneratorBoundaryPacketLeaf U) : I5C.TransverseDiskApproximationLeaf U :=
  I3C.transverseDiskApproximationLeaf_of_generatorCollars
    (fun X N hX B hB k base loop hgen hnull =>
      (h X N hX B hB k base loop hgen hnull).elim collaredGenerators_of_boundaryPacket)

end Poincare4D.H1.Handle.DGP
