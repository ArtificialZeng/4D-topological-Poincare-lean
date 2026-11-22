import I3CMarkedBoundaryRegular
import DGPReparametrize
import DGPMarked

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3DiskSource I3Collar I3Middle I3SmoothMiddle I3UpperSide I3AttachingCircle I3AttachingAnnulus
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
variable {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
  {s : Side} {p q : W U} {γ δ : Path p q} {Δ : γ.Homotopy δ}

/-- Exact anchoring data kept when the upper representative is changed.
The lower mark and whiskers are those of the original filled disk. -/
structure ActualAdmittedCollar (C : I3A.CollaredDisk R m b X N s γ δ Δ) where
  upper : FullUpperEmbedding C.T
  upper_regular : UpperFrontierRegular upper
  upper_fixed : EqOn upper.upper C.K.upper (Icc C.T.a C.T.d)ᶜ
  annulus : OriginalMarkedAnnulus C.E upper
  admitted : AdmittedCollar annulus
  radius : ℝ
  wider_than_annulus : annulus.r < radius
  below_one : radius < 1
  fill : C(ClosedDisk,W U)
  in_band : ∀ z, fill z ∈ H1.band R m b
  in_interior : ∀ z, diskRadius z < 1 → fill z ∈ interiorStratum U
  exact_fill : ∀ z (hz : radius ≤ diskRadius z),
    fill z = annulus.collar (diskInAnnulus z (wider_than_annulus.le.trans hz))

/-- Same anchored mark, whiskers and original contraction. The upper read
changes through a fixed-endpoint side homotopy, and the new annulus is
glued onto the actual original contraction by the accepted filling theorem. -/
theorem actual_admitted_collared_disk (C : I3A.CollaredDisk R m b X N s γ δ Δ)
    (hΔ : ∀ z, Δ z ∈ H1.band R m b) : Nonempty (ActualAdmittedCollar C) := by
  obtain ⟨K,hRegular,hFixed,M,hAdmit⟩ := actual_admitted_annulus_of_prepared_pair C.E C.K
  obtain ⟨v,hv,hv₁,F,hB,hShell,_,_,_⟩ :=
    M.fill_original_marked_disk Δ C.left C.right C.ηL C.T C.E K C.ηL_mem
      C.left_mem C.right_mem hΔ
  obtain ⟨G,hGB,hGI,hGS⟩ := marked_filling_with_interior_read M hv hv₁ F hB hShell
  exact ⟨⟨K,hRegular,hFixed,M,hAdmit,v,hv,hv₁,G,hGB,hGI,hGS⟩⟩

def ActualAdmittedCollar.complexDisk {C : I3A.CollaredDisk R m b X N s γ δ Δ}
    (D : ActualAdmittedCollar C) :
    DGP.AdmittedDisk N (H1.band R m b) (H1.band R m b ∩ interiorStratum U) ℂ :=
  DGP.admittedDisk_of_marked_read D.annulus D.admitted D.wider_than_annulus D.below_one
    D.fill D.in_band D.in_interior D.exact_fill

def ActualAdmittedCollar.diskTwo {C : I3A.CollaredDisk R m b X N s γ δ Δ}
    (D : ActualAdmittedCollar C) :
    DGP.AdmittedDisk N (H1.band R m b) (H1.band R m b ∩ interiorStratum U) (Disk 2) :=
  D.complexDisk.reparametrize Complex.orthonormalBasisOneI.repr.symm

/-- The actual finite presentation disks all admit newly regularized
anchored collars. Disjointness of the different prescribed collars is a
separate simultaneous selection question. -/
theorem original_disks_admit_regular_collars (A : Presentation X) (h : OriginalDisks R m b A) :
    let γ := fun i : Fin A.count => (A.mark i).path.map
      (f := (Subtype.val : X → W U)) continuous_subtype_val
    ∃ δ : ∀ i, Path (A.mark i).left.val (A.mark i).right.val,
      ∃ Δ : ∀ i, (γ i).Homotopy (δ i),
        ∃ C : ∀ i, I3A.CollaredDisk R m b X N (A.mark i).side (γ i) (δ i) (Δ i),
          Nonempty (∀ i, ActualAdmittedCollar (C i)) := by
  obtain ⟨δ,Δ,D,hδ,hD,hRead,_,hLower,hUpper⟩ := h
  let hΔ i z := hRead i z ▸ hD i (diskQuotient z)
  let C i := (collaredDisk_of_controlled_side_homotopy (N := N) (A.mark i).side _ (δ i) (Δ i)
      (fun t => ⟨((A.mark i).path t).property,hLower i t ▸ hD i (lowerSemicircle t)⟩)
      (fun t => ⟨hδ i t,hUpper i t ▸ hD i (upperSemicircle t)⟩) (hΔ i)).some
  exact ⟨δ,Δ,C,⟨fun i => (actual_admitted_collared_disk (C i) (hΔ i)).some⟩⟩

end Poincare4D.H1.Handle.I3C
