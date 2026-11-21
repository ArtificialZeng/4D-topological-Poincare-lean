import DGPBasic

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open scoped FundamentalGroupoid

namespace Poincare4D.H1.Handle.DGP
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I5C (circlePoint circlePoint_mem_sphere)
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem transverseDiskApproximationLeaf_of_diskGeneralPosition
    (h : DiskGeneralPosition U) (hCollars : I5GeneratorCollarLeaf U) :
    I5C.TransverseDiskApproximationLeaf U := by
  intro X N hX B hB k base loop hgen hnull
  obtain ⟨K⟩ := hCollars X N hX B hB k base loop hgen hnull
  obtain ⟨G,hG⟩ := h (Disk 2) Complex.orthonormalBasisOneI.repr N B hB
    (fun _ => B ∩ interiorStratum U) (fun _ => hB.inter interior_open)
    (fun _ => Subset.rfl) K.collar K.disjoint
  have hMake (i : Fin k) : ∃ D : I5C.TransverseInteriorDisk X N B,
      EqOn D.map (G i).read (closedBall 0 1) ∧
      EqOn D.map (K.generator i).map (sphere 0 1) := by
    let Q := K.collar i
    let g := G i
    obtain ⟨f,hf,hEq,hAway,hRank,hRegular⟩ := paste_exterior g (K.extend_smooth i)
    have hBoundary {z : Disk 2} (hz : z ∈ sphere 0 1) : g.radius < ‖z‖ := by
      rw [mem_sphere_zero_iff_norm.mp hz]
      exact g.radius_lt_one
    have hF {z : Disk 2} (hz : z ∈ sphere 0 1) : f z = (K.generator i).map z :=
      (hAway (hBoundary hz)).trans (K.boundary i hz)
    refine ⟨⟨f,hf,g.injOn.congr hEq.symm,hRank,?_,?_,?_,?_,?_⟩,hEq,fun _ hz => hF hz⟩
    · rintro _ ⟨z,hz,rfl⟩
      rw [hEq hz]
      exact g.band hz
    · rintro _ ⟨z,hz,rfl⟩
      rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hz) with he | he
      · rw [hF (mem_sphere_zero_iff_norm.mpr he)]
        exact (K.generator i).in_interior ⟨z,mem_sphere_zero_iff_norm.mpr he,rfl⟩
      · rw [hEq hz]
        exact (g.moving (mem_ball_zero_iff.mpr he)).2
    · rintro _ ⟨z,hz,rfl⟩
      rw [hF hz]
      exact (K.generator i).in_frontier ⟨z,hz,rfl⟩
    · intro z hz hFront
      apply hRegular z hz
      rwa [neat_frontier_eq N] at hFront
    · intro z hz
      have ho : IsOpen {z : Disk 2 | g.radius < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have he : (N.ρ ∘ f) =ᶠ[𝓝 z] N.ρ ∘ Q.seed := by
        filter_upwards [ho.mem_nhds (hBoundary hz)] with x hx
        exact congrArg N.ρ (hAway hx)
      rw [he.fderiv_eq (𝕜 := ℝ)]
      exact K.radial i z hz
  choose D hD hBoundary using hMake
  have hImages (i : Fin k) : (D i).disk = (G i).read '' closedBall 0 1 :=
    (hD i).image_eq
  refine ⟨D,fun i j hij => by simpa only [hImages] using hG hij,?_⟩
  intro x
  refine top_unique ((K.generates x).symm.le.trans (Subgroup.normalClosure_mono ?_))
  rintro g ⟨i, β, rfl⟩
  have hval : ∀ t, (K.generator i).loop t = (D i).boundaryLoop t := fun t => by
    apply Subtype.ext
    exact (hBoundary i (circlePoint_mem_sphere t)).symm
  have hbase : (K.generator i).base = (D i).boundaryBase := hval 0
  have haux : ∀ {a b : frontier X} (hab : a = b) (p : Path a a) (q : Path b b) (β : Path x a),
      (∀ t, p t = q t) → ∃ β' : Path x b,
        fundamentalGroupChangeBasepoint β (CategoryTheory.End.of ⟦p⟧) =
          fundamentalGroupChangeBasepoint β' (CategoryTheory.End.of ⟦q⟧) := by
    rintro a _ rfl p q β hpq
    have hpeq : p = q := Path.ext (funext hpq)
    subst hpeq
    exact ⟨β,rfl⟩
  obtain ⟨β',hβ'⟩ := haux hbase (K.generator i).loop (D i).boundaryLoop β hval
  exact ⟨i,β',hβ'⟩

end Poincare4D.H1.Handle.DGP
