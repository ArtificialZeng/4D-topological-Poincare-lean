import I5XCollarSeedPaste
import I5XCollarAnnularMap
import I5XCollarShellStability

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The literal based contraction gives a contraction of the sphere read in
the same prescribed set. -/
theorem collar_sphere_read_null {V : Set (W U)} {x : W U} {loop : Path x x}
    (f : C(CollarSphere,V)) (hread : ∀ t, (f (collarCircleToSphere (collarTurn t))).val = loop t)
    (H : loop.Homotopy (Path.refl x)) (hH : ∀ z, H z ∈ V) :
    ∃ p : V, Nonempty (f.Homotopy (ContinuousMap.const CollarSphere p)) := by
  let e : C(CollarCircle,CollarSphere) := ⟨collarCircleToSphere,collarCircleToSphere.continuous⟩
  let g := f.comp e
  have he : (g (collarTurn 0)).val = x := (hread 0).trans loop.source
  let K : (readCollarLoop g).Homotopy (Path.refl (g (collarTurn 0))) := {
    toFun := fun z => ⟨H z,hH z⟩
    continuous_toFun := H.continuous.subtype_mk _
    map_zero_left := fun t => Subtype.ext ((H.apply_zero t).trans (hread t).symm)
    map_one_left := fun t => Subtype.ext ((H.apply_one t).trans he.symm)
    prop' := by
      intro t s hs
      apply Subtype.ext
      rcases (show s = 0 ∨ s = 1 from hs) with rfl | rfl
      · exact (H.source t).trans he.symm
      · exact (H.target t).trans ((hread 1).trans loop.target).symm }
  obtain ⟨G,_⟩ := free_circle_homotopy_of_based K g (fun _ => rfl)
  refine ⟨g (collarTurn 0),⟨?_⟩⟩
  let e' : C(CollarSphere,CollarCircle) := ⟨collarCircleToSphere.symm,collarCircleToSphere.symm.continuous⟩
  let G' := G.compContinuousMap e'
  have he₀ : g.comp e' = f := by
    apply ContinuousMap.ext
    intro q
    change f (collarCircleToSphere (collarCircleToSphere.symm q)) = f q
    rw [collarCircleToSphere.apply_symm_apply]
  rw [he₀] at G'
  exact G'

/-- A marked regular circle and its actual interior null-homotopy supply
every admission field. The shell lies in any chosen open control set. -/
theorem marked_circle_seed_with_radial {X B O : Set (W U)} (N : NeatFrontier U X)
    (C : I5MarkedRegularCircle X B) (hO : IsOpen O)
    (hOV : O ⊆ B ∩ interiorStratum U)
    (hCO : C.circle.map '' sphere 0 1 ⊆ O)
    (H : (C.circle.loop.map continuous_subtype_val).Homotopy (Path.refl C.circle.base.val))
    (hH : ∀ z, H z ∈ B ∩ interiorStratum U) :
    ∃ Q : DGP.AdmittedDisk N B (B ∩ interiorStratum U) (Disk 2),
      Q.seed '' DGP.shell (Disk 2) Q.r ⊆ O ∧
      EqOn Q.seed C.circle.map (sphere 0 1) ∧
      ContMDiffOn 𝓘(ℝ,Disk 2) nativeModel ∞ Q.seed {z | Q.r < ‖z‖} ∧
      ∀ z ∈ sphere (0 : Disk 2) 1, fderiv ℝ (N.ρ ∘ Q.seed) z z ≠ 0 := by
  obtain ⟨d,a,hd,ha,haO,haC,haL,haR⟩ := i5_radial_candidate N C hO hCO
  let Ω := ({0} : Set (Disk 2))ᶜ
  have hΩ : IsOpen Ω := isOpen_compl_singleton
  have hS : sphere (0 : Disk 2) 1 ⊆ Ω := by
    intro z hz hzero
    have hn := mem_sphere_zero_iff_norm.mp hz
    change z = 0 at hzero
    simp [hzero] at hn
  have hI : a '' sphere (0 : Disk 2) 1 ⊆ interiorStratum U := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hOV (haO (hS hz))).2
  have hJ : InjOn a (sphere (0 : Disk 2) 1) := C.circle.injOn.congr haC.symm
  obtain ⟨r,hr,hr₁,hrΩ,hrI,hrRank⟩ := collar_shell_rank_inj hΩ ha hS hI hJ haR
  let V := B ∩ interiorStratum U
  let f : C(CollarSphere,V) :=
    ⟨fun q => ⟨C.circle.map q.val,hOV (hCO (mem_image_of_mem _ q.property))⟩,
      (C.circle.smooth.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨p,⟨G⟩⟩ := collar_sphere_read_null f (by
    intro t
    change C.circle.map (collarCircleToSphere (collarTurn t)).val = C.circle.map (I5C.circlePoint t)
    rw [collarCircleToSphere_turn]) H hH
  obtain ⟨s,hs,hsv,hEq,hExt⟩ := paste_seed_inside_radial_read ha.continuousOn (haO.mono_right hOV)
    f (fun q => (haC q.property).symm) G hr hr₁
  have hσ : ∀ z ∈ sphere (0 : Disk 2) 1, z ∈ DGP.shell (Disk 2) r :=
    fun z hz => ⟨sphere_subset_closedBall hz,by change r ≤ ‖z‖; rw [mem_sphere_zero_iff_norm.mp hz]; exact hr₁.le⟩
  have hdA (z : Disk 2) (hz : z ∈ Ω) :
      fderiv ℝ (N.ρ ∘ a) z = fderiv ℝ (collarClock d) z := by
    have he : N.ρ ∘ a =ᶠ[𝓝 z] (fun w => collarClock d w + N.c) := by
      filter_upwards [hΩ.mem_nhds hz] with w hw
      exact (haL w hw).trans (add_comm _ _)
    rw [he.fderiv_eq,(((collarClock_smooth d).differentiable (by simp) z).hasFDerivAt.add_const N.c).fderiv]
  let Q : DGP.AdmittedDisk N B V (Disk 2) := {
    seed := s
    continuous := hs
    band := hsv.mono_right inter_subset_left
    moving := hsv.mono_left ball_subset_closedBall
    r := r
    r_pos := hr
    r_lt_one := hr₁
    collar_smooth := (ha.mono hrΩ).congr hEq
    collar_inj := hrI.congr hEq.symm
    collar_rank := by
      intro z hz
      have hu := (DGP.shell_uniqueDiffOn hr hr₁ z hz).uniqueMDiffWithinAt
      have hD := ((ha z (hrΩ hz)).contMDiffAt (hΩ.mem_nhds (hrΩ hz))).mdifferentiableAt (by simp)
      rw [mfderivWithin_congr_of_mem hEq hz,mfderivWithin_eq_mfderiv hu hD]
      exact hrRank z hz
    collar_regular := by
      intro z hz hzL
      have hzO := hrΩ hz
      have hz₀ : z ∈ sphere (0 : Disk 2) 1 := by
        rw [← collarClock_eq_zero_iff hd.ne']
        have he := haL z hzO
        rw [← hEq hz,hzL] at he
        linarith
      have hEq' : EqOn (N.ρ ∘ s) (N.ρ ∘ a) (DGP.shell (Disk 2) r) :=
        fun _ hw => congrArg N.ρ (hEq hw)
      have hD : DifferentiableAt ℝ (N.ρ ∘ a) z :=
        ((N.smooth.comp_contMDiffOn ha z hzO).contMDiffAt
          (hΩ.mem_nhds hzO)).contDiffAt.differentiableAt (by simp)
      rw [fderivWithin_congr' hEq' hz,fderivWithin_eq_fderiv (DGP.shell_uniqueDiffOn hr hr₁ z hz) hD,
        hdA z hzO]
      intro h
      have hn := DFunLike.congr_fun h z
      rw [collarClock_radial d hz₀] at hn
      exact hd.ne' hn }
  have hExtΩ : {z : Disk 2 | r < ‖z‖} ⊆ Ω := by
    intro z hz hzero
    change r < ‖z‖ at hz
    change z = 0 at hzero
    simp [hzero,not_lt.mpr hr.le] at hz
  refine ⟨Q,?_,?_,(ha.mono hExtΩ).congr hExt,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    change s z ∈ O
    rw [hEq hz]
    exact haO (hrΩ hz)
  · intro z hz
    exact (hEq (hσ z hz)).trans (haC hz)
  · intro z hz
    have hE : N.ρ ∘ s =ᶠ[𝓝 z] N.ρ ∘ a := by
      have hOpen : IsOpen {w : Disk 2 | r < ‖w‖} := isOpen_lt continuous_const continuous_norm
      have hmem : z ∈ {w : Disk 2 | r < ‖w‖} := by
        change r < ‖z‖
        rw [mem_sphere_zero_iff_norm.mp hz]
        exact hr₁
      filter_upwards [hOpen.mem_nhds hmem] with w hw
      exact congrArg N.ρ (hExt hw)
    change fderiv ℝ (N.ρ ∘ s) z z ≠ 0
    rw [hE.fderiv_eq,hdA z (hS hz),collarClock_radial d hz]
    exact hd.ne'

end Poincare4D.H1.Handle.I5X
