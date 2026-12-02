import ARCAssemblyJoin
import H1I2Nov18Main

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Assembly

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)}
  {A : ArcRequest X} {N : NeatFrontier U X} {C : TargetCollar N A}
  {D : Prepared N A C}

private def assembledCore (K : Connector D) : Disk 1 → W U :=
  realAmbient (joined K) ∘ unitTime

private theorem left_parameter {a : ℝ} (ha : 0 < a) (x : Disk 1) :
    line (stretch 0 a (unitTime x)) = left + a⁻¹ • (x-left) := by
  apply coord_injective
  simp only [coord_line, map_add, map_sub, map_smul, coord_left, smul_eq_mul]
  rw [unitTime_eq]
  unfold stretch
  field_simp [ha.ne']
  ring

private theorem right_parameter {a : ℝ} (ha : a < 1) (x : Disk 1) :
    line (stretch a 1 (unitTime x)) = right + (1-a)⁻¹ • (x-right) := by
  apply coord_injective
  simp only [coord_line, map_add, map_sub, map_smul, coord_right, smul_eq_mul]
  rw [unitTime_eq]
  unfold stretch
  field_simp [(sub_pos.mpr ha).ne']
  ring

/-- The signed radial derivative at the fixed point of a positive dilation
is the original signed derivative times its slope. -/
private theorem transverse_dilation {x : Disk 1} {f g : Disk 1 → ℝ} {s : ℝ}
    (hs : 0 < s) (hf : DifferentiableAt ℝ f x)
    (heq : g =ᶠ[𝓝 x] f ∘ (fun y => x + s • (y-x)))
    (htrans : Transverse .attach f x) : Transverse .attach g x := by
  let p : Disk 1 → Disk 1 := fun y => x + s • (y-x)
  have hpx : p x = x := by simp [p]
  have hp : HasFDerivAt p (s • ContinuousLinearMap.id ℝ (Disk 1)) x :=
    (((hasFDerivAt_id x).sub_const x).const_smul s).const_add x
  have hfd : HasFDerivAt f (fderiv ℝ f x) (p x) := hpx.symm ▸ hf.hasFDerivAt
  change 0 < fderiv ℝ g x x
  change 0 < fderiv ℝ f x x at htrans
  rw [heq.fderiv_eq, (hfd.comp x hp).fderiv]
  simpa using mul_pos hs htrans

private theorem assembled_left_germ (K : Connector D) :
    assembledCore K =ᶠ[𝓝 left]
      ambient D.seed.core ∘ (fun x => left + (joinTime K)⁻¹ • (x-left)) := by
  have hs : ContMDiff 𝓘(ℝ,Disk 1) 𝓘(ℝ) ∞ unitTime := affine_smooth _ _
  have hn : Iio (joinTime K) ∈ 𝓝 (unitTime left) := by
    rw [unitTime_left]
    exact Iio_mem_nhds (joinTime_pos K)
  filter_upwards [hs.continuous.continuousAt.preimage_mem_nhds hn] with x hx
  have hx' : unitTime x < joinTime K := hx
  change (joined K (unitTime x)).val =
    (D.seed.core (left+(joinTime K)⁻¹ • (x-left))).val
  rw [joined_left K hx'.le]
  change (D.seed.core (line (stretch 0 (joinTime K) (unitTime x)))).val = _
  rw [left_parameter (joinTime_pos K)]

private theorem assembled_right_germ (K : Connector D) :
    assembledCore K =ᶠ[𝓝 right]
      ambient K.core ∘ (fun x => right + (1-joinTime K)⁻¹ • (x-right)) := by
  have hs : ContMDiff 𝓘(ℝ,Disk 1) 𝓘(ℝ) ∞ unitTime := affine_smooth _ _
  have hn : Ioi (joinTime K) ∈ 𝓝 (unitTime right) := by
    rw [unitTime_right]
    exact Ioi_mem_nhds (joinTime_lt_one K)
  filter_upwards [hs.continuous.continuousAt.preimage_mem_nhds hn] with x hx
  have hx' : joinTime K < unitTime x := hx
  change (joined K (unitTime x)).val =
    (K.core (right+(1-joinTime K)⁻¹ • (x-right))).val
  rw [joined_right K hx']
  change (K.core (line (stretch (joinTime K) 1 (unitTime x)))).val = _
  rw [right_parameter (joinTime_lt_one K)]

private theorem coreFor_of_connector (K : Connector D) : CoreFor N A := by
  let f := assembledCore K
  let a := joinTime K
  have ha : 0 < a := joinTime_pos K
  have ha' : a < 1 := joinTime_lt_one K
  have hs : ContMDiff 𝓘(ℝ,Disk 1) 𝓘(ℝ) ∞ unitTime := affine_smooth _ _
  obtain ⟨hsmooth, himm⟩ := joined_regular K
  have hleft : f left = A.source := by
    have h := (assembled_left_germ K).self_of_nhds
    simpa [f, ambient, Function.comp_def] using h.trans (by simpa using D.seed.start)
  have hright : f right = A.target := by
    have h := (assembled_right_germ K).self_of_nhds
    simpa [f, ambient, Function.comp_def] using h.trans (by simpa using K.finish)
  refine ⟨f, hsmooth.comp hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy heq
    apply unitTime_injective
    apply joined_injective K (unitTime_mem A hx) (unitTime_mem A hy)
    exact Subtype.val_injective heq
  · intro x hx
    change Injective (mfderiv 𝓘(ℝ,Disk 1) nativeModel (realAmbient (joined K) ∘ unitTime) x)
    rw [mfderiv_comp x (hsmooth.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))]
    exact (himm _ (unitTime_mem A hx)).comp (unitTime_immersion x)
  · have hstr : f '' coreDom A.placement 1 ⊆ arcStratum U A.placement := by
      rintro _ ⟨x, _, rfl⟩
      exact (joined K (unitTime x)).property
    cases hp : A.placement with
    | interior => simpa only [hp, CoreStratum, arcStratum] using hstr
    | half s => simpa only [hp, CoreStratum, arcStratum] using hstr
    | mixed s => exact (A.not_mixed s hp).elim
  · rw [attachArc_eq, image_insert_eq, image_singleton, hleft, hright]
  · rintro _ ⟨x, ⟨hx, hxnot⟩, rfl⟩
    have hu := unitTime_mem A hx
    change ¬ f x ∈ X
    by_cases hxa : unitTime x ≤ a
    · let t := line (stretch 0 a (unitTime x))
      have ht : t ∈ coreDom A.placement 1 :=
        (line_stretch_bijOn A ha).mapsTo ⟨hu.1,hxa⟩
      have hne : t ≠ left := by
        intro h
        have he : line (stretch 0 a (unitTime x)) = line (stretch 0 a 0) := by simpa using h
        have hxleft : x = left :=
          unitTime_injective (((stretch_injective ha) (line_injective he)).trans unitTime_left.symm)
        apply hxnot
        rw [attachArc_eq, hxleft]
        exact mem_insert _ _
      change ¬ (joined K (unitTime x)).val ∈ X
      rw [joined_left K hxa]
      exact D.seed.outside t ht hne
    · have hax : a < unitTime x := lt_of_not_ge hxa
      let t := line (stretch a 1 (unitTime x))
      have ht : t ∈ coreDom A.placement 1 :=
        (line_stretch_bijOn A ha').mapsTo ⟨hax.le,hu.2⟩
      have hne : t ≠ right := by
        intro h
        have he : line (stretch a 1 (unitTime x)) = line (stretch a 1 1) := by
          simpa only [stretch_right ha', line_right] using h
        have hxright : x = right :=
          unitTime_injective (((stretch_injective ha') (line_injective he)).trans unitTime_right.symm)
        apply hxnot
        rw [attachArc_eq, hxright]
        exact mem_insert_of_mem _ (mem_singleton _)
      change ¬ (joined K (unitTime x)).val ∈ X
      rw [joined_right K hax]
      exact K.outside t ht hne
  · intro x hx
    rw [attachArc_eq] at hx
    rcases hx with hx | hx
    · subst x
      have hd : DifferentiableAt ℝ (N.ρ ∘ ambient D.seed.core) left :=
        ((N.smooth.comp D.seed.smooth).contDiff.differentiable (by simp)) left
      apply transverse_dilation (inv_pos.mpr ha) hd _ D.seed.transverse
      filter_upwards [assembled_left_germ K] with y hy
      exact congrArg N.ρ hy
    · have hx' : x = right := hx
      subst x
      have hd : DifferentiableAt ℝ (N.ρ ∘ ambient K.core) right :=
        ((N.smooth.comp K.smooth).contDiff.differentiable (by simp)) right
      apply transverse_dilation (inv_pos.mpr (sub_pos.mpr ha')) hd _ K.transverse
      filter_upwards [assembled_right_germ K] with y hy
      exact congrArg N.ρ hy
  · rintro _ ⟨x,hx,rfl⟩
    have hu := unitTime_mem A hx
    change (joined K (unitTime x)).val ∈ A.support
    by_cases hxa : unitTime x ≤ a
    · rw [joined_left K hxa]
      exact D.seed.support ⟨_, (line_stretch_bijOn A ha).mapsTo ⟨hu.1,hxa⟩, rfl⟩
    · have hax : a < unitTime x := lt_of_not_ge hxa
      rw [joined_right K hax]
      exact K.support ⟨_, (line_stretch_bijOn A ha').mapsTo ⟨hax.le,hu.2⟩, rfl⟩

/-- Assemble the actual prepared seed and any supplied connector. -/
theorem assemblyTarget_holds : AssemblyTarget U := by
  intro X N A C D K
  exact coreFor_of_connector K

/-- The original arc-site conclusion with the connector as its sole input. -/
theorem arcSiteLeaf_of_connector (hc : ConnectorTarget U) : ArcSiteLeaf U :=
  arcSiteLeaf_of_connector_assembly hc assemblyTarget_holds

/-- Apply the original H1 I2 geometric consumer on the same realization. -/
theorem i2GeometryW_of_connector (R : OriginalRealization U) (hc : ConnectorTarget U) :
    i2GeometryW R :=
  i2GeometryW_of_arc R (arcSiteLeaf_of_connector hc)

end Poincare4D.H1.Handle.H1I2.ARCTransport
