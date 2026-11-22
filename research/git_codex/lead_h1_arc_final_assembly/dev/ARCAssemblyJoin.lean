import ARCAssemblyParameter

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

namespace Assembly

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)}
  {A : ArcRequest X} {N : NeatFrontier U X} {C : TargetCollar N A}
  {D : Prepared N A C}

def joinTime (K : Connector D) : ℝ := D.d / (D.d + K.d)

theorem joinTime_pos (K : Connector D) : 0 < joinTime K :=
  div_pos D.d_pos (add_pos D.d_pos K.d_pos)

theorem joinTime_lt_one (K : Connector D) : joinTime K < 1 :=
  (div_lt_one (add_pos D.d_pos K.d_pos)).mpr (lt_add_of_pos_right _ K.d_pos)

theorem joinTime_complement (K : Connector D) :
    1 - joinTime K = K.d / (D.d + K.d) := by
  unfold joinTime
  field_simp [ne_of_gt (add_pos D.d_pos K.d_pos)]
  ring

def branch (c : Disk 1 → St A) (l r : ℝ) : ℝ → St A := c ∘ line ∘ stretch l r

def joined (K : Connector D) : ℝ → St A :=
  (Iic (joinTime K)).piecewise (branch D.seed.core 0 (joinTime K))
    (branch K.core (joinTime K) 1)

theorem joined_left (K : Connector D) {u : ℝ} (hu : u ≤ joinTime K) :
    joined K u = branch D.seed.core 0 (joinTime K) u := ite_eq_left hu

theorem joined_right (K : Connector D) {u : ℝ} (hu : joinTime K < u) :
    joined K u = branch K.core (joinTime K) 1 u := ite_eq_right hu.not_ge

theorem branch_join (K : Connector D) :
    branch D.seed.core 0 (joinTime K) (joinTime K) =
      branch K.core (joinTime K) 1 (joinTime K) := by
  simpa only [branch, comp_apply, stretch_right (joinTime_pos K), stretch_left,
    line_right, line_left, Seed.tip] using K.start.symm

theorem joined_injective (K : Connector D) : InjOn (joined K) (Icc 0 1) := by
  have hbL := line_stretch_bijOn A (joinTime_pos K)
  have hbR := line_stretch_bijOn A (joinTime_lt_one K)
  apply injective_glue (joinTime_pos K) (joinTime_lt_one K)
    (D.seed.injOn.comp hbL.injOn hbL.mapsTo) (K.injOn.comp hbR.injOn hbR.mapsTo) (branch_join K)
  rw [image_comp D.seed.core (line ∘ stretch 0 (joinTime K)) _,
    image_comp K.core (line ∘ stretch (joinTime K) 1) _,
    hbL.image_eq, hbR.image_eq, K.intersection]
  simp only [comp_apply, stretch_right (joinTime_pos K), line_right, Seed.tip]

private theorem comp_immersion {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → W U} {x : E}
    (hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) f x)
    (hg : MDifferentiableAt 𝓘(ℝ,F) nativeModel g (f x))
    (hif : Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x))
    (hig : Injective (mfderiv 𝓘(ℝ,F) nativeModel g (f x))) :
    Injective (mfderiv 𝓘(ℝ,E) nativeModel (g ∘ f) x) := by
  rw [mfderiv_comp x hg hf]
  exact hig.comp hif

private theorem branch_smooth (c : Disk 1 → St A) (l r : ℝ)
    (hc : ContMDiff 𝓘(ℝ,Disk 1) nativeModel ∞ (ambient c)) :
    ContMDiff 𝓘(ℝ) nativeModel ∞ (realAmbient (branch c l r)) := by
  change ContMDiff 𝓘(ℝ) nativeModel ∞ (ambient c ∘ line ∘ stretch l r)
  rw [stretch_eq_affine]
  exact hc.comp (line.contDiff.contMDiff.comp (affine_smooth _ _))

private theorem branch_immersion {c : Disk 1 → St A} {l r u : ℝ} (hlr : l < r)
    (hc : ContMDiff 𝓘(ℝ,Disk 1) nativeModel ∞ (ambient c))
    (hi : Injective (mfderiv 𝓘(ℝ,Disk 1) nativeModel (ambient c) (line (stretch l r u)))) :
    Injective (mfderiv 𝓘(ℝ) nativeModel (realAmbient (branch c l r)) u) := by
  have he : line ∘ stretch l r = affine ((2/(r-l)) • line) (line (-2*l/(r-l)-1)) := by
    rw [stretch_eq_affine]
    funext x
    simp [affine, ← smul_eq_mul]
  have hp : 2 / (r-l) ≠ 0 := ne_of_gt (div_pos (by norm_num) (sub_pos.mpr hlr))
  have hlin : Injective (((2/(r-l)) • line) : ℝ →L[ℝ] Disk 1) :=
    (smul_right_injective _ hp).comp line_injective
  have hi' : Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ,Disk 1) (line ∘ stretch l r) u) := by
    rw [he]
    exact affine_immersion hlin _ _
  have hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ,Disk 1) ∞ (line ∘ stretch l r) := by
    rw [he]
    exact affine_smooth _ _
  exact comp_immersion (f := line ∘ stretch l r) (g := ambient c)
    (hs.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp)) hi' hi

private theorem real_linear_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ →L[ℝ] E} (hL : L ≠ 0) : Injective L := by
  have h1 : L 1 ≠ 0 := by
    intro he
    apply hL
    apply ContinuousLinearMap.ext
    intro x
    change L x = 0
    calc
      L x = L (x • (1 : ℝ)) := by simp
      _ = 0 := by rw [map_smul, he, smul_zero]
  intro x y he
  apply smul_left_injective ℝ h1
  calc
    x • L 1 = L (x • (1 : ℝ)) := (L.map_smul x 1).symm
    _ = L (y • (1 : ℝ)) := by simpa using he
    _ = y • L 1 := L.map_smul y 1

/-- The actual two extensions are globally smooth after gluing. At their seam,
the common target axis supplies the immersion. -/
theorem joined_regular (K : Connector D) :
    ContMDiff 𝓘(ℝ) nativeModel ∞ (realAmbient (joined K)) ∧
      ∀ u ∈ Icc (0:ℝ) 1, Injective (mfderiv 𝓘(ℝ) nativeModel (realAmbient (joined K)) u) := by
  let a := joinTime K
  have ha : 0 < a := joinTime_pos K
  have ha' : a < 1 := joinTime_lt_one K
  let f := branch D.seed.core 0 a
  let g := branch K.core a 1
  let kL := 2/a
  let kR := 2/(1-a)
  let k := 2*(D.d+K.d)
  have hkL : 0 < kL := div_pos (by norm_num) ha
  have hkR : 0 < kR := div_pos (by norm_num) (sub_pos.mpr ha')
  have hk : 0 < k := mul_pos (by norm_num) (add_pos D.d_pos K.d_pos)
  have hrateL : D.d*kL = k := by
    dsimp [kL,k,a,joinTime]
    field_simp [ne_of_gt D.d_pos, ne_of_gt (add_pos D.d_pos K.d_pos)]

  have hrateR : K.d*kR = k := by
    change K.d*(2/(1-joinTime K)) = k
    rw [joinTime_complement]
    dsimp [k]
    field_simp [ne_of_gt K.d_pos, ne_of_gt (add_pos D.d_pos K.d_pos)]

  have htL (u : ℝ) : stretch 0 a u = 1 + kL*(u-a) := by
    unfold stretch
    dsimp [kL]
    field_simp [ne_of_gt ha]
    ring
  have htR (u : ℝ) : stretch a 1 u = -1 + kR*(u-a) := by
    unfold stretch
    dsimp [kR]
    ring
  let τ : ℝ → ℝ := affine (k • ContinuousLinearMap.id ℝ ℝ) (1-k*a)
  have hτ (u : ℝ) : τ u = 1+k*(u-a) := by
    change k*u+(1-k*a) = _
    ring
  have hτa : τ a = 1 := by simp [hτ]
  let h := targetEndTrace C ∘ τ
  let r := min (D.b/kL) (K.b/kR)
  have hr : 0 < r := lt_min (div_pos D.b_pos hkL) (div_pos K.b_pos hkR)
  have hleft : ∀ u ∈ ball a r, u ≤ a → f u = h u := by
    intro u hu hua
    have hdist : |u-a| < r := by simpa only [mem_ball, Real.dist_eq] using hu
    rw [abs_of_nonpos (sub_nonpos.mpr hua)] at hdist
    have hb : -(u-a)*kL < D.b := (lt_div_iff₀ hkL).mp (hdist.trans_le (min_le_left _ _))
    have hmem : stretch 0 a u ∈ Icc (1-D.b) 1 := by
      rw [htL]
      exact ⟨by linarith, by linarith [mul_nonpos_of_nonneg_of_nonpos hkL.le (sub_nonpos.mpr hua)]⟩
    change D.seed.core (line (stretch 0 a u)) = targetEndTrace C (τ u)
    rw [line_eq, D.straight _ hmem, targetEndTrace, hτ, htL]
    congr 1
    calc
      3*C.ε + D.d*(1-(1+kL*(u-a))) = 3*C.ε - (D.d*kL)*(u-a) := by ring
      _ = 3*C.ε + (1-(1+k*(u-a))) := by rw [hrateL]; ring
  have hright : ∀ u ∈ ball a r, a ≤ u → g u = h u := by
    intro u hu hua
    have hdist : |u-a| < r := by simpa only [mem_ball, Real.dist_eq] using hu
    rw [abs_of_nonneg (sub_nonneg.mpr hua)] at hdist
    have hb : (u-a)*kR < K.b := (lt_div_iff₀ hkR).mp (hdist.trans_le (min_le_right _ _))
    have hmem : stretch a 1 u ∈ Icc (-1) (-1+K.b) := by
      rw [htR]
      exact ⟨by linarith [mul_nonneg hkR.le (sub_nonneg.mpr hua)], by linarith⟩
    change K.core (line (stretch a 1 u)) = targetEndTrace C (τ u)
    rw [line_eq, K.straight _ hmem, targetEndTrace, hτ, htR]
    congr 1
    calc
      3*C.ε - K.d*((-1+kR*(u-a))+1) = 3*C.ε - (K.d*kR)*(u-a) := by ring
      _ = 3*C.ε + (1-(1+k*(u-a))) := by rw [hrateR]; ring
  obtain ⟨J,hJ,h1,htrace,hD⟩ := targetEndTrace_regular C
  have htraceAt : ContMDiffAt 𝓘(ℝ) nativeModel ∞ (realAmbient (targetEndTrace C)) (τ a) := by
    rw [hτa]
    exact htrace.contMDiffAt (hJ.mem_nhds h1)
  have hτsmooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ τ := affine_smooth _ _
  have hhs : ContMDiffAt 𝓘(ℝ) nativeModel ∞ (realAmbient h) a :=
    htraceAt.comp a hτsmooth.contMDiffAt
  have hhimm : Injective (mfderiv 𝓘(ℝ) nativeModel (realAmbient h) a) := by
    apply comp_immersion (hτsmooth.mdifferentiableAt (by simp)) (htraceAt.mdifferentiableAt (by simp))
    · exact affine_immersion (smul_right_injective ℝ hk.ne') _ _
    · rw [hτa]
      exact real_linear_injective hD
  have hpiece : realAmbient (joined K) = (Iic a).piecewise (realAmbient f) (realAmbient g) := by
    funext u
    by_cases hu : u ≤ a
    · rw [piecewise_eq_of_mem (Iic a) _ _ hu]
      exact congrArg Subtype.val (joined_left K hu)
    · rw [piecewise_eq_of_notMem (Iic a) _ _ hu]
      exact congrArg Subtype.val (joined_right K (lt_of_not_ge hu))
  refine ⟨?_, ?_⟩
  · rw [hpiece]
    exact smooth_glue hr (branch_smooth _ _ _ D.seed.smooth) (branch_smooth _ _ _ K.smooth)
      hhs (fun u hu hua => congrArg Subtype.val (hleft u hu hua))
      (fun u hu hua => congrArg Subtype.val (hright u hu hua))
  · intro u hu
    rcases lt_trichotomy u a with hua | heq | hua
    · apply immersion_eventuallyEq (g := realAmbient f)
      · filter_upwards [Iio_mem_nhds hua] with v hv
        exact congrArg Subtype.val (joined_left K (le_of_lt hv))
      · exact branch_immersion ha D.seed.smooth (D.seed.immersion _
          ((line_stretch_bijOn A ha).mapsTo ⟨hu.1,hua.le⟩))
    · subst u
      apply immersion_eventuallyEq (g := realAmbient h) _ hhimm
      filter_upwards [ball_mem_nhds a hr] with v hv
      by_cases hva : v ≤ a
      · exact congrArg Subtype.val ((joined_left K hva).trans (hleft v hv hva))
      · exact congrArg Subtype.val ((joined_right K (lt_of_not_ge hva)).trans (hright v hv (le_of_not_ge hva)))
    · apply immersion_eventuallyEq (g := realAmbient g)
      · filter_upwards [Ioi_mem_nhds hua] with v hv
        exact congrArg Subtype.val (joined_right K hv)
      · exact branch_immersion ha' K.smooth (K.immersion _
          ((line_stretch_bijOn A ha').mapsTo ⟨hua.le,hu.2⟩))

end Assembly
end Poincare4D.H1.Handle.H1I2.ARCTransport
