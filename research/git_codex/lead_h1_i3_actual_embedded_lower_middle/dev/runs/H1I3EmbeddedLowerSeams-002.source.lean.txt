import H1I3ActualEmbeddedLoop

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3SmoothMiddle.PreparedTipPair
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
  {s : Side} {p q : W U} {L A : Path p q}
  (T : PreparedTipPair R m b N s L A)

def lowerLeftRead (t : ℝ) : W U :=
  tipGerm T.leftBox T.leftTangent true (t/(2*T.ε))

def lowerRightRead (t : ℝ) : W U :=
  tipGerm T.rightBox T.rightTangent false ((t-1)/(2*T.ε))

def lowerLeftWindow : Set ℝ := Ioo (-T.ε/2) (3*T.ε/4)

def lowerRightWindow : Set ℝ := Ioo (1-3*T.ε/4) (1+T.ε/2)

def lowerOpenInterval : Set ℝ := Ioo (-T.ε/2) (1+T.ε/2)

/-- The real parameter reads use the exact original normalized signed germs.
The two switch points are in open neighborhoods where the reads agree. -/
def gluedLowerRead (f : ℝ → W U) (t : ℝ) : W U :=
  if t < (T.a : ℝ) then T.lowerLeftRead t
  else if (T.d : ℝ) < t then T.lowerRightRead t else f t

theorem gluedLowerRead_middle (f : ℝ → W U) {t : ℝ}
    (ht : t ∈ Icc (T.a : ℝ) (T.d : ℝ)) : T.gluedLowerRead f t = f t := by
  simp [gluedLowerRead,not_lt_of_ge ht.1,not_lt_of_ge ht.2]

theorem gluedLowerRead_left (K : Path p q) (f : ℝ → W U)
    (hmid : ∀ t ∈ Icc T.a T.d, K t = f t)
    (hl : ∀ t : I, (t : ℝ) ≤ 3*T.ε/4 → K t = T.lowerLeftRead t)
    {x : ℝ} (hx : x ∈ T.lowerLeftWindow) : T.gluedLowerRead f x = T.lowerLeftRead x := by
  by_cases ha : x < (T.a : ℝ)
  · simp [gluedLowerRead,ha]
  have hxhi : x < 3*T.ε/4 := hx.2
  have hd : x ≤ (T.d : ℝ) := by rw [T.d_exact]; linarith [T.ε_small]
  have h0 : 0 ≤ x := by linarith [not_lt.mp ha,T.a_exact,T.ε_pos]
  have h1 : x ≤ 1 := by linarith [hxhi,T.ε_small]
  let t : I := ⟨x,⟨h0,h1⟩⟩
  have ht : t ∈ Icc T.a T.d := ⟨not_lt.mp ha,hd⟩
  rw [T.gluedLowerRead_middle f ⟨not_lt.mp ha,hd⟩]
  exact (hmid t ht).symm.trans (hl t hxhi.le)

theorem gluedLowerRead_right (K : Path p q) (f : ℝ → W U)
    (hmid : ∀ t ∈ Icc T.a T.d, K t = f t)
    (hr : ∀ t : I, 1-3*T.ε/4 ≤ (t : ℝ) → K t = T.lowerRightRead t)
    {x : ℝ} (hx : x ∈ T.lowerRightWindow) : T.gluedLowerRead f x = T.lowerRightRead x := by
  have hxlo : 1-3*T.ε/4 < x := hx.1
  have ha : (T.a : ℝ) ≤ x := by rw [T.a_exact]; linarith [T.ε_small]
  by_cases hd : (T.d : ℝ) < x
  · simp [gluedLowerRead,not_lt_of_ge ha,hd]
  have h0 : 0 ≤ x := by linarith [hxlo,T.ε_small]
  have h1 : x ≤ 1 := by linarith [not_lt.mp hd,T.d_exact,T.ε_pos]
  let t : I := ⟨x,⟨h0,h1⟩⟩
  have ht : t ∈ Icc T.a T.d := ⟨ha,not_lt.mp hd⟩
  rw [T.gluedLowerRead_middle f ⟨ha,not_lt.mp hd⟩]
  exact (hmid t ht).symm.trans (hr t hxlo.le)

theorem gluedLowerRead_path (K : Path p q) (f : ℝ → W U)
    (hmid : ∀ t ∈ Icc T.a T.d, K t = f t)
    (hl : ∀ t : I, (t : ℝ) ≤ 3*T.ε/4 → K t = T.lowerLeftRead t)
    (hr : ∀ t : I, 1-3*T.ε/4 ≤ (t : ℝ) → K t = T.lowerRightRead t)
    (t : I) : T.gluedLowerRead f t = K t := by
  by_cases ha : (t : ℝ) < (T.a : ℝ)
  · have h : (t : ℝ) ≤ 3*T.ε/4 := by linarith [ha,T.a_exact,T.ε_pos]
    simpa [gluedLowerRead,ha] using (hl t h).symm
  by_cases hd : (T.d : ℝ) < (t : ℝ)
  · have h : 1-3*T.ε/4 ≤ (t : ℝ) := by linarith [hd,T.d_exact,T.ε_pos]
    simpa [gluedLowerRead,ha,hd] using (hr t h).symm
  exact (T.gluedLowerRead_middle f ⟨not_lt.mp ha,not_lt.mp hd⟩).trans
    (hmid t ⟨not_lt.mp ha,not_lt.mp hd⟩).symm

theorem lowerLeftRead_regular {x : ℝ} (hx : x ∈ T.lowerLeftWindow) :
    ContMDiffAt 𝓘(ℝ) nativeModel ∞ T.lowerLeftRead x ∧
      mfderiv 𝓘(ℝ) nativeModel T.lowerLeftRead x 1 ≠ 0 := by
  have hε : 0 < 2*T.ε := mul_pos (by norm_num) T.ε_pos
  let c : ℝ := 1/(2*T.ε)
  have hc : 0 < c := one_div_pos.mpr hε
  have he (y : ℝ) : y/(2*T.ε) = 0+c*y := by dsimp [c]; ring
  have hmem : 0+c*x ∈ Ioo (-2) 2 := by
    rw [← he]
    exact ⟨(lt_div_iff₀ hε).mpr (by linarith [hx.1,T.ε_pos]),
      (div_lt_iff₀ hε).mpr (by linarith [hx.2,T.ε_pos])⟩
  exact regular_affine_germ hc.ne'
    (T.left_smooth.contMDiffAt (isOpen_Ioo.mem_nhds hmem)) (T.left_regular _ hmem)
    (Filter.Eventually.of_forall (fun y => congrArg (tipGerm T.leftBox T.leftTangent true) (he y)))

theorem lowerRightRead_regular {x : ℝ} (hx : x ∈ T.lowerRightWindow) :
    ContMDiffAt 𝓘(ℝ) nativeModel ∞ T.lowerRightRead x ∧
      mfderiv 𝓘(ℝ) nativeModel T.lowerRightRead x 1 ≠ 0 := by
  have hε : 0 < 2*T.ε := mul_pos (by norm_num) T.ε_pos
  let c : ℝ := 1/(2*T.ε)
  have hc : 0 < c := one_div_pos.mpr hε
  have he (y : ℝ) : (y-1)/(2*T.ε) = -c+c*y := by dsimp [c]; ring
  have hmem : -c+c*x ∈ Ioo (-2) 2 := by
    rw [← he]
    exact ⟨(lt_div_iff₀ hε).mpr (by linarith [hx.1,T.ε_pos]),
      (div_lt_iff₀ hε).mpr (by linarith [hx.2,T.ε_pos])⟩
  exact regular_affine_germ hc.ne'
    (T.right_smooth.contMDiffAt (isOpen_Ioo.mem_nhds hmem)) (T.right_regular _ hmem)
    (Filter.Eventually.of_forall (fun y => congrArg (tipGerm T.rightBox T.rightTangent false) (he y)))

theorem lowerOpenInterval_contains : Icc (0 : ℝ) 1 ⊆ T.lowerOpenInterval := by
  intro x hx
  exact ⟨by linarith [hx.1,T.ε_pos],by linarith [hx.2,T.ε_pos]⟩

theorem gluedLowerRead_smooth_regular (K : Path p q) (f : ℝ → W U)
    (hmid : ∀ t ∈ Icc T.a T.d, K t = f t)
    (hl : ∀ t : I, (t : ℝ) ≤ 3*T.ε/4 → K t = T.lowerLeftRead t)
    (hr : ∀ t : I, 1-3*T.ε/4 ≤ (t : ℝ) → K t = T.lowerRightRead t)
    (hsf : ContMDiff 𝓘(ℝ) nativeModel ∞ f)
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ) nativeModel f t 1 ≠ 0) :
    (∀ t : I, T.gluedLowerRead f t = K t) ∧
    ContMDiffOn 𝓘(ℝ) nativeModel ∞ (T.gluedLowerRead f) T.lowerOpenInterval ∧
    ∀ t ∈ T.lowerOpenInterval, mfderiv 𝓘(ℝ) nativeModel (T.gluedLowerRead f) t 1 ≠ 0 := by
  have hlocal (x : ℝ) (hx : x ∈ T.lowerOpenInterval) :
      ContMDiffAt 𝓘(ℝ) nativeModel ∞ (T.gluedLowerRead f) x ∧
      mfderiv 𝓘(ℝ) nativeModel (T.gluedLowerRead f) x 1 ≠ 0 := by
    have hcopy (g : ℝ → W U) (he : T.gluedLowerRead f =ᶠ[𝓝 x] g)
        (hs : ContMDiffAt 𝓘(ℝ) nativeModel ∞ g x)
        (h : mfderiv 𝓘(ℝ) nativeModel g x 1 ≠ 0) :
        ContMDiffAt 𝓘(ℝ) nativeModel ∞ (T.gluedLowerRead f) x ∧
        mfderiv 𝓘(ℝ) nativeModel (T.gluedLowerRead f) x 1 ≠ 0 := by
      refine ⟨hs.congr_of_eventuallyEq he,?_⟩
      rw [he.mfderiv_eq, ContinuousLinearMap.comp_apply]
      exact h
    by_cases h₁ : x < 3*T.ε/4
    · have h : x ∈ T.lowerLeftWindow := ⟨hx.1,h₁⟩
      have hopen : IsOpen T.lowerLeftWindow := isOpen_Ioo
      apply hcopy T.lowerLeftRead _ (T.lowerLeftRead_regular h).1 (T.lowerLeftRead_regular h).2
      filter_upwards [hopen.mem_nhds h] with y hy
      exact T.gluedLowerRead_left K f hmid hl hy
    by_cases h₂ : 1-3*T.ε/4 < x
    · have h : x ∈ T.lowerRightWindow := ⟨h₂,hx.2⟩
      have hopen : IsOpen T.lowerRightWindow := isOpen_Ioo
      apply hcopy T.lowerRightRead _ (T.lowerRightRead_regular h).1 (T.lowerRightRead_regular h).2
      filter_upwards [hopen.mem_nhds h] with y hy
      exact T.gluedLowerRead_right K f hmid hr hy
    have h : x ∈ Ioo (T.a : ℝ) (T.d : ℝ) :=
      ⟨by linarith [not_lt.mp h₁,T.a_exact,T.ε_pos],
        by linarith [not_lt.mp h₂,T.d_exact,T.ε_pos]⟩
    apply hcopy f _ hsf.contMDiffAt (hreg x)
    filter_upwards [isOpen_Ioo.mem_nhds h] with y hy
    exact T.gluedLowerRead_middle f ⟨hy.1.le,hy.2.le⟩
  exact ⟨T.gluedLowerRead_path K f hmid hl hr,
    fun x hx => (hlocal x hx).1.contMDiffWithinAt, fun x hx => (hlocal x hx).2⟩

end Poincare4D.H1.Handle.I3SmoothMiddle.PreparedTipPair
