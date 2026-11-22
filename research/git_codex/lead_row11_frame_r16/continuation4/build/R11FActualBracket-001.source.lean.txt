import R11FActualR3

noncomputable section

namespace Poincare4D.R11F.R3

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5PortBridge H3 H45 H456

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {Q : JointExportR4 B}

private theorem flow_height_step_gt (F : FlowExportR3 B) (w : W U) (a b : ℝ)
    (ab : a < b) (ha : (a,w) ∈ F.flow.domain) (hb : (b,w) ∈ F.flow.domain)
    (hd : (b-a,F.flow.map a w) ∈ F.flow.domain)
    (hregular : F.flow.map a w ∉ criticalSet B) :
    F.flow.height (F.flow.map a w) < F.flow.height (F.flow.map b w) := by
  have he : b-a+a = b := by ring
  rw [← he] at hb
  have hadd := F.flow.add (b-a) a w ha hd hb
  rw [he] at hadd
  rw [hadd]
  exact F.strict _ _ hd (sub_pos.mpr ab) hregular

/-- The remaining flow geometry before applying the intermediate value
argument. The terminal inequality only requires the prescribed height
to be bracketed. The endpoint may be beyond the common level. -/
structure SignedRegularBracket (F : FlowExportR3 B) (source : Sphere2 → W U)
    (sign : ℝ) (obstacles target : Set (W U)) where
  duration : C(Sphere2,ℝ)
  direction : ∀ s, 0 < sign * duration s
  segment : ∀ (t : unitInterval) s, (t.val*duration s,source s) ∈ F.flow.domain
  step : ∀ (t u : unitInterval) s, t.val*duration s < u.val*duration s →
    (u.val*duration s - t.val*duration s,F.flow.map (t.val*duration s) (source s)) ∈ F.flow.domain
  regular : ∀ (t : unitInterval) s, F.flow.map (t.val*duration s) (source s) ∉ criticalSet B
  levelHeight : ℝ
  heightContinuous : Continuous (fun p : unitInterval × Sphere2 =>
    F.flow.height (F.flow.map (p.1.val*duration p.2) (source p.2)))
  zero_read : ∀ (t : unitInterval) s,
    sign * (F.flow.height (F.flow.map (t.val*duration s) (source s)) - levelHeight) = 0 →
      F.flow.map (t.val*duration s) (source s) ∈ target
  ends : ∀ s, source s ∉ obstacles →
    sign * (F.flow.height (F.flow.map 0 (source s)) - levelHeight) ≤ 0 ∧
      0 ≤ sign * (F.flow.height (F.flow.map (duration s) (source s)) - levelHeight)

section Derive

variable {F : FlowExportR3 B} {source : Sphere2 → W U} {sign : ℝ}
  {obs target : Set (W U)} (L : SignedRegularBracket F source sign obs target)

private theorem SignedRegularBracket.strictScore (s : Sphere2) :
    StrictMono (fun t : unitInterval =>
      sign * (F.flow.height (F.flow.map (t.val*L.duration s) (source s)) - L.levelHeight)) := by
  intro t u htu
  have htu' : t.val < u.val := htu
  have hd := L.direction s
  rcases mul_pos_iff.mp hd with ⟨hsgn,htm⟩ | ⟨hsgn,htm⟩
  · have htime := mul_lt_mul_of_pos_right htu' htm
    have hh := flow_height_step_gt F (source s) _ _ htime (L.segment t s) (L.segment u s)
      (L.step t u s htime) (L.regular t s)
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right hh _) hsgn
  · have htime := mul_lt_mul_of_neg_right htu' htm
    have hh := flow_height_step_gt F (source s) _ _ htime (L.segment u s) (L.segment t s)
      (L.step u t s htime) (L.regular u s)
    exact mul_lt_mul_of_neg_left (sub_lt_sub_right hh _) hsgn

/-- The actual H3 flow supplies all of the signed monotonicity. -/
def SignedRegularBracket.band (sourceContinuous : Continuous source) :
    ClearingBand (originalTransport F.flow) source obs target where
  duration := L.duration
  in_domain := L.segment
  trace := ⟨fun p => F.flow.map (p.1.val*L.duration p.2) (source p.2),
    F.flow.continuous.comp_continuous
      (((continuous_subtype_val.comp continuous_fst).mul
        (L.duration.continuous.comp continuous_snd)).prodMk (sourceContinuous.comp continuous_snd))
      (fun p => L.segment p.1 p.2)⟩
  trace_eq := fun _ _ => rfl
  score := ⟨fun p => sign * (F.flow.height (F.flow.map (p.1.val*L.duration p.2) (source p.2)) -
      L.levelHeight),continuous_const.mul (L.heightContinuous.sub continuous_const)⟩
  section_read := L.zero_read
  bracket s := by
    by_cases hs : source s ∈ obs
    · exact Or.inl hs
    · exact Or.inr ⟨by simpa using (L.ends s hs).1,by simpa using (L.ends s hs).2,
        L.strictScore s⟩

end Derive

/-- Producer for the selected R3 plus window from the native signed
comparison endpoints and the original regular flow slab. -/
def selectedPlusExitBand_of_regular_bracket (Pk : PackageR4 B Q) (Ho : H4OutputR4 Pk)
    (b : BSideR4 Pk.toR3 Ho) (i : ℕ) (c : (selectedR3World Pk Ho).P i)
    (L : SignedRegularBracket Q.flowExport (plusSource (selectedR3World Pk Ho) b i c)
      (H3.dir i) (lowerObstacles Pk.toR3 i) (Pk.toR3.T.M2 i)) :
    PlusExitBand (selectedR3World Pk Ho) b i c where
  band := L.band (((b.Bmove i).map 1).symm.continuous.comp
    ((selectedR3World Pk Ho).rawA i c).continuous)
  levelHeight := L.levelHeight
  direction := L.direction
  score_read := fun _ _ => rfl

end Poincare4D.R11F.R3
