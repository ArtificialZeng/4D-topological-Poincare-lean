import H1I3CommonTipGerm

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3SmoothMiddle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle (I)
open I3StrictLower
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def tipMask (ε : ℝ) (t : I) : ℝ := max 0 (min 1 (2-(t:ℝ)/ε))

theorem tipMask_continuous (ε : ℝ) : Continuous (tipMask ε) :=
  continuous_const.max (continuous_const.min (continuous_const.sub (continuous_subtype_val.div_const ε)))

theorem tipMask_bounds (ε : ℝ) (t : I) : tipMask ε t ∈ Icc 0 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem tipMask_one {ε : ℝ} (hε : 0 < ε) {t : I} (ht : (t:ℝ) ≤ ε) : tipMask ε t = 1 := by
  have h : (t:ℝ)/ε ≤ 1 := (div_le_iff₀ hε).mpr (by simpa only [one_mul] using ht)
  unfold tipMask
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem tipMask_zero {ε : ℝ} (hε : 0 < ε) {t : I} (ht : 2*ε ≤ (t:ℝ)) :
    tipMask ε t = 0 := by
  have h : 2 ≤ (t:ℝ)/ε := (le_div_iff₀ hε).mpr ht
  unfold tipMask
  rw [max_eq_left ((min_le_right _ _).trans (by linarith))]

def insertedTipTime (first lower : Bool) (ε : ℝ) (t : I) : ℝ :=
  tipSigned first (tipSigned lower ((t:ℝ)/(2*ε)))

theorem insertedTipTime_continuous (first lower : Bool) (ε : ℝ) :
    Continuous (insertedTipTime first lower ε) :=
  (tipSigned_smooth first).continuous.comp ((tipSigned_smooth lower).continuous.comp
    (continuous_subtype_val.div_const _))

@[simp] theorem insertedTipTime_zero (first lower : Bool) (ε : ℝ) :
    insertedTipTime first lower ε 0 = 0 := by simp [insertedTipTime]

theorem insertedTipTime_small {ε : ℝ} (hε : 0 < ε) {t : I} (ht : (t:ℝ) ≤ 2*ε)
    (first lower : Bool) : |insertedTipTime first lower ε t| < 2 := by
  unfold insertedTipTime
  rw [abs_tipSigned,abs_tipSigned,abs_of_nonneg (div_nonneg t.property.1 (by positivity))]
  exact ((div_le_one (by positivity : 0 < 2*ε)).mpr ht).trans_lt (by norm_num)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
variable {s : Side} {p q : W U} {G : Set (W U)}

theorem tipCoord_continuous (C : NativeTipBox U s p G) (v : Euclidean4) (first : Bool) :
    Continuous (tipCoord C v first) :=
  (continuous_const.add (continuous_id.smul continuous_const)).prodMk
    (continuous_const.mul (Real.smoothTransition.continuous.comp (tipSigned_smooth first).continuous))

/-- Insert a prescribed signed germ at the initial point. The upper
insertion stays on the same side. The lower insertion stays physically
interior away from the original endpoints at every time. -/
theorem insert_initial_tip (C : NativeTipBox U s p G) {v : Euclidean4} (hv : ‖v‖ = C.radius/2)
    (first lower : Bool) (L : Path p q) {ε : ℝ} (hε : 0 < ε) (hshort : ε < 1/8)
    (hreads : ∀ t : I, (t:ℝ) ≤ 2*ε → L t ∈ C.region)
    (hside : ∀ t, if lower then (t ≠ 0 → t ≠ 1 → L t ∈ interiorStratum U)
      else L t ∈ sideSet U s) :
    ∃ L' : Path p q, ∃ H : L.Homotopy L',
      (∀ (u t : I), 2*ε ≤ (t:ℝ) → H (u,t) = L t) ∧
      (∀ u t, H (u,t) = L t ∨ H (u,t) ∈ G) ∧
      (∀ u t, if lower then (t ≠ 0 → t ≠ 1 → H (u,t) ∈ interiorStratum U)
        else H (u,t) ∈ sideSet U s) ∧
      ∀ t : I, (t:ℝ) ≤ ε → L' t = tipGerm C v first (insertedTipTime first lower ε t) := by
  let K : Set (Euclidean4 × ℝ) := closedBall C.center C.radius ×ˢ Icc 0 C.depth
  have hK : Convex ℝ K := (convex_closedBall _ _).prod (convex_Icc _ _)
  let S : Set (I × I) := {z | (z.2:ℝ) ≤ 2*ε}
  have hS : IsClosed S := isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  let T : Set (I × I) := {z | tipMask ε z.2 ≠ 0}
  have hT : IsOpen T :=
    (isClosed_eq ((tipMask_continuous ε).comp continuous_snd) continuous_const).isOpen_compl
  have hTS : closure T ⊆ S := closure_minimal (by
    intro z hz
    exact le_of_not_gt (fun h => hz (tipMask_zero hε h.le))) hS
  let a := fun z : I × I => (z.1:ℝ)*tipMask ε z.2
  let r := fun z : I × I => C.read (L z.2)
  let v' := fun z : I × I => tipCoord C v first (insertedTipTime first lower ε z.2)
  let mix := fun z => AffineMap.lineMap (r z) (v' z) (a z)
  have ha (z : I × I) : a z ∈ Icc 0 1 := by
    refine ⟨mul_nonneg z.1.property.1 (tipMask_bounds ε z.2).1,?_⟩
    exact (mul_le_of_le_one_right z.1.property.1 (tipMask_bounds ε z.2).2).trans z.1.property.2
  have hv' (z : I × I) (hz : z ∈ S) : v' z ∈ K :=
    tipCoord_mem C hv first (insertedTipTime_small hε hz first lower)
  have hr (z : I × I) (hz : z ∈ S) : r z ∈ K := C.map_read (hreads z.2 hz)
  have hm (z : I × I) (hz : z ∈ S) : mix z ∈ K := hK.lineMap_mem (hr z hz) (hv' z hz) (ha z)
  have hac : Continuous a := (continuous_subtype_val.comp continuous_fst).mul
    ((tipMask_continuous ε).comp continuous_snd)
  have hrc : ContinuousOn r S :=
    C.continuous_read.comp (L.continuous.comp continuous_snd).continuousOn (fun z hz => hreads z.2 hz)
  have hvc : Continuous v' := (tipCoord_continuous C v first).comp
    ((insertedTipTime_continuous first lower ε).comp continuous_snd)
  have hmix : ContinuousOn mix S := by
    apply ((hac.continuousOn.smul (hvc.continuousOn.sub hrc)).add hrc).congr
    intro z _
    simp only [mix,AffineMap.lineMap_apply_module',Pi.add_apply,Pi.smul_apply',Pi.sub_apply]
  let f := fun z : I × I => if tipMask ε z.2 ≠ 0 then C.write (mix z) else L z.2
  have hzero (z : I × I) (hz : z ∈ S) (ha0 : a z = 0) : C.write (mix z) = L z.2 := by
    change C.write (AffineMap.lineMap (r z) (v' z) (a z)) = L z.2
    rw [ha0,AffineMap.lineMap_apply_zero]
    exact C.write_read _ (hreads z.2 hz)
  have hf : Continuous f := by
    change Continuous (fun z : I × I => if tipMask ε z.2 ≠ 0 then C.write (mix z) else L z.2)
    apply continuous_if
    · intro z hz
      have hz0 : tipMask ε z.2 = 0 :=
        not_not.mp (fun h => hz.2 (hT.interior_eq.symm ▸ (show z ∈ T from h)))
      exact hzero z (hTS hz.1) (by simp [a,hz0])
    · exact C.smooth_write.continuousOn.comp (hmix.mono hTS) (fun z hz => hm z (hTS hz))
    · exact (L.continuous.comp continuous_snd).continuousOn
  have hsource (u : I) : f (u,0) = p := by
    change (if tipMask ε 0 ≠ 0 then C.write (mix (u,0)) else L 0) = p
    split
    · have hread : r (u,0) = (C.center,0) := by
        change C.read (L 0) = (C.center,0)
        rw [L.source,C.read_tip]
      have hnew : v' (u,0) = (C.center,0) := by simp [v',tipCoord]
      change C.write (AffineMap.lineMap (r (u,0)) (v' (u,0)) (a (u,0))) = p
      rw [hread,hnew,AffineMap.lineMap_same_apply]
      exact C.write_tip
    · exact L.source
  have hfix (u t : I) (ht : 2*ε ≤ (t:ℝ)) : f (u,t) = L t := by
    simp [f,tipMask_zero hε ht]
  have htarget (u : I) : f (u,1) = q :=
    (hfix u 1 (show 2*ε ≤ (1:ℝ) by linarith)).trans L.target
  let L' : Path p q :=
    ⟨⟨fun t => f (1,t),hf.comp (continuous_const.prodMk continuous_id)⟩,hsource 1,htarget 1⟩
  let H : L.Homotopy L' :=
    { toFun := f
      continuous_toFun := hf
      map_zero_left := fun t => by
        change (if tipMask ε t ≠ 0 then C.write (mix (0,t)) else L t) = L t
        split
        · rename_i h
          exact hzero (0,t) (hTS (subset_closure (show (0,t) ∈ T from h))) (by simp [a])
        · rfl
      map_one_left := fun _ => rfl
      prop' := by
        intro u t ht
        rcases ht with h0 | h1
        · subst t
          exact (hsource u).trans L.source.symm
        · have e : t = 1 := h1
          subst t
          exact (htarget u).trans L.target.symm }
  refine ⟨L',H,hfix,?_,?_,?_⟩
  · intro u t
    change f (u,t) = L t ∨ f (u,t) ∈ G
    unfold f
    split
    · rename_i h
      exact Or.inr (C.map_write (hm (u,t) (hTS (subset_closure (show (u,t) ∈ T from h)))))
    · exact Or.inl rfl
  · intro u t
    by_cases ht : tipMask ε t ≠ 0
    · have hz := hTS (subset_closure (show (u,t) ∈ T from ht))
      have hd : sideDepth U s (H (u,t)) = (mix (u,t)).2 := by
        change sideDepth U s (f (u,t)) = _
        rw [show f (u,t) = C.write (mix (u,t)) by simp [f,ht]]
        exact (C.read_depth _).symm.trans (congrArg Prod.snd (C.read_write _ (hm (u,t) hz)))
      have hc : (mix (u,t)).2 = (1-a (u,t))*(r (u,t)).2+a (u,t)*(v' (u,t)).2 := by
        change (AffineMap.lineMap (r (u,t)) (v' (u,t)) (a (u,t))).2 = _
        rw [AffineMap.lineMap_apply_module] <;> rfl
      cases lower with
      | false =>
        have hL : L t ∈ sideSet U s := hside t
        have hro : (r (u,t)).2 = 0 := (C.read_depth _).trans ((sideDepth_zero_iff s _).mpr hL)
        have hv0 : (v' (u,t)).2 = 0 := by
          change (C.depth/2)*Real.smoothTransition
            (tipSigned first (insertedTipTime first false ε t)) = 0
          rw [insertedTipTime,tipSigned_twice]
          have hn : tipSigned false ((t:ℝ)/(2*ε)) ≤ 0 :=
            neg_nonpos.mpr (div_nonneg t.property.1 (by positivity))
          rw [Real.smoothTransition.zero_of_nonpos hn,mul_zero]
        exact (sideDepth_zero_iff s _).mp (by rw [hd,hc,hro,hv0]; ring)
      | true =>
        change t ≠ 0 → t ≠ 1 → H (u,t) ∈ interiorStratum U
        intro h0 h1
        have hL : L t ∈ interiorStratum U := hside t h0 h1
        have hrpos : 0 < (r (u,t)).2 := by
          rw [show (r (u,t)).2 = sideDepth U s (L t) from C.read_depth _]
          refine lt_of_le_of_ne (sideDepth_nonneg s _) (fun he => ?_)
          exact (Set.disjoint_left.mp (interiorStratum_disjoint_side s) hL)
            ((sideDepth_zero_iff s _).mp he.symm)
        have htpos : 0 < (t:ℝ) :=
          lt_of_le_of_ne t.property.1 (fun e => h0 (Subtype.ext e.symm))
        have hvpos : 0 < (v' (u,t)).2 := by
          change 0 < (C.depth/2)*Real.smoothTransition
            (tipSigned first (insertedTipTime first true ε t))
          rw [insertedTipTime,tipSigned_twice]
          exact mul_pos (half_pos C.depth_pos)
            (Real.smoothTransition.pos_of_pos (div_pos htpos (by positivity)))
        apply sideDepth_physical_interior s
        · rw [hd,hc]
          by_cases h1a : a (u,t) = 1
          · simpa [h1a] using hvpos
          · exact add_pos_of_pos_of_nonneg
              (mul_pos (sub_pos.mpr (lt_of_le_of_ne (ha (u,t)).2 h1a)) hrpos)
              (mul_nonneg (ha (u,t)).1 hvpos.le)
        · rw [hd]
          exact (hm (u,t) hz).2.2.trans_lt C.depth_small
    · have he : H (u,t) = L t := by change f (u,t) = L t; simp [f,ht]
      rw [he]
      exact hside t
  · intro t ht
    have hm1 := tipMask_one hε ht
    change f (1,t) = _
    have hf1 : f (1,t) = C.write (mix (1,t)) := by simp [f,hm1]
    have ha1 : a (1,t) = 1 := by simp [a,hm1]
    rw [hf1]
    change C.write (AffineMap.lineMap (r (1,t)) (v' (1,t)) (a (1,t))) = _
    rw [ha1,AffineMap.lineMap_apply_one]
    rfl

end Poincare4D.H1.Handle.I3SmoothMiddle
