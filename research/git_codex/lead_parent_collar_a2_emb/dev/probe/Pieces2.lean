import PCEMain
import PCEInterpolation

noncomputable section
set_option autoImplicit false
open Set Metric Topology Filter
namespace Poincare4D.ParentCollarLead.PCE
open PCA2 ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (leftParameter rightParameter epsilon phaseConstant)

@[local fun_prop] theorem continuous_graph_comp {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => smoothGraph (f x) (g x)) := continuous_graph.comp (hf.prodMk hg)

@[local fun_prop] theorem continuous_weight_comp {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => smoothWeight (f x) (g x)) := continuous_weight.comp (hf.prodMk hg)

@[local fun_prop] theorem continuous_complex_comp {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => (⟨f x, g x⟩ : ℂ)) := continuous_mk.comp (hf.prodMk hg)

@[local fun_prop] theorem continuous_base_comp {X : Type*} [TopologicalSpace X]
    (negative : Bool) {f : X → ℝ} {g : X → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => collarBase negative (f x) (g x)) := by
  cases negative <;> simp only [collarBase, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

@[local fun_prop] theorem continuous_radius1_comp {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => collarRadius1 (f x) (g x)) := by unfold collarRadius1; fun_prop

@[local fun_prop] theorem continuous_radius2_comp {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => collarRadius2 (f x) (g x)) := by unfold collarRadius2; fun_prop

@[local fun_prop] theorem continuous_regDepth_comp {X : Type*} [TopologicalSpace X]
    {lam : ℝ → ℝ} (hlam : Continuous lam) {D : X → ℝ} {z : X → ℂ}
    (hD : Continuous D) (hz : Continuous z) :
    Continuous (fun x => regDepth lam (D x) (z x)) := by unfold regDepth; fun_prop

/-- Both corrected local polar branches extend continuously across zero depth. -/
theorem continuous_jLocalR2 (negative j : Bool) (lam : ℝ → ℝ) (hlam : Continuous lam) (η : ℝ) :
    Continuous (jLocalR2 negative j lam η) := by
  unfold jLocalR2 jLocalR jCut
  cases j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

/-- The corrected local collar is continuous also at its closed core. -/
theorem continuous_collarRealR (negative : Bool) (lam : ℝ → ℝ) (hlam : Continuous lam) :
    Continuous (collarRealR negative lam) := by
  unfold collarRealR collarCoordR collarAngle
  fun_prop

theorem jWeightR_zero (j : Bool) (lam : ℝ → ℝ) (q : ℂ × ℂ)
    (hX : 0 < jSide j * (q.1.re - jTau j))
    (hd : regDepth lam (-q.1.im) q.2 ≤ 2 * (jSide j * (q.1.re - jTau j))) :
    jWeightR j lam q = 0 := by
  unfold jWeightR
  split_ifs with hp hs
  · rw [Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ hp]; nlinarith)]
    norm_num
  · exact (not_le.mpr hX hs).elim
  · rfl

theorem eventually_jPolarR2_local (negative j : Bool) (lam : ℝ → ℝ)
    (hlam : Continuous lam) (η : ℝ) (q : ℂ × ℂ)
    (hX : 0 < jSide j * (q.1.re - jTau j))
    (hd : regDepth lam (-q.1.im) q.2 < 2 * (jSide j * (q.1.re - jTau j))) :
    jPolarR2 negative j lam η =ᶠ[𝓝 q] jLocalR2 negative j lam η := by
  have hxc : Continuous (fun q : ℂ × ℂ => jSide j * (q.1.re-jTau j)) := by fun_prop
  have hN := ((isOpen_lt continuous_const hxc).inter
    (isOpen_lt (continuous_regDepth lam hlam) (continuous_const.mul hxc))).mem_nhds ⟨hX,hd⟩
  filter_upwards [hN] with r hr
  simp only [jPolarR2, jWeightR_zero j lam r hr.1 hr.2.le, zero_smul, add_zero]

/-- The singular depth-zero cone limit, including the actual junction slice. -/
theorem continuousAt_jPolarR2_core (negative j : Bool) (lam : ℝ → ℝ)
    {δ L κ : ℝ} (hp : IsProfile lam δ L κ) (η : ℝ) (q : ℂ × ℂ)
    (him : q.1.im = 0) (hz : ‖q.2‖ ≤ δ) (hu : |q.2.re| < 1/16)
    (hX : 0 ≤ jSide j * (q.1.re-jTau j)) : ContinuousAt (jPolarR2 negative j lam η) q := by
  have hd : regDepth lam (-q.1.im) q.2 = 0 := by simp [regDepth,him,hp.2.1 _ hz]
  have hcL := (continuous_jLocalR2 negative j lam hp.1.continuous η).continuousAt (x := q)
  rcases hX.eq_or_lt with hzero | hpos
  · have hre : q.1.re-jTau j = 0 := by
      have h := congrArg (fun t : ℝ => jSide j * t) hzero.symm
      rw [← mul_assoc, jSide_sq, one_mul, mul_zero] at h
      exact h
    have hslice := slice_eq him hre
    have hcB := (cda_jOut negative j (q := q) (by
      rw [hslice]; exact slice_mem_goodB j q.2 (hu.trans (by norm_num)))).continuousAt
    have hlocal : jLocalR2 negative j lam η q = jLocal negative j q := by
      have hr : regDepth lam (-q.1.im) q.2 = -q.1.im := by rw [hd,him]; simp
      have he : jLocalR negative j lam q = jLocal negative j q := by
        dsimp only [jLocalR,jLocal]
        rw [hr]
      dsimp only [jLocalR2]
      rw [hr,sub_self,mul_zero,sub_zero,he]
    have heq : jOut negative j q = jLocalR2 negative j lam η q := by
      rw [hlocal, hslice]
      exact sub_eq_zero.mp (slice_diff_zero negative j q.2 hu)
    exact continuousAt_bounded_interpolation hcL hcB heq (fun r => by
      obtain ⟨h0,h1⟩ := jWeightR_bounds j lam r
      simpa [Real.norm_eq_abs, abs_of_nonneg h0] using h1)
  · exact hcL.congr_of_eventuallyEq
      (eventually_jPolarR2_local negative j lam hp.1.continuous η q hpos (by rw [hd]; linarith))

def closedCone {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (j : Bool) : Set (ℂ × ℂ) :=
  parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε ∩
    {q | 0 ≤ jSide j * (q.1.re-jTau j) ∧ jSide j * (q.1.re-jTau j) ≤ C.η}

/-- Continuity on the closed phase cone, at both phase endpoints and at zero depth. -/
theorem continuousOn_closedCone {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) :
    ContinuousOn (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η) (closedCone T.coordinates j) := by
  intro q hq
  by_cases hc : q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k
  · exact (continuousAt_jPolarR2_core (sign k) j _ T.coordinates.profile _ q hc.1 hc.2
      ((Complex.abs_re_le_norm _).trans_lt (hq.1.1.2.1.trans_le T.coordinates.small)) hq.2.1).continuousWithinAt
  · by_cases hhi : jSide j * (q.1.re-jTau j) < T.coordinates.η
    · have hb := parent_cone_box T j q hq.1 hc hq.2.1 hhi
      exact ((T.small.data.good j).1.contDiffAt ((isOpen_jBoxR2 j _ _ _).mem_nhds hb)).continuousAt.continuousWithinAt
    · have he : jSide j * (q.1.re-jTau j) = T.coordinates.η := le_antisymm hq.2.2 (le_of_not_gt hhi)
      have hD : -q.1.im ≤ T.coordinates.ε := (neg_le_abs _).trans hq.1.1.1.le
      have hd : regDepth T.coordinates.lam (-q.1.im) q.2 ≤ T.coordinates.η := by
        have hf := T.coordinates.fits
        linarith [regDepth_le_add T.coordinates.profile (neg_nonneg.mpr hq.1.2) q.2]
      have hev := eventually_jPolarR2_local (sign k) j _ T.coordinates.profile.1.continuous
        T.coordinates.η q (by rw [he]; exact T.coordinates.η_pos) (by rw [he]; linarith [T.coordinates.η_pos])
      exact ((continuous_jLocalR2 (sign k) j _ T.coordinates.profile.1.continuous _).continuousAt.congr_of_eventuallyEq hev).continuousWithinAt

/-- The prepared cone remains in the port disk at its closed local endpoint. -/
theorem closedCone_mem {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ) (hq : q ∈ closedCone T.coordinates j) :
    jDisk (sign k) (FiniteKinkPorts.center (k,j))
      (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q) ∈ cReg (k,j) := by
  by_cases hlt : jSide j * (q.1.re-jTau j) < T.coordinates.η
  · exact T.coordinates.cone_mem j q hq.1 hq.2.1 hlt
  have he : jSide j * (q.1.re-jTau j) = T.coordinates.η := le_antisymm hq.2.2 (le_of_not_gt hlt)
  have hD : 0 ≤ -q.1.im := neg_nonneg.mpr hq.1.2
  have hDε : -q.1.im ≤ T.coordinates.ε := (neg_le_abs _).trans hq.1.1.1.le
  have hf := T.coordinates.fits
  have hd : regDepth T.coordinates.lam (-q.1.im) q.2 ≤ T.coordinates.η := by
    linarith [regDepth_le_add T.coordinates.profile hD q.2]
  have hη := T.coordinates.η_pos
  have hx : |q.1.re-jTau j| = T.coordinates.η := by
    cases j <;> simp [jSide] at he
    · rw [abs_of_nonneg (by linarith)]; exact he
    · rw [abs_of_nonpos (by linarith)]; linarith
  have hlam0 := profile_nonneg T.coordinates.profile ‖q.2‖
  have hlam1 := T.coordinates.profile.2.2.2.2 ‖q.2‖
  have hn : ‖((-q.1.im,T.coordinates.lam ‖q.2‖,q.1.re-jTau j) : RadialParam)‖ ≤ T.coordinates.η := by
    simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_of_nonneg hD,abs_of_nonneg hlam0,hx]
    exact ⟨by linarith [T.coordinates.ε_pos],by linarith [T.coordinates.ε_pos],le_rfl⟩
  have hc := T.small.eta_bound
  change T.coordinates.η ≤ controlRadius (sign k) / 2 at hc
  have hn' : ‖((-q.1.im,T.coordinates.lam ‖q.2‖,q.1.re-jTau j) : RadialParam)‖ < controlRadius (sign k) :=
    hn.trans_lt (by linarith [controlRadius_pos (sign k)])
  obtain ⟨hl,_⟩ := controlRadius_spec (sign k) j _ q.2 hn' (hq.1.1.2.1.le.trans T.coordinates.small)
  rw [localBaseParam_actual] at hl
  obtain ⟨hl,hu⟩ := abs_lt.mp hl
  have hb : normalRadius < (jLocalR (sign k) j T.coordinates.lam q).1.re := by
    norm_num [normalRadius,portRadius] at *; linarith
  have hu' : (jLocalR (sign k) j T.coordinates.lam q).1.re < 1/2 := by
    norm_num [portRadius] at hu; linarith
  have hnormal := local_normal_bounds (sign k) j T.coordinates.lam q hD hb
  rw [jPolarR2_local (sign k) j T.coordinates.lam T.coordinates.η_pos q hd he.ge]
  apply disk_mem_of_polar (sign k) j k _ hb hu'
  apply abs_le.mpr
  have hδ := ExplicitFiniteGeneratorTubes.radius_pos sign k
  have hs := T.coordinates.small
  norm_num [normalRadius] at hnormal ⊢
  constructor <;> linarith

def conePoint {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : closedCone T.coordinates j) : FiniteKinkPlumbing.Space sign :=
  cdisk sign (k,j) ⟨_,closedCone_mem T j q q.property⟩

theorem continuous_conePoint {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) : Continuous (conePoint T j) := by
  have hc := continuousOn_iff_continuous_domRestrict.mp (continuousOn_closedCone T j)
  exact (continuous_cdisk sign (k,j)).comp
    (((contDiff_jDisk (sign k) (FiniteKinkPorts.center (k,j))).continuous.comp hc).subtype_mk _)

def closedLocal {n : ℕ} {sign : Fin n → Bool} {k : Fin n} (C : PieceParameters sign k) : Set (ℂ × ℂ) :=
  parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε ∩ {q | C.η ≤ q.1.re ∧ q.1.re ≤ 1/2-C.η}
def closedOutside {n : ℕ} {sign : Fin n → Bool} {k : Fin n} (C : PieceParameters sign k) : Set (ℂ × ℂ) :=
  parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε ∩ {q | 1/2 ≤ q.1.re ∧ q.1.re ≤ 1}
def localFormula {n : ℕ} {sign : Fin n → Bool} {k : Fin n} (C : PieceParameters sign k)
    (q : closedLocal C) : FiniteKinkPlumbing.Space sign :=
  localPoint sign k C.lam q (parent_local_mem (sign k) C.lam C.profile
    (ExplicitFiniteGeneratorTubes.radius_pos sign k) C.η_pos C.η_small C.small C.fits q q.property.1 q.property.2.1 q.property.2.2)
theorem continuous_localFormula {n : ℕ} {sign : Fin n → Bool} {k : Fin n} (C : PieceParameters sign k) :
    Continuous (localFormula C) := by
  apply (FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign k).continuous.comp
  apply (KinkyPlumbing.closedPlumbingHomeomorph (sign k) (by norm_num : normalRadius ≤ portRadius)).symm.continuous.comp
  exact (((continuous_collarRealR (sign k) C.lam C.profile.1.continuous).comp
    contDiff_toCollar.continuous).comp continuous_subtype_val).subtype_mk _
theorem outsideExists {n : ℕ} {sign : Fin n → Bool} {k : Fin n} (C : PieceParameters sign k)
    (q : closedOutside C) : ∃ o : FiniteKinkPorts.Outside n, ((o.1 : ℂ),(o.2 : ℂ)) = parentCoord sign k q := by
  apply outside_mem sign k q q.property.2
  · exact (Complex.abs_re_le_norm _).trans_lt (q.property.1.1.2.1.trans_le C.outside_width)
  · exact (Complex.abs_re_le_norm _).trans (q.property.1.1.2.1.le.trans C.small)
  · have hD := (neg_le_abs q.val.1.im).trans_lt q.property.1.1.1
    have hδ := ExplicitFiniteGeneratorTubes.radius_pos sign k
    have hs := C.small
    norm_num [normalRadius]
    linarith
  · exact q.property.1.2
def outsidePoint {n : ℕ} {sign : Fin n → Bool} {k : Fin n} (C : PieceParameters sign k)
    (q : closedOutside C) : FiniteKinkPorts.Outside n := (outsideExists C q).choose
def outsideFormula {n : ℕ} {sign : Fin n → Bool} {k : Fin n} (C : PieceParameters sign k)
    (q : closedOutside C) : FiniteKinkPlumbing.Space sign := FiniteKinkPlumbing.outsideInclusion sign (outsidePoint C q)
theorem continuous_outsideFormula {n : ℕ} {sign : Fin n → Bool} {k : Fin n} (C : PieceParameters sign k) :
    Continuous (outsideFormula C) := by
  apply (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).continuous.comp
  have he : IsEmbedding (fun o : FiniteKinkPorts.Outside n => ((o.1 : ℂ),(o.2 : ℂ))) :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  apply he.continuous_iff.mpr
  have heq : (fun q : closedOutside C => ((outsidePoint C q).1.val,(outsidePoint C q).2.val)) =
      (fun q : closedOutside C => parentCoord sign k q) := by
    funext q; exact (outsideExists C q).choose_spec
  change Continuous (fun q : closedOutside C => ((outsidePoint C q).1.val,(outsidePoint C q).2.val))
  rw [heq]
  exact (contDiff_parentCoord sign k).continuous.comp continuous_subtype_val

end Poincare4D.ParentCollarLead.PCE
