import H2FNativeWindowsR3

noncomputable section
set_option autoImplicit false
open Set Metric Filter TopologicalSpace Topology Function
open scoped Manifold ContDiff ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace Poincare4D.H2F
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts B2S
open CompactTriadInterface (Handle Foot zeroDisk)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private def localPositive {k : ℕ} (d : ℝ) (q : Handle k) :
    EuclideanSpace ℝ (Fin (5-k)) := d • q.2.val

private def localScale {k : ℕ} (d : ℝ) (q : Handle k) : ℝ :=
  Real.sqrt (d^2 + ‖localPositive d q‖^2)

private def localCellVector {k : ℕ} (hk : k ≤ 5) (d : ℝ) (q : Handle k) : MorseModel 5 :=
  recombine hk (localScale d q • q.1.val) (localPositive d q)

private theorem localCellVector_continuous {k : ℕ} (hk : k ≤ 5) (d : ℝ) :
    Continuous (localCellVector hk d) := by
  have hpos : Continuous (localPositive (k := k) d) :=
    (continuous_const (y := d)).smul (continuous_subtype_val.comp continuous_snd)
  have hscale : Continuous (localScale (k := k) d) :=
    (continuous_const.add (hpos.norm.pow 2)).sqrt
  have hneg : Continuous (fun q : Handle k => localScale d q • q.1.val) :=
    hscale.smul (continuous_subtype_val.comp continuous_fst)
  apply continuous_pi
  intro i
  by_cases hi : i.val < k
  · simp only [localCellVector,recombine,hi,dite_true]
    let j : Fin k := ⟨i.val,hi⟩
    change Continuous (fun q : Handle k => EuclideanSpace.equiv (Fin k) ℝ
      (localScale d q • q.1.val) j)
    exact (continuous_apply j).comp ((EuclideanSpace.equiv (Fin k) ℝ).continuous.comp hneg)
  · simp only [localCellVector,recombine,hi,dite_false]
    let j : Fin (5-k) := ⟨i.val-k,by have := i.isLt; omega⟩
    change Continuous (fun q : Handle k => EuclideanSpace.equiv (Fin (5-k)) ℝ
      (localPositive d q) j)
    exact (continuous_apply j).comp ((EuclideanSpace.equiv (Fin (5-k)) ℝ).continuous.comp hpos)

private theorem localCellVector_injective {k : ℕ} (hk : k ≤ 5) {d : ℝ} (hd : 0 < d) :
    Injective (localCellVector hk d) := by
  intro x y h
  have hp := congrArg (posPart hk) h
  simp only [localCellVector,posPart_recombine,localPositive] at hp
  have hpos : x.2 = y.2 := Subtype.ext (smul_right_injective _ hd.ne' hp)
  have hn := congrArg (negPart hk) h
  simp only [localCellVector,negPart_recombine] at hn
  have hscale : localScale d x = localScale d y := by simp [localScale,localPositive,hpos]
  rw [← hscale] at hn
  have hh : 0 < localScale d x := by
    unfold localScale
    positivity
  exact Prod.ext (Subtype.ext (smul_right_injective _ hh.ne' hn)) hpos

private theorem localCellVector_bound {k : ℕ} (hk : k ≤ 5) {d : ℝ} (hd : 0 < d)
    (q : Handle k) :
    morseNorm 5 (localCellVector hk d q) ≤ 2*d ∧
    ‖negPart hk (localCellVector hk d q)‖^2 ≤ d^2 + ‖localPositive d q‖^2 ∧
    ‖posPart hk (localCellVector hk d q)‖^2 ≤ d^2 := by
  have hx : ‖q.1.val‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.property
  have hy : ‖q.2.val‖ ≤ 1 := mem_closedBall_zero_iff.mp q.2.property
  have hpos : ‖localPositive d q‖ ≤ d := by
    rw [localPositive,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    exact mul_le_of_le_one_right hd.le hy
  have hpos2 : ‖localPositive d q‖^2 ≤ d^2 := by nlinarith [norm_nonneg (localPositive d q)]
  have hscale0 : 0 ≤ localScale d q := Real.sqrt_nonneg _
  have hscale2 : (localScale d q)^2 = d^2 + ‖localPositive d q‖^2 :=
    Real.sq_sqrt (by positivity)
  have hneg : ‖localScale d q • q.1.val‖ ≤ localScale d q := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hscale0]
    exact mul_le_of_le_one_right hscale0 hx
  have hneg2 : ‖localScale d q • q.1.val‖^2 ≤ d^2 + ‖localPositive d q‖^2 := by
    nlinarith [norm_nonneg (localScale d q • q.1.val)]
  have hm := morseNorm_sq_eq_negPart_add_posPart hk (localCellVector hk d q)
  simp only [localCellVector,negPart_recombine,posPart_recombine] at hm ⊢
  refine ⟨?_,hneg2,hpos2⟩
  have hnorm := norm_nonneg (WithLp.toLp 2 (localCellVector hk d q))
  change 0 ≤ morseNorm 5 (localCellVector hk d q) at hnorm
  nlinarith [mul_nonneg hd.le hnorm]

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P] {U : Opens P}
  {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}

/-- The closed native chart cell can be chosen with its entire foot in a
single lower level and the entire cell in the corresponding closed band. -/
theorem native_local_foot_level_R3 (p : Crit S) {V : Set (W U)} (hV : V ∈ 𝓝 p.val)
    {limit : ℝ} (hlimit : 0 < limit) :
    let c := S.chart p.val p.property.1 p.property.2
    ∃ d > 0, d < limit ∧ ∃ J : C(Handle c.k,W U),
      IsClosedEmbedding J ∧ range J ⊆ V ∧
      J (zeroDisk c.k,zeroDisk (5-c.k)) = p.val ∧
      (∀ q : Foot c.k, S.f (J q.val) = S.f p - d^2/2) ∧
      (∀ q, S.f (J q) ∈ Icc (S.f p - d^2/2) (S.f p + d^2/2)) := by
  dsimp only
  let c := S.chart p.val p.property.1 p.property.2
  have hR : 0 < c.R := by linarith [c.hr₀,c.hr₀R]
  have hz : (0 : MorseModel 5) ∈ c.χ.source :=
    c.hball (mem_ball_self (hR.trans c.hRR'))
  have hV' : c.χ ⁻¹' V ∈ 𝓝 0 :=
    (c.χ.continuousAt hz).preimage_mem_nhds (c.hχ0.symm ▸ hV)
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp hV'
  let d := min (min r c.R) limit / 4
  have hd : 0 < d := div_pos (lt_min (lt_min hr hR) hlimit) (by norm_num)
  have hsmall : d < limit := by
    dsimp [d]
    linarith [min_le_right (min r c.R) limit]
  have hsmall_r : 2*d < r := by
    have hle := (min_le_left (min r c.R) limit).trans (min_le_left r c.R)
    dsimp [d]
    linarith
  have hsmall_R : 2*d < c.R := by
    have hle := (min_le_left (min r c.R) limit).trans (min_le_right r c.R)
    dsimp [d]
    linarith
  let g := localCellVector c.hk d
  have hb (q : Handle c.k) := localCellVector_bound c.hk hd q
  have hRad (q : Handle c.k) : morseNorm 5 (g q) ≤ c.R := (hb q).1.trans hsmall_R.le
  have hg (q : Handle c.k) : g q ∈ c.χ.source := c.hsrc _ (hRad q)
  have hv (q : Handle c.k) : c.χ (g q) ∈ V := by
    apply hrV
    rw [mem_ball,dist_zero_right]
    exact (morseNorm_piNorm_le _).trans_lt ((hb q).1.trans_lt hsmall_r)
  have hJ : Continuous (c.χ ∘ g) :=
    c.χ.continuousOn.comp_continuous (localCellVector_continuous c.hk d) hg
  have iJ : Injective (c.χ ∘ g) := fun _ _ h =>
    localCellVector_injective c.hk hd (c.χ.injOn (hg _) (hg _) h)
  refine ⟨d,hd,hsmall,⟨_,hJ⟩,hJ.isClosedEmbedding iJ,?_,?_,?_,?_⟩
  · rintro _ ⟨q,rfl⟩
    exact hv q
  · change c.χ (g (zeroDisk c.k,zeroDisk (5-c.k))) = p.val
    have hzero : g (zeroDisk c.k,zeroDisk (5-c.k)) = 0 := by
      ext i
      simp [g,localCellVector,recombine,localPositive,zeroDisk]
    rw [hzero,c.hχ0]
  · intro q
    change S.f (c.χ (g q.val)) = S.f p - d^2/2
    rw [c.hnorm _ (hRad q.val),morseNormalForm_split]
    have hfoot : ‖q.val.1.val‖ = 1 := q.property
    simp only [g,localCellVector,negPart_recombine,posPart_recombine]
    rw [norm_smul,Real.norm_eq_abs,localScale,abs_of_nonneg (Real.sqrt_nonneg _),hfoot,mul_one]
    rw [Real.sq_sqrt (by positivity : 0 ≤ d^2 + ‖localPositive d q.val‖^2)]
    ring
  · intro q
    change S.f (c.χ (g q)) ∈ Icc _ _
    rw [c.hnorm _ (hRad q),morseNormalForm_split]
    have hN := (hb q).2.1
    have hP := (hb q).2.2
    have hh : ‖posPart c.hk (g q)‖ = ‖localPositive d q‖ := by
      change ‖posPart c.hk (localCellVector c.hk d q)‖ = _
      rw [localCellVector,posPart_recombine]
    change ‖negPart c.hk (g q)‖^2 ≤ d^2 + ‖localPositive d q‖^2 at hN
    change ‖posPart c.hk (g q)‖^2 ≤ d^2 at hP
    rw [← hh] at hN
    constructor <;> nlinarith [sq_nonneg ‖negPart c.hk (g q)‖]

private theorem native_product_critical_interior_R3 (T : MorseState productBoundaryR2) (p : Crit T) :
    nativeModel.IsInteriorPoint p.val := by
  change p.val ∈ nativeModel.interior (W productCapR2)
  rw [← ModelWithCorners.compl_boundary]
  intro hboundary
  change p.val ∈ ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary (W productCapR2) at hboundary
  rw [CappedBoundary.boundary_eq_ends productCapR2] at hboundary
  exact (T.critical_interior _ p.property.1 p.property.2).2
    (productBoundaryR2.faces_in (by simpa [productTriadR2] using hboundary))

private theorem product_chart_index_R3 (T : MorseState productBoundaryR2) (p : Crit T) :
    (T.chart p.val p.property.1 p.property.2).k = Index T p := by
  refine (T.chart p.val p.property.1 p.property.2).hkidx.symm.trans ?_
  exact DifferentialGeometry.Morse.sigNeg_chartHessianAt_transContinuousLinearEquiv
    nativeModel fiveCoordinates T.smooth (native_product_critical_interior_R3 T p) p.property.2

/-- NON-VACUOUS native cut data for the same ordered four-point state.
Each closed embedded cell has the correct native index, exact centre,
a foot at its lower cut, and a closed window isolating its critical value.
The global before/after pieces and gluing to the extending product collar
are additional requirements of B3. -/
theorem ordered_native_cells_with_feet_R3 :
    ∃ (T : MorseState productBoundaryR2) (p r q : Crit T),
      Index T p = 2 ∧ Index T q = 3 ∧ T.f p < T.f r ∧ T.f r < T.f q ∧
      Ordered T ∧
      ∀ x : Crit T, ∃ a b : ℝ, ∃ J : C(Handle (Index T x),W productCapR2),
        (0 < a ∧ a < T.f x ∧ T.f x < b ∧ b < 1) ∧
        (∀ z ∈ Crit T, T.f z ∈ Icc a b → z = x.val) ∧
        IsClosedEmbedding J ∧ range J ⊆ interior productTriadR2.carrier ∧
        J (zeroDisk (Index T x),zeroDisk (5-Index T x)) = x.val ∧
        (∀ v : Foot (Index T x), T.f (J v.val) = a) ∧
        ∀ v, T.f (J v) ∈ Icc a b := by
  obtain ⟨T,p,r,s,q,_,hp,_,_,hq,hpr,hrs,hsq,_,hOrd,hWin⟩ := ordered_native_windows_R3
  refine ⟨T,p,r,q,hp,hq,hpr,hrs.trans hsq,hOrd,?_⟩
  intro x
  obtain ⟨l,u,hl,only⟩ := hWin x
  let limit := min (1 : ℝ) (min (T.f x-l) (u-T.f x))
  have hlimit : 0 < limit := lt_min zero_lt_one
    (lt_min (sub_pos.mpr hl.2.1) (sub_pos.mpr hl.2.2.1))
  have hinside := isOpen_interior.mem_nhds (T.critical_interior _ x.property.1 x.property.2).1
  obtain ⟨d,hd,hsmall,J,hJ,hIn,hC,hFoot,hLevel⟩ := native_local_foot_level_R3 x hinside hlimit
  have hdx : d < T.f x - l := hsmall.trans_le
    ((min_le_right (1 : ℝ) _).trans (min_le_left _ _))
  have hxd : d < u - T.f x := hsmall.trans_le
    ((min_le_right (1 : ℝ) _).trans (min_le_right _ _))
  have hd1 : d < 1 := hsmall.trans_le (min_le_left _ _)
  have hd2 : d^2/2 < d := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd1.le)]
  let a := T.f x - d^2/2
  let b := T.f x + d^2/2
  have hla : l < a := by dsimp [a]; linarith
  have hbu : b < u := by dsimp [b]; linarith
  have hxa : a < T.f x := by dsimp [a]; nlinarith [sq_pos_of_pos hd]
  have hxb : T.f x < b := by dsimp [b]; nlinarith [sq_pos_of_pos hd]
  have hix := product_chart_index_R3 T x
  rw [← hix]
  refine ⟨a,b,J,⟨hl.1.trans hla,hxa,hxb,hbu.trans hl.2.2.2⟩,?_,hJ,hIn,hC,hFoot,hLevel⟩
  intro z hz hz'
  exact only z hz ⟨hla.le.trans hz'.1,hz'.2.trans hbu.le⟩

end Poincare4D.H2F
