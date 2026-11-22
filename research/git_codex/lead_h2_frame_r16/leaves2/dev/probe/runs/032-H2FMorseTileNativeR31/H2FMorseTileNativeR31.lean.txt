import H2FMorseTileFacesR31
import H2FB3AfterR3

noncomputable section
set_option autoImplicit false
open Set Metric Filter TopologicalSpace Topology Function
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace Poincare4D.H2F
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts B2S
open CompactTriadInterface (Handle Foot FreeFace zeroDisk)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private def handleInBall {k : ℕ} (q : Handle k) :
    {x : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (5-k)) // ‖x‖ ≤ 1} :=
  ⟨(q.1.val,q.2.val),by
    rw [Prod.norm_def,max_le_iff]
    exact ⟨mem_closedBall_zero_iff.mp q.1.property,mem_closedBall_zero_iff.mp q.2.property⟩⟩

def tileOfHandleR31 {k : ℕ} (q : Handle k) :=
  (quadraticTileHomeomorphR31 (handleInBall q)).val

private theorem tileOfHandleR31_continuous (k : ℕ) : Continuous (tileOfHandleR31 : Handle k → _) :=
  tileRadialHomeomorphR31.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))

private theorem tileOfHandleR31_injective (k : ℕ) : Injective (tileOfHandleR31 : Handle k → _) := by
  intro q q' h
  have he := tileRadialHomeomorphR31.injective h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

private theorem tileOfHandleR31_norm_le (k : ℕ) (q : Handle k) : ‖tileOfHandleR31 q‖ ≤ 2 := by
  have hr : tileRadiusR31 (tileOfHandleR31 q) ≤ 1 := by
    have ht := (quadraticTileHomeomorphR31 (handleInBall q)).property
    change tileGaugeR31 (tileOfHandleR31 q) ≤ 1 at ht
    rw [← tileRadius_sq_R31] at ht
    have hr := tileRadius_nonneg_R31 (tileOfHandleR31 q)
    by_contra h
    have h' : 1 < tileRadiusR31 (tileOfHandleR31 q) := not_le.mp h
    nlinarith [mul_pos (zero_lt_one.trans h') (sub_pos.mpr h')]
  exact (tileRadius_bounds_R31 (tileOfHandleR31 q)).1.trans (by linarith)

private def tileCoords {k : ℕ} (hk : k ≤ 5) (d : ℝ) (q : Handle k) : MorseModel 5 :=
  recombine hk (d • (tileOfHandleR31 q).1) ((Real.sqrt 2 * d) • (tileOfHandleR31 q).2)

private theorem tileCoords_continuous {k : ℕ} (hk : k ≤ 5) (d : ℝ) : Continuous (tileCoords hk d) := by
  have hneg : Continuous (fun q : Handle k => d • (tileOfHandleR31 q).1) :=
    (continuous_const (y := d)).smul (continuous_fst.comp (tileOfHandleR31_continuous k))
  have hpos : Continuous (fun q : Handle k => (Real.sqrt 2 * d) • (tileOfHandleR31 q).2) :=
    (continuous_const (y := Real.sqrt 2 * d)).smul (continuous_snd.comp (tileOfHandleR31_continuous k))
  apply continuous_pi
  intro i
  by_cases hi : i.val < k
  · simp only [tileCoords,recombine,hi,dite_true]
    let j : Fin k := ⟨i.val,hi⟩
    exact (continuous_apply j).comp ((EuclideanSpace.equiv (Fin k) ℝ).continuous.comp hneg)
  · simp only [tileCoords,recombine,hi,dite_false]
    let j : Fin (5-k) := ⟨i.val-k,by have := i.isLt; omega⟩
    exact (continuous_apply j).comp ((EuclideanSpace.equiv (Fin (5-k)) ℝ).continuous.comp hpos)

private theorem tileCoords_injective {k : ℕ} (hk : k ≤ 5) {d : ℝ} (hd : 0 < d) :
    Injective (tileCoords hk d) := by
  intro x y h
  have hn := congrArg (negPart hk) h
  have hp := congrArg (posPart hk) h
  simp only [tileCoords,negPart_recombine] at hn
  simp only [tileCoords,posPart_recombine] at hp
  exact tileOfHandleR31_injective k (Prod.ext (smul_right_injective _ hd.ne' hn)
    (smul_right_injective _ (mul_pos (Real.sqrt_pos.2 (by norm_num)) hd).ne' hp))

private theorem tileCoords_norm {k : ℕ} (hk : k ≤ 5) {d : ℝ} (hd : 0 < d) (q : Handle k) :
    morseNorm 5 (tileCoords hk d q) ≤ 4*d := by
  let y := tileOfHandleR31 q
  have hb := tileOfHandleR31_norm_le k q
  change ‖y‖ ≤ 2 at hb
  rw [Prod.norm_def,max_le_iff] at hb
  have hh := morseNorm_sq_eq_negPart_add_posPart hk (tileCoords hk d q)
  simp only [tileCoords,negPart_recombine,posPart_recombine,norm_smul] at hh
  change morseNorm 5 (tileCoords hk d q)^2 =
    (‖d‖*‖y.1‖)^2 + (‖Real.sqrt 2*d‖*‖y.2‖)^2 at hh
  rw [Real.norm_of_nonneg hd.le,Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt 2*d)] at hh
  have hsq : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hnorm := norm_nonneg (WithLp.toLp 2 (tileCoords hk d q))
  change 0 ≤ morseNorm 5 (tileCoords hk d q) at hnorm
  have h1 : 0 ≤ ‖y.1‖ := norm_nonneg _
  have h2 : 0 ≤ ‖y.2‖ := norm_nonneg _
  have h1' : (d*‖y.1‖)^2 ≤ (2*d)^2 := by
    have h' : d*‖y.1‖ ≤ 2*d := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hb.1)]
    exact sq_le_sq' (by linarith [mul_nonneg hd.le h1]) h'
  have h2' : (Real.sqrt 2*d*‖y.2‖)^2 ≤ (2*(Real.sqrt 2*d))^2 := by
    have h' : Real.sqrt 2*d*‖y.2‖ ≤ 2*(Real.sqrt 2*d) := by
      nlinarith [mul_nonneg (by positivity : 0 ≤ Real.sqrt 2*d) (sub_nonneg.mpr hb.2)]
    exact sq_le_sq' (by linarith [mul_nonneg (by positivity : 0 ≤ Real.sqrt 2*d) h2]) h'
  have hsum : morseNorm 5 (tileCoords hk d q)^2 ≤ (4*d)^2 := by
    have her : (2*(Real.sqrt 2*d))^2 = 8*d^2 := by
      rw [show (2*(Real.sqrt 2*d))^2 = 4*(Real.sqrt 2)^2*d^2 by ring,hsq]
      ring
    rw [her] at h2'
    nlinarith [sq_nonneg d]
  by_contra nh
  have hgt := not_le.mp nh
  have hlt := sq_lt_sq' (by linarith : -morseNorm 5 (tileCoords hk d q) < 4*d) hgt
  linarith

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
  {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}

/-- An actual small chart tile at a native critical point. Its free face is
exactly at the upper cut. The foot is the lower cut together with the
invariant-product seam. The closed cell can be placed inside any given
neighbourhood of the critical point. -/
theorem native_quadratic_tile_R31 (p : Crit S) {V : Set (W U)} (hV : V ∈ 𝓝 p.val)
    {limit : ℝ} (hlimit : 0 < limit) :
    let c := S.chart p.val p.property.1 p.property.2
    ∃ d > 0, d < limit ∧ ∃ J : C(Handle c.k,W U),
      IsClosedEmbedding J ∧ range J ⊆ V ∧ J (zeroDisk c.k,zeroDisk (5-c.k)) = p.val ∧
      (∀ q, S.f (J q) ∈ Icc (S.f p - d^2/2) (S.f p + d^2/2)) ∧
      (∀ q, q ∈ FreeFace c.k ↔ S.f (J q) = S.f p + d^2/2) ∧
      (∀ q, ‖negPart c.hk (c.χ.symm (J q))‖ * ‖posPart c.hk (c.χ.symm (J q))‖ ≤ Real.sqrt 2*d^2) ∧
      ∀ q, q ∈ Foot c.k ↔ S.f (J q) = S.f p - d^2/2 ∨
        ‖negPart c.hk (c.χ.symm (J q))‖ * ‖posPart c.hk (c.χ.symm (J q))‖ = Real.sqrt 2*d^2 := by
  dsimp only
  let c := S.chart p.val p.property.1 p.property.2
  have hR : 0 < c.R := by linarith [c.hr₀,c.hr₀R]
  have hz : (0 : MorseModel 5) ∈ c.χ.source :=
    c.hball (mem_ball_self (hR.trans c.hRR'))
  have hV' : c.χ ⁻¹' V ∈ 𝓝 0 :=
    (c.χ.continuousAt hz).preimage_mem_nhds (c.hχ0.symm ▸ hV)
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp hV'
  let d := min (min r c.R) limit / 8
  have hd : 0 < d := div_pos (lt_min (lt_min hr hR) hlimit) (by norm_num)
  have hsmall : d < limit := by dsimp [d]; linarith [min_le_right (min r c.R) limit]
  have hsmall_r : 4*d < r := by
    dsimp [d]
    linarith [(min_le_left (min r c.R) limit).trans (min_le_left r c.R)]
  have hsmall_R : 4*d < c.R := by
    dsimp [d]
    linarith [(min_le_left (min r c.R) limit).trans (min_le_right r c.R)]
  let g := tileCoords c.hk d
  have hRad (q : Handle c.k) : morseNorm 5 (g q) ≤ c.R :=
    (tileCoords_norm c.hk hd q).trans hsmall_R.le
  have hg (q : Handle c.k) : g q ∈ c.χ.source := c.hsrc _ (hRad q)
  have hv (q : Handle c.k) : c.χ (g q) ∈ V := by
    apply hrV
    rw [mem_ball,dist_zero_right]
    exact (morseNorm_piNorm_le _).trans_lt ((tileCoords_norm c.hk hd q).trans_lt hsmall_r)
  have hJ : Continuous (c.χ ∘ g) := c.χ.continuousOn.comp_continuous (tileCoords_continuous c.hk d) hg
  have iJ : Injective (c.χ ∘ g) := fun _ _ h => tileCoords_injective c.hk hd (c.χ.injOn (hg _) (hg _) h)
  let J : C(Handle c.k,W U) := ⟨_,hJ⟩
  have height (q : Handle c.k) : S.f (J q) = S.f p + d^2/2 * tileHeightR31 (tileOfHandleR31 q) := by
    change S.f (c.χ (g q)) = _
    rw [c.hnorm _ (hRad q),morseNormalForm_split]
    simp only [g,tileCoords,negPart_recombine,posPart_recombine,norm_smul]
    rw [Real.norm_of_nonneg hd.le,Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt 2*d)]
    unfold tileHeightR31
    have hh : (Real.sqrt 2*d*‖(tileOfHandleR31 q).2‖)^2 = 2*d^2*‖(tileOfHandleR31 q).2‖^2 := by
      rw [show (Real.sqrt 2*d*‖(tileOfHandleR31 q).2‖)^2 = (Real.sqrt 2)^2*d^2*‖(tileOfHandleR31 q).2‖^2 by ring,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hh]
    ring
  have product (q : Handle c.k) : ‖negPart c.hk (c.χ.symm (J q))‖ *
      ‖posPart c.hk (c.χ.symm (J q))‖ = Real.sqrt 2*d^2*tileProductR31 (tileOfHandleR31 q) := by
    change ‖negPart c.hk (c.χ.symm (c.χ (g q)))‖ * ‖posPart c.hk (c.χ.symm (c.χ (g q)))‖ = _
    rw [c.χ.left_inv (hg q)]
    simp only [g,tileCoords,negPart_recombine,posPart_recombine,norm_smul]
    rw [Real.norm_of_nonneg hd.le,Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt 2*d)]
    unfold tileProductR31
    ring
  refine ⟨d,hd,hsmall,J,hJ.isClosedEmbedding iJ,?_,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨q,rfl⟩
    exact hv q
  · change c.χ (g (zeroDisk c.k,zeroDisk (5-c.k))) = p.val
    have hzero : g (zeroDisk c.k,zeroDisk (5-c.k)) = 0 := by
      ext i
      simp [g,tileCoords,tileOfHandleR31,quadraticTileHomeomorphR31,handleInBall,recombine,
        zeroDisk,tileRadial_apply_R31]
    rw [hzero,c.hχ0]
  · intro q
    rw [height]
    have hb := (quadraticTileHomeomorphR31 (handleInBall q)).property
    have hab : |tileHeightR31 (tileOfHandleR31 q)| ≤ 1 := (le_max_left _ _).trans hb
    obtain ⟨hlo,hhi⟩ := abs_le.mp hab
    constructor <;> nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hlo),
      mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hhi)]
  · intro q
    rw [height]
    change ‖q.2.val‖ = 1 ↔ _
    refine (show ‖q.2.val‖ = 1 ↔ tileHeightR31 (tileOfHandleR31 q) = 1 from
      quadraticTile_free_iff_R31 (handleInBall q)).trans ?_
    constructor
    · intro h
      rw [h,mul_one]
    · intro h
      have he : d^2/2 * tileHeightR31 (tileOfHandleR31 q) = d^2/2 * 1 := by linarith
      exact mul_left_cancel₀ (by positivity) he
  · intro q
    rw [product]
    have hb := (quadraticTileHomeomorphR31 (handleInBall q)).property
    have hb' : tileProductR31 (tileOfHandleR31 q) ≤ 1 := (le_max_right _ _).trans hb
    exact mul_le_of_le_one_right (by positivity) hb'
  · intro q
    rw [height,product]
    change ‖q.1.val‖ = 1 ↔ _
    refine (show ‖q.1.val‖ = 1 ↔ tileHeightR31 (tileOfHandleR31 q) = -1 ∨
      tileProductR31 (tileOfHandleR31 q) = 1 from quadraticTile_foot_iff_R31 (handleInBall q)).trans ?_
    apply or_congr
    · constructor
      · intro h
        rw [h]
        ring
      · intro h
        have he : d^2/2 * tileHeightR31 (tileOfHandleR31 q) = d^2/2 * (-1) := by linarith
        exact mul_left_cancel₀ (by positivity) he
    · constructor
      · intro h
        rw [h,mul_one]
      · intro h
        have he : Real.sqrt 2*d^2*tileProductR31 (tileOfHandleR31 q) = Real.sqrt 2*d^2*1 := by
          simpa only [mul_one] using h
        exact mul_left_cancel₀ (by positivity) he

end Poincare4D.H2F
