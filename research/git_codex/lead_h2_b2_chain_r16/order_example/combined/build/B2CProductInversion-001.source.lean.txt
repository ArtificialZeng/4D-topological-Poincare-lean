import B2CFirstBirthSupport
import B2CProductSeedR2
import B2COrderObstruction

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private abbrev PW := W productCapR2

private local instance : IsManifold fiveModel ∞ PW := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ PW
  infer_instance

private theorem product_isInterior (x : PW) (h : productHeightR2 x ∈ Ioo (0 : ℝ) 1) :
    nativeModel.IsInteriorPoint x := by
  apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
  change x ∉ nativeModel.boundary PW
  rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) productCapR2]
  rintro (⟨p,rfl⟩ | ⟨p,rfl⟩)
  · exact (lt_irrefl 0) h.1
  · exact (lt_irrefl 1) h.2

private theorem product_off_collar (x : PW) (h : productHeightR2 x ∈ Ioo (1/8 : ℝ) (7/8)) :
    x ∈ interior productTriadR2.carrier \ closure productBoundaryR2.N := by
  have hc : closure productBoundaryR2.N ⊆ productHeightR2 ⁻¹' (Iic (1/8) ∪ Ici (7/8)) := by
    apply closure_minimal _ ((isClosed_Iic.union isClosed_Ici).preimage productBoundaryR2.smooth.continuous)
    intro z hz
    change productHeightR2 z ∈ Iio (1/8 : ℝ) ∪ Ioi (7/8) at hz
    change productHeightR2 z ∈ Iic (1/8 : ℝ) ∪ Ici (7/8)
    rcases hz with h | h
    · change productHeightR2 z < 1/8 at h
      exact Or.inl (mem_Iic.mpr h.le)
    · change 7/8 < productHeightR2 z at h
      exact Or.inr (mem_Ici.mpr h.le)
  refine ⟨by change x ∈ interior (univ : Set PW); simp, fun hx => ?_⟩
  rcases hc hx with h' | h'
  · exact (not_le_of_gt h.1) h'
  · exact (not_le_of_gt h.2) h'

private theorem product_seed_regular (x : PW) :
    ¬ IsCriticalPointAt nativeModel productSeedR2.f x := by
  intro h
  have hx : x ∈ Crit productSeedR2 := ⟨mem_univ _, h⟩
  rw [productCrit_emptyR2] at hx
  simp at hx

private theorem born_height_mem_band {D : BoundaryData productTriadR2} {S : MorseState D}
    {e : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 PW ∞} {a t b : ℝ}
    (B : NativeBirthHeight S e a t b) {x : PW} (hx : x ∈ e '' B.localBirth.K) :
    S.f x ∈ Ioo a b ∧ B.f x ∈ Ioo a b := by
  obtain ⟨y,hy,rfl⟩ := image_mono B.localBirth.inside hx
  exact ⟨B.old_band y hy, B.new_band y hy⟩

/-- The two independent birth regions in the actual product height. -/
def productBirthBandsR2 : Set PW :=
  productHeightR2 ⁻¹' (Ioo (1/4) (3/8) ∪ Ioo (5/8) (3/4))

structure B2CProductBirthBands where
  state : MorseState productBoundaryR2
  lateTwo : PW
  earlyThree : PW
  late_crit : lateTwo ∈ Crit state
  early_crit : earlyThree ∈ Crit state
  late_index : Index state lateTwo = 2
  early_index : Index state earlyThree = 3
  late_position : productHeightR2 lateTwo ∈ Ioo (5/8) (3/4)
  early_position : productHeightR2 earlyThree ∈ Ioo (1/4) (3/8)
  late_height : state.f lateTwo ∈ Ioo (5/8) (3/4)
  early_height : state.f earlyThree ∈ Ioo (1/4) (3/8)
  crit_in : Crit state ⊆ productBirthBandsR2
  saddle : ∀ x ∈ Crit state, Index state x = 2 ∨ Index state x = 3
  height_off : EqOn state.f productHeightR2 productBirthBandsR2ᶜ

/-- Two actual disjoint births on the compact product make a later index 2
critical point and an earlier index 3 critical point. -/
theorem exists_product_birth_bandsR2 : Nonempty B2CProductBirthBands := by
  let resident : Sphere4 := Classical.choice inferInstance
  let x := productLiftR2 (resident, ⟨1/3, by constructor <;> norm_num⟩)
  let y := productLiftR2 (resident, ⟨2/3, by constructor <;> norm_num⟩)
  have hx : productSeedR2.f x = 1/3 := rfl
  have hy : productSeedR2.f y = 2/3 := rfl
  obtain ⟨e, _, ⟨B⟩⟩ := exists_native_birth_at_regular_point productSeedR2 x
    (product_isInterior x (by change (1/3 : ℝ) ∈ Ioo 0 1; constructor <;> norm_num))
    (product_off_collar x (by change (1/3 : ℝ) ∈ Ioo (1/8) (7/8); constructor <;> norm_num))
    (product_seed_regular x)
    (a := 1/4) (b := 3/8) (by norm_num)
    (by rw [hx]; constructor <;> norm_num) (by norm_num)
  obtain ⟨T, hTf, _, hTroom⟩ := exists_first_birth_with_chart_support B productCrit_emptyR2
  let q := e (axis (-B.localBirth.r))
  have hTcrit : Crit T = Crit productSeedR2 ∪ {e (axis B.localBirth.r), q} := by
    change {z | z ∈ productTriadR2.carrier ∧ IsCriticalPointAt nativeModel T.f z} = _
    rw [hTf]
    exact B.critical_exact
  have hqT : q ∈ Crit T := hTcrit.symm ▸ Or.inr (by simp)
  have hq3 : Index T q = 3 := by
    change morseIndex nativeModel T.f q = 3
    rw [hTf]
    exact B.high_index
  have hqband : T.f q ∈ Ioo (1/4 : ℝ) (3/8) := hTf.symm ▸
    (born_height_mem_band B B.high_in_support).2
  have hyroom : y ∉ e '' ball (0 : E5) B.δ := by
    rintro ⟨v,hv,he⟩
    have h := B.old_band v hv
    rw [he, hy] at h
    exact (by norm_num : ¬ ((2/3 : ℝ) < 3/8)) h.2
  have hyoff : y ∉ e '' B.localBirth.K :=
    fun h => hyroom (image_mono B.localBirth.inside h)
  have hyGerm := (B.germ_off y hyoff)
  have hyT : T.f y = 2/3 := by rw [hTf, hyGerm.eq_of_nhds, hy]
  have hyReg : ¬ IsCriticalPointAt nativeModel T.f y := by
    rw [hTf]
    unfold IsCriticalPointAt
    rw [hyGerm.mfderiv_eq]
    exact product_seed_regular y
  obtain ⟨e', _, B', _, S', hSf, _, _⟩ := exists_native_birth_state_at_clear_point T y
    (product_isInterior y (by change (2/3 : ℝ) ∈ Ioo 0 1; constructor <;> norm_num))
    (product_off_collar y (by change (2/3 : ℝ) ∈ Ioo (1/8) (7/8); constructor <;> norm_num))
    hyReg (fun h => hyroom (hTroom h))
    (a := 5/8) (b := 3/4) (by norm_num)
    (by rw [hyT]; constructor <;> norm_num) (by norm_num)
  let p := e' (axis B'.localBirth.r)
  have hScrit : Crit S' = Crit T ∪ {p, e' (axis (-B'.localBirth.r))} := by
    change {z | z ∈ productTriadR2.carrier ∧ IsCriticalPointAt nativeModel S'.f z} = _
    rw [hSf]
    exact B'.critical_exact
  have hpS : p ∈ Crit S' := hScrit.symm ▸ Or.inr (by simp)
  have hqS : q ∈ Crit S' := hScrit.symm ▸ Or.inl hqT
  have hp2 : Index S' p = 2 := by
    change morseIndex nativeModel S'.f p = 2
    rw [hSf]
    exact B'.low_index
  have hq3' : Index S' q = 3 := by
    change morseIndex nativeModel S'.f q = 3
    rw [hSf, B'.old_index q hqT]
    exact hq3
  have hqoff : q ∉ e' '' B'.localBirth.K := fun h =>
    (by norm_num : ¬ ((5/8 : ℝ) < 3/8)) ((born_height_mem_band B' h).1.1.trans hqband.2)
  have hqeq : S'.f q = T.f q := by
    rw [hSf]
    exact (B'.germ_off q hqoff).eq_of_nhds
  have hT_placement {z : PW} (hz : z ∈ Crit T) : productHeightR2 z ∈ Ioo (1/4) (3/8) := by
    have hm : z ∈ ({e (axis B.localBirth.r), q} : Set PW) := by
      simpa only [hTcrit, productCrit_emptyR2, empty_union] using hz
    rcases hm with h | h
    · change z = e (axis B.localBirth.r) at h
      subst z
      exact (born_height_mem_band B B.low_in_support).1
    · change z = q at h
      subst z
      exact (born_height_mem_band B B.high_in_support).1
  have hT_ind {z : PW} (hz : z ∈ Crit T) : Index T z = 2 ∨ Index T z = 3 := by
    have hm : z ∈ ({e (axis B.localBirth.r), q} : Set PW) := by
      simpa only [hTcrit, productCrit_emptyR2, empty_union] using hz
    rcases hm with h | h
    · change z = e (axis B.localBirth.r) at h
      subst z
      left
      change morseIndex nativeModel T.f _ = 2
      rw [hTf]
      exact B.low_index
    · change z = q at h
      exact Or.inr (h ▸ hq3)
  have hOffFirst {z : PW} (h : z ∉ e '' B.localBirth.K) : T.f z = productHeightR2 z := by
    rw [hTf]
    exact (B.germ_off z h).eq_of_nhds
  have hSecondPlace {z : PW} (h : z ∈ e' '' B'.localBirth.K) :
      productHeightR2 z ∈ Ioo (5/8) (3/4) := by
    have hm := (born_height_mem_band B' h).1
    have hof : z ∉ e '' B.localBirth.K := fun h' =>
      (by norm_num : ¬ ((5/8 : ℝ) < 3/8))
        (hm.1.trans (hTf.symm ▸ (born_height_mem_band B h').2.2))
    rwa [hOffFirst hof] at hm
  refine ⟨{
    state := S'
    lateTwo := p
    earlyThree := q
    late_crit := hpS
    early_crit := hqS
    late_index := hp2
    early_index := hq3'
    late_position := hSecondPlace B'.low_in_support
    early_position := hT_placement hqT
    late_height := hSf.symm ▸ (born_height_mem_band B' B'.low_in_support).2
    early_height := hqeq.symm ▸ hqband
    crit_in := ?_
    saddle := ?_
    height_off := ?_
  }⟩
  · intro z hz
    rcases hScrit ▸ hz with hz | hz
    · exact Or.inl (hT_placement hz)
    rcases hz with hz | hz
    · change z = p at hz
      subst z
      exact Or.inr (hSecondPlace B'.low_in_support)
    · change z = e' (axis (-B'.localBirth.r)) at hz
      subst z
      exact Or.inr (hSecondPlace B'.high_in_support)
  · intro z hz
    rcases hScrit ▸ hz with hz | hz
    · change morseIndex nativeModel S'.f z = 2 ∨ morseIndex nativeModel S'.f z = 3
      rw [hSf, B'.old_index z hz]
      exact hT_ind hz
    rcases hz with hz | hz
    · change z = p at hz
      exact Or.inl (hz ▸ hp2)
    · change z = e' (axis (-B'.localBirth.r)) at hz
      subst z
      right
      change morseIndex nativeModel S'.f _ = 3
      rw [hSf]
      exact B'.high_index
  · intro z hz
    have hfirst : z ∉ e '' B.localBirth.K := fun h =>
      hz (Or.inl (born_height_mem_band B h).1)
    have hsecond : z ∉ e' '' B'.localBirth.K := fun h => hz (Or.inr (hSecondPlace h))
    rw [hSf, (B'.germ_off z hsecond).eq_of_nhds, hOffFirst hfirst]

/-- The complement of the finite critical set approaches each critical
point from the carrier interior, in its genuine Morse chart. -/
private theorem critical_closure_regular (S : MorseState productBoundaryR2)
    {p : PW} (hp : p ∈ Crit S) : p ∈ closure (interior productTriadR2.carrier \ Crit S) := by
  refine _root_.mem_closure_iff.mpr ?_
  intro O hO hpO
  let V := O ∩ interior productTriadR2.carrier ∩ (Crit S \ {p})ᶜ
  have hV : IsOpen V := (hO.inter isOpen_interior).inter
    (S.critical.subset sdiff_subset).isClosed.isOpen_compl
  have hpV : p ∈ V := ⟨⟨hpO, (S.critical_interior p hp.1 hp.2).1⟩, fun h => h.2 (by simp)⟩
  let d := S.chart p hp.1 hp.2
  let v : E5 := fun _ => 1
  have hline : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
  have hzero : morseNorm 5 ((0 : ℝ) • v) < d.R := by
    simpa only [zero_smul, morseNorm_zero] using d.R_pos
  have hz := d.hsrc _ hzero.le
  have hχ := (d.χ.continuousAt hz).comp_of_eq hline.continuousAt rfl
  have hval : d.χ ((0 : ℝ) • v) ∈ V := by simpa only [zero_smul, d.hχ0] using hpV
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), morseNorm 5 (t • v) < d.R :=
    (continuous_morseNorm.comp hline).continuousAt.preimage_mem_nhds (Iio_mem_nhds hzero)
  have hv : ∀ᶠ t in 𝓝 (0 : ℝ), d.χ (t • v) ∈ V := hχ.preimage_mem_nhds (hV.mem_nhds hval)
  have hpositive : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hm, hVt⟩ := (hpositive.and ((hn.and hv).filter_mono nhdsWithin_le_nhds)).exists
  have hne : d.χ (t • v) ≠ p := by
    intro he
    have hh := d.χ.injOn (d.hsrc _ hm.le) (d.hball d.zero_mem_ball) (he.trans d.hχ0.symm)
    have hh0 := congrFun hh (0 : Fin 5)
    simp [v] at hh0
    linarith
  exact ⟨d.χ (t • v), hVt.1.1, hVt.1.2, fun hc => hVt.2 ⟨hc, hne⟩⟩

/-- The unchanged universal ordering leaf fails even on the same
nondegenerate compact cylinder as the R2 sanity example. -/
theorem exists_not_b2s2_R2 : ∃ D : BoundaryData productTriadR2, ¬ B2S2 D := by
  obtain ⟨B⟩ := exists_product_birth_bandsR2
  exact exists_not_b2s2_of_inversion B.state B.late_crit B.early_crit
    (critical_closure_regular B.state B.late_crit) (critical_closure_regular B.state B.early_crit)
    (by rw [B.late_index,B.early_index]; decide) (by linarith [B.early_height.2,B.late_height.1])

end Poincare4D.B2S
