import I3WSharpMove1
import I5XCollarInteriorPush

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3W

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3U I3V I5X

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Pushing a closed-side null-homotopy strictly off the frontier and into `interiorStratum U` -/

private def pushBuf (s : ℝ) : ℝ := min |s| (1 / 2 : ℝ)

private theorem pushBuf_le (s : ℝ) : pushBuf s ≤ 1 / 2 := min_le_right _ _

private theorem pushBuf_nonneg (s : ℝ) : 0 ≤ pushBuf s := le_min (abs_nonneg _) (by norm_num)

private def pushHeight' (s : ℝ) (t : unitInterval) : unitInterval :=
  ⟨max (pushBuf s) (min (1 - pushBuf s) (t : ℝ)),
    ⟨(pushBuf_nonneg s).trans (le_max_left _ _),
      max_le (by linarith [pushBuf_le s]) ((min_le_right _ _).trans t.property.2)⟩⟩

private def pushIn' (z : ℝ × W U) : W U :=
  ⟨(z.2.val.1, pushHeight' z.1 z.2.val.2), z.2.property.imp_left fun ht =>
    Subtype.mk_lt_mk.mpr (max_lt (by linarith [pushBuf_le z.1])
      ((min_le_right _ _).trans_lt (show (z.2.val.2 : ℝ) < 1 from ht)))⟩

private theorem interior_iff_ht (w : W U) :
    w ∈ interiorStratum U ↔ 0 < (w.val.2 : ℝ) ∧ (w.val.2 : ℝ) < 1 := by
  constructor
  · intro hw
    refine ⟨lt_of_le_of_ne w.val.2.property.1 fun he =>
        hw (Or.inl ⟨w.val.1, Subtype.ext (Prod.ext rfl (Subtype.ext he.symm).symm)⟩),
      lt_of_le_of_ne w.val.2.property.2 fun he => ?_⟩
    have ht : w.val.2 = 1 := Subtype.ext he
    exact hw (Or.inr ⟨⟨w.val.1, w.property.resolve_left fun h => lt_irrefl _ (ht ▸ h)⟩,
      Subtype.ext (Prod.ext rfl ht.symm)⟩)
  · rintro ⟨hl, hh⟩ (⟨_, rfl⟩ | ⟨_, rfl⟩)
    · exact lt_irrefl 0 hl
    · exact lt_irrefl 1 hh

private theorem continuous_pushIn' : Continuous (pushIn' : ℝ × W U → W U) := by
  unfold pushIn' pushHeight' pushBuf; fun_prop

private theorem pushIn'_fixed (s : ℝ) (w : W U)
    (hl : pushBuf s ≤ (w.val.2 : ℝ)) (hh : (w.val.2 : ℝ) ≤ 1 - pushBuf s) :
    pushIn' (s, w) = w := by
  apply Subtype.ext; apply Prod.ext
  · rfl
  · apply Subtype.ext
    change max (pushBuf s) (min (1 - pushBuf s) (w.val.2 : ℝ)) = w.val.2
    rw [min_eq_right hh, max_eq_right hl]

private theorem pushIn'_zero (w : W U) : pushIn' (0, w) = w :=
  pushIn'_fixed 0 w (by simpa [pushBuf] using w.val.2.property.1) (by simpa [pushBuf] using w.val.2.property.2)

private theorem pushIn'_interior {s : ℝ} (hs : 0 < s) (w : W U) :
    pushIn' (s, w) ∈ interiorStratum U := by
  have hb : 0 < pushBuf s := lt_min (abs_pos.mpr hs.ne') (by norm_num)
  have hbl : pushBuf s ≤ 1 / 2 := pushBuf_le s
  refine (interior_iff_ht _).mpr ⟨hb.trans_le (le_max_left _ _), ?_⟩
  change max (pushBuf s) (min (1 - pushBuf s) (w.val.2 : ℝ)) < 1
  exact max_lt (by linarith) ((min_le_left _ _).trans_lt (by linarith))

/-- Push a free null-homotopy of a sphere in an open set `V` into `V ∩ interiorStratum U`,
fixing the boundary sphere (which already lies in `interiorStratum U`) pointwise. -/
theorem push_sphere_nullhomotopy_to_interior {V : Set (W U)} (hV : IsOpen V)
    {f : C(CollarSphere, W U)} (hfI : ∀ q, f q ∈ interiorStratum U)
    {p₀ : W U} (H : C(unitInterval × CollarSphere, W U))
    (hH0 : ∀ q, H (0, q) = f q) (hH1 : ∀ q, H (1, q) = p₀) (hHV : ∀ p, H p ∈ V) :
    ∃ (p₁ : W U) (H' : C(unitInterval × CollarSphere, W U)),
      (∀ q, H' (0, q) = f q) ∧ (∀ q, H' (1, q) = p₁) ∧
      (∀ p, H' p ∈ V ∩ interiorStratum U) := by
  let O₁ : Set (ℝ × (unitInterval × CollarSphere)) := {z | pushIn' (z.1, H z.2) ∈ V}
  have hO₁ : IsOpen O₁ := hV.preimage (continuous_pushIn'.comp (continuous_fst.prodMk (H.continuous.comp continuous_snd)))
  have h0₁ : ({0} : Set ℝ) ×ˢ (univ : Set (unitInterval × CollarSphere)) ⊆ O₁ := by
    rintro ⟨s, z⟩ ⟨hs, _⟩; have hs0 : s = 0 := mem_singleton_iff.mp hs; subst hs0
    change pushIn' (0, H z) ∈ V; rw [pushIn'_zero]; exact hHV z
  obtain ⟨D₁, E₁, hD₁, _, h0D₁, hE₁, hDE₁⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ hO₁ h0₁
  let O₂ : Set (ℝ × CollarSphere) :=
    {z | pushBuf z.1 < ((f z.2).val.2 : ℝ) ∧ ((f z.2).val.2 : ℝ) < 1 - pushBuf z.1}
  have hc₁ : Continuous (fun z : ℝ × CollarSphere => pushBuf z.1) := (continuous_abs.min continuous_const).comp continuous_fst
  have hc₂ : Continuous (fun z : ℝ × CollarSphere => ((f z.2).val.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp (f.continuous.comp continuous_snd)))
  have hO₂ : IsOpen O₂ := (isOpen_lt hc₁ hc₂).inter (isOpen_lt hc₂ (continuous_const.sub hc₁))
  have h0₂ : ({0} : Set ℝ) ×ˢ (univ : Set CollarSphere) ⊆ O₂ := by
    rintro ⟨s, q⟩ ⟨hs, _⟩; have hs0 : s = 0 := mem_singleton_iff.mp hs; subst hs0
    have h0 : pushBuf 0 = 0 := by simp [pushBuf]
    have hi := (interior_iff_ht (f q)).mp (hfI q)
    exact ⟨by change pushBuf 0 < _; rw [h0]; exact hi.1, by change _ < 1 - pushBuf 0; rw [h0, sub_zero]; exact hi.2⟩
  obtain ⟨D₂, E₂, hD₂, _, h0D₂, hE₂, hDE₂⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ hO₂ h0₂
  obtain ⟨ε, hε, hsmall⟩ := Metric.isOpen_iff.mp (hD₁.inter hD₂) 0 ⟨h0D₁ rfl, h0D₂ rfl⟩
  let s : ℝ := ε / 2
  have hs : 0 < s := half_pos hε
  have hsD : s ∈ D₁ ∩ D₂ := hsmall (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs]; dsimp [s]; linarith)
  let H' : C(unitInterval × CollarSphere, W U) :=
    ⟨fun z => pushIn' (s, H z), continuous_pushIn'.comp (continuous_const.prodMk H.continuous)⟩
  refine ⟨pushIn' (s, p₀), H', ?_, ?_, ?_⟩
  · intro q; change pushIn' (s, H (0, q)) = f q; rw [hH0]
    have hq := hDE₂ (show (s, q) ∈ D₂ ×ˢ E₂ from ⟨hsD.2, hE₂ (mem_univ q)⟩)
    exact pushIn'_fixed s (f q) hq.1.le hq.2.le
  · intro q; change pushIn' (s, H (1, q)) = pushIn' (s, p₀); rw [hH1]
  · intro z; exact ⟨hDE₁ (show (s, z) ∈ D₁ ×ˢ E₁ from ⟨hsD.1, hE₁ (mem_univ z)⟩), pushIn'_interior hs _⟩

/-- Push a free null-homotopy on the closed side (`Y` if `pos = true`, `(interior Y)ᶜ` if `pos = false`)
strictly into the open side (`interior Y` if `pos = true`, `Yᶜ` if `pos = false`) intersected with
`B ∩ interiorStratum U`, fixing the boundary sphere `f` (already in the open side and `interiorStratum U`). -/
theorem collar_push_nullhomotopy {B Y : Set (W U)} (NY : NeatFrontier U Y) (hB : IsOpen B)
    (pos : Bool) {f : C(CollarSphere, W U)}
    (hfSide : ∀ q, if pos then f q ∈ interior Y else f q ∈ Yᶜ)
    (hfInt : ∀ q, f q ∈ interiorStratum U)
    {p₀ : W U} (H : C(unitInterval × CollarSphere, W U))
    (hH0 : ∀ q, H (0, q) = f q) (hH1 : ∀ q, H (1, q) = p₀)
    (hHSide : ∀ p, (if pos then H p ∈ Y else H p ∈ (interior Y)ᶜ) ∧ H p ∈ B) :
    ∃ (p₁ : W U) (H' : C(unitInterval × CollarSphere, W U)),
      (∀ q, H' (0, q) = f q) ∧ (∀ q, H' (1, q) = p₁) ∧
      (∀ p, (if pos then H' p ∈ interior Y else H' p ∈ Yᶜ) ∧ H' p ∈ B ∩ interiorStratum U) := by
  let S_op : Set (W U) := if pos then interior Y else Yᶜ
  have hSopen : IsOpen S_op := by cases pos <;> [exact (neat_isClosed NY).isOpen_compl; exact isOpen_interior]
  let K_img : Set (W U) := range H
  have hKComp : IsCompact K_img := isCompact_range H.continuous
  let K_fr : Set (W U) := K_img ∩ frontier Y
  have hKfrComp : IsCompact K_fr := hKComp.inter_right isClosed_frontier
  obtain ⟨R_c, hRcOpen, hKfrRc, ε, hε, ⟨C⟩⟩ :=
    hcCompactLevelCollarsTarget_holds Y NY K_fr hKfrComp (inter_subset_right.trans NY.frontier_subset)
  let K_away : Set (W U) := (K_img \ R_c) ∪ range f
  have hKawayComp : IsCompact K_away := (hKComp.diff hRcOpen).union (isCompact_range f.continuous)
  have hPosAway : ∀ w ∈ K_away, 0 < |NY.ρ w - NY.c| := by
    rintro w (⟨_, hwNotR⟩ | ⟨q, rfl⟩)
    · exact abs_pos.mpr (sub_ne_zero.mpr fun heq => hwNotR (hKfrRc ⟨‹_›, by rwa [neat_frontier_eq NY]⟩))
    · have hq := hfSide q
      cases hpos : pos
      · simp only [hpos, Bool.false_eq_true, ↓reduceIte, mem_compl_iff] at hq
        exact abs_pos.mpr (sub_ne_zero.mpr fun heq => hq ((Set.ext_iff.mp NY.eq _).mpr heq.ge))
      · simp only [hpos, ↓reduceIte] at hq
        have hgt : NY.c < NY.ρ (f q) := (neat_interior_eq NY).subset hq
        exact abs_pos.mpr (sub_ne_zero.mpr hgt.ne')
  obtain ⟨δ₀, hδ₀pos, hδ₀le⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ w ∈ K_away, δ₀ ≤ |NY.ρ w - NY.c| := by
    by_cases hE : K_away.Nonempty
    · obtain ⟨w₀, hw₀, hmin⟩ := hKawayComp.exists_isMinOn hE
        ((NY.smooth.continuous.sub continuous_const).abs.continuousOn)
      exact ⟨|NY.ρ w₀ - NY.c|, hPosAway w₀ hw₀, fun w hw => hmin hw⟩
    · exact ⟨1, one_pos, fun w hw => (hE ⟨w, hw⟩).elim⟩
  let A : Set (W U) := K_img ∩ {w | |NY.ρ w - NY.c| ≤ δ₀ / 2}
  have hAComp : IsCompact A :=
    hKComp.inter_right (isClosed_Iic.preimage (NY.smooth.continuous.sub continuous_const).abs)
  have hARc : A ⊆ R_c := fun w ⟨hwK, hwLe⟩ => by
    change |NY.ρ w - NY.c| ≤ δ₀ / 2 at hwLe
    by_contra hNotR; linarith [hδ₀le w (Or.inl ⟨hwK, hNotR⟩)]
  let O_flow : Set (W U × ℝ) := (R_c ×ˢ Ioo (-ε) ε) ∩ C.fflow ⁻¹' B
  have hOflowOpen : IsOpen O_flow :=
    C.fflow_smooth.continuousOn.isOpen_inter_preimage (hRcOpen.prod isOpen_Ioo) hB
  have hA0Sub : A ×ˢ ({0} : Set ℝ) ⊆ O_flow := by
    rintro ⟨w, t⟩ ⟨hwA, ht0⟩
    have ht : t = 0 := mem_singleton_iff.mp ht0
    subst ht
    refine ⟨⟨hARc hwA, by linarith, hε⟩, ?_⟩
    change C.fflow (w, 0) ∈ B
    rw [C.fflow_zero w (hARc hwA)]
    obtain ⟨z, rfl⟩ := hwA.1; exact (hHSide z).2
  obtain ⟨U_A, D_t, _, hDtOpen, hAUA, h0Dt, hSubFlow⟩ :=
    generalized_tube_lemma hAComp isCompact_singleton hOflowOpen hA0Sub
  obtain ⟨δ₂, hδ₂pos, hδ₂sub⟩ := Metric.isOpen_iff.mp hDtOpen 0 (h0Dt rfl)
  let δ : ℝ := min (δ₀ / 2) (min (δ₂ / 2) (ε / 2))
  have hδpos : 0 < δ := lt_min (half_pos hδ₀pos) (lt_min (half_pos hδ₂pos) (half_pos hε))
  let sgn : ℝ := if pos then 1 else -1
  let pushFun (z : unitInterval × CollarSphere) : W U :=
    if |NY.ρ (H z) - NY.c| ≤ δ then C.fflow (H z, sgn * (δ - |NY.ρ (H z) - NY.c|)) else H z
  have hPushCont : Continuous pushFun := by
    let S₁ : Set (unitInterval × CollarSphere) := {z | |NY.ρ (H z) - NY.c| ≤ δ}
    let S₂ : Set (unitInterval × CollarSphere) := {z | δ ≤ |NY.ρ (H z) - NY.c|}
    have hdC : Continuous (fun z => |NY.ρ (H z) - NY.c|) :=
      ((NY.smooth.continuous.comp H.continuous).sub continuous_const).abs
    have hS₁Cl : IsClosed S₁ := isClosed_Iic.preimage hdC
    have hS₂Cl : IsClosed S₂ := isClosed_Ici.preimage hdC
    have hOn1 : ContinuousOn pushFun S₁ := by
      have hEq1 : EqOn pushFun (fun z => C.fflow (H z, sgn * (δ - |NY.ρ (H z) - NY.c|))) S₁ :=
        fun z hz => if_pos hz
      refine (C.fflow_smooth.continuousOn.comp
        (H.continuous.continuousOn.prodMk (continuous_const.mul (continuous_const.sub hdC)).continuousOn)
        (fun z hz => ?_)).congr hEq1
      have hz' : |NY.ρ (H z) - NY.c| ≤ δ := hz
      have hA_z : H z ∈ A := ⟨mem_range_self z, hz'.trans (min_le_left _ _)⟩
      have hT : sgn * (δ - |NY.ρ (H z) - NY.c|) ∈ Ioo (-ε) ε := by
        have hle : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
        have hnn : 0 ≤ δ - |NY.ρ (H z) - NY.c| := sub_nonneg.mpr hz'
        have hbd : δ - |NY.ρ (H z) - NY.c| ≤ δ := by linarith [abs_nonneg (NY.ρ (H z) - NY.c)]
        cases pos <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] <;>
          constructor <;> linarith
      exact ⟨hARc hA_z, hT⟩
    have hOn2 : ContinuousOn pushFun S₂ := by
      have hEq2 : EqOn pushFun H S₂ := fun z hz => by
        dsimp [pushFun]; split_ifs with h1
        · have heq : |NY.ρ (H z) - NY.c| = δ := le_antisymm h1 hz
          rw [heq, sub_self, mul_zero]
          exact C.fflow_zero _ (hARc ⟨mem_range_self z, h1.trans (min_le_left _ _)⟩)
        · rfl
      exact H.continuous.continuousOn.congr hEq2
    have hCov : S₁ ∪ S₂ = univ := eq_univ_of_forall fun z => le_total |NY.ρ (H z) - NY.c| δ
    simpa only [hCov, continuousOn_univ] using hOn1.union_of_isClosed hOn2 hS₁Cl hS₂Cl
  let H₁ : C(unitInterval × CollarSphere, W U) := ⟨pushFun, hPushCont⟩
  have hH₁0 (q : CollarSphere) : H₁ (0, q) = f q := by
    change pushFun (0, q) = f q; dsimp [pushFun]; rw [hH0]
    have hgt : δ < |NY.ρ (f q) - NY.c| := lt_of_le_of_lt (min_le_left _ _) (by linarith [hδ₀le (f q) (Or.inr (mem_range_self q))])
    rw [if_neg (not_le.mpr hgt)]
  have hH₁1 (q : CollarSphere) : H₁ (1, q) = (if |NY.ρ p₀ - NY.c| ≤ δ then C.fflow (p₀, sgn * (δ - |NY.ρ p₀ - NY.c|)) else p₀) := by
    change pushFun (1, q) = _; dsimp [pushFun]; rw [hH1]
  have hH₁In (z : unitInterval × CollarSphere) : H₁ z ∈ S_op ∩ B := by
    change pushFun z ∈ S_op ∩ B; dsimp [pushFun]
    split_ifs with hle
    · have hA_z : H z ∈ A := ⟨mem_range_self z, hle.trans (min_le_left _ _)⟩
      have ht_in : sgn * (δ - |NY.ρ (H z) - NY.c|) ∈ ball (0 : ℝ) δ₂ := by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_mul]
        have hs1 : |sgn| = 1 := by cases pos <;> simp [sgn]
        rw [hs1, one_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
        have h1 : δ ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        linarith [abs_nonneg (NY.ρ (H z) - NY.c)]
      have hFl := hSubFlow (show (H z, sgn * (δ - |NY.ρ (H z) - NY.c|)) ∈ U_A ×ˢ D_t from ⟨hAUA hA_z, hδ₂sub ht_in⟩)
      refine ⟨?_, hFl.2⟩
      have hLev := C.fflow_level (H z) (hARc hA_z) _ hFl.1.2
      cases hpos : pos
      · simp only [S_op, sgn, hpos, Bool.false_eq_true, ↓reduceIte, mem_compl_iff] at hLev ⊢
        have hleC : NY.ρ (H z) ≤ NY.c := by
          have hNotI : H z ∉ interior Y := by
            simpa only [hpos, Bool.false_eq_true, ↓reduceIte, mem_compl_iff] using (hHSide z).1
          exact le_of_not_gt fun hgt => hNotI ((neat_interior_eq NY).symm.subset hgt)
        have habs : |NY.ρ (H z) - NY.c| = NY.c - NY.ρ (H z) := by rw [abs_of_nonpos (by linarith)]; ring
        intro hInY
        have hge : NY.c ≤ NY.ρ (C.fflow (H z, -1 * (δ - |NY.ρ (H z) - NY.c|))) := (Set.ext_iff.mp NY.eq _).mp hInY
        rw [hLev, habs] at hge; linarith
      · simp only [S_op, sgn, hpos, ↓reduceIte] at hLev ⊢
        have hgeC : NY.c ≤ NY.ρ (H z) := (Set.ext_iff.mp NY.eq _).mp (by simpa only [hpos, ↓reduceIte] using (hHSide z).1)
        have habs : |NY.ρ (H z) - NY.c| = NY.ρ (H z) - NY.c := abs_of_nonneg (by linarith)
        apply (neat_interior_eq NY).symm.subset
        change NY.c < NY.ρ (C.fflow (H z, 1 * (δ - |NY.ρ (H z) - NY.c|)))
        rw [hLev, habs]; linarith
    · refine ⟨?_, (hHSide z).2⟩
      have hgt : δ < |NY.ρ (H z) - NY.c| := lt_of_not_ge hle
      cases hpos : pos
      · simp only [S_op, hpos, Bool.false_eq_true, ↓reduceIte, mem_compl_iff]
        have hNotI : H z ∉ interior Y := by
          simpa only [hpos, Bool.false_eq_true, ↓reduceIte, mem_compl_iff] using (hHSide z).1
        have hleC : NY.ρ (H z) ≤ NY.c := le_of_not_gt fun h => hNotI ((neat_interior_eq NY).symm.subset h)
        intro hInY
        have hge : NY.c ≤ NY.ρ (H z) := (Set.ext_iff.mp NY.eq _).mp hInY
        have heq : NY.ρ (H z) = NY.c := le_antisymm hleC hge
        rw [heq, sub_self, abs_zero] at hgt; linarith
      · simp only [S_op, hpos, ↓reduceIte]
        have hgeC : NY.c ≤ NY.ρ (H z) := (Set.ext_iff.mp NY.eq _).mp (by simpa only [hpos, ↓reduceIte] using (hHSide z).1)
        apply (neat_interior_eq NY).symm.subset
        change NY.c < NY.ρ (H z)
        have hne : NY.ρ (H z) ≠ NY.c := fun heq => by rw [heq, sub_self, abs_zero] at hgt; linarith
        exact lt_of_le_of_ne hgeC hne.symm
  obtain ⟨p₁, H', hH'0, hH'1, hH'Mem⟩ :=
    push_sphere_nullhomotopy_to_interior (hSopen.inter hB) hfInt H₁ hH₁0 hH₁1 hH₁In
  exact ⟨p₁, H', hH'0, hH'1, fun z => ⟨by cases hpos : pos <;> simpa only [S_op, hpos, Bool.false_eq_true, ↓reduceIte] using (hH'Mem z).1.1,
    (hH'Mem z).1.2, (hH'Mem z).2⟩⟩

end Poincare4D.H1.Handle.I3W
