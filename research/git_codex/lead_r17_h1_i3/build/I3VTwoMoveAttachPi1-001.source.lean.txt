import I3VTwoMoveAttachSlide

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open Path.Homotopic.Quotient (mk_trans mk_symm trans_assoc symm_trans trans_symm refl_trans trans_refl)

namespace Poincare4D.H1.Handle.I3V

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3U

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Two-move attach `π₁`-surjection and presentation pushforward -/

/-- When the attached arc `A` is cancelled in `Y`, every path in `X ∪ D` between points of `X`
is homotopic in `Y` to a path lying wholly in `X`. -/
theorem arc_union_path_lifts {X D Y : Set (W U)} {s₀ : Side}
    (hX : IsClosed X) (hD : IsClosed D) (A : HalfArcAttachment X D s₀)
    (hXY : X ⊆ Y) (hDY : D ⊆ Y) (hArc : ArcHomotopicIntoOld A hXY hDY)
    {a b : X} (ζ : Path (⟨a.val, Or.inl a.property⟩ : (X ∪ D : Set (W U))) ⟨b.val, Or.inl b.property⟩) :
    ∃ δ : Path a b,
      (ζ.map (inc (X ∪ D) Y (union_subset hXY hDY)).continuous).Homotopic
        (δ.map (inc X Y hXY).continuous) := by
  classical
  let XD : Set (W U) := X ∪ D
  let jXD : C(XD, Y) := inc XD Y (union_subset hXY hDY)
  let jX : C(X, Y) := inc X Y hXY
  let midU : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let mid : W U := (A.chart midU).val
  let U₁ : Set XD := {x | x.val ≠ mid}
  let U₂ : Set XD := {x | x.val ∉ X}
  have hU₁ : IsOpen U₁ := isOpen_ne.preimage continuous_subtype_val
  have hU₂ : IsOpen U₂ := hX.isOpen_compl.preimage continuous_subtype_val
  have hMidNotX : mid ∉ X := by
    intro h
    rcases (A.endpoints midU).mp h with h0 | h1
    · have := congrArg Subtype.val h0; norm_num [midU] at this
    · have := congrArg Subtype.val h1; norm_num [midU] at this
  have hCov : U₁ ∪ U₂ = univ := eq_univ_of_forall fun x => by
    by_cases h : x.val = mid
    · exact Or.inr (show x.val ∉ X from h.symm ▸ hMidNotX)
    · exact Or.inl h
  let cov : Bool → Set unitInterval := fun b => if b then ζ ⁻¹' U₁ else ζ ⁻¹' U₂
  have hCovOpen : ∀ b, IsOpen (cov b) := fun b => by
    cases b <;> [exact hU₂.preimage ζ.continuous; exact hU₁.preimage ζ.continuous]
  have hCovSub : (univ : Set unitInterval) ⊆ ⋃ b, cov b := fun t _ => by
    rcases (hCov.symm ▸ mem_univ (ζ t) : ζ t ∈ U₁ ∪ U₂) with h1 | h2
    · exact mem_iUnion.mpr ⟨true, h1⟩
    · exact mem_iUnion.mpr ⟨false, h2⟩
  obtain ⟨rLeb, hrLeb, hLeb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hCovOpen hCovSub
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hrLeb
  let pt (k : ℕ) : unitInterval :=
    ⟨min ((k : ℝ) / (N + 1)) 1,
      ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩⟩
  let pref (k : ℕ) : Path (ζ 0) (ζ (pt k)) :=
    ⟨⟨fun t => ζ ⟨t.val * (pt k).val,
        ⟨mul_nonneg t.property.1 (pt k).property.1,
         by nlinarith [t.property.1, t.property.2, (pt k).property.1, (pt k).property.2]⟩⟩,
      ζ.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _)⟩,
      by simp, by simp⟩
  have hInd : ∀ k : ℕ, ∃ δ : Path a (arcBasePt A (ζ (pt k))),
      (((pref k).trans (arcConn A (ζ (pt k)))).map jXD.continuous).Homotopic
        ((δ.map jX.continuous).cast (congrArg jXD ζ.source) rfl) := by
    intro k
    induction k with
    | zero =>
      have h0 : pt 0 = 0 := Subtype.ext (by simp [pt])
      have haB : arcBasePt A (ζ 0) = a := by
        rw [ζ.source]; unfold arcBasePt; rw [dite_eq_left_of_eq_true (eq_true a.property)]
      let δ₀ : Path a (arcBasePt A (ζ (pt 0))) := (Path.refl a).cast rfl (by rw [h0, haB])
      refine ⟨δ₀, ?_⟩
      have hEq : (((pref 0).trans (arcConn A (ζ (pt 0)))).map jXD.continuous) =
          (δ₀.map jX.continuous).cast (congrArg jXD ζ.source) rfl := by
        apply Path.ext; funext t; apply Subtype.ext
        have hpt : (pt 0).val = 0 := by simp [pt]
        have hsrc : (ζ (pt 0)).val = a.val := by rw [h0, ζ.source]
        simp only [Path.map_coe, Function.comp_apply, Path.trans_apply]
        split_ifs with ht
        · change (ζ ⟨(2 * t.val) * (pt 0).val, _⟩).val = a.val
          have hz0 : (⟨(2 * t.val) * (pt 0).val,
              ⟨mul_nonneg (by linarith [t.property.1]) (pt 0).property.1,
               by nlinarith [t.property.1, ht, (pt 0).property.1, (pt 0).property.2]⟩⟩ : unitInterval) = 0 :=
            Subtype.ext (by simp [hpt])
          rw [hz0]; exact congrArg (fun w : XD => w.val) ζ.source
        · change arcSlideVal A _ (ζ (pt 0)) = a.val
          have hx : (ζ (pt 0)).val ∈ X := hsrc.symm ▸ a.property
          unfold arcSlideVal; rw [dite_eq_left_of_eq_true (eq_true hx)]; exact hsrc
      exact hEq ▸ Path.Homotopic.refl _
    | succ k ih =>
      obtain ⟨δk, hδk⟩ := ih
      let seg (t : unitInterval) : unitInterval :=
        ⟨(1 - t.val) * (pt k).val + t.val * (pt (k + 1)).val,
          ⟨by nlinarith [t.property.1, t.property.2, (pt k).property.1, (pt (k + 1)).property.1],
           by nlinarith [t.property.1, t.property.2, (pt k).property.2, (pt (k + 1)).property.2]⟩⟩
      have hSegCont : Continuous seg := Continuous.subtype_mk
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)) _
      let pSeg : Path (ζ (pt k)) (ζ (pt (k + 1))) :=
        ⟨⟨fun t => ζ (seg t), ζ.continuous.comp hSegCont⟩,
          congrArg ζ (Subtype.ext (by simp [seg])), congrArg ζ (Subtype.ext (by simp [seg]))⟩
      have hSegBall : ∀ t : unitInterval, seg t ∈ ball (pt k) rLeb := by
        intro t
        rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
        have hle : (pt k).val ≤ (pt (k + 1)).val := by
          dsimp [pt]
          apply min_le_min _ le_rfl
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast Nat.le_succ k
        have hdiff : (pt (k + 1)).val - (pt k).val ≤ 1 / ((N : ℝ) + 1) := by
          dsimp [pt]
          have hStep : ((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) - (k : ℝ) / ((N : ℝ) + 1) =
              1 / ((N : ℝ) + 1) := by push_cast; ring
          rcases le_total (((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) 1 with h1 | h1
          · rw [min_eq_left h1, min_eq_left (le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)) h1)]
            exact hStep.le
          · rw [min_eq_right h1]
            rcases le_total ((k : ℝ) / ((N : ℝ) + 1)) 1 with h2 | h2
            · rw [min_eq_left h2]; linarith
            · rw [min_eq_right h2]; norm_num; positivity
        have hval : (seg t).val - (pt k).val = t.val * ((pt (k + 1)).val - (pt k).val) := by
          dsimp [seg]; ring
        rw [hval, abs_of_nonneg (mul_nonneg t.property.1 (sub_nonneg.mpr hle))]
        exact (mul_le_of_le_one_left (sub_nonneg.mpr hle) t.property.2).trans_lt (hdiff.trans_lt hN)
      obtain ⟨b, hb⟩ := hLeb (pt k) (mem_univ _)
      have hSegIn : (∀ t, (pSeg t).val ≠ mid) ∨ (∀ t, (pSeg t).val ∉ X) := by
        cases b with
        | true => exact Or.inl fun t => hb (hSegBall t)
        | false => exact Or.inr fun t => hb (hSegBall t)
      obtain ⟨δStep, hδStep⟩ := arc_union_segment_lifts hX hD A hXY hDY hArc pSeg hSegIn
      have hPrefSplit : (pref (k + 1)).Homotopic ((pref k).trans pSeg) := by
        let p1 : Path (0 : unitInterval) (pt (k + 1)) :=
          ⟨⟨fun t => ⟨t.val * (pt (k + 1)).val,
              ⟨mul_nonneg t.property.1 (pt (k + 1)).property.1,
               by nlinarith [t.property.1, t.property.2, (pt (k + 1)).property.1, (pt (k + 1)).property.2]⟩⟩,
            Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _⟩,
            Subtype.ext (by simp), Subtype.ext (by simp)⟩
        let p0 : Path (0 : unitInterval) (pt k) :=
          ⟨⟨fun t => ⟨t.val * (pt k).val,
              ⟨mul_nonneg t.property.1 (pt k).property.1,
               by nlinarith [t.property.1, t.property.2, (pt k).property.1, (pt k).property.2]⟩⟩,
            Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _⟩,
            Subtype.ext (by simp), Subtype.ext (by simp)⟩
        let pS : Path (pt k) (pt (k + 1)) := ⟨⟨seg, hSegCont⟩, Subtype.ext (by simp [seg]), Subtype.ext (by simp [seg])⟩
        obtain ⟨F⟩ := unitInterval_paths_homotopic p1 (p0.trans pS)
        exact ⟨(F.map ζ.toContinuousMap).cast rfl
          (Path.ext (funext fun t => by simp [Path.trans_apply, pref, pSeg, p0, pS]))⟩
      refine ⟨δk.trans δStep, ?_⟩
      have hJ : (((pref (k + 1)).trans (arcConn A (ζ (pt (k + 1))))).map jXD.continuous).Homotopic
          ((((pref k).trans (arcConn A (ζ (pt k)))).map jXD.continuous).trans
            ((((arcConn A (ζ (pt k))).symm.trans pSeg).trans (arcConn A (ζ (pt (k + 1))))).map jXD.continuous)) := by
        apply Path.Homotopic.Quotient.eq.mp
        rw [Path.map_trans, Path.map_trans, Path.map_trans, Path.map_trans, ← Path.map_symm,
          mk_trans, mk_trans, mk_trans, mk_trans, mk_trans, mk_symm]
        have hQS' : Path.Homotopic.Quotient.mk ((pref (k + 1)).map jXD.continuous) =
            (Path.Homotopic.Quotient.mk ((pref k).map jXD.continuous)).trans
              (Path.Homotopic.Quotient.mk (pSeg.map jXD.continuous)) := by
          rw [← mk_trans, ← Path.map_trans]
          exact Path.Homotopic.Quotient.eq.mpr (Nonempty.elim hPrefSplit fun F => ⟨F.map jXD⟩)
        rw [hQS']
        simp only [trans_assoc]
        rw [← trans_assoc (Path.Homotopic.Quotient.mk ((arcConn A (ζ (pt k))).map jXD.continuous)),
          trans_symm, refl_trans]
      have hCat : ((δk.map jX.continuous).cast (congrArg jXD ζ.source) rfl).trans (δStep.map jX.continuous) =
          ((δk.trans δStep).map jX.continuous).cast (congrArg jXD ζ.source) rfl := by
        apply Path.ext; funext t; apply Subtype.ext
        change (((δk.map jX.continuous).cast (congrArg jXD ζ.source) rfl).trans (δStep.map jX.continuous) t).val =
          ((δk.trans δStep) t).val
        rw [Path.trans_apply, Path.trans_apply]
        split_ifs <;> rfl
      exact hJ.trans ((hδk.hcomp hδStep).trans (hCat ▸ Path.Homotopic.refl _))
  obtain ⟨δN, hδN⟩ := hInd (N + 1)
  have hPt1 : pt (N + 1) = 1 := Subtype.ext (by
    dsimp [pt]
    have h1 : (((N + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) = 1 := by push_cast; exact div_self (by positivity)
    rw [h1, min_self])
  have hZ1 : ζ (pt (N + 1)) = ⟨b.val, Or.inl b.property⟩ := by rw [hPt1, ζ.target]
  have hbB : arcBasePt A (ζ (pt (N + 1))) = b := by
    rw [hZ1]; unfold arcBasePt; rw [dite_eq_left_of_eq_true (eq_true b.property)]
  refine ⟨δN.cast rfl hbB.symm, ?_⟩
  have hP1 : (pref (N + 1)).map jXD.continuous = (ζ.map jXD.continuous).cast
      (congrArg jXD ζ.source) (congrArg jXD hZ1) := by
    apply Path.ext; funext t; apply Subtype.ext
    have hVal : (pt (N + 1)).val = 1 := congrArg Subtype.val hPt1
    change (ζ ⟨t.val * (pt (N + 1)).val, _⟩).val = (ζ t).val
    congr 1; congr 1; apply Subtype.ext; change t.val * (pt (N + 1)).val = t.val; rw [hVal, mul_one]
  have hConn1 : (arcConn A (ζ (pt (N + 1)))).map jXD.continuous =
      (Path.refl (jX b)).cast (congrArg jXD hZ1) (congrArg jX hbB) := by
    apply Path.ext; funext s; apply Subtype.ext
    have hEq : (ζ (pt (N + 1))).val = b.val := by rw [hPt1, ζ.target]
    change arcSlideVal A s (ζ (pt (N + 1))) = b.val
    unfold arcSlideVal; rw [dite_eq_left_of_eq_true (eq_true (hEq.symm ▸ b.property))]; exact hEq
  obtain ⟨H⟩ := hδN
  have hCast := H.pathCast (congrArg jXD ζ.source).symm (congrArg jX hbB).symm
  have hLHS : ((((pref (N + 1)).trans (arcConn A (ζ (pt (N + 1))))).map jXD.continuous).cast
      (congrArg jXD ζ.source).symm (congrArg jX hbB).symm) =
      (ζ.map jXD.continuous).trans (Path.refl (jX b)) := by
    apply Path.ext; funext t; apply Subtype.ext
    by_cases ht : t.val ≤ 1 / 2
    · have hL : ((((pref (N + 1)).trans (arcConn A (ζ (pt (N + 1))))).map jXD.continuous).cast
          (congrArg jXD ζ.source).symm (congrArg jX hbB).symm t).val =
          (pref (N + 1) ⟨2 * t.val, ⟨by linarith [t.property.1], by linarith⟩⟩).val := by
        change (((pref (N + 1)).trans (arcConn A (ζ (pt (N + 1))))) t).val = _
        rw [Path.trans_apply, dite_eq_left_of_eq_true (eq_true ht)]
      have hR : (((ζ.map jXD.continuous).trans (Path.refl (jX b))) t).val =
          (ζ ⟨2 * t.val, ⟨by linarith [t.property.1], by linarith⟩⟩).val := by
        have hT := congrArg (fun w : Y => w.val) (Path.trans_apply (ζ.map jXD.continuous) (Path.refl (jX b)) t)
        rw [dite_eq_left_of_eq_true (eq_true ht)] at hT
        exact hT
      rw [hL, hR]
      exact congrArg (fun p : Path _ _ => (p ⟨2 * t.val,
        ⟨by linarith [t.property.1], by linarith⟩⟩).val) hP1
    · have hL : ((((pref (N + 1)).trans (arcConn A (ζ (pt (N + 1))))).map jXD.continuous).cast
          (congrArg jXD ζ.source).symm (congrArg jX hbB).symm t).val =
          (arcConn A (ζ (pt (N + 1))) ⟨2 * t.val - 1, ⟨by linarith, by linarith [t.property.2]⟩⟩).val := by
        change (((pref (N + 1)).trans (arcConn A (ζ (pt (N + 1))))) t).val = _
        rw [Path.trans_apply, dite_eq_right_of_eq_false (eq_false ht)]
      have hR : (((ζ.map jXD.continuous).trans (Path.refl (jX b))) t).val = b.val := by
        have hT := congrArg (fun w : Y => w.val) (Path.trans_apply (ζ.map jXD.continuous) (Path.refl (jX b)) t)
        rw [dite_eq_right_of_eq_false (eq_false ht)] at hT
        exact hT
      rw [hL, hR]
      exact congrArg (fun p : Path _ _ => (p ⟨2 * t.val - 1,
        ⟨by linarith, by linarith [t.property.2]⟩⟩).val) hConn1
  have hRHS : (((δN.map jX.continuous).cast (congrArg jXD ζ.source) rfl).cast
      (congrArg jXD ζ.source).symm (congrArg jX hbB).symm) = (δN.cast rfl hbB.symm).map jX.continuous := by
    apply Path.ext; funext t; rfl
  exact (Path.Homotopic.trans_refl (ζ.map jXD.continuous)).symm.trans ⟨hCast.cast hLHS hRHS⟩

end Poincare4D.H1.Handle.I3V
