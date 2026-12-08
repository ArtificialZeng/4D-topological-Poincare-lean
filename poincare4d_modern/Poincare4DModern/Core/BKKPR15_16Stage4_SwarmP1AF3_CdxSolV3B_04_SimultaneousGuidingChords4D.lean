import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02D_ActualSelectedCrossingCharts4D

/-!
# Simultaneous actual guiding chords

Choose a direction on each partner source disk avoiding every direction
between distinct double-point preimages. The resulting parallel chords
avoid all other crossings and one another. This construction includes
selected self-hits, and needs no ordering of the actual crossing labels.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Classical Manifold ContDiff RealInnerProductSpace

section ParallelChords

/-- A single direction works for every pair of distinct points of a finite
set. Unlike selecting the direction separately at each marked point, this
also prohibits intersection of their parallel lines. -/
theorem cdxSolV3B_parallel_direction (F : Set (Euc 2)) (hF : F.Finite) :
    ∃ d : Euc 2, ‖d‖ = 1 ∧
      ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∀ t : ℝ, x + t • d ≠ y := by
  classical
  let B := (fun p : Euc 2 × Euc 2 => ‖p.2 - p.1‖⁻¹ • (p.2 - p.1)) '' (F ×ˢ F)
  have hB : B.Finite := (hF.prod hF).image _
  let uOf : ℝ → Euc 2 := fun θ => WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  have huOf_inj : Set.InjOn uOf (Set.Ioo (0 : ℝ) 1) := by
    intro θ₁ h₁ θ₂ h₂ hEq
    have hsin : Real.sin θ₁ = Real.sin θ₂ := by
      simpa [uOf] using congrArg (fun w : Euc 2 => w 1) hEq
    have hpi := Real.pi_gt_three
    exact Real.strictMonoOn_sin.injOn
      ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
      ⟨by linarith [h₂.1], by linarith [h₂.2]⟩ hsin
  obtain ⟨d, ⟨θ, _, rfl⟩, hnot⟩ :=
    (((Set.Ioo_infinite zero_lt_one).image huOf_inj).sdiff hB).nonempty
  have hd : ‖uOf θ‖ = 1 := by
    have hs : ‖uOf θ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [uOf, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg (uOf θ)]
  refine ⟨uOf θ, hd, fun x hx y hy hxy t he => ?_⟩
  have hs : y - x = t • uOf θ := by rw [← he, add_sub_cancel_left]
  have ht : t ≠ 0 := by
    intro e
    subst t
    exact hxy (by simpa using he)
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hs' : x - y = (-t) • uOf θ := by
      rw [← neg_sub, hs, neg_smul]
    have hn : ‖x - y‖ = -t := by
      rw [hs', norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ -t), hd, mul_one]
    apply hnot
    refine ⟨(y,x), ⟨hy,hx⟩, ?_⟩
    change ‖x - y‖⁻¹ • (x - y) = uOf θ
    rw [hn,hs',smul_smul,inv_mul_cancel₀ (neg_ne_zero.mpr ht),one_smul]
  · have hn : ‖y - x‖ = t := by rw [hs, norm_smul, Real.norm_of_nonneg hpos.le,hd,mul_one]
    apply hnot
    refine ⟨(x,y),⟨hx,hy⟩,?_⟩
    change ‖y - x‖⁻¹ • (y - x) = uOf θ
    rw [hn,hs,smul_smul,inv_mul_cancel₀ ht,one_smul]


/-- For a fixed unit direction, there is a positive exit length. The
straight segment stays strictly inside the disk until that exit. -/
theorem cdxSolV3B_parallel_chord_exit {v d : Euc 2}
    (hv : ‖v‖ < 1) (hd : ‖d‖ = 1) :
    ∃ L : ℝ, 0 < L ∧ ‖v + L • d‖ = 1 ∧
      ∀ s : ℝ, 0 ≤ s → s < 1 → ‖v + (s * L) • d‖ < 1 := by
  let f : ℝ → ℝ := fun t => ‖v + t • d‖
  have hfc : Continuous f := (continuous_const.add (continuous_id.smul continuous_const)).norm
  have h0 : f 0 < 1 := by simpa [f] using hv
  have h3 : 1 < f 3 := by
    have h := norm_add_le (v + (3 : ℝ) • d) (-v)
    rw [add_comm v, add_assoc, add_neg_cancel, add_zero, norm_neg,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), hd, mul_one] at h
    rw [add_comm ((3 : ℝ) • d) v] at h
    change 1 < ‖v + (3 : ℝ) • d‖
    linarith
  obtain ⟨L,hL,heq⟩ := (intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 3)
    hfc.continuousOn) (show (1 : ℝ) ∈ Icc (f 0) (f 3) from ⟨h0.le,h3.le⟩)
  have hL0 : 0 < L := by
    rcases eq_or_lt_of_le hL.1 with e | lt
    · rw [← e] at heq
      exact (not_lt_of_ge (le_of_eq heq.symm) h0).elim
    · exact lt
  change ‖v + L • d‖ = 1 at heq
  refine ⟨L,hL0,heq,fun s hs hlt => ?_⟩
  have hvec : v + (s * L) • d = (1 - s) • v + s • (v + L • d) := by
    module
  rw [hvec]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ 1-s),abs_of_nonneg hs,heq,mul_one]
  nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hv)]

end ParallelChords

section Actual

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {Idx : Type} {Kobs : Set M} {b : Idx → FramedDiskBoundary M Kobs}
  {C₀ : ∀ x, SmoothCap4D (b x)} {orient : SmoothOrientation4D M}
  {Zo : Set M} {Zc : Idx → Set M}
  {G : Extra05EGenericCapFamily b C₀ orient Zo Zc}

/-- The full set of crossing preimages on any one cap equals the union of
the selected preimages and the retained partner preimages. -/
theorem cdxSolV3B_crossing_preimages_of_selection
    (Sel : Extra05EPunctureSelection G) (y : Idx) :
    {v : ClosedD2 | ∃ w : Idx, ∃ u : ClosedD2,
      (w,u) ≠ (y,v) ∧ (G.C y).disc.core v = (G.C w).disc.core u} =
      (Sel.P y : Set ClosedD2) ∪ {v | ∃ (x : Idx) (u : Sel.P x), Sel.partner x u = (y,v)} := by
  classical
  ext v
  constructor
  · rintro ⟨w,u,hne,hHit⟩
    by_cases hv : v ∈ Sel.P y
    · exact Or.inl hv
    · have hu : u ∈ Sel.P w := by
        by_contra hn
        by_cases hyw : y = w
        · subst w
          have huv : v ≠ u := fun e => hne (by rw [e])
          exact Sel.self_inj_off_P y v u hv hn huv hHit
        · exact Sel.pair_disj_off_P y w hyw v u hv hn hHit
      let q : Sel.P w := ⟨u,hu⟩
      have h := Sel.partner_unique w q y v ((Sel.partner_hit w q).symm.trans hHit.symm)
      rcases h with h | h
      · exact (hne h.symm).elim
      · exact Or.inr ⟨w,q,h.symm⟩
  · rintro (hv | ⟨x,u,h⟩)
    · let q : Sel.P y := ⟨v,hv⟩
      exact ⟨(Sel.partner y q).1,(Sel.partner y q).2,
        (Sel.partner_ne y q).symm,Sel.partner_hit y q⟩
    · have hh := (Sel.partner_hit x u).symm
      rw [h] at hh
      exact ⟨x,u.1,fun e => Sel.partner_ne x u (e.trans h.symm),hh⟩

/-- Obtain one unit direction per cap simultaneously. Every line based at
a crossing preimage misses every other crossing preimage in that cap. -/
theorem cdxSolV3B_actual_parallel_directions
    (Sel : Extra05EPunctureSelection G) :
    ∃ d : Idx → Euc 2, (∀ y, ‖d y‖ = 1) ∧
      ∀ y (v w : ClosedD2),
        (v ∈ Sel.P y ∨ ∃ (x : Idx) (u : Sel.P x), Sel.partner x u = (y,v)) →
        (w ∈ Sel.P y ∨ ∃ (x : Idx) (u : Sel.P x), Sel.partner x u = (y,w)) →
        v ≠ w → ∀ t : ℝ, v.1 + t • d y ≠ w.1 := by
  classical
  let F (y : Idx) : Set ClosedD2 :=
    (Sel.P y : Set ClosedD2) ∪ {v | ∃ (x : Idx) (u : Sel.P x), Sel.partner x u = (y,v)}
  have hF (y : Idx) : (F y).Finite := (Sel.P y).finite_toSet.union (Sel.partner_set_fin y)
  choose d hd hline using fun y => cdxSolV3B_parallel_direction
    (Subtype.val '' F y) ((hF y).image Subtype.val)
  refine ⟨d,hd,fun y v w hv hw hne t => ?_⟩
  exact hline y v.1 ⟨v,hv,rfl⟩ w.1 ⟨w,hw,rfl⟩
    (fun h => hne (Subtype.ext h)) t

/-- Partner preimages are distinct for distinct selections, even when
their partner-cap labels coincide. -/
theorem cdxSolV3B_partner_injective (Sel : Extra05EPunctureSelection G) :
    Injective fun p : S2BPuncIdx Sel => Sel.partner p.1 p.2 := by
  rintro ⟨x,u⟩ ⟨y,v⟩ h
  change Sel.partner x u = Sel.partner y v at h
  have hh : (G.C (Sel.partner x u).1).disc.core (Sel.partner x u).2 =
      (G.C y).disc.core v.1 := by rw [h]; exact (Sel.partner_hit y v).symm
  rcases Sel.partner_unique x u y v.1 hh with he | he
  · have hy : y = x := congrArg Prod.fst he
    subst y
    have hv : v = u := Subtype.ext (congrArg Prod.snd he)
    rw [hv]
  · exfalso
    apply Sel.partner_not_P x u
    rw [← he]
    exact v.2


/-- Simultaneous guiding chords on the original selected crossing data.
Their images are pairwise disjoint; every positive-time point is free
of *all* other core preimages. The initial point is the actual selected
double point, and every chord terminates on the original partner boundary. -/
theorem cdxSolV3B_actual_disjoint_guiding_chords
    (Sel : Extra05EPunctureSelection G) :
    let y := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).1
    let v := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).2
    ∃ (d : Idx → Euc 2) (L : S2BPuncIdx Sel → ℝ)
      (γ : S2BPuncIdx Sel → C(unitInterval, ClosedD2)),
      (∀ i, ‖d i‖ = 1) ∧ (∀ p, 0 < L p) ∧
      (∀ p t, (γ p t).1 = (v p).1 + (t.1 * L p) • d (y p)) ∧
      (∀ p, γ p 0 = v p) ∧
      (∀ p, ‖(γ p 1).1‖ = 1) ∧
      (∀ p t, t.1 < 1 → ‖(γ p t).1‖ < 1) ∧
      (∀ p, (G.C (y p)).disc.core (γ p 0) = (G.C p.1).disc.core p.2.1) ∧
      (∀ p t, t.1 < 1 → (G.C (y p)).disc.core (γ p t) ∉ Zo) ∧
      (∀ p t, (G.C (y p)).disc.core (γ p t) ∉ Zc (y p)) ∧
      (∀ p t, 0 < t.1 → ∀ (i : Idx) (w : ClosedD2),
        (i,w) ≠ (y p, γ p t) →
        (G.C (y p)).disc.core (γ p t) ≠ (G.C i).disc.core w) ∧
      (∀ p, Injective (fun t => (G.C (y p)).disc.core (γ p t))) ∧
      Pairwise (fun p q => Disjoint
        (range (fun t => (G.C (y p)).disc.core (γ p t)))
        (range (fun t => (G.C (y q)).disc.core (γ q t)))) := by
  classical
  intro y v
  obtain ⟨d,hd,hline⟩ := cdxSolV3B_actual_parallel_directions Sel
  have hv (p : S2BPuncIdx Sel) : ‖(v p).1‖ < 1 :=
    (Sel.partner_lt_rcol p.1 p.2).trans (G.hr_col (y p)).2
  choose L hL hEnd hIn using fun p : S2BPuncIdx Sel =>
    cdxSolV3B_parallel_chord_exit (hv p) (hd (y p))
  let f (p : S2BPuncIdx Sel) (t : unitInterval) : Euc 2 :=
    (v p).1 + (t.1 * L p) • d (y p)
  have hMem (p : S2BPuncIdx Sel) (t : unitInterval) : f p t ∈ ClosedD2 := by
    rw [mem_closedBall_zero_iff]
    rcases eq_or_lt_of_le t.2.2 with ht | ht
    · simpa [f,ht] using (hEnd p).le
    · exact (hIn p _ t.2.1 ht).le
  let γ (p : S2BPuncIdx Sel) : C(unitInterval, ClosedD2) :=
    ⟨fun t => ⟨f p t,hMem p t⟩, Continuous.subtype_mk
      (continuous_const.add ((continuous_subtype_val.mul continuous_const).smul continuous_const)) _⟩
  have hγ0 (p : S2BPuncIdx Sel) : γ p 0 = v p := Subtype.ext (by simp [γ,f])
  have hγ1 (p : S2BPuncIdx Sel) : ‖(γ p 1).1‖ = 1 := by simpa [γ,f] using hEnd p
  have hγin (p : S2BPuncIdx Sel) (t : unitInterval) (ht : t.1 < 1) :
      ‖(γ p t).1‖ < 1 := hIn p _ t.2.1 ht
  have hParam (p : S2BPuncIdx Sel) : Injective (γ p) := by
    intro t s he
    have he' : (t.1 * L p) • d (y p) = (s.1 * L p) • d (y p) :=
      add_left_cancel (congrArg Subtype.val he)
    have hn := congrArg norm he'
    simp only [norm_smul,hd,mul_one,Real.norm_of_nonneg (mul_nonneg t.2.1 (hL p).le),
      Real.norm_of_nonneg (mul_nonneg s.2.1 (hL p).le)] at hn
    exact Subtype.ext (mul_right_cancel₀ (hL p).ne' hn)
  have hClean (p : S2BPuncIdx Sel) (t : unitInterval) (ht : 0 < t.1)
      (i : Idx) (w : ClosedD2) (hne : (i,w) ≠ (y p,γ p t)) :
      (G.C (y p)).disc.core (γ p t) ≠ (G.C i).disc.core w := by
    intro he
    have hbad : γ p t ∈ (Sel.P (y p) : Set ClosedD2) ∪
        {v' | ∃ (x : Idx) (u : Sel.P x), Sel.partner x u = (y p,v')} := by
      rw [← cdxSolV3B_crossing_preimages_of_selection Sel]
      exact ⟨i,w,hne,he⟩
    have hn : v p ≠ γ p t := by
      intro h
      have hh := hParam p ((hγ0 p).trans h)
      exact (ne_of_gt ht) (congrArg Subtype.val hh).symm
    exact hline (y p) (v p) (γ p t) (Or.inr ⟨p.1,p.2,rfl⟩) hbad hn
      (t.1 * L p) rfl
  have hOff (p : S2BPuncIdx Sel) (t : unitInterval) : γ p t ∉ Sel.P (y p) := by
    rcases eq_or_lt_of_le t.2.1 with ht | ht
    · have he : t = 0 := Subtype.ext ht.symm
      rw [he,hγ0]
      exact Sel.partner_not_P p.1 p.2
    · intro hmem
      have hbad : γ p t ∈ {v' : ClosedD2 | ∃ i : Idx, ∃ w : ClosedD2,
          (i,w) ≠ (y p,v') ∧ (G.C (y p)).disc.core v' = (G.C i).disc.core w} := by
        rw [cdxSolV3B_crossing_preimages_of_selection Sel]
        exact Or.inl hmem
      obtain ⟨i,w,hne,he⟩ := hbad
      exact hClean p t ht i w hne he
  have hCore (p q : S2BPuncIdx Sel) (t s : unitInterval)
      (he : (G.C (y p)).disc.core (γ p t) = (G.C (y q)).disc.core (γ q s)) :
      (y p,γ p t) = (y q,γ q s) := by
    by_cases h : y p = y q
    · have he' : (G.C (y p)).disc.core (γ p t) = (G.C (y p)).disc.core (γ q s) := by
        calc _ = (G.C (y q)).disc.core (γ q s) := he
             _ = _ := congrArg (fun i : Idx => (G.C i).disc.core (γ q s)) h.symm
      have hh : γ p t = γ q s := by
        by_contra hn
        exact Sel.self_inj_off_P (y p) _ _ (hOff p t) (by simpa only [h] using hOff q s) hn he'
      exact Prod.ext h hh
    · exact (Sel.pair_disj_off_P _ _ h _ _ (hOff p t) (hOff q s) he).elim
  refine ⟨d,L,γ,hd,hL,fun _ _ => rfl,hγ0,hγ1,hγin,
    fun p => (congrArg ((G.C (y p)).disc.core) (hγ0 p)).trans (Sel.partner_hit p.1 p.2).symm,
    fun p t ht => G.open_disj _ _ (mem_ball_zero_iff.mpr (hγin p t ht)),
    fun p t => disjoint_left.mp (G.core_disj (y p)) ⟨γ p t,rfl⟩,
    hClean,fun p t s he => hParam p (congrArg Prod.snd (hCore p p t s he)),?_⟩
  intro p q hpq
  rw [disjoint_left]
  rintro _ ⟨t,rfl⟩ ⟨s,he⟩
  have h := hCore p q t s he.symm
  have hy0 := congrArg (fun a : Idx × ClosedD2 => a.1) h
  have hy : y p = y q := hy0
  have hne : v p ≠ v q := fun hv =>
    hpq (cdxSolV3B_partner_injective Sel (show Sel.partner p.1 p.2 = Sel.partner q.1 q.2 from Prod.ext hy hv))
  have hEq := congrArg (fun w : Idx × ClosedD2 => w.2.1) h
  change (v p).1 + (t.1 * L p) • d (y p) =
    (v q).1 + (s.1 * L q) • d (y q) at hEq
  rw [← hy] at hEq
  have hShift : (v p).1 + (t.1 * L p - s.1 * L q) • d (y p) = (v q).1 := by
    rw [sub_smul,← add_sub_assoc,hEq,add_sub_cancel_right]
  exact hline (y p) (v p) (v q)
    (Or.inr ⟨p.1,p.2,rfl⟩)
    (Or.inr ⟨q.1,q.2,Prod.ext hy.symm rfl⟩) hne _ hShift


/-- The full compact guiding chords form a locally finite family, not just
their individual crossing points. They therefore have pairwise disjoint
open rooms. The room is permitted to meet the selected sheet at the
initial point: it is not an impossible one-sheet ambient support. -/
theorem cdxSolV3B_actual_guiding_chord_rooms
    (Sel : Extra05EPunctureSelection G)
    (γ : S2BPuncIdx Sel → C(unitInterval, ClosedD2))
    (hγ0 : ∀ p, γ p 0 = (Sel.partner p.1 p.2).2)
    (hClean : ∀ (p : S2BPuncIdx Sel) (t : unitInterval), 0 < t.1 →
      ∀ (i : Idx) (w : ClosedD2),
        (i,w) ≠ ((Sel.partner p.1 p.2).1, γ p t) →
        (G.C (Sel.partner p.1 p.2).1).disc.core (γ p t) ≠ (G.C i).disc.core w)
    (hDisj : Pairwise fun p q : S2BPuncIdx Sel => Disjoint
      (range (fun t => (G.C (Sel.partner p.1 p.2).1).disc.core (γ p t)))
      (range (fun t => (G.C (Sel.partner q.1 q.2).1).disc.core (γ q t))))
    (A B : S2BPuncIdx Sel → Set ClosedD2)
    (hA : ∀ p, IsOpen (A p)) (hB : ∀ p, IsOpen (B p))
    (hA0 : ∀ p, p.2.1 ∈ A p) (hBγ : ∀ p t, γ p t ∈ B p) :
    let T := fun p : S2BPuncIdx Sel =>
      range (fun t => (G.C (Sel.partner p.1 p.2).1).disc.core (γ p t))
    ∃ U : S2BPuncIdx Sel → Set M,
      (∀ p, IsOpen (U p)) ∧ (∀ p, T p ⊆ U p) ∧
      Pairwise (fun p q => Disjoint (U p) (U q)) ∧
      LocallyFinite U ∧
      (∀ p i (w : ClosedD2), (G.C i).disc.core w ∈ U p →
        (i = p.1 ∧ w ∈ A p) ∨
        (i = (Sel.partner p.1 p.2).1 ∧ w ∈ B p)) := by
  classical
  intro T
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  have hSub (p : S2BPuncIdx Sel) : T p ⊆ range (G.C (Sel.partner p.1 p.2).1).disc.framing :=
    (show T p ⊆ range (G.C (Sel.partner p.1 p.2).1).disc.core from
      range_comp_subset_range _ _).trans (G.C (Sel.partner p.1 p.2).1).disc.range_core_subset
  have hLf : LocallyFinite T := by
    intro z
    obtain ⟨V,hV,hfin⟩ := G.lf z
    let S : Set Idx := {i | (range (G.C i).disc.framing ∩ V).Nonempty}
    let F (i : Idx) : Set (Idx × ClosedD2) :=
      (fun w : ClosedD2 => (i,w)) '' {w | ∃ (x : Idx) (u : Sel.P x), Sel.partner x u = (i,w)}
    have hF : (⋃ i ∈ S, F i).Finite :=
      hfin.biUnion (fun i _ => (Sel.partner_set_fin i).image _)
    refine ⟨V,hV,(hF.preimage (cdxSolV3B_partner_injective Sel).injOn).subset ?_⟩
    rintro p ⟨z',hz',hzV⟩
    exact mem_iUnion₂.mpr ⟨(Sel.partner p.1 p.2).1,⟨z',hSub p hz',hzV⟩,
      (Sel.partner p.1 p.2).2,⟨p.1,p.2,rfl⟩,rfl⟩
  obtain ⟨V,hV,hVT,hVdisj⟩ := r2b_voronoi_open_sep T
    (fun p => isCompact_range ((G.C (Sel.partner p.1 p.2).1).disc.core.continuous.comp (γ p).continuous))
    (fun p => range_nonempty _) hDisj hLf
  let far (p : S2BPuncIdx Sel) (i : Idx) : Set ClosedD2 :=
    {w | (i = p.1 → w ∉ A p) ∧ (i = (Sel.partner p.1 p.2).1 → w ∉ B p)}
  let Ob (p : S2BPuncIdx Sel) := ⋃ i : Idx, (G.C i).disc.core '' far p i
  have hFar (p : S2BPuncIdx Sel) (i : Idx) : IsClosed (far p i) := by
    have h1 : IsClosed {w : ClosedD2 | i = p.1 → w ∉ A p} := by
      by_cases h : i = p.1
      · simp only [h,true_implies]
        change IsClosed (A p)ᶜ
        exact (hA p).isClosed_compl
      · simp [h]
    have h2 : IsClosed {w : ClosedD2 | i = (Sel.partner p.1 p.2).1 → w ∉ B p} := by
      by_cases h : i = (Sel.partner p.1 p.2).1
      · simp only [h,true_implies]
        change IsClosed (B p)ᶜ
        exact (hB p).isClosed_compl
      · simp [h]
    exact h1.inter h2
  have hOb (p : S2BPuncIdx Sel) : IsClosed (Ob p) :=
    (G.lf.subset (fun i => (image_subset_range _ _).trans (G.C i).disc.range_core_subset)).isClosed_iUnion
      (fun i => ((hFar p i).isCompact.image (G.C i).disc.core.continuous).isClosed)
  have hTO (p : S2BPuncIdx Sel) : Disjoint (T p) (Ob p) := by
    rw [disjoint_left]
    rintro _ ⟨t,rfl⟩ h
    rcases mem_iUnion.mp h with ⟨i,w,hw,he⟩
    change (G.C i).disc.core w = (G.C (Sel.partner p.1 p.2).1).disc.core (γ p t) at he
    rcases eq_or_lt_of_le t.2.1 with ht | ht
    · have ht' : t = 0 := Subtype.ext ht.symm
      rw [ht',hγ0] at he
      rcases Sel.partner_unique p.1 p.2 i w he.symm with h | h
      · have hw' : w = p.2.1 := congrArg Prod.snd h
        exact hw.1 (congrArg Prod.fst h) (by rw [hw']; exact hA0 p)
      · have heq : w = γ p 0 := (congrArg Prod.snd h).trans (hγ0 p).symm
        exact hw.2 (congrArg Prod.fst h) (by rw [heq]; exact hBγ p 0)
    · have h : (i,w) = ((Sel.partner p.1 p.2).1,γ p t) := by
        by_contra hn
        exact hClean p t ht i w hn he.symm
      have hw' : w = γ p t := congrArg Prod.snd h
      exact hw.2 (congrArg Prod.fst h) (by rw [hw']; exact hBγ p t)
  obtain ⟨W,hW,hWT,hWlf⟩ := exists_locallyFinite_open_expansion T hLf
  let U (p : S2BPuncIdx Sel) := W p ∩ (V p ∩ (Ob p)ᶜ)
  refine ⟨U,fun p => (hW p).inter ((hV p).inter (hOb p).isOpen_compl),
    fun p z hz => ⟨hWT p hz,hVT p hz,disjoint_left.mp (hTO p) hz⟩,
    fun p q hpq => (hVdisj hpq).mono (inter_subset_right.trans inter_subset_left)
      (inter_subset_right.trans inter_subset_left),
    hWlf.subset (fun p => inter_subset_left),?_⟩
  intro p i w hw
  by_contra hn
  apply hw.2.2
  exact mem_iUnion.mpr ⟨i,w,⟨fun h ha => hn (Or.inl ⟨h,ha⟩),
    fun h hb => hn (Or.inr ⟨h,hb⟩)⟩,rfl⟩

end Actual

#print axioms cdxSolV3B_parallel_direction
#print axioms cdxSolV3B_parallel_chord_exit
#print axioms cdxSolV3B_crossing_preimages_of_selection
#print axioms cdxSolV3B_actual_parallel_directions
#print axioms cdxSolV3B_partner_injective
#print axioms cdxSolV3B_actual_disjoint_guiding_chords
#print axioms cdxSolV3B_actual_guiding_chord_rooms

end Poincare4DModern.Core
