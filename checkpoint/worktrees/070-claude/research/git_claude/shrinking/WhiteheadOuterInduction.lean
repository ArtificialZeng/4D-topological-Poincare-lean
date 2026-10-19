import WhiteheadRadialRange

/-!
# The prototype outer induction: properties (1)–(4) (Freedman 1982, pp. 407–409)

The main induction over the depth, for the chosen rotated prototype (one spatial stage chain `rotStage`, placed disks
`placedDisk v θ`). All gaps of all depths, each with a finite tag type `I v`, get widths, tolerances and heights such
that:

1. every placed disk lies in `A − J`: radial coordinate in `(0, 1)`, no point in any open middle-third box `𝔅`, no
   point in a future upper box (`placedDisk_mem_A`);
2. placed disks of DISTINCT gaps are disjoint:
   * equal depth: disjoint radial windows;
   * different depths: the deeper disk lies in its own radial thickening, which every shallower disk misses by the
     finite-layer clearance (Freedman's segregation; the deeper tolerance is chosen below that clearance);
3. and 4. the limit heights are jointly injective over ALL gaps and tags on the limit set:
   * one gap: the tagged sub-induction;
   * equal depth: the windows;
   * different depths: a shallower limit point lies in the deeper spatial stage, outside the deeper radial window.

The recursion (`outerSeq`) treats depth `d` after all shallower depths. Its tolerance is
`min (ρ/4) ((1/3)^(d+1)/4)`, where `ρ` is the minimum of the finitely many clearances
(`exists_finite_layer_clearance`, which uses DS063) of the shallower families at level `d`.

Not claimed: tags of ONE gap are not physically disjoint (they agree off the hatch interiors and on the boundary, in
the one model capsule), so (2) is stated for distinct gaps; ramification and signs; the actual product-radial `X_n` of
an arbitrary Casson design; the Casson pair; standardness; DET; the Poincaré theorem.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real Topology

section OuterInduction

open DS045CantorGapIntervals Poincare4D.BingShrinking.Whitehead.CantorExit

theorem hatchHomeo_mem_truncDisk (h : Bool) {z : ℂ} (hz : ‖z‖ ≤ 2) : hatchHomeo h z ∈ truncDisk 2 := by
  cases h
  · exact spanHatchLow_subset_truncDisk le_rfl ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩
  · exact spanHatchHigh_subset_truncDisk le_rfl ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩

/-- A point of a radial window lies within the window radius of the closed gap. -/
theorem exists_closedGap_near {v : List Bool} {y δ : ℝ} (hδ : 0 < δ)
    (hy : y ∈ Ioo (leftEndpoint v - δ) (rightEndpoint v + δ)) : ∃ a ∈ closedGap v, |y - a| < δ := by
  have hl := leftEndpoint_lt_rightEndpoint v
  refine ⟨max (leftEndpoint v) (min y (rightEndpoint v)), ⟨le_max_left _ _, max_le hl.le (min_le_right _ _)⟩, ?_⟩
  rw [abs_sub_lt_iff]
  constructor
  · have h1 : min y (rightEndpoint v) ≤ max (leftEndpoint v) (min y (rightEndpoint v)) := le_max_right _ _
    rcases le_total y (rightEndpoint v) with h | h
    · rw [min_eq_left h] at h1 ⊢; linarith
    · rw [min_eq_right h] at h1 ⊢; linarith [hy.2]
  · rcases le_total (leftEndpoint v) (min y (rightEndpoint v)) with h | h
    · rw [max_eq_right h]; linarith [min_le_left y (rightEndpoint v)]
    · rw [max_eq_left h]; linarith [hy.1]

/-- The placed disk lies in spatial stage `|v|`. -/
theorem placedDisk_spatial_mem {v : List Bool} {p : ℝ × ℝ} (hp : p ∈ truncDisk 2) :
    spatialParent v.length (spanMap p) ∈ rotStage v.length := by
  rw [show rotStage v.length = spatialParent v.length '' rotStage 0 from rotStage_add v.length 0]
  exact ⟨spanMap p, spanMap_mem_stageT_of_truncDisk hp, rfl⟩

/-- The placed sub-induction disk lies in the radial `(ε + κ)`-thickening of its own upper box. -/
theorem placedDisk_subset_radialThickening {v : List Bool} {κ W ε : ℝ} {θ : ℝ × ℝ → ℝ}
    (hd : SubinductionDisk v κ W θ) (hW0 : 0 ≤ W) (hWε : W < gapHalfWidth v + ε) (hpos : 0 < ε + κ) :
    placedDisk v θ ⊆ radialThickening v (ε + κ) := by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  refine ⟨placedDisk_spatial_mem hp, ?_⟩
  have hw := hd.mem_window hW0 hWε p
  exact exists_closedGap_near (y := θ p) hpos ⟨by linarith [hw.1], by linarith [hw.2]⟩

/-- The height of a placed point lies in the radial window of its gap. -/
theorem placedDisk_height_mem_window {v : List Bool} {κ W ε : ℝ} {θ : ℝ × ℝ → ℝ}
    (hd : SubinductionDisk v κ W θ) (hW0 : 0 ≤ W) (hWε : W < gapHalfWidth v + ε) {x : Ambient}
    (hx : x ∈ placedDisk v θ) : x.2.1 ∈ Ioo (leftEndpoint v - (ε + κ)) (rightEndpoint v + (ε + κ)) := by
  obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hx
  have hw := hd.mem_window hW0 hWε p
  exact (⟨by linarith [hw.1], by linarith [hw.2]⟩ :
    θ p ∈ Ioo (leftEndpoint v - (ε + κ)) (rightEndpoint v + (ε + κ)))

/-! ### The recursion over the depth -/

/-- The data of the outer induction: per gap a width, the tagged heights and the two tolerances. -/
structure OuterData (I : List Bool → Type*) where
  W : List Bool → ℝ
  θ : (v : List Bool) → I v → ℝ × ℝ → ℝ
  ε : List Bool → ℝ
  κ : List Bool → ℝ

/-- The invariant once the gaps of depth `< d` are treated: the tagged producer output with small tolerances, and
every shallower placed disk misses the radial window of every deeper treated gap. -/
def OuterGood {I : List Bool → Type*} (d : ℕ) (D : OuterData I) : Prop :=
  (∀ v : List Bool, v.length < d →
    0 < D.ε v ∧ 0 < D.κ v ∧ D.ε v + D.κ v < (1 / 3 : ℝ) ^ (v.length + 1) ∧
    TaggedOutput (I v) v (D.ε v) (D.κ v) (D.W v) (D.θ v)) ∧
  (∀ v v' : List Bool, v.length < d → v'.length < v.length → ∀ t' : I v',
    Disjoint (placedDisk v' (D.θ v' t')) (radialThickening v (D.ε v + D.κ v)))

/-- **One depth of the outer induction.** All gaps of depth `d` are treated at once with a common tolerance below the
finite-layer clearance of every shallower family. -/
theorem exists_outer_step {I : List Bool → Type*} [∀ v, Finite (I v)] (d : ℕ) (D : OuterData I)
    (hD : OuterGood d D) :
    ∃ D' : OuterData I, OuterGood (d + 1) D' ∧
      ∀ v : List Bool, v.length ≠ d → D'.W v = D.W v ∧ D'.θ v = D.θ v ∧ D'.ε v = D.ε v ∧ D'.κ v = D.κ v := by
  classical
  obtain ⟨hD1, hD2⟩ := hD
  -- the finite-layer clearance of every shallower family at level `d`
  have hclr : ∀ v' : List Bool, ∃ r : ℝ, 0 < r ∧ (v'.length < d → ∀ (t' : I v') (e : List Bool), e.length = d →
      Disjoint (placedDisk v' (D.θ v' t')) (radialThickening e r)) := by
    intro v'
    by_cases hv' : v'.length < d
    · obtain ⟨-, -, -, hout⟩ := hD1 v' hv'
      obtain ⟨-, -, -, -, hdisk, -⟩ := hout
      obtain ⟨r, hr, hcl⟩ := exists_finite_layer_clearance v' (D.θ v') (fun t => (hdisk t).1)
        (fun t => (hdisk t).2.2.2.1) (fun t => (hdisk t).2.2.2.2.2.2.2.1) d hv'
      exact ⟨r, hr, fun _ => hcl⟩
    · exact ⟨1, one_pos, fun h => absurd h hv'⟩
  choose r hr hrcl using hclr
  -- one common radius below all of them: there are finitely many shallower gaps
  have hfin : Finite {v' : List Bool // v'.length < d} := (finite_words_length_lt d).to_subtype
  obtain ⟨ρ, hρ, hρle⟩ :=
    exists_pos_le_of_finite (fun v' : {v' : List Bool // v'.length < d} => r v'.1) (fun v' => hr v'.1)
  -- the common tolerance of depth `d`
  set δ : ℝ := min (ρ / 4) ((1 / 3 : ℝ) ^ (d + 1) / 4) with hδdef
  have hp : (0 : ℝ) < (1 / 3 : ℝ) ^ (d + 1) := by positivity
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδρ : δ ≤ ρ / 4 := min_le_left _ _
  have hδc : δ ≤ (1 / 3 : ℝ) ^ (d + 1) / 4 := min_le_right _ _
  -- the new families of depth `d`
  have hnew : ∀ v : List Bool, ∃ W : ℝ, ∃ θ : I v → ℝ × ℝ → ℝ, TaggedOutput (I v) v δ δ W θ := fun v => by
    obtain ⟨W, θ, hout, -⟩ := exists_tagged_upper_diagonal_clearance (I v) v δ δ hδ0 hδ0
    exact ⟨W, θ, hout⟩
  choose Wn θn hn using hnew
  refine ⟨⟨fun v => if v.length = d then Wn v else D.W v, fun v => if v.length = d then θn v else D.θ v,
    fun v => if v.length = d then δ else D.ε v, fun v => if v.length = d then δ else D.κ v⟩, ⟨?_, ?_⟩, ?_⟩
  · intro v hv
    by_cases hvd : v.length = d
    · simp only [ite_eq_left hvd]
      refine ⟨hδ0, hδ0, ?_, hn v⟩
      rw [hvd]
      linarith
    · simp only [ite_eq_right hvd]
      exact hD1 v (by omega)
  · intro v v' hv hv' t'
    have hv'd : v'.length ≠ d := by omega
    by_cases hvd : v.length = d
    · simp only [ite_eq_left hvd, ite_eq_right hv'd]
      have hle : ρ ≤ r v' := hρle ⟨v', by omega⟩
      have hsub : radialThickening v (δ + δ) ⊆ radialThickening v (r v') := by
        rintro x ⟨hx1, a, ha, hxa⟩
        exact ⟨hx1, a, ha, by linarith⟩
      exact (hrcl v' (by omega) t' v hvd).mono_right hsub
    · simp only [ite_eq_right hvd, ite_eq_right hv'd]
      exact hD2 v v' (by omega) hv' t'
  · intro v hv
    exact ⟨ite_eq_right hv, ite_eq_right hv, ite_eq_right hv, ite_eq_right hv⟩

/-- The outer stages, by recursion on the depth (each step chosen by `exists_outer_step`). -/
noncomputable def outerSeq (I : List Bool → Type*) [∀ v, Finite (I v)] :
    (d : ℕ) → {D : OuterData I // OuterGood d D}
  | 0 => ⟨⟨fun _ => 0, fun _ _ _ => 0, fun _ => 1, fun _ => 1⟩,
      ⟨fun _ hv => absurd hv (Nat.not_lt_zero _), fun _ _ hv => absurd hv (Nat.not_lt_zero _)⟩⟩
  | d + 1 => ⟨Classical.choose (exists_outer_step d (outerSeq I d).1 (outerSeq I d).2),
      (Classical.choose_spec (exists_outer_step d (outerSeq I d).1 (outerSeq I d).2)).1⟩

variable (I : List Bool → Type*) [∀ v, Finite (I v)]

/-- Once a gap is treated, later stages never change its data. -/
theorem outerSeq_agree (v : List Bool) (n : ℕ) :
    (outerSeq I (v.length + 1 + n)).1.W v = (outerSeq I (v.length + 1)).1.W v ∧
    (outerSeq I (v.length + 1 + n)).1.θ v = (outerSeq I (v.length + 1)).1.θ v ∧
    (outerSeq I (v.length + 1 + n)).1.ε v = (outerSeq I (v.length + 1)).1.ε v ∧
    (outerSeq I (v.length + 1 + n)).1.κ v = (outerSeq I (v.length + 1)).1.κ v := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := (Classical.choose_spec (exists_outer_step (v.length + 1 + n)
      (outerSeq I (v.length + 1 + n)).1 (outerSeq I (v.length + 1 + n)).2)).2 v (by omega)
    obtain ⟨i1, i2, i3, i4⟩ := ih
    exact ⟨h1.trans i1, h2.trans i2, h3.trans i3, h4.trans i4⟩

/-- The limit data: each gap takes its values from the stage that treats its depth. -/
def outerW (v : List Bool) : ℝ := (outerSeq I (v.length + 1)).1.W v
def outerθ (v : List Bool) : I v → ℝ × ℝ → ℝ := (outerSeq I (v.length + 1)).1.θ v
def outerε (v : List Bool) : ℝ := (outerSeq I (v.length + 1)).1.ε v
def outerκ (v : List Bool) : ℝ := (outerSeq I (v.length + 1)).1.κ v

theorem outer_good (v : List Bool) :
    0 < outerε I v ∧ 0 < outerκ I v ∧ outerε I v + outerκ I v < (1 / 3 : ℝ) ^ (v.length + 1) ∧
    TaggedOutput (I v) v (outerε I v) (outerκ I v) (outerW I v) (outerθ I v) :=
  (outerSeq I (v.length + 1)).2.1 v (Nat.lt_succ_self _)

theorem outerθ_eq_of_le (v : List Bool) {d : ℕ} (hd : v.length + 1 ≤ d) :
    (outerSeq I d).1.θ v = outerθ I v := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  exact (outerSeq_agree I v n).2.1

/-- **Segregation**: a shallower placed disk misses the radial window of every deeper gap. -/
theorem outer_cross (v v' : List Bool) (hlt : v'.length < v.length) (t' : I v') :
    Disjoint (placedDisk v' (outerθ I v' t')) (radialThickening v (outerε I v + outerκ I v)) := by
  have h := (outerSeq I (v.length + 1)).2.2 v v' (Nat.lt_succ_self _) hlt t'
  rw [outerθ_eq_of_le I v' (by omega : v'.length + 1 ≤ v.length + 1)] at h
  exact h

theorem outer_disk (v : List Bool) (t : I v) :
    SubinductionDisk v (outerκ I v) (outerW I v) (outerθ I v t) ∧ 0 ≤ outerW I v ∧
      outerW I v < gapHalfWidth v + outerε I v := by
  obtain ⟨-, -, -, hout⟩ := outer_good I v
  obtain ⟨hW1, hW2, -, -, hdisk, -⟩ := hout
  exact ⟨hdisk t, by linarith [gapHalfWidth_pos v], hW2⟩

/-- **The prototype outer induction** (Freedman 1982, pp. 407–409, properties (1)–(4)), for finite tag types `I v`:
widths, tolerances and heights for EVERY gap with
* the complete tagged producer output for each gap, with `ε v + κ v < (1/3)^(|v|+1)`;
* (1) every placed disk in `A − J`: radial coordinate in `(0, 1)`, outside `𝔅`, outside the future upper boxes;
* (2) placed disks of distinct gaps are disjoint;
* (3)/(4) the limit heights are jointly injective over all gaps and tags. -/
theorem exists_outer_family :
    ∃ (W : List Bool → ℝ) (θ : (v : List Bool) → I v → ℝ × ℝ → ℝ) (ε κ : List Bool → ℝ),
      (∀ v, 0 < ε v ∧ 0 < κ v ∧ ε v + κ v < (1 / 3 : ℝ) ^ (v.length + 1) ∧
        TaggedOutput (I v) v (ε v) (κ v) (W v) (θ v)) ∧
      (∀ v (t : I v), ∀ x ∈ placedDisk v (θ v t),
        x.2.1 ∈ Ioo 0 1 ∧ x ∉ middleThirdBoxes ∧ x ∉ futureUpperBoxes v) ∧
      (∀ v v' : List Bool, v ≠ v' → ∀ (t : I v) (t' : I v'),
        Disjoint (placedDisk v (θ v t)) (placedDisk v' (θ v' t'))) ∧
      InjOn (fun x : (Σ v, I v) × (ℝ × ℝ) => θ x.1.1 x.1.2 x.2) {x | x.2 ∈ hatchLimitSet} := by
  refine ⟨outerW I, outerθ I, outerε I, outerκ I, outer_good I, ?_, ?_, ?_⟩
  · -- (1)
    intro v t
    obtain ⟨hd, hW0, hWε⟩ := outer_disk I v t
    exact placedDisk_mem_A hd hW0 hWε (outer_good I v).2.2.1
  · -- (2)
    intro v v' hne t t'
    obtain ⟨hd, hW0, hWε⟩ := outer_disk I v t
    obtain ⟨hd', hW0', hWε'⟩ := outer_disk I v' t'
    have hpos : 0 < outerε I v + outerκ I v := by linarith [(outer_good I v).1, (outer_good I v).2.1]
    have hpos' : 0 < outerε I v' + outerκ I v' := by linarith [(outer_good I v').1, (outer_good I v').2.1]
    rcases lt_trichotomy v'.length v.length with hlt | heq | hgt
    · exact ((outer_cross I v v' hlt t').mono_right (placedDisk_subset_radialThickening hd hW0 hWε hpos)).symm
    · rw [Set.disjoint_left]
      intro x hx hx'
      exact Set.disjoint_left.1 (window_disjoint_of_sameDepth heq.symm hne (outer_good I v).2.2.1
        (outer_good I v').2.2.1) (placedDisk_height_mem_window hd hW0 hWε hx)
        (placedDisk_height_mem_window hd' hW0' hWε' hx')
    · exact (outer_cross I v' v hgt t).mono_right (placedDisk_subset_radialThickening hd' hW0' hWε' hpos')
  · -- (3)/(4)
    rintro ⟨⟨v, t⟩, p⟩ hp ⟨⟨v', t'⟩, p'⟩ hp' heq
    have heq' : outerθ I v t p = outerθ I v' t' p' := heq
    -- a shallower limit point never shares its height with a deeper disk
    have hcrossH : ∀ (u u' : List Bool) (s : I u) (s' : I u') (q q' : ℝ × ℝ), u'.length < u.length →
        q' ∈ hatchLimitSet → outerθ I u s q ≠ outerθ I u' s' q' := by
      intro u u' s s' q q' hlt hq' hqq
      obtain ⟨hd, hW0, hWε⟩ := outer_disk I u s
      have hpos : 0 < outerε I u + outerκ I u := by linarith [(outer_good I u).1, (outer_good I u).2.1]
      obtain ⟨h, z, hz, rfl, hall⟩ := hq'
      -- the placed shallower limit point
      have hmem : parentLift u'.length (heightLift (outerθ I u' s') (hatchHomeo h z)) ∈
          placedDisk u' (outerθ I u' s') :=
        ⟨_, ⟨hatchHomeo h z, hatchHomeo_mem_truncDisk h hz, rfl⟩, rfl⟩
      -- it lies in spatial stage `|u|`
      have hstage : spatialParent u'.length (spanMap (hatchHomeo h z)) ∈ rotStage u.length := by
        have h1 := hall (u.length - u'.length - 1)
        have h2 := (spatialParent_mem_rotStage_iff u'.length (u.length - u'.length - 1 + 1)
          (spanMap_mem_stageT_of_truncDisk (hatchHomeo_mem_truncDisk h hz))).2 h1
        rwa [show u'.length + (u.length - u'.length - 1 + 1) = u.length by omega] at h2
      -- its height is the deeper height, inside the deeper radial window
      have hw := hd.mem_window hW0 hWε q
      obtain ⟨a, ha, hya⟩ := exists_closedGap_near hpos
        (⟨by linarith [hw.1], by linarith [hw.2]⟩ :
          outerθ I u s q ∈ Ioo (leftEndpoint u - (outerε I u + outerκ I u)) (rightEndpoint u + (outerε I u + outerκ I u)))
      rw [hqq] at hya
      exact Set.disjoint_left.1 (outer_cross I u u' hlt s') hmem ⟨hstage, a, ha, hya⟩
    by_cases hvv : v = v'
    · -- one gap: the tagged joint injection
      subst hvv
      obtain ⟨-, -, -, hout⟩ := outer_good I v
      obtain ⟨-, -, -, -, -, hinj⟩ := hout
      have hpair := @hinj (t, p) hp (t', p') hp' heq'
      have ht : t = t' := congrArg Prod.fst hpair
      have hpp : p = p' := congrArg Prod.snd hpair
      subst ht
      subst hpp
      rfl
    · exfalso
      rcases lt_trichotomy v'.length v.length with hlt | hlen | hgt
      · exact hcrossH v v' t t' p p' hlt hp' heq'
      · obtain ⟨hd, hW0, hWε⟩ := outer_disk I v t
        obtain ⟨hd', hW0', hWε'⟩ := outer_disk I v' t'
        have w1 := hd.mem_window hW0 hWε p
        have w2 := hd'.mem_window hW0' hWε' p'
        rw [heq'] at w1
        exact Set.disjoint_left.1 (window_disjoint_of_sameDepth hlen.symm hvv (outer_good I v).2.2.1
          (outer_good I v').2.2.1) (⟨by linarith [w1.1], by linarith [w1.2]⟩ :
            outerθ I v' t' p' ∈ Ioo (leftEndpoint v - (outerε I v + outerκ I v))
              (rightEndpoint v + (outerε I v + outerκ I v)))
          (⟨by linarith [w2.1], by linarith [w2.2]⟩ :
            outerθ I v' t' p' ∈ Ioo (leftEndpoint v' - (outerε I v' + outerκ I v'))
              (rightEndpoint v' + (outerε I v' + outerκ I v')))
      · exact hcrossH v' v t' t p' p hgt hp heq'.symm

end OuterInduction

end Poincare4D.BingShrinking.Whitehead
