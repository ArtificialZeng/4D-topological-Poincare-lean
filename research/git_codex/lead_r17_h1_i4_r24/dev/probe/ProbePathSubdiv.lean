import I4UStage1R24

/-!
# Path Subdivision, Square Homotopy & Radial Disk Retraction (`I4UPathSubdiv`)

Reusable elementary topological lemmas (zero well-founded recursion, standard axioms only):
1. `linTime`, `segPath`, `segPath_concat`, `gridPt`, `path_subdivide_two_open`: Lebesgue-number
   subdivision of any path along a 2-set open cover.
2. `square_edges_homotopic`: in any continuous square `H : I × I → Z`, `(left) * (bottom) ≃ (top) * (right)`.
3. `disk_radial_retract`: radial strong deformation retraction of `(F ∪ f '' D) \ {f 0}` onto `F`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped unitInterval Classical

namespace Poincare4D.H1.Handle.I4U

section PathSubdiv

variable {Z : Type*} [TopologicalSpace Z]

def linTime (s t u : unitInterval) : unitInterval :=
  ⟨(1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ),
    ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr u.property.2) s.property.1) (mul_nonneg u.property.1 t.property.1),
     by nlinarith [u.property.1, u.property.2, s.property.2, t.property.2]⟩⟩

lemma linTime_cont (s t : unitInterval) : Continuous (linTime s t) :=
  (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
    (continuous_subtype_val.mul continuous_const)).subtype_mk _

def segPath {a b : Z} (γ : Path a b) (s t : unitInterval) : Path (γ s) (γ t) :=
  ⟨⟨fun u => γ (linTime s t u), γ.continuous.comp (linTime_cont s t)⟩,
    by simp [linTime], by simp [linTime]⟩

lemma segPath_concat {a b : Z} (γ : Path a b) (r s t : unitInterval) :
    ((segPath γ r s).trans (segPath γ s t)).Homotopic (segPath γ r t) := by
  let p1 : Path r s := ⟨⟨linTime r s, linTime_cont r s⟩, by simp [linTime], by simp [linTime]⟩
  let p2 : Path s t := ⟨⟨linTime s t, linTime_cont s t⟩, by simp [linTime], by simp [linTime]⟩
  let p12 : Path r t := p1.trans p2
  let q : Path r t := ⟨⟨linTime r t, linTime_cont r t⟩, by simp [linTime], by simp [linTime]⟩
  have hI : p12.Homotopic q :=
    ⟨{ toFun := fun p => linTime (p12 p.2) (q p.2) p.1
       continuous_toFun := (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
         (continuous_subtype_val.comp (p12.continuous.comp continuous_snd))).add
         ((continuous_subtype_val.comp continuous_fst).mul
           (continuous_subtype_val.comp (q.continuous.comp continuous_snd)))).subtype_mk _
       map_zero_left := fun u => Subtype.ext (by simp [linTime])
       map_one_left := fun u => Subtype.ext (by simp [linTime])
       prop' := fun v u hu => by
         rcases hu with rfl | rfl
         · apply Subtype.ext; change (1 - (v : ℝ)) * (p12 0 : ℝ) + (v : ℝ) * (q 0 : ℝ) = (p12 0 : ℝ)
           rw [p12.source, q.source]; ring
         · apply Subtype.ext; change (1 - (v : ℝ)) * (p12 1 : ℝ) + (v : ℝ) * (q 1 : ℝ) = (p12 1 : ℝ)
           rw [p12.target, q.target]; ring }⟩
  have hmap := hI.map ⟨γ, γ.continuous⟩
  have hL : p12.map γ.continuous = (segPath γ r s).trans (segPath γ s t) := by
    ext u; change γ ((p1.trans p2) u) = _; simp only [Path.trans_apply]; split_ifs <;> rfl
  rw [hL] at hmap; exact hmap

/-- In any continuous square `H : I × I → Z`, `(left edge) * (bottom edge) ≃ (top edge) * (right edge)`. -/
lemma square_edges_homotopic (H : C(unitInterval × unitInterval, Z)) :
    let eL : Path (H (0, 0)) (H (1, 0)) :=
      ⟨⟨fun t => H (t, 0), H.continuous.comp (continuous_id.prodMk continuous_const)⟩, rfl, rfl⟩
    let eB : Path (H (1, 0)) (H (1, 1)) :=
      ⟨⟨fun t => H (1, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩, rfl, rfl⟩
    let eT : Path (H (0, 0)) (H (0, 1)) :=
      ⟨⟨fun t => H (0, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩, rfl, rfl⟩
    let eR : Path (H (0, 1)) (H (1, 1)) :=
      ⟨⟨fun t => H (t, 1), H.continuous.comp (continuous_id.prodMk continuous_const)⟩, rfl, rfl⟩
    (eL.trans eB).Homotopic (eT.trans eR) := by
  let aL : Path ((0 : unitInterval), (0 : unitInterval)) (1, 0) :=
    ⟨⟨fun t => (t, 0), continuous_id.prodMk continuous_const⟩, rfl, rfl⟩
  let aB : Path ((1 : unitInterval), (0 : unitInterval)) (1, 1) :=
    ⟨⟨fun t => (1, t), continuous_const.prodMk continuous_id⟩, rfl, rfl⟩
  let aT : Path ((0 : unitInterval), (0 : unitInterval)) (0, 1) :=
    ⟨⟨fun t => (0, t), continuous_const.prodMk continuous_id⟩, rfl, rfl⟩
  let aR : Path ((0 : unitInterval), (1 : unitInterval)) (1, 1) :=
    ⟨⟨fun t => (t, 1), continuous_id.prodMk continuous_const⟩, rfl, rfl⟩
  let pL := aL.trans aB
  let pR := aT.trans aR
  have hsq : pL.Homotopic pR :=
    ⟨{ toFun := fun q => (linTime (pL q.2).1 (pR q.2).1 q.1, linTime (pL q.2).2 (pR q.2).2 q.1)
       continuous_toFun :=
         ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
           (continuous_subtype_val.comp (continuous_fst.comp (pL.continuous.comp continuous_snd)))).add
           ((continuous_subtype_val.comp continuous_fst).mul
             (continuous_subtype_val.comp (continuous_fst.comp (pR.continuous.comp continuous_snd))))).subtype_mk _).prodMk
         ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
           (continuous_subtype_val.comp (continuous_snd.comp (pL.continuous.comp continuous_snd)))).add
           ((continuous_subtype_val.comp continuous_fst).mul
             (continuous_subtype_val.comp (continuous_snd.comp (pR.continuous.comp continuous_snd))))).subtype_mk _)
       map_zero_left := fun u => Prod.ext (Subtype.ext (by simp [linTime])) (Subtype.ext (by simp [linTime]))
       map_one_left := fun u => Prod.ext (Subtype.ext (by simp [linTime])) (Subtype.ext (by simp [linTime]))
       prop' := fun v u hu => by
         rcases hu with rfl | rfl
         · apply Prod.ext <;> apply Subtype.ext <;> simp [linTime, pL, pR, aL, aT]
         · apply Prod.ext <;> apply Subtype.ext <;> simp [linTime, pL, pR, aB, aR] }⟩
  have hmap := hsq.map H
  have h1 : pL.map H.continuous =
      (⟨⟨fun t => H (t, 0), H.continuous.comp (continuous_id.prodMk continuous_const)⟩, rfl, rfl⟩ : Path (H (0, 0)) (H (1, 0))).trans
      ⟨⟨fun t => H (1, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩, rfl, rfl⟩ := by
    ext u; simp only [pL, Path.map_trans, Path.trans_apply]; split_ifs <;> rfl
  have h2 : pR.map H.continuous =
      (⟨⟨fun t => H (0, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩, rfl, rfl⟩ : Path (H (0, 0)) (H (0, 1))).trans
      ⟨⟨fun t => H (t, 1), H.continuous.comp (continuous_id.prodMk continuous_const)⟩, rfl, rfl⟩ := by
    ext u; simp only [pR, Path.map_trans, Path.trans_apply]; split_ifs <;> rfl
  rw [h1, h2] at hmap; exact hmap

def gridPt (N k : ℕ) : unitInterval :=
  ⟨min 1 ((k : ℝ) / N), le_min zero_le_one (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)), min_le_left _ _⟩

lemma gridPt_zero (N : ℕ) : gridPt N 0 = 0 := Subtype.ext (by simp [gridPt])
lemma gridPt_self {N : ℕ} (hN : 0 < N) : gridPt N N = 1 :=
  Subtype.ext (by simp [gridPt, (Nat.cast_pos.mpr hN).ne'])

lemma path_subdivide_two_open {a b : Z} (γ : Path a b) {U₁ U₂ : Set Z}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = univ) :
    ∃ N : ℕ, 0 < N ∧ ∀ k < N,
      (∀ u : unitInterval, segPath γ (gridPt N k) (gridPt N (k + 1)) u ∈ U₁) ∨
      (∀ u : unitInterval, segPath γ (gridPt N k) (gridPt N (k + 1)) u ∈ U₂) := by
  let c : Bool → Set unitInterval := fun b => if b then γ ⁻¹' U₁ else γ ⁻¹' U₂
  have hc : ∀ i, IsOpen (c i) := fun i => by cases i <;> [exact hU₂.preimage γ.continuous; exact hU₁.preimage γ.continuous]
  have hcov' : (univ : Set unitInterval) ⊆ ⋃ i, c i := fun t _ => by
    rcases (eq_univ_iff_forall.mp hcov (γ t)) with h1 | h2
    · exact mem_iUnion.mpr ⟨true, h1⟩
    · exact mem_iUnion.mpr ⟨false, h2⟩
  obtain ⟨δ, hδ0, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := unitInterval)) hc hcov'
  obtain ⟨N, hNlt⟩ := exists_nat_one_div_lt hδ0
  refine ⟨N + 1, Nat.succ_pos N, fun k hk => ?_⟩
  have hNpos : (0 : ℝ) < (N + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  obtain ⟨i, hi⟩ := hleb (gridPt (N + 1) k) (mem_univ _)
  have hsub (u : unitInterval) : linTime (gridPt (N + 1) k) (gridPt (N + 1) (k + 1)) u ∈ ball (gridPt (N + 1) k) δ := by
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
    have h1 : ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hk.le)
    have h2 : (((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hk)
    change |(1 - (u : ℝ)) * min 1 ((k : ℝ) / _) + (u : ℝ) * min 1 (((k + 1 : ℕ) : ℝ) / _) - min 1 ((k : ℝ) / _)| < δ
    rw [min_eq_right h1, min_eq_right h2]
    have hdiff : (1 - (u : ℝ)) * ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) +
        (u : ℝ) * (((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) - ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) =
        (u : ℝ) * (1 / ((N + 1 : ℕ) : ℝ)) := by push_cast; ring
    rw [hdiff, abs_of_nonneg (mul_nonneg u.property.1 (by positivity))]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) u.property.2) (by simpa using hNlt)
  cases i with
  | true => left; intro u; exact hi (hsub u)
  | false => right; intro u; exact hi (hsub u)

end PathSubdiv

section DiskRetract

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace Z] [T2Space Z]

theorem disk_radial_retract {F : Set Z} (hF : IsClosed F)
    (f : E → Z) (hf : Continuous f) (hinj : InjOn f (closedBall 0 1))
    (hb : f '' sphere 0 1 ⊆ F) (hd : f '' ball 0 1 ⊆ Fᶜ) :
    let K : Set Z := F ∪ f '' closedBall 0 1
    let U₁ : Set K := {z | z.val ≠ f 0}
    ∃ H : C(unitInterval × U₁, U₁),
      (∀ z : U₁, H (0, z) = z) ∧ (∀ z : U₁, (H (1, z)).val.val ∈ F) ∧
      (∀ t : unitInterval, ∀ z : U₁, z.val.val ∈ F → H (t, z) = z) ∧
      (∀ t : unitInterval, ∀ z : U₁, z.val.val ∈ f '' closedBall 0 1 →
        (H (t, z)).val.val ∈ f '' closedBall 0 1) := by
  intro K U₁
  have hcompD : IsCompact (closedBall (0 : E) 1) := isCompact_closedBall 0 1
  let eD : closedBall (0 : E) 1 ≃ₜ (f '' closedBall 0 1 : Set Z) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
      (fun v : closedBall (0 : E) 1 => (⟨f v.val, ⟨v.val, v.property, rfl⟩⟩ : (f '' closedBall 0 1 : Set Z)))
      ⟨fun a b hab => Subtype.ext (hinj a.property b.property (congrArg Subtype.val hab)),
       fun ⟨_, v, hv, rfl⟩ => ⟨⟨v, hv⟩, rfl⟩⟩) ((hf.comp continuous_subtype_val).subtype_mk _)
  have heD_symm (z : (f '' closedBall 0 1 : Set Z)) : f (eD.symm z).val = z.val :=
    congrArg Subtype.val (eD.apply_symm_apply z)
  have hv_pos (z : U₁) (hz : z.val.val ∈ f '' closedBall 0 1) : 0 < ‖(eD.symm ⟨z.val.val, hz⟩).val‖ := by
    by_contra hle; push Not at hle
    have h0 : (eD.symm ⟨z.val.val, hz⟩).val = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    exact z.property (by rw [← heD_symm ⟨z.val.val, hz⟩, h0])
  let Hfun (p : unitInterval × U₁) : U₁ :=
    if hz : p.2.val.val ∈ f '' closedBall 0 1 then
      let v := (eD.symm ⟨p.2.val.val, hz⟩).val
      let c : ℝ := (1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖v‖⁻¹
      have hp : 0 < ‖v‖ := hv_pos p.2 hz
      have h1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp (eD.symm _).property
      have hc0 : 0 ≤ c := add_nonneg (sub_nonneg.mpr p.1.property.2) (mul_nonneg p.1.property.1 (inv_nonneg.mpr hp.le))
      have hcn : ‖c • v‖ = (1 - (p.1 : ℝ)) * ‖v‖ + (p.1 : ℝ) := by
        rw [norm_smul, Real.norm_of_nonneg hc0]; dsimp only [c]; field_simp
      have hle : c • v ∈ closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff, hcn]; nlinarith [p.1.property.1, p.1.property.2]
      have hne0 : c • v ≠ 0 := by
        intro h0; have : ‖c • v‖ = 0 := by rw [h0, norm_zero]
        rw [hcn] at this; nlinarith [p.1.property.1, p.1.property.2]
      ⟨⟨f (c • v), Or.inr ⟨c • v, hle, rfl⟩⟩, fun heq =>
        hne0 (hinj hle (mem_closedBall_self zero_le_one) heq)⟩
    else p.2
  have hfix (t : unitInterval) (z : U₁) (hzF : z.val.val ∈ F) : Hfun (t, z) = z := by
    dsimp only [Hfun]; split_ifs with hz
    · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp (eD.symm ⟨z.val.val, hz⟩).property) with h1 | hlt
      · apply Subtype.ext; apply Subtype.ext
        change f (((1 - (t : ℝ)) + (t : ℝ) * ‖_‖⁻¹) • _) = z.val.val
        rw [h1, inv_one, mul_one, sub_add_cancel, one_smul]; exact heD_symm _
      · exact False.elim (hd ⟨_, mem_ball_zero_iff.mpr hlt, heD_symm _⟩ hzF)
    · rfl
  have hcont : Continuous Hfun := by
    let S1 : Set (unitInterval × U₁) := {p | p.2.val.val ∈ f '' closedBall 0 1}
    let S2 : Set (unitInterval × U₁) := {p | p.2.val.val ∈ F}
    refine continuousOn_univ.mp ((eq_univ_of_forall fun p => p.2.val.property.symm : S1 ∪ S2 = univ) ▸
      ContinuousOn.union_of_isClosed ?_ (continuous_snd.continuousOn.congr fun p hp => hfix p.1 p.2 hp)
        ((hcompD.image hf).isClosed.preimage (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
        (hF.preimage (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
    rw [continuousOn_iff_continuous_domRestrict]
    have hvc : Continuous (fun p : S1 => (eD.symm ⟨p.val.2.val.val, p.property⟩).val) :=
      continuous_subtype_val.comp (eD.symm.continuous.comp
        ((continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _))
    have htc : Continuous (fun p : S1 => (p.val.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hcv := (((continuous_const (y := (1 : ℝ))).sub htc).add
      (htc.mul ((continuous_norm.comp hvc).inv₀ fun p => (hv_pos p.val.2 p.property).ne'))).smul hvc
    refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ((hf.comp hcv).congr fun p => ?_))
    change f _ = (Hfun p.val).val.val; dsimp only [Hfun]
    rw [dite_eq_left (show p.val.2.val.val ∈ f '' closedBall 0 1 from p.property)]; rfl
  refine ⟨⟨Hfun, hcont⟩, fun z => ?_, fun z => ?_, hfix, fun t z hzD => ?_⟩
  · change Hfun (0, z) = z; dsimp only [Hfun]; split_ifs with hz
    · apply Subtype.ext; apply Subtype.ext
      change f (((1 - (0 : ℝ)) + (0 : ℝ) * _) • _) = z.val.val
      simp only [sub_zero, zero_mul, add_zero, one_smul]; exact heD_symm _
    · rfl
  · change (Hfun (1, z)).val.val ∈ F; dsimp only [Hfun]; split_ifs with hz
    · change f (((1 - (1 : ℝ)) + (1 : ℝ) * _) • _) ∈ F
      simp only [sub_self, one_mul, zero_add]
      exact hb ⟨_, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (hv_pos z hz).ne']), rfl⟩
    · exact z.val.property.resolve_right hz
  · change (Hfun (t, z)).val.val ∈ f '' closedBall 0 1; dsimp only [Hfun]; rw [dite_eq_left hzD]
    exact ⟨_, mem_closedBall_zero_iff.mpr (by
      have hp := hv_pos z hzD; have h1 := mem_closedBall_zero_iff.mp (eD.symm ⟨z.val.val, hzD⟩).property
      have hc0 : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) * ‖(eD.symm ⟨z.val.val, hzD⟩).val‖⁻¹ :=
        add_nonneg (sub_nonneg.mpr t.property.2) (mul_nonneg t.property.1 (inv_nonneg.mpr hp.le))
      rw [norm_smul, Real.norm_of_nonneg hc0]
      have : ((1 - (t : ℝ)) + (t : ℝ) * ‖(eD.symm ⟨z.val.val, hzD⟩).val‖⁻¹) *
        ‖(eD.symm ⟨z.val.val, hzD⟩).val‖ = (1 - (t : ℝ)) * ‖(eD.symm ⟨z.val.val, hzD⟩).val‖ + (t : ℝ) := by field_simp
      rw [this]; nlinarith [t.property.1, t.property.2]), rfl⟩

end DiskRetract

end Poincare4D.H1.Handle.I4U
