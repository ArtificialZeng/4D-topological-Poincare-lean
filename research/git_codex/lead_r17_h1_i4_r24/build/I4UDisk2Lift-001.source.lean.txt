import I4UPathSubdiv

/-!
# Path Lifting for 2-Disk Attachments (`I4UDisk2Lift`)

Proves UNCONDITIONALLY (zero Van Kampen, zero well-founded recursion, standard axioms only):
`disk2_attachment_lifts_paths`: attaching a closed 2-disk `D²` along `S¹` to a closed set `F`
lifts every path in `F ∪ D²` between points of `F` to a path in `F` homotopic rel endpoints
inside `F ∪ D²`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped unitInterval Classical

namespace Poincare4D.H1.Handle.I4U
open Poincare4D.H1.Handle

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z]

/-- Attaching a 2-disk `D²` along `S¹` to a closed set `F`: every path in `F ∪ D²` between points
of `F` lifts to a path in `F` homotopic rel endpoints inside `F ∪ D²`. -/
theorem disk2_attachment_lifts_paths {F : Set Z} (hF : IsClosed F)
    (f : Disk 2 → Z) (hf : Continuous f) (hinj : InjOn f (closedBall 0 1))
    (hb : f '' sphere 0 1 ⊆ F) (hd : f '' ball 0 1 ⊆ Fᶜ) :
    let K : Set Z := F ∪ f '' closedBall 0 1
    let incF : C(F, K) := ⟨fun y => ⟨y.val, Or.inl y.property⟩, continuous_subtype_val.subtype_mk _⟩
    ∀ (x y : F) (γ : Path (incF x) (incF y)),
      ∃ δ : Path x y, Path.Homotopic (δ.map incF.continuous) γ := by
  intro K incF x y γ
  let U₁ : Set K := {z | z.val ≠ f 0}
  let U₂ : Set K := {z | z.val ∈ f '' ball 0 1}
  have hU₁ : IsOpen U₁ := isOpen_ne.preimage continuous_subtype_val
  have hU₂ : IsOpen U₂ := by
    have hc : U₂ᶜ = {z : K | z.val ∈ F} := by
      ext z; simp only [U₂, mem_compl_iff, mem_ofPred_eq]; constructor
      · intro h; rcases z.property with hF' | ⟨v, hv, hfv⟩
        · exact hF'
        · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hv) with h1 | hlt
          · exact hfv ▸ hb ⟨v, mem_sphere_zero_iff_norm.mpr h1, rfl⟩
          · exact False.elim (h ⟨v, mem_ball_zero_iff.mpr hlt, hfv⟩)
      · rintro hzF ⟨v, hv, hfv⟩; exact hd ⟨v, hv, hfv⟩ hzF
    exact isClosed_compl_iff.mp (hc ▸ hF.preimage continuous_subtype_val)
  have hcov : U₁ ∪ U₂ = univ := eq_univ_of_forall fun z =>
    if h : z.val = f 0 then Or.inr ⟨0, mem_ball_self zero_lt_one, h.symm⟩ else Or.inl h
  obtain ⟨Hrad, hH0, hH1, hHfix, hHD⟩ := disk_radial_retract hF f hf hinj hb hd
  obtain ⟨N, hN0, hsub⟩ := path_subdivide_two_open γ hU₁ hU₂ hcov
  have hS1_conn : PathConnectedSpace (sphere (0 : Disk 2) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 zero_le_one)
  let e0 : Disk 2 := PiLp.single 2 ⟨0, by decide⟩ (1 : ℝ)
  have he0S : e0 ∈ sphere (0 : Disk 2) 1 := by simp [e0, PiLp.norm_single]
  have radData (z : K) : ∃ (q : F) (p : Path z (incF q)),
      (z.val ∈ F → q.val = z.val ∧ ∀ t, p t = z) ∧
      (z.val ∈ f '' closedBall 0 1 → ∀ t, (p t).val ∈ f '' closedBall 0 1) ∧
      (∀ hz : z ∈ U₁, q.val = (Hrad (1, ⟨z, hz⟩)).val.val ∧ ∀ t, p t = (Hrad (t, ⟨z, hz⟩)).val) := by
    by_cases hz : z ∈ U₁
    · refine ⟨⟨(Hrad (1, ⟨z, hz⟩)).val.val, hH1 ⟨z, hz⟩⟩,
        ⟨⟨fun t => (Hrad (t, ⟨z, hz⟩)).val, continuous_subtype_val.comp (Hrad.continuous.comp (continuous_id.prodMk continuous_const))⟩,
          congrArg Subtype.val (hH0 ⟨z, hz⟩), Subtype.ext rfl⟩,
        fun hzF => ⟨congrArg (fun w : U₁ => w.val.val) (hHfix 1 ⟨z, hz⟩ hzF), fun t => congrArg Subtype.val (hHfix t ⟨z, hz⟩ hzF)⟩,
        fun hzD t => hHD t ⟨z, hz⟩ hzD, fun _ => ⟨rfl, fun _ => rfl⟩⟩
    · have hz0 : z.val = f 0 := not_not.mp hz
      refine ⟨⟨f e0, hb ⟨e0, he0S, rfl⟩⟩,
        ⟨⟨fun t => ⟨f ((t : ℝ) • e0), Or.inr ⟨_, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg t.property.1, mem_sphere_zero_iff_norm.mp he0S, mul_one]; exact t.property.2), rfl⟩⟩,
          (hf.comp (continuous_subtype_val.smul continuous_const)).subtype_mk _⟩,
          Subtype.ext (by simp [hz0]), Subtype.ext (by simp [incF])⟩,
        fun hzF => False.elim (hd ⟨0, mem_ball_self zero_lt_one, hz0.symm⟩ hzF), fun _ t => ⟨_, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg t.property.1, mem_sphere_zero_iff_norm.mp he0S, mul_one]; exact t.property.2), rfl⟩,
        fun hz' => False.elim (hz hz')⟩
  choose qF radP hradF hradD hradU1 using radData
  let eD : closedBall (0 : Disk 2) 1 ≃ₜ (f '' closedBall 0 1 : Set Z) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
      (fun v : closedBall (0 : Disk 2) 1 => (⟨f v.val, ⟨v.val, v.property, rfl⟩⟩ : (f '' closedBall 0 1 : Set Z)))
      ⟨fun a b hab => Subtype.ext (hinj a.property b.property (congrArg Subtype.val hab)),
       fun ⟨_, v, hv, rfl⟩ => ⟨⟨v, hv⟩, rfl⟩⟩) ((hf.comp continuous_subtype_val).subtype_mk _)
  have step (k : ℕ) (hk : k < N) : ∃ τ : Path (qF (γ (gridPt N k))) (qF (γ (gridPt N (k + 1)))),
      Path.Homotopic ((radP (γ (gridPt N k))).trans (τ.map incF.continuous))
        ((segPath γ (gridPt N k) (gridPt N (k + 1))).trans (radP (γ (gridPt N (k + 1))))) := by
    let seg := segPath γ (gridPt N k) (gridPt N (k + 1))
    rcases hsub k hk with h1 | h2
    · have h0U : γ (gridPt N k) ∈ U₁ := seg.source ▸ h1 0
      have h1U : γ (gridPt N (k + 1)) ∈ U₁ := seg.target ▸ h1 1
      let τ : Path (qF (γ (gridPt N k))) (qF (γ (gridPt N (k + 1)))) :=
        ⟨⟨fun u => ⟨(Hrad (1, ⟨seg u, h1 u⟩)).val.val, hH1 _⟩,
          (continuous_subtype_val.comp (continuous_subtype_val.comp (Hrad.continuous.comp
            (continuous_const.prodMk (seg.continuous.subtype_mk h1))))).subtype_mk _⟩,
          Subtype.ext (by
            change (Hrad (1, ⟨seg 0, h1 0⟩)).val.val = (qF (γ (gridPt N k))).val
            rw [(hradU1 _ h0U).1]
            exact congrArg (fun z : U₁ => (Hrad (1, z)).val.val) (Subtype.ext seg.source)),
          Subtype.ext (by
            change (Hrad (1, ⟨seg 1, h1 1⟩)).val.val = (qF (γ (gridPt N (k + 1)))).val
            rw [(hradU1 _ h1U).1]
            exact congrArg (fun z : U₁ => (Hrad (1, z)).val.val) (Subtype.ext seg.target))⟩
      refine ⟨τ, ?_⟩
      let Hsq : C(unitInterval × unitInterval, K) :=
        ⟨fun p => (Hrad (p.1, ⟨seg p.2, h1 p.2⟩)).val,
          continuous_subtype_val.comp (Hrad.continuous.comp (continuous_fst.prodMk
            ((seg.continuous.comp continuous_snd).subtype_mk fun p => h1 p.2)))⟩
      have hsq := square_edges_homotopic Hsq
      have h00 : γ (gridPt N k) = Hsq (0, 0) := ((congrArg Subtype.val (hH0 _)).trans seg.source).symm
      have h11 : incF (qF (γ (gridPt N (k + 1)))) = Hsq (1, 1) :=
        Subtype.ext (by
          change (qF (γ (gridPt N (k + 1)))).val = (Hrad (1, ⟨seg 1, h1 1⟩)).val.val
          rw [(hradU1 _ h1U).1]
          exact congrArg (fun z : U₁ => (Hrad (1, z)).val.val) (Subtype.ext seg.target.symm))
      have hcast := hsq.pathCast h00 h11
      have hL : ((⟨⟨fun t => Hsq (t, 0), Hsq.continuous.comp (continuous_id.prodMk continuous_const)⟩, rfl, rfl⟩ :
          Path (Hsq (0, 0)) (Hsq (1, 0))).trans
          ⟨⟨fun t => Hsq (1, t), Hsq.continuous.comp (continuous_const.prodMk continuous_id)⟩, rfl, rfl⟩).cast h00 h11 =
          (radP (γ (gridPt N k))).trans (τ.map incF.continuous) := by
        apply Path.ext; funext t; simp only [Path.cast_coe, Path.trans_apply]; split_ifs
        · rw [(hradU1 _ h0U).2]; exact congrArg (fun z : U₁ => (Hrad (_, z)).val) (Subtype.ext seg.source)
        · rfl
      have hR : ((⟨⟨fun t => Hsq (0, t), Hsq.continuous.comp (continuous_const.prodMk continuous_id)⟩, rfl, rfl⟩ :
          Path (Hsq (0, 0)) (Hsq (0, 1))).trans
          ⟨⟨fun t => Hsq (t, 1), Hsq.continuous.comp (continuous_id.prodMk continuous_const)⟩, rfl, rfl⟩).cast h00 h11 =
          seg.trans (radP (γ (gridPt N (k + 1)))) := by
        apply Path.ext; funext t; simp only [Path.cast_coe, Path.trans_apply]; split_ifs
        · exact congrArg Subtype.val (hH0 ⟨seg _, h1 _⟩)
        · rw [(hradU1 _ h1U).2]; exact congrArg (fun z : U₁ => (Hrad (_, z)).val) (Subtype.ext seg.target)
      rw [← hL, ← hR]; exact hcast
    · have h0D : (γ (gridPt N k)).val ∈ f '' closedBall 0 1 := image_mono ball_subset_closedBall (seg.source ▸ h2 0)
      have h1D : (γ (gridPt N (k + 1))).val ∈ f '' closedBall 0 1 := image_mono ball_subset_closedBall (seg.target ▸ h2 1)
      have hq0D : (qF (γ (gridPt N k))).val ∈ f '' closedBall 0 1 := by
        have := hradD _ h0D 1; rwa [(radP _).target] at this
      have hq1D : (qF (γ (gridPt N (k + 1)))).val ∈ f '' closedBall 0 1 := by
        have := hradD _ h1D 1; rwa [(radP _).target] at this
      have memS (q : F) (hqD : q.val ∈ f '' closedBall 0 1) : (eD.symm ⟨q.val, hqD⟩).val ∈ sphere (0 : Disk 2) 1 := by
        rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp (eD.symm ⟨q.val, hqD⟩).property) with h1 | hlt
        · exact mem_sphere_zero_iff_norm.mpr h1
        · exact False.elim (hd ⟨_, mem_ball_zero_iff.mpr hlt, congrArg Subtype.val (eD.apply_symm_apply _)⟩ q.property)
      obtain ⟨pS⟩ := PathConnectedSpace.joined (⟨_, memS _ hq0D⟩ : sphere (0 : Disk 2) 1) ⟨_, memS _ hq1D⟩
      let τ : Path (qF (γ (gridPt N k))) (qF (γ (gridPt N (k + 1)))) :=
        ⟨⟨fun t => ⟨f (pS t).val, hb ⟨_, (pS t).property, rfl⟩⟩,
          (hf.comp (continuous_subtype_val.comp pS.continuous)).subtype_mk _⟩,
          Subtype.ext (by change f (pS 0).val = _; rw [pS.source]; exact congrArg Subtype.val (eD.apply_symm_apply _)),
          Subtype.ext (by change f (pS 1).val = _; rw [pS.target]; exact congrArg Subtype.val (eD.apply_symm_apply _))⟩
      refine ⟨τ, ?_⟩
      let L := (radP (γ (gridPt N k))).trans (τ.map incF.continuous)
      let R := seg.trans (radP (γ (gridPt N (k + 1))))
      have hLD (t : unitInterval) : (L t).val ∈ f '' closedBall 0 1 := by
        dsimp only [L]; rw [Path.trans_apply]; split_ifs
        · exact hradD _ h0D _
        · exact ⟨_, sphere_subset_closedBall (pS _).property, rfl⟩
      have hRD (t : unitInterval) : (R t).val ∈ f '' closedBall 0 1 := by
        dsimp only [R]; rw [Path.trans_apply]; split_ifs
        · exact image_mono ball_subset_closedBall (h2 _)
        · exact hradD _ h1D _
      let vL (t : unitInterval) : Disk 2 := (eD.symm ⟨(L t).val, hLD t⟩).val
      let vR (t : unitInterval) : Disk 2 := (eD.symm ⟨(R t).val, hRD t⟩).val
      have hvL_c : Continuous vL := continuous_subtype_val.comp (eD.symm.continuous.comp ((continuous_subtype_val.comp L.continuous).subtype_mk hLD))
      have hvR_c : Continuous vR := continuous_subtype_val.comp (eD.symm.continuous.comp ((continuous_subtype_val.comp R.continuous).subtype_mk hRD))
      have hconv (s t : unitInterval) : (1 - (s : ℝ)) • vL t + (s : ℝ) • vR t ∈ closedBall (0 : Disk 2) 1 :=
        convex_closedBall 0 1 (eD.symm _).property (eD.symm _).property (sub_nonneg.mpr s.property.2) s.property.1 (sub_add_cancel 1 (s : ℝ))
      exact ⟨{ toFun := fun p => ⟨f ((1 - (p.1 : ℝ)) • vL p.2 + (p.1 : ℝ) • vR p.2), Or.inr ⟨_, hconv p.1 p.2, rfl⟩⟩
               continuous_toFun := (hf.comp (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
                 (hvL_c.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul (hvR_c.comp continuous_snd)))).subtype_mk _
               map_zero_left := fun t => Subtype.ext (by
                 change f ((1 - (0 : ℝ)) • vL t + (0 : ℝ) • vR t) = (L t).val
                 simp only [sub_zero, one_smul, zero_smul, add_zero]
                 exact congrArg Subtype.val (eD.apply_symm_apply ⟨(L t).val, hLD t⟩))
               map_one_left := fun t => Subtype.ext (by
                 change f ((1 - (1 : ℝ)) • vL t + (1 : ℝ) • vR t) = (R t).val
                 simp only [sub_self, zero_smul, one_smul, zero_add]
                 exact congrArg Subtype.val (eD.apply_symm_apply ⟨(R t).val, hRD t⟩))
               prop' := fun s t ht => Subtype.ext (by
                 have heq : vL t = vR t := by
                   rcases ht with rfl | rfl
                   · exact congrArg (fun w : closedBall (0 : Disk 2) 1 => w.val) (congrArg eD.symm (Subtype.ext (congrArg (fun z : K => z.val) (L.source.trans R.source.symm))))
                   · exact congrArg (fun w : closedBall (0 : Disk 2) 1 => w.val) (congrArg eD.symm (Subtype.ext (congrArg (fun z : K => z.val) (L.target.trans R.target.symm))))
                 change f ((1 - (s : ℝ)) • vL t + (s : ℝ) • vR t) = (L t).val
                 rw [← heq, ← add_smul, sub_add_cancel, one_smul]; exact congrArg Subtype.val (eD.apply_symm_apply _)) }⟩
  have hind : ∀ k ≤ N, ∃ δ : Path (qF (γ (gridPt N 0))) (qF (γ (gridPt N k))),
      Path.Homotopic ((radP (γ (gridPt N 0))).trans (δ.map incF.continuous))
        ((segPath γ (gridPt N 0) (gridPt N k)).trans (radP (γ (gridPt N k)))) := by
    intro k; induction k with
    | zero =>
      intro _; refine ⟨Path.refl _, ?_⟩
      have h0 : segPath γ (gridPt N 0) (gridPt N 0) = Path.refl _ :=
        Path.ext (funext fun u => congrArg γ (Subtype.ext (by simp [linTime]; ring)))
      rw [h0]; exact (Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans _).symm
    | succ k ih =>
      intro hk
      obtain ⟨δ₁, hδ₁⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨τ, hτ⟩ := step k (Nat.lt_of_succ_le hk)
      refine ⟨δ₁.trans τ, Path.Homotopic.Quotient.eq.mp ?_⟩
      have h1 := Path.Homotopic.Quotient.eq.mpr hδ₁
      have h2 := Path.Homotopic.Quotient.eq.mpr hτ
      have hcat := Path.Homotopic.Quotient.eq.mpr (segPath_concat γ (gridPt N 0) (gridPt N k) (gridPt N (k + 1)))
      simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans] at h1 h2 hcat ⊢
      rw [← Path.Homotopic.Quotient.trans_assoc, h1, Path.Homotopic.Quotient.trans_assoc, h2,
        ← Path.Homotopic.Quotient.trans_assoc, hcat]
  obtain ⟨δ₀, hδ₀⟩ := hind N le_rfl
  have hγ0 : γ (gridPt N 0) = incF x := by rw [gridPt_zero, γ.source]
  have hγN : γ (gridPt N N) = incF y := by rw [gridPt_self hN0, γ.target]
  have hqx : qF (γ (gridPt N 0)) = x :=
    Subtype.ext ((hradF _ (hγ0.symm ▸ x.property)).1.trans (congrArg Subtype.val hγ0))
  have hqy : qF (γ (gridPt N N)) = y :=
    Subtype.ext ((hradF _ (hγN.symm ▸ y.property)).1.trans (congrArg Subtype.val hγN))
  refine ⟨δ₀.cast hqx.symm hqy.symm, ?_⟩
  have hcast := hδ₀.pathCast hγ0.symm (congrArg incF hqy.symm)
  have hL2 : ((radP (γ (gridPt N 0))).trans (δ₀.map incF.continuous)).cast hγ0.symm (congrArg incF hqy.symm) =
      ((Path.refl (incF x)).trans ((δ₀.cast hqx.symm hqy.symm).map incF.continuous)) := by
    apply Path.ext; funext t; simp only [Path.cast_coe, Path.trans_apply]; split_ifs
    · exact ((hradF _ (hγ0.symm ▸ x.property)).2 _).trans hγ0
    · rfl
  have hR2 : ((segPath γ (gridPt N 0) (gridPt N N)).trans (radP (γ (gridPt N N)))).cast hγ0.symm (congrArg incF hqy.symm) =
      γ.trans (Path.refl (incF y)) := by
    apply Path.ext; funext t; simp only [Path.cast_coe, Path.trans_apply]; split_ifs
    · change γ (linTime (gridPt N 0) (gridPt N N) _) = γ _; congr 1; apply Subtype.ext
      rw [gridPt_zero, gridPt_self hN0]; simp [linTime]
    · exact ((hradF _ (hγN.symm ▸ y.property)).2 _).trans hγN
  rw [hL2, hR2] at hcast
  exact (Path.Homotopic.refl_trans _).symm.trans (hcast.trans (Path.Homotopic.trans_refl _))

end Poincare4D.H1.Handle.I4U
