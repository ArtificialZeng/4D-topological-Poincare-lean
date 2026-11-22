import I4UPathSubdiv

/-!
# Path Straightening for 1-Disk Attachments (`I4UDisk1Straighten`)

Proves UNCONDITIONALLY (pure structural recursion, zero well-founded recursion, standard axioms):
`disk1_attachment_straightens_paths`: attaching a closed 1-disk `D¹ ⊆ S` along `S⁰ ⊆ F ∩ S` to a
closed set `F ⊆ Z` preserves path-straightening into `S` for every path in `F ∪ D¹` between
points of `S`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped unitInterval Classical

namespace Poincare4D.H1.Handle.I4U
open Poincare4D.H1.Handle

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z]

private def scanU1 (P : ℕ → Prop) (a d : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x) (fun _ ih x => if P x then ih (x + 1) else x) d a

private lemma scanU1_zero (P : ℕ → Prop) (a : ℕ) : scanU1 P a 0 = a := rfl

private lemma scanU1_succ (P : ℕ → Prop) (a d : ℕ) :
    scanU1 P a (d + 1) = if P a then scanU1 P (a + 1) d else a := rfl

private lemma scanU1_ge (P : ℕ → Prop) : ∀ d a, a ≤ scanU1 P a d := by
  intro d; induction d with
  | zero => intro _; exact le_rfl
  | succ d ih =>
    intro a; rw [scanU1_succ]; split_ifs
    · exact le_trans (Nat.le_succ a) (ih (a + 1))
    · exact le_rfl

private lemma scanU1_le (P : ℕ → Prop) : ∀ d a, scanU1 P a d ≤ a + d := by
  intro d; induction d with
  | zero => intro _; exact le_rfl
  | succ d ih =>
    intro a; rw [scanU1_succ]; split_ifs
    · exact le_trans (ih (a + 1)) (by omega)
    · omega

private lemma scanU1_all (P : ℕ → Prop) : ∀ d a j, a ≤ j → j < scanU1 P a d → P j := by
  intro d; induction d with
  | zero => intro _ _ h1 h2; rw [scanU1_zero] at h2; omega
  | succ d ih =>
    intro a j h1 h2; rw [scanU1_succ] at h2; split_ifs at h2 with ha
    · rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact ha
      · exact ih (a + 1) j hlt h2
    · omega

private lemma scanU1_stop (P : ℕ → Prop) : ∀ d a, scanU1 P a d < a + d → ¬ P (scanU1 P a d) := by
  intro d; induction d with
  | zero => intro _ h; rw [scanU1_zero] at h; omega
  | succ d ih =>
    intro a h; rw [scanU1_succ] at h ⊢; split_ifs with ha
    · rw [ite_eq_left ha] at h; exact ih (a + 1) (by omega)
    · exact ha

/-- Attaching a 1-disk `D¹ ⊆ S` along `S⁰ ⊆ F ∩ S` to a closed set `F`: if every path in `F`
between points of `S` straightens into `S` inside `Z`, then every path in `F ∪ D¹` between points
of `S` straightens into `S` inside `Z`. -/
theorem disk1_attachment_straightens_paths {F S : Set Z} (hF : IsClosed F)
    (f : Disk 1 → Z) (hf : Continuous f) (hinj : InjOn f (closedBall 0 1))
    (hb : f '' sphere 0 1 ⊆ F ∩ S) (hd : f '' ball 0 1 ⊆ Fᶜ)
    (hDS : f '' closedBall 0 1 ⊆ S)
    (hFstr : ∀ (x y : S) (p : Path x.val y.val), (∀ t, p t ∈ F) →
      ∃ δ : Path x y, Path.Homotopic p (δ.map continuous_subtype_val)) :
    ∀ (x y : S) (γ : Path x.val y.val), (∀ t, γ t ∈ F ∪ f '' closedBall 0 1) →
      ∃ δ : Path x y, Path.Homotopic γ (δ.map continuous_subtype_val) := by
  intro x y γ hγK
  let K : Set Z := F ∪ f '' closedBall 0 1
  let γK : Path (⟨x.val, γ.source ▸ hγK 0⟩ : K) ⟨y.val, γ.target ▸ hγK 1⟩ :=
    ⟨⟨fun t => ⟨γ t, hγK t⟩, γ.continuous.subtype_mk hγK⟩, Subtype.ext γ.source, Subtype.ext γ.target⟩
  let U₁ : Set K := {z | z.val ≠ f 0}
  let U₂ : Set K := {z | z.val ∈ f '' ball 0 1}
  have hU₁ : IsOpen U₁ := isOpen_ne.preimage continuous_subtype_val
  have hU₂ : IsOpen U₂ := by
    have hc : U₂ᶜ = {z : K | z.val ∈ F} := by
      ext z; simp only [U₂, mem_compl_iff, mem_ofPred_eq]; constructor
      · intro h; rcases z.property with hF' | ⟨v, hv, hfv⟩
        · exact hF'
        · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hv) with h1 | hlt
          · exact hfv ▸ (hb ⟨v, mem_sphere_zero_iff_norm.mpr h1, rfl⟩).1
          · exact False.elim (h ⟨v, mem_ball_zero_iff.mpr hlt, hfv⟩)
      · rintro hzF ⟨v, hv, hfv⟩; exact hd ⟨v, hv, hfv⟩ hzF
    exact isClosed_compl_iff.mp (hc ▸ hF.preimage continuous_subtype_val)
  have hcov : U₁ ∪ U₂ = univ := eq_univ_of_forall fun z =>
    if h : z.val = f 0 then Or.inr ⟨0, mem_ball_self zero_lt_one, h.symm⟩ else Or.inl h
  obtain ⟨Hrad, hH0, hH1, hHfix, hHD⟩ := disk_radial_retract hF f hf hinj (hb.trans inter_subset_left) hd
  obtain ⟨N, hN0, hsub⟩ := path_subdivide_two_open γK hU₁ hU₂ hcov
  let isU1 (k : ℕ) : Prop := ∀ u : unitInterval, segPath γK (gridPt N k) (gridPt N (k + 1)) u ∈ U₁
  have hradS (z : U₁) (hzS : z.val.val ∈ S) (t : unitInterval) : (Hrad (t, z)).val.val ∈ S := by
    rcases z.val.property with hzF | hzD
    · rw [hHfix t z hzF]; exact hzS
    · exact hDS (hHD t z hzD)
  let radZ (z : U₁) : Path z.val.val (Hrad (1, z)).val.val :=
    ⟨⟨fun t => (Hrad (t, z)).val.val,
      continuous_subtype_val.comp (continuous_subtype_val.comp
        (Hrad.continuous.comp (continuous_id.prodMk continuous_const)))⟩,
      congrArg (fun w : U₁ => w.val.val) (hH0 z), rfl⟩
  -- Straighten a contiguous run `[a, c]` of `U₁`-intervals with endpoints in `S`
  have runU1 (a c : ℕ) (hac : a ≤ c) (hcN : c ≤ N)
      (hall : ∀ j, a ≤ j → j < c → isU1 j)
      (haS : γ (gridPt N a) ∈ S) (hcS : γ (gridPt N c) ∈ S) :
      ∃ δ : Path (⟨γ (gridPt N a), haS⟩ : S) ⟨γ (gridPt N c), hcS⟩,
        Path.Homotopic (segPath γ (gridPt N a) (gridPt N c)) (δ.map continuous_subtype_val) := by
    rcases eq_or_lt_of_le hac with rfl | hlt
    · refine ⟨Path.refl _, ?_⟩
      have heq : segPath γ (gridPt N a) (gridPt N a) = Path.refl _ :=
        Path.ext (funext fun u => congrArg γ (Subtype.ext (by simp [linTime]; ring)))
      rw [heq]; exact Path.Homotopic.refl _
    have haU : γK (gridPt N a) ∈ U₁ := by
      have := hall a le_rfl hlt 0; simpa [segPath, linTime] using this
    have hcU : γK (gridPt N c) ∈ U₁ := by
      have h1 := hall (c - 1) (by omega) (by omega) 1
      have hcc : c - 1 + 1 = c := by omega
      rw [hcc] at h1; simpa [segPath, linTime] using h1
    have hrun : ∀ d, a + d ≤ c → ∀ (hdU : γK (gridPt N (a + d)) ∈ U₁),
        ∃ τ : Path (Hrad (1, ⟨γK (gridPt N a), haU⟩)).val.val
            (Hrad (1, ⟨γK (gridPt N (a + d)), hdU⟩)).val.val,
          (∀ t, τ t ∈ F) ∧
          Path.Homotopic ((radZ ⟨γK (gridPt N a), haU⟩).trans τ)
            ((segPath γ (gridPt N a) (gridPt N (a + d))).trans
              (radZ ⟨γK (gridPt N (a + d)), hdU⟩)) := by
      intro d; induction d with
      | zero =>
        intro _ hdU
        have hEq : (⟨γK (gridPt N (a + 0)), hdU⟩ : U₁) = ⟨γK (gridPt N a), haU⟩ := rfl
        refine ⟨Path.refl _, fun _ => hH1 _, ?_⟩
        have h0 : segPath γ (gridPt N a) (gridPt N a) = Path.refl _ :=
          Path.ext (funext fun u => congrArg γ (Subtype.ext (by simp [linTime]; ring)))
        change Path.Homotopic ((radZ ⟨γK (gridPt N a), haU⟩).trans (Path.refl _))
          ((segPath γ (gridPt N a) (gridPt N a)).trans (radZ ⟨γK (gridPt N a), haU⟩))
        rw [h0]; exact (Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans _).symm
      | succ d ih =>
        intro had hdU
        have hstepU : isU1 (a + d) := hall (a + d) (by omega) (by omega)
        have h0U : γK (gridPt N (a + d)) ∈ U₁ := by
          have := hstepU 0; simpa [segPath, linTime] using this
        obtain ⟨τ₁, hτ₁F, hτ₁⟩ := ih (by omega) h0U
        let segK := segPath γK (gridPt N (a + d)) (gridPt N (a + d + 1))
        let τ₂ : Path (Hrad (1, ⟨γK (gridPt N (a + d)), h0U⟩)).val.val
            (Hrad (1, ⟨γK (gridPt N (a + d + 1)), hdU⟩)).val.val :=
          ⟨⟨fun u => (Hrad (1, ⟨segK u, hstepU u⟩)).val.val,
            continuous_subtype_val.comp (continuous_subtype_val.comp (Hrad.continuous.comp
              (continuous_const.prodMk (segK.continuous.subtype_mk hstepU))))⟩,
            congrArg (fun z : U₁ => (Hrad (1, z)).val.val) (Subtype.ext segK.source),
            congrArg (fun z : U₁ => (Hrad (1, z)).val.val) (Subtype.ext segK.target)⟩
        let Hsq : C(unitInterval × unitInterval, Z) :=
          ⟨fun p => (Hrad (p.1, ⟨segK p.2, hstepU p.2⟩)).val.val,
            continuous_subtype_val.comp (continuous_subtype_val.comp (Hrad.continuous.comp
              (continuous_fst.prodMk ((segK.continuous.comp continuous_snd).subtype_mk fun p => hstepU p.2))))⟩
        have h00 : γ (gridPt N (a + d)) = Hsq (0, 0) :=
          ((congrArg (fun w : U₁ => w.val.val) (hH0 ⟨segK 0, hstepU 0⟩)).trans
            (congrArg (fun z : K => z.val) segK.source)).symm
        have h11 : (Hrad (1, ⟨γK (gridPt N (a + d + 1)), hdU⟩)).val.val = Hsq (1, 1) :=
          congrArg (fun z : U₁ => (Hrad (1, z)).val.val) (Subtype.ext segK.target.symm)
        have hsq := (square_edges_homotopic Hsq).pathCast h00 h11
        have hL : ((⟨⟨fun t => Hsq (t, 0), Hsq.continuous.comp (continuous_id.prodMk continuous_const)⟩, rfl, rfl⟩ :
            Path (Hsq (0, 0)) (Hsq (1, 0))).trans
            ⟨⟨fun t => Hsq (1, t), Hsq.continuous.comp (continuous_const.prodMk continuous_id)⟩, rfl, rfl⟩).cast h00 h11 =
            (radZ ⟨γK (gridPt N (a + d)), h0U⟩).trans τ₂ := by
          apply Path.ext; funext t; simp only [Path.cast_coe, Path.trans_apply]; split_ifs
          · exact congrArg (fun z : U₁ => (Hrad (_, z)).val.val) (Subtype.ext segK.source)
          · rfl
        have hR : ((⟨⟨fun t => Hsq (0, t), Hsq.continuous.comp (continuous_const.prodMk continuous_id)⟩, rfl, rfl⟩ :
            Path (Hsq (0, 0)) (Hsq (0, 1))).trans
            ⟨⟨fun t => Hsq (t, 1), Hsq.continuous.comp (continuous_id.prodMk continuous_const)⟩, rfl, rfl⟩).cast h00 h11 =
            (segPath γ (gridPt N (a + d)) (gridPt N (a + d + 1))).trans
              (radZ ⟨γK (gridPt N (a + d + 1)), hdU⟩) := by
          apply Path.ext; funext t; simp only [Path.cast_coe, Path.trans_apply]; split_ifs
          · exact congrArg (fun w : U₁ => w.val.val) (hH0 ⟨segK _, hstepU _⟩)
          · exact congrArg (fun z : U₁ => (Hrad (_, z)).val.val) (Subtype.ext segK.target)
        rw [hL, hR] at hsq
        refine ⟨τ₁.trans τ₂, fun t => by rw [Path.trans_apply]; split_ifs; exact hτ₁F _; exact hH1 _,
          Path.Homotopic.Quotient.eq.mp ?_⟩
        have h1 := Path.Homotopic.Quotient.eq.mpr hτ₁
        have h2 := Path.Homotopic.Quotient.eq.mpr hsq
        have hcat := Path.Homotopic.Quotient.eq.mpr
          (segPath_concat γ (gridPt N a) (gridPt N (a + d)) (gridPt N (a + d + 1)))
        simp only [Path.Homotopic.Quotient.mk_trans] at h1 h2 hcat ⊢
        rw [← Path.Homotopic.Quotient.trans_assoc, h1, Path.Homotopic.Quotient.trans_assoc, h2,
          ← Path.Homotopic.Quotient.trans_assoc, hcat]; rfl
    have hca : a + (c - a) = c := by omega
    obtain ⟨τ0, hτ0F, hτ0⟩ := hrun (c - a) (by omega) (hca.symm ▸ hcU)
    have hqa_eq : (Hrad (1, ⟨γK (gridPt N c), hcU⟩)).val.val =
        (Hrad (1, ⟨γK (gridPt N (a + (c - a))), hca.symm ▸ hcU⟩)).val.val :=
      congrArg (fun z : U₁ => (Hrad (1, z)).val.val)
        (Subtype.ext (congrArg γK (congrArg (gridPt N) hca.symm)))
    have hqcS : (Hrad (1, ⟨γK (gridPt N c), hcU⟩)).val.val ∈ S := hradS ⟨γK (gridPt N c), hcU⟩ hcS 1
    have hqaS : (Hrad (1, ⟨γK (gridPt N a), haU⟩)).val.val ∈ S := hradS ⟨γK (gridPt N a), haU⟩ haS 1
    let τ : Path (Hrad (1, ⟨γK (gridPt N a), haU⟩)).val.val (Hrad (1, ⟨γK (gridPt N c), hcU⟩)).val.val :=
      τ0.cast rfl hqa_eq
    obtain ⟨δF, hδF⟩ := hFstr ⟨_, hqaS⟩ ⟨_, hqcS⟩ τ (fun t => by simpa [τ] using hτ0F t)
    let rA : Path (⟨γ (gridPt N a), haS⟩ : S) ⟨_, hqaS⟩ :=
      ⟨⟨fun t => ⟨(radZ ⟨γK (gridPt N a), haU⟩) t, hradS _ haS t⟩,
        (radZ _).continuous.subtype_mk _⟩, Subtype.ext (radZ _).source, Subtype.ext (radZ _).target⟩
    let rC : Path (⟨γ (gridPt N c), hcS⟩ : S) ⟨_, hqcS⟩ :=
      ⟨⟨fun t => ⟨(radZ ⟨γK (gridPt N c), hcU⟩) t, hradS _ hcS t⟩,
        (radZ _).continuous.subtype_mk _⟩, Subtype.ext (radZ _).source, Subtype.ext (radZ _).target⟩
    refine ⟨(rA.trans δF).trans rC.symm, Path.Homotopic.Quotient.eq.mp ?_⟩
    have hτ_hom : Path.Homotopic ((rA.map continuous_subtype_val).trans τ)
        ((segPath γ (gridPt N a) (gridPt N c)).trans (rC.map continuous_subtype_val)) := by
      have hcast := hτ0.pathCast rfl hqa_eq
      have h1 : ((radZ ⟨γK (gridPt N a), haU⟩).trans τ0).cast rfl hqa_eq =
          (rA.map continuous_subtype_val).trans τ := by
        ext t; simp only [Path.cast_coe, Path.trans_apply]; split_ifs <;> rfl
      have h2 : ((segPath γ (gridPt N a) (gridPt N (a + (c - a)))).trans
          (radZ ⟨γK (gridPt N (a + (c - a))), hca.symm ▸ hcU⟩)).cast rfl hqa_eq =
          (segPath γ (gridPt N a) (gridPt N c)).trans (rC.map continuous_subtype_val) := by
        ext t; simp only [Path.cast_coe, Path.trans_apply]; split_ifs
        · change γ (linTime (gridPt N a) (gridPt N (a + (c - a))) _) = γ (linTime (gridPt N a) (gridPt N c) _)
          rw [hca]
        · change (Hrad (_, ⟨γK (gridPt N (a + (c - a))), hca.symm ▸ hcU⟩)).val.val =
            (Hrad (_, ⟨γK (gridPt N c), hcU⟩)).val.val
          exact congrArg (fun z : U₁ => (Hrad (_, z)).val.val)
            (Subtype.ext (congrArg γK (congrArg (gridPt N) hca)))
      rwa [h1, h2] at hcast
    have hA := Path.Homotopic.Quotient.eq.mpr hτ_hom
    have hB := Path.Homotopic.Quotient.eq.mpr hδF
    have hinv := Path.Homotopic.Quotient.eq.mpr
      (Path.Homotopic.trans_symm (rC.map continuous_subtype_val))
    have href := Path.Homotopic.Quotient.eq.mpr
      (Path.Homotopic.trans_refl (segPath γ (gridPt N a) (gridPt N c)))
    simp only [Path.map_trans, Path.map_symm, Path.Homotopic.Quotient.mk_trans] at hA hB hinv href ⊢
    rw [← href, ← hinv, ← Path.Homotopic.Quotient.trans_assoc, ← hA, hB]
  -- Outer structural induction on `fuel` covering `[a, N]`
  have hγN_S : γ (gridPt N N) ∈ S := by rw [gridPt_self hN0, γ.target]; exact y.property
  have hTail : ∀ fuel a, a ≤ N → N - a ≤ fuel → ∀ (haS : γ (gridPt N a) ∈ S),
      ∃ δ : Path (⟨γ (gridPt N a), haS⟩ : S) ⟨γ (gridPt N N), hγN_S⟩,
        Path.Homotopic (segPath γ (gridPt N a) (gridPt N N)) (δ.map continuous_subtype_val) := by
    intro fuel; induction fuel with
    | zero =>
      intro a haN h0 haS
      have hEq : a = N := by omega
      subst a
      refine ⟨Path.refl _, ?_⟩
      have heq : segPath γ (gridPt N N) (gridPt N N) = Path.refl _ :=
        Path.ext (funext fun u => congrArg γ (Subtype.ext (by simp [linTime]; ring)))
      rw [heq]; exact Path.Homotopic.refl _
    | succ fuel ih =>
      intro a haN hle haS
      let c := scanU1 isU1 a (N - a)
      have hac : a ≤ c := scanU1_ge isU1 (N - a) a
      have hcN : c ≤ N := (scanU1_le isU1 (N - a) a).trans (by omega)
      have hall : ∀ j, a ≤ j → j < c → isU1 j := fun j h1 h2 => scanU1_all isU1 (N - a) a j h1 h2
      rcases eq_or_lt_of_le hcN with hcEq | hclt
      · rw [hcEq] at hall
        exact runU1 a N haN le_rfl hall haS hγN_S
      · have hnot : ¬ isU1 c := scanU1_stop isU1 (N - a) a (by omega)
        have hU2c : ∀ u, segPath γK (gridPt N c) (gridPt N (c + 1)) u ∈ U₂ :=
          (hsub c hclt).resolve_left hnot
        have hsegS : ∀ u, segPath γ (gridPt N c) (gridPt N (c + 1)) u ∈ S := fun u =>
          hDS (image_mono ball_subset_closedBall (hU2c u))
        have hcS : γ (gridPt N c) ∈ S := by simpa [segPath, linTime] using hsegS 0
        have hc1S : γ (gridPt N (c + 1)) ∈ S := by simpa [segPath, linTime] using hsegS 1
        obtain ⟨δ₁, hδ₁⟩ := runU1 a c hac hcN hall haS hcS
        let δ₂ : Path (⟨γ (gridPt N c), hcS⟩ : S) ⟨γ (gridPt N (c + 1)), hc1S⟩ :=
          ⟨⟨fun u => ⟨segPath γ (gridPt N c) (gridPt N (c + 1)) u, hsegS u⟩,
            (segPath γ (gridPt N c) (gridPt N (c + 1))).continuous.subtype_mk hsegS⟩,
            Subtype.ext (by simp [segPath, linTime]), Subtype.ext (by simp [segPath, linTime])⟩
        obtain ⟨δ₃, hδ₃⟩ := ih (c + 1) hclt (by omega) hc1S
        refine ⟨(δ₁.trans δ₂).trans δ₃, Path.Homotopic.Quotient.eq.mp ?_⟩
        have h1 := Path.Homotopic.Quotient.eq.mpr hδ₁
        have h3 := Path.Homotopic.Quotient.eq.mpr hδ₃
        have hc1 := Path.Homotopic.Quotient.eq.mpr (segPath_concat γ (gridPt N a) (gridPt N c) (gridPt N (c + 1)))
        have hc2 := Path.Homotopic.Quotient.eq.mpr (segPath_concat γ (gridPt N a) (gridPt N (c + 1)) (gridPt N N))
        have h2eq : δ₂.map continuous_subtype_val = segPath γ (gridPt N c) (gridPt N (c + 1)) := by ext u; rfl
        simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans] at h1 h3 hc1 hc2 ⊢
        rw [h2eq, ← h1, ← h3, hc1, hc2]
  have hγ0_eq : x.val = γ (gridPt N 0) := by rw [gridPt_zero, γ.source]
  have hγN_eq : y.val = γ (gridPt N N) := by rw [gridPt_self hN0, γ.target]
  have hγ0_S : γ (gridPt N 0) ∈ S := hγ0_eq ▸ x.property
  obtain ⟨δ₀, hδ₀⟩ := hTail N 0 (Nat.zero_le N) (Nat.sub_le N 0) hγ0_S
  refine ⟨δ₀.cast (Subtype.ext hγ0_eq) (Subtype.ext hγN_eq), ?_⟩
  have hcast := hδ₀.pathCast hγ0_eq hγN_eq
  have hL : (segPath γ (gridPt N 0) (gridPt N N)).cast hγ0_eq hγN_eq = γ := by
    ext u; change γ (linTime (gridPt N 0) (gridPt N N) u) = γ u
    congr 1; apply Subtype.ext; rw [gridPt_zero, gridPt_self hN0]; simp [linTime]
  have hR : (δ₀.map continuous_subtype_val).cast hγ0_eq hγN_eq =
      (δ₀.cast (Subtype.ext hγ0_eq) (Subtype.ext hγN_eq)).map continuous_subtype_val := by ext u; rfl
  rwa [hL, hR] at hcast

end Poincare4D.H1.Handle.I4U
