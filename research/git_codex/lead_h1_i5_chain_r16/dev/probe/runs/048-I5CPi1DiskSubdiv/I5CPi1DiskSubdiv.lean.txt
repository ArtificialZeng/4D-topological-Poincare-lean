import I5CPi1Disk

/-!
# §10 H1 Improvement 5 (`I5C`) — Path subdivision, deformation into `M`, and `π₁` surjectivity

Completes the disk-attachment path deformation lemmas on top of `I5CPi1Disk`:
* `DiskAttachment.path_homotopic_into`: when `sphere (0 : E) 1` is path-connected, every path in `Z`
  with endpoints in `M` is homotopic rel endpoints to a path in `M`.
* `DiskAttachment.pi1_surjective`: `FundamentalGroup.map inc x` is surjective.
* `DiskAttachment.joined_iff_of_pathConnectedSphere`: `M ↪ Z` induces a bijection on `π₀`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped ContinuousMap
namespace Poincare4D.H1.Handle.I5C
namespace DiskAttachment

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace Z] [T2Space Z] {M : Set Z} (A : DiskAttachment E Z M)

/-! ## Uniform grid subpaths and reparametrization homotopies -/

private def gridPt (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k ≤ N) : unitInterval :=
  ⟨(k : ℝ) / (N : ℝ),
    div_nonneg (Nat.cast_nonneg k) (Nat.cast_pos.mpr hN).le,
    (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hk)⟩

private def gridInterp (N : ℕ) (hN : 0 < N) (i j : ℕ) (hi : i ≤ j) (hj : j ≤ N)
    (t : unitInterval) : unitInterval :=
  ⟨(1 - (t : ℝ)) * ((i : ℝ) / (N : ℝ)) + (t : ℝ) * ((j : ℝ) / (N : ℝ)), by
    have h0 := t.property.1; have h1 := t.property.2
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hi0 : 0 ≤ (i : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg i) hNp.le
    have hj0 : 0 ≤ (j : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg j) hNp.le
    nlinarith, by
    have h0 := t.property.1; have h1 := t.property.2
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hi1 : (i : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNp).mpr (Nat.cast_le.mpr (hi.trans hj))
    have hj1 : (j : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNp).mpr (Nat.cast_le.mpr hj)
    nlinarith⟩

private def gridSubpath {a b : Z} (γ : Path a b) (N : ℕ) (hN : 0 < N)
    (i j : ℕ) (hi : i ≤ j) (hj : j ≤ N) :
    Path (γ (gridPt N hN i (hi.trans hj))) (γ (gridPt N hN j hj)) where
  toFun t := γ (gridInterp N hN i j hi hj t)
  continuous_toFun := γ.continuous.comp
    ((((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)).subtype_mk _)
  source' := congrArg γ (Subtype.ext (by simp [gridInterp, gridPt]))
  target' := congrArg γ (Subtype.ext (by simp [gridInterp, gridPt]))

private theorem gridSubpath_full {a b : Z} (γ : Path a b) (N : ℕ) (hN : 0 < N) :
    (gridSubpath γ N hN 0 N (Nat.zero_le N) le_rfl).cast
      (by change a = γ (gridPt N hN 0 _); rw [show gridPt N hN 0 (Nat.zero_le N) = 0 from Subtype.ext (by simp [gridPt]), γ.source])
      (by change b = γ (gridPt N hN N le_rfl); rw [show gridPt N hN N le_rfl = 1 from Subtype.ext (div_self (Nat.cast_ne_zero.mpr (ne_of_gt hN))), γ.target]) = γ := by
  ext t; change γ (gridInterp N hN 0 N (Nat.zero_le N) le_rfl t) = γ t; congr 1; apply Subtype.ext
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  simp [gridInterp, div_self hN0]

private theorem gridSubpath_trans_homotopic {a b : Z} (γ : Path a b) (N : ℕ) (hN : 0 < N)
    (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ N) :
    (gridSubpath γ N hN i k (hij.trans hjk) hk).Homotopic
      ((gridSubpath γ N hN i j hij (hjk.trans hk)).trans (gridSubpath γ N hN j k hjk hk)) := by
  let p₁ : Path (gridPt N hN i ((hij.trans hjk).trans hk)) (gridPt N hN j (hjk.trans hk)) :=
    ⟨⟨gridInterp N hN i j hij (hjk.trans hk), (((continuous_const.sub continuous_subtype_val).mul continuous_const).add (continuous_subtype_val.mul continuous_const)).subtype_mk _⟩,
      Subtype.ext (by simp [gridInterp, gridPt]), Subtype.ext (by simp [gridInterp, gridPt])⟩
  let p₂ : Path (gridPt N hN j (hjk.trans hk)) (gridPt N hN k hk) :=
    ⟨⟨gridInterp N hN j k hjk hk, (((continuous_const.sub continuous_subtype_val).mul continuous_const).add (continuous_subtype_val.mul continuous_const)).subtype_mk _⟩,
      Subtype.ext (by simp [gridInterp, gridPt]), Subtype.ext (by simp [gridInterp, gridPt])⟩
  let p₀ : Path (gridPt N hN i ((hij.trans hjk).trans hk)) (gridPt N hN k hk) :=
    ⟨⟨gridInterp N hN i k (hij.trans hjk) hk, (((continuous_const.sub continuous_subtype_val).mul continuous_const).add (continuous_subtype_val.mul continuous_const)).subtype_mk _⟩,
      Subtype.ext (by simp [gridInterp, gridPt]), Subtype.ext (by simp [gridInterp, gridPt])⟩
  have hI : p₀.Homotopic (p₁.trans p₂) :=
    ⟨{ toFun := fun q => ⟨(1 - (q.1 : ℝ)) * (p₀ q.2 : ℝ) + (q.1 : ℝ) * ((p₁.trans p₂) q.2 : ℝ),
         by have := q.1.property.1; have := q.1.property.2; have := (p₀ q.2).property.1; have := ((p₁.trans p₂) q.2).property.1; nlinarith,
         by have := q.1.property.1; have := q.1.property.2; have := (p₀ q.2).property.2; have := ((p₁.trans p₂) q.2).property.2; nlinarith⟩
       continuous_toFun :=
         (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (continuous_subtype_val.comp (p₀.continuous.comp continuous_snd))).add
           ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp ((p₁.trans p₂).continuous.comp continuous_snd)))).subtype_mk _
       map_zero_left := fun t => Subtype.ext (by simp)
       map_one_left := fun t => Subtype.ext (by simp)
       prop' := fun u t ht => by
         rcases ht with rfl | rfl
         · apply Subtype.ext; change (1 - (u : ℝ)) * (p₀ 0 : ℝ) + (u : ℝ) * ((p₁.trans p₂) 0 : ℝ) = (p₀ 0 : ℝ); rw [p₀.source, (p₁.trans p₂).source]; ring
         · apply Subtype.ext; change (1 - (u : ℝ)) * (p₀ 1 : ℝ) + (u : ℝ) * ((p₁.trans p₂) 1 : ℝ) = (p₀ 1 : ℝ); rw [p₀.target, (p₁.trans p₂).target]; ring }⟩
  have hmap := hI.map ⟨γ, γ.continuous⟩; rw [Path.map_trans] at hmap; exact hmap

/-! ## Deforming a path off `A.f 0` and then into `M` -/

theorem path_homotopic_off_center [PathConnectedSpace (sphere (0 : E) 1)]
    {a b : Z} (ha : a ≠ A.f 0) (hb : b ≠ A.f 0) (γ : Path a b) :
    ∃ σ : Path a b, (∀ t, σ t ≠ A.f 0) ∧ γ.Homotopic σ := by
  classical
  let U₁ : Set Z := {A.f 0}ᶜ
  let U₂ : Set Z := A.f '' ball (0 : E) 1
  have hU₁ : IsOpen U₁ := isOpen_compl_singleton
  have hU₂ : IsOpen U₂ := A.isOpen_interior
  let cov : Bool → Set unitInterval := fun c => if c then γ ⁻¹' U₁ else γ ⁻¹' U₂
  have hcov_open : ∀ c, IsOpen (cov c) := fun c => by
    cases c with
    | true => exact hU₁.preimage γ.continuous
    | false => exact hU₂.preimage γ.continuous
  have hcov_univ : (univ : Set unitInterval) ⊆ ⋃ c, cov c := fun t _ => by
    by_cases h : γ t = A.f 0
    · exact mem_iUnion.mpr ⟨false, by change γ t ∈ U₂; rw [h]; exact ⟨0, mem_ball_self zero_lt_one, rfl⟩⟩
    · exact mem_iUnion.mpr ⟨true, h⟩
  obtain ⟨δ, hδpos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hcov_open hcov_univ
  obtain ⟨N, hN_lt⟩ := exists_nat_one_div_lt hδpos
  have hNpos : 0 < N + 1 := Nat.succ_pos N
  let M_n := N + 1
  have hstep_cov : ∀ k (hk : k < M_n),
      (∀ t, gridSubpath γ M_n hNpos k (k + 1) (Nat.le_succ k) hk t ∈ U₁) ∨
      (∀ t, gridSubpath γ M_n hNpos k (k + 1) (Nat.le_succ k) hk t ∈ U₂) := by
    intro k hk
    obtain ⟨c, hc⟩ := hleb (gridPt M_n hNpos k (le_of_lt hk)) (mem_univ _)
    have hball : ∀ t, gridInterp M_n hNpos k (k + 1) (Nat.le_succ k) hk t ∈
        ball (gridPt M_n hNpos k (le_of_lt hk)) δ := fun t => by
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hNp : (0 : ℝ) < M_n := Nat.cast_pos.mpr hNpos
      have hdiff : ((gridInterp M_n hNpos k (k + 1) (Nat.le_succ k) hk t : ℝ) -
          (gridPt M_n hNpos k (le_of_lt hk) : ℝ)) = (t : ℝ) / (M_n : ℝ) := by
        dsimp [gridInterp, gridPt]; push_cast; field_simp; ring
      rw [hdiff, abs_of_nonneg (div_nonneg t.property.1 hNp.le)]
      calc (t : ℝ) / (M_n : ℝ) ≤ 1 / (M_n : ℝ) := div_le_div_of_nonneg_right t.property.2 hNp.le
        _ < δ := by simpa [M_n] using hN_lt
    cases c with
    | true => exact Or.inl (fun t => hc (hball t))
    | false => exact Or.inr (fun t => hc (hball t))
  have htail : ∀ (rem : ℕ) (i : ℕ) (hi : i ≤ M_n), M_n - i = rem →
      γ (gridPt M_n hNpos i hi) ∈ U₁ →
      ∃ σ : Path (γ (gridPt M_n hNpos i hi)) (γ (gridPt M_n hNpos M_n le_rfl)),
        (∀ t, σ t ∈ U₁) ∧ (gridSubpath γ M_n hNpos i M_n hi le_rfl).Homotopic σ := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | h rem ih =>
      intro i hi hrem hiU₁
      rcases eq_or_lt_of_le hi with rfl | hlt
      · refine ⟨Path.refl _, fun _ => hiU₁, ?_⟩
        have heq : gridSubpath γ M_n hNpos M_n M_n le_rfl le_rfl = Path.refl _ := by
          ext t; change γ (gridInterp M_n hNpos M_n M_n le_rfl le_rfl t) = γ (gridPt M_n hNpos M_n le_rfl)
          congr 1; apply Subtype.ext; dsimp [gridInterp, gridPt]; ring
        rw [heq]
      · by_cases h1 : ∀ t, gridSubpath γ M_n hNpos i (i + 1) (Nat.le_succ i) hlt t ∈ U₁
        · have hi1 : γ (gridPt M_n hNpos (i + 1) hlt) ∈ U₁ := by
            have := h1 1; rwa [(gridSubpath γ M_n hNpos i (i + 1) (Nat.le_succ i) hlt).target] at this
          obtain ⟨σ₂, hσ₂U₁, hσ₂hom⟩ := ih (M_n - (i + 1)) (by omega) (i + 1) hlt rfl hi1
          refine ⟨(gridSubpath γ M_n hNpos i (i + 1) (Nat.le_succ i) hlt).trans σ₂, ?_, ?_⟩
          · intro t; unfold Path.trans; dsimp; split_ifs <;> [exact h1 _; exact hσ₂U₁ _]
          · exact (gridSubpath_trans_homotopic γ M_n hNpos i (i + 1) M_n (Nat.le_succ i) hlt le_rfl).trans
              (Path.Homotopic.hcomp (Path.Homotopic.refl _) hσ₂hom)
        · -- Find first j > i with γ (j/M_n) ∈ U₁
          let Pj : ℕ → Prop := fun j => i < j ∧ ∃ hj : j ≤ M_n, γ (gridPt M_n hNpos j hj) ∈ U₁
          have hPex : ∃ j, Pj j := ⟨M_n, hlt, le_rfl, by
            have h1' : gridPt M_n hNpos M_n le_rfl = 1 :=
              Subtype.ext (div_self (Nat.cast_ne_zero.mpr (ne_of_gt hNpos)))
            rw [h1', γ.target]; exact hb⟩
          let j := Nat.find hPex
          have hjSpec : Pj j := Nat.find_spec hPex
          obtain ⟨hij, hjM, hjU₁⟩ := hjSpec
          have hsegU₂ : ∀ t, gridSubpath γ M_n hNpos i j hij.le hjM t ∈ U₂ := by
            intro t
            let x : ℝ := (gridInterp M_n hNpos i j hij.le hjM t : ℝ) * (M_n : ℝ)
            have hNp : (0 : ℝ) < M_n := Nat.cast_pos.mpr hNpos
            have hx_lo : (i : ℝ) ≤ x := by
              dsimp [x, gridInterp]
              have h0 := t.property.1; have h1' := t.property.2
              have : ((1 - (t : ℝ)) * ((i : ℝ) / (M_n : ℝ)) + (t : ℝ) * ((j : ℝ) / (M_n : ℝ))) * (M_n : ℝ) =
                  (1 - (t : ℝ)) * i + (t : ℝ) * j := by field_simp
              rw [this]; have : (i : ℝ) ≤ j := Nat.cast_le.mpr hij.le; nlinarith
            have hx_hi : x ≤ (j : ℝ) := by
              dsimp [x, gridInterp]
              have h0 := t.property.1; have h1' := t.property.2
              have : ((1 - (t : ℝ)) * ((i : ℝ) / (M_n : ℝ)) + (t : ℝ) * ((j : ℝ) / (M_n : ℝ))) * (M_n : ℝ) =
                  (1 - (t : ℝ)) * i + (t : ℝ) * j := by field_simp
              rw [this]; have : (i : ℝ) ≤ j := Nat.cast_le.mpr hij.le; nlinarith
            let k : ℕ := min (Nat.floor x) (j - 1)
            have hik : i ≤ k := le_min (Nat.le_floor hx_lo) (by omega)
            have hkj : k < j := (min_le_right _ _).trans_lt (by omega)
            have hkM : k < M_n := hkj.trans_le hjM
            have hxk_lo : (k : ℝ) ≤ x := le_trans (Nat.cast_le.mpr (min_le_left _ _))
              (Nat.floor_le (le_trans (Nat.cast_nonneg i) hx_lo))
            have hxk_hi : x ≤ (k : ℝ) + 1 := by
              by_cases hfl : Nat.floor x ≤ j - 1
              · have hk_eq : k = Nat.floor x := min_eq_left hfl
                rw [hk_eq]; exact (Nat.lt_floor_add_one x).le
              · have hk_eq : k = j - 1 := min_eq_right (by omega)
                rw [hk_eq, Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]; linarith
            let s : unitInterval := ⟨x - (k : ℝ), by linarith, by linarith⟩
            have hpt : gridInterp M_n hNpos i j hij.le hjM t =
                gridInterp M_n hNpos k (k + 1) (Nat.le_succ k) hkM s := by
              apply Subtype.ext
              dsimp [gridInterp, s, x]; push_cast; field_simp; ring
            have hU₂k : ∀ u, gridSubpath γ M_n hNpos k (k + 1) (Nat.le_succ k) hkM u ∈ U₂ := by
              rcases hstep_cov k hkM with hkU₁ | hkU₂
              · exfalso
                rcases eq_or_lt_of_le hik with hik_eq | hik_lt
                · refine h1 (fun u => ?_)
                  have hpt' : gridInterp M_n hNpos i (i + 1) (Nat.le_succ i) hlt u =
                      gridInterp M_n hNpos k (k + 1) (Nat.le_succ k) hkM u :=
                    Subtype.ext (by simp [gridInterp, hik_eq])
                  change γ _ ∈ U₁; rw [hpt']; exact hkU₁ u
                · exact Nat.find_min hPex hkj ⟨hik_lt, hkM.le, by
                    have := hkU₁ 0; rwa [(gridSubpath γ M_n hNpos k (k + 1) (Nat.le_succ k) hkM).source] at this⟩
              · exact hkU₂
            change γ (gridInterp M_n hNpos i j hij.le hjM t) ∈ U₂
            rw [hpt]; exact hU₂k s
          have hai : γ (gridPt M_n hNpos i (hij.le.trans hjM)) ∈ U₁ ∩ U₂ := ⟨hiU₁, by
            have := hsegU₂ 0; rwa [(gridSubpath γ M_n hNpos i j hij.le hjM).source] at this⟩
          have hbj : γ (gridPt M_n hNpos j hjM) ∈ U₁ ∩ U₂ := ⟨hjU₁, by
            have := hsegU₂ 1; rwa [(gridSubpath γ M_n hNpos i j hij.le hjM).target] at this⟩
          obtain ⟨σ₁, hσ₁U₁, hσ₁hom⟩ := A.path_in_U2_homotopic_to_U1_inter_U2 hai hbj _ hsegU₂
          obtain ⟨σ₂, hσ₂U₁, hσ₂hom⟩ := ih (M_n - j) (by omega) j hjM rfl hjU₁
          refine ⟨σ₁.trans σ₂, ?_, ?_⟩
          · intro t; unfold Path.trans; dsimp; split_ifs <;> [exact hσ₁U₁ _; exact hσ₂U₁ _]
          · exact (gridSubpath_trans_homotopic γ M_n hNpos i j M_n hij.le hjM le_rfl).trans
              (hσ₁hom.hcomp hσ₂hom)
  have h0U₁ : γ (gridPt M_n hNpos 0 (Nat.zero_le _)) ∈ U₁ := by
    have h0 : gridPt M_n hNpos 0 (Nat.zero_le _) = 0 := Subtype.ext (by simp [gridPt])
    rw [h0, γ.source]; exact ha
  obtain ⟨σ, hσU₁, hσhom⟩ := htail M_n 0 (Nat.zero_le _) (by simp) h0U₁
  have hs0 : γ (gridPt M_n hNpos 0 (Nat.zero_le _)) = a := by
    have h0 : gridPt M_n hNpos 0 (Nat.zero_le _) = 0 := Subtype.ext (by simp [gridPt])
    rw [h0, γ.source]
  have hs1 : γ (gridPt M_n hNpos M_n le_rfl) = b := by
    have h1 : gridPt M_n hNpos M_n le_rfl = 1 :=
      Subtype.ext (div_self (Nat.cast_ne_zero.mpr (ne_of_gt hNpos)))
    rw [h1, γ.target]
  refine ⟨σ.cast hs0.symm hs1.symm, hσU₁, ?_⟩
  have hfull : (gridSubpath γ M_n hNpos 0 M_n (Nat.zero_le M_n) le_rfl).cast hs0.symm hs1.symm = γ :=
    gridSubpath_full γ M_n hNpos
  have hcast : ((gridSubpath γ M_n hNpos 0 M_n (Nat.zero_le M_n) le_rfl).cast hs0.symm hs1.symm).Homotopic
      (σ.cast hs0.symm hs1.symm) := by
    have : ∀ {x y x' y' : Z} {p q : Path x y}, p.Homotopic q → (hx : x' = x) → (hy : y' = y) →
        (p.cast hx hy).Homotopic (q.cast hx hy) := by rintro _ _ _ _ _ _ h rfl rfl; exact h
    exact this hσhom hs0.symm hs1.symm
  rwa [hfull] at hcast

include A in
theorem path_homotopic_into [PathConnectedSpace (sphere (0 : E) 1)]
    (x y : M) (γ : Path (x : Z) (y : Z)) :
    ∃ δ : Path x y, γ.Homotopic (δ.map continuous_subtype_val) := by
  have hx0 : (x : Z) ≠ A.f 0 := fun h =>
    disjoint_left.mp A.hdisj ⟨0, mem_ball_self zero_lt_one, h.symm⟩ x.property
  have hy0 : (y : Z) ≠ A.f 0 := fun h =>
    disjoint_left.mp A.hdisj ⟨0, mem_ball_self zero_lt_one, h.symm⟩ y.property
  obtain ⟨σ, hσ, hγσ⟩ := A.path_homotopic_off_center hx0 hy0 γ
  obtain ⟨H, hH0, hH1, hHfix⟩ := A.puncturedRetract
  let δ : Path x y :=
    { toFun := fun t => ⟨(H (1, ⟨σ t, hσ t⟩)).val, hH1 _⟩
      continuous_toFun := (continuous_subtype_val.comp (H.continuous.comp
        (continuous_const.prodMk (σ.continuous.subtype_mk hσ)))).subtype_mk _
      source' := Subtype.ext (by
        have hmem : (⟨σ 0, hσ 0⟩ : ({A.f 0}ᶜ : Set Z)).val ∈ M := by change σ 0 ∈ M; rw [σ.source]; exact x.property
        exact (congrArg Subtype.val (hHfix 1 ⟨σ 0, hσ 0⟩ hmem)).trans σ.source)
      target' := Subtype.ext (by
        have hmem : (⟨σ 1, hσ 1⟩ : ({A.f 0}ᶜ : Set Z)).val ∈ M := by change σ 1 ∈ M; rw [σ.target]; exact y.property
        exact (congrArg Subtype.val (hHfix 1 ⟨σ 1, hσ 1⟩ hmem)).trans σ.target) }
  have hσδ : σ.Homotopic (δ.map continuous_subtype_val) :=
    ⟨{ toFun := fun p => (H (p.1, ⟨σ p.2, hσ p.2⟩)).val
       continuous_toFun := continuous_subtype_val.comp (H.continuous.comp
         (continuous_fst.prodMk ((σ.continuous.comp continuous_snd).subtype_mk _)))
       map_zero_left := fun t => congrArg Subtype.val (hH0 ⟨σ t, hσ t⟩)
       map_one_left := fun _ => rfl
       prop' := fun u t ht => by
         rcases ht with rfl | rfl
         · have hmem : (⟨σ 0, hσ 0⟩ : ({A.f 0}ᶜ : Set Z)).val ∈ M := by change σ 0 ∈ M; rw [σ.source]; exact x.property
           exact congrArg Subtype.val (hHfix u ⟨σ 0, hσ 0⟩ hmem)
         · have hmem : (⟨σ 1, hσ 1⟩ : ({A.f 0}ᶜ : Set Z)).val ∈ M := by change σ 1 ∈ M; rw [σ.target]; exact y.property
           exact congrArg Subtype.val (hHfix u ⟨σ 1, hσ 1⟩ hmem) }⟩
  exact ⟨δ, hγσ.trans hσδ⟩

include A in
theorem pi1_surjective [PathConnectedSpace (sphere (0 : E) 1)] (x : M) :
    Surjective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(M, Z)) x) := by
  intro g
  rcases g with ⟨g⟩
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  obtain ⟨δ, hδ⟩ := A.path_homotopic_into x x γ
  refine ⟨CategoryTheory.End.of ⟦δ⟧, ?_⟩
  apply CategoryTheory.End.ext
  exact Path.Homotopic.Quotient.eq.mpr hδ.symm

end DiskAttachment
end Poincare4D.H1.Handle.I5C
