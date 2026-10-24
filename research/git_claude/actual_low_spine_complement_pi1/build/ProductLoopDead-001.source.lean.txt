import GridPushoff

/-! Local loop death in product chart pieces (pure topology).

A map is *path-rigid* when it sends any two paths with common ends to homotopic paths.
* A null-homotopic map is path-rigid (`PathRigid.of_nullhomotopic`, through the actual square of its null-homotopy).
* So is a map with simply connected domain.
* A map on a product is path-rigid when all its slices are (`PathRigid.prod`): a path is homotopic to its first
  leg followed by its second leg.
* A map on a punctured disk whose circle of radius `r` is a null-homotopic circle map is itself null-homotopic, by
  the radial deformation (`nullhomotopic_punctured`).

A chart piece `Φ : B₁ ×ˢ B₂ → B` whose core is `{z ∈ Z₁} ∪ {w ∈ Z₂}` is `LoopDead` as soon as the map induced on
`(B₁ − Z₁) × (B₂ − Z₂)` is path-rigid (`loopDead_of_productChart`). -/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualLowSpinePi1Proof
open Set Topology Function Metric unitInterval
open GlobalSelfPlumbing (Plane Ambient)

section Rigid
variable {A A' Z : Type*} [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace Z]

/-- A map sending paths with common ends to homotopic paths. -/
def PathRigid (f : C(A, Z)) : Prop :=
  ∀ {a b : A} (γ δ : Path a b), (γ.map f.continuous).Homotopic (δ.map f.continuous)

theorem homotopic_cancel_right {X : Type*} [TopologicalSpace X] {a b c : X} {p : Path a b} {q : Path b c}
    {r : Path a c} (h : (p.trans q).Homotopic r) : p.Homotopic (r.trans q.symm) := by
  have k1 : p.Homotopic (p.trans (q.trans q.symm)) :=
    (Path.Homotopic.symm ⟨Path.Homotopy.transRefl p⟩).trans
      (Path.Homotopic.hcomp (Path.Homotopic.refl p) ⟨Path.Homotopy.reflTransSymm q⟩)
  exact k1.trans ((homotopic_assoc p q q.symm).symm.trans (Path.Homotopic.hcomp h (Path.Homotopic.refl _)))

theorem PathRigid.of_nullhomotopic {f : C(A, Z)} (hf : f.Nullhomotopic) : PathRigid f := by
  obtain ⟨c, ⟨H⟩⟩ := hf
  let track : (a : A) → Path (f a) c := fun a =>
    { toFun := fun s => H (s, a)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := H.apply_zero a
      target' := H.apply_one a }
  have key : ∀ {a b : A} (γ : Path a b),
      (γ.map f.continuous).Homotopic (((track a).trans (Path.refl c)).trans (track b).symm) := by
    intro a b γ
    let F : C(I × I, Z) := ⟨fun u => H (u.1, γ u.2), H.continuous.comp (continuous_fst.prodMk
      (γ.continuous.comp continuous_snd))⟩
    have hsq := DifferentialGeometry.Topology.square_boundary_homotopic (γ.map f.continuous) (Path.refl c)
      (track a) (track b) F (fun s => H.apply_zero (γ s)) (fun s => H.apply_one (γ s))
      (fun t => by change H (t, γ 0) = H (t, a); rw [γ.source])
      (fun t => by change H (t, γ 1) = H (t, b); rw [γ.target])
    exact homotopic_cancel_right hsq
  intro a b γ δ
  exact (key γ).trans (key δ).symm

theorem PathRigid.of_simplyConnected [SimplyConnectedSpace A] (f : C(A, Z)) : PathRigid f :=
  fun γ δ => (SimplyConnectedSpace.paths_homotopic γ δ).map f

theorem PathRigid.prod (g : C(A × A', Z))
    (h₁ : ∀ w : A', PathRigid (g.comp ⟨fun z => (z, w), continuous_id.prodMk continuous_const⟩))
    (h₂ : ∀ z : A, PathRigid (g.comp ⟨fun w => (z, w), continuous_const.prodMk continuous_id⟩)) :
    PathRigid g := by
  have key : ∀ {a b : A × A'} (γ : Path a b), (γ.map g.continuous).Homotopic
      (((γ.map continuous_fst).map (g.comp ⟨fun z => (z, a.2), continuous_id.prodMk continuous_const⟩).continuous).trans
        ((γ.map continuous_snd).map
          (g.comp ⟨fun w => (b.1, w), continuous_const.prodMk continuous_id⟩).continuous)) := by
    intro a b γ
    have hγ : γ = (γ.map continuous_fst).prod (γ.map continuous_snd) := by
      ext t <;> rfl
    have hh : ((γ.map continuous_fst).prod (γ.map continuous_snd)).Homotopic
        (((γ.map continuous_fst).prod (Path.refl a.2)).trans ((Path.refl b.1).prod (γ.map continuous_snd))) := by
      rw [Path.trans_prod_eq_prod_trans]
      exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl _).symm (Path.Homotopy.reflTrans _).symm⟩
    have hm := hh.map g
    rw [← hγ, Path.map_trans] at hm
    exact hm
  intro a b γ δ
  exact (key γ).trans ((Path.Homotopic.hcomp (h₁ a.2 _ _) (h₂ b.1 _ _)).trans (key δ).symm)

end Rigid

/-- **Radial deformation.** On a punctured disk, a map whose circle of radius `r` is a null-homotopic circle map is
null-homotopic. -/
theorem nullhomotopic_punctured {Z : Type*} [TopologicalSpace Z] {S : Set Plane} {ρ r : ℝ} (hr : 0 < r)
    (hrρ : r < ρ) (hS₁ : ∀ w ∈ S, w ≠ 0 ∧ ‖w‖ < ρ) (hS₂ : ∀ w : Plane, w ≠ 0 → ‖w‖ < ρ → w ∈ S)
    (h : C(↥S, Z)) (m : C(sphere (0 : ℂ) 1, Z)) (hm : m.Nullhomotopic)
    (hhm : ∀ (u : sphere (0 : ℂ) 1) (hu : r • (u : ℂ) ∈ S), h ⟨r • (u : ℂ), hu⟩ = m u) : h.Nullhomotopic := by
  have hnz : ∀ w : ↥S, ‖(w : Plane)‖ ≠ 0 := fun w => norm_ne_zero_iff.mpr (hS₁ _ w.2).1
  have hnrm : ∀ w : ↥S, (‖(w : Plane)‖⁻¹ : ℝ) • (w : Plane) ∈ sphere (0 : ℂ) 1 := fun w => by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (hnz w)]
  let nrm : C(↥S, sphere (0 : ℂ) 1) :=
    ⟨fun w => ⟨_, hnrm w⟩, ((continuous_norm.comp continuous_subtype_val).inv₀ hnz |>.smul
      continuous_subtype_val).subtype_mk _⟩
  let c : I × ↥S → ℝ := fun p => (1 - (p.1 : ℝ)) + (p.1 : ℝ) * (r / ‖(p.2 : Plane)‖)
  have hc : Continuous c := (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_const.div
      (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) fun p => hnz p.2))
  have hcpos : ∀ p, 0 < c p := fun p => by
    have h0 := p.1.2.1
    have h1 := p.1.2.2
    have hq : 0 < r / ‖(p.2 : Plane)‖ := div_pos hr (norm_pos_iff.mpr (hS₁ _ p.2.2).1)
    rcases eq_or_lt_of_le h1 with h | h
    · simp only [c, h, sub_self, zero_add, one_mul]; exact hq
    · have : 0 < 1 - (p.1 : ℝ) := by linarith
      have := mul_nonneg h0 hq.le
      simp only [c]; linarith
  have hmem : ∀ p : I × ↥S, c p • (p.2 : Plane) ∈ S := fun p => by
    have hw := hS₁ _ p.2.2
    refine hS₂ _ (smul_ne_zero (hcpos p).ne' hw.1) ?_
    rw [norm_smul, Real.norm_of_nonneg (hcpos p).le]
    have hn : c p * ‖(p.2 : Plane)‖ = (1 - (p.1 : ℝ)) * ‖(p.2 : Plane)‖ + (p.1 : ℝ) * r := by
      simp only [c]
      field_simp [hnz p.2]
    rw [hn]
    have h0 := p.1.2.1
    have h1 := p.1.2.2
    have k1 := mul_le_mul_of_nonneg_left hw.2.le (sub_nonneg.mpr h1)
    have k2 := mul_le_mul_of_nonneg_left hrρ.le h0
    rcases eq_or_lt_of_le h1 with he | hlt
    · rw [he] at k1 k2 ⊢
      linarith
    · have k3 := mul_lt_mul_of_pos_left hw.2 (sub_pos.mpr hlt)
      linarith
  let R : ContinuousMap.Homotopy h (m.comp nrm) :=
    { toFun := fun p => h ⟨c p • (p.2 : Plane), hmem p⟩
      continuous_toFun := h.continuous.comp ((hc.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
      map_zero_left := fun w => by
        change h ⟨c (0, w) • (w : Plane), _⟩ = h w
        congr 1
        apply Subtype.ext
        change c (0, w) • (w : Plane) = w
        simp [c]
      map_one_left := fun w => by
        change h ⟨c (1, w) • (w : Plane), _⟩ = m (nrm w)
        have he : c (1, w) • (w : Plane) = r • ((nrm w : sphere (0 : ℂ) 1) : ℂ) := by
          change ((1 - 1) + 1 * (r / ‖(w : Plane)‖)) • (w : Plane) = r • ((‖(w : Plane)‖⁻¹ : ℝ) • (w : Plane))
          rw [smul_smul, sub_self, zero_add, one_mul, div_eq_mul_inv]
        rw [← hhm (nrm w) (he ▸ hmem (1, w))]
        congr 1
        exact Subtype.ext he }
  obtain ⟨y, hy⟩ := hm.comp_left nrm
  have hR : ContinuousMap.Homotopic h (m.comp nrm) := ⟨R⟩
  exact ⟨y, hR.trans hy⟩

section Chart
variable {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z] {C : Set B} {B₁ B₂ Z₁ Z₂ : Set Plane}

omit [TopologicalSpace B] in
theorem productChart_not_mem (Φ : ↥(B₁ ×ˢ B₂) → B) (hcore : ∀ k, Φ k ∈ C ↔ (k : Ambient).1 ∈ Z₁ ∨ (k : Ambient).2 ∈ Z₂)
    (p : ↥(B₁ \ Z₁) × ↥(B₂ \ Z₂)) : Φ ⟨((p.1 : Plane), (p.2 : Plane)), p.1.2.1, p.2.2.1⟩ ∉ C := fun h =>
  ((hcore _).mp h).elim p.1.2.2 p.2.2.2

/-- The map induced by a product chart piece on `(B₁ − Z₁) × (B₂ − Z₂)`. -/
def productMap (ι : C(↥Cᶜ, Z)) (Φ : ↥(B₁ ×ˢ B₂) → B) (hΦc : Continuous Φ)
    (hcore : ∀ k, Φ k ∈ C ↔ (k : Ambient).1 ∈ Z₁ ∨ (k : Ambient).2 ∈ Z₂) : C(↥(B₁ \ Z₁) × ↥(B₂ \ Z₂), Z) :=
  ⟨fun p => ι ⟨_, productChart_not_mem Φ hcore p⟩,
    ι.continuous.comp ((hΦc.comp (((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)).subtype_mk _)⟩

theorem productMap_apply (ι : C(↥Cᶜ, Z)) (Φ : ↥(B₁ ×ˢ B₂) → B) (hΦc : Continuous Φ)
    (hcore : ∀ k, Φ k ∈ C ↔ (k : Ambient).1 ∈ Z₁ ∨ (k : Ambient).2 ∈ Z₂) (p : ↥(B₁ \ Z₁) × ↥(B₂ \ Z₂)) :
    productMap ι Φ hΦc hcore p = ι ⟨_, productChart_not_mem Φ hcore p⟩ := rfl

/-- **Local loop death in a product chart piece.** -/
theorem loopDead_of_productChart (ι : C(↥Cᶜ, Z)) (Φ : ↥(B₁ ×ˢ B₂) → B) (hΦ : IsEmbedding Φ)
    (hcore : ∀ k, Φ k ∈ C ↔ (k : Ambient).1 ∈ Z₁ ∨ (k : Ambient).2 ∈ Z₂)
    (hg : PathRigid (productMap ι Φ hΦ.continuous hcore)) : LoopDead C ι (range Φ) := by
  let e := hΦ.toHomeomorph
  have hk : ∀ (z : ↥Cᶜ) (hz : (z : B) ∈ range Φ), Φ (e.symm ⟨z, hz⟩) = z := fun z hz =>
    congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
  have hnZ : ∀ (z : ↥Cᶜ) (hz : (z : B) ∈ range Φ),
      ((e.symm ⟨z, hz⟩ : Ambient).1 ∉ Z₁) ∧ ((e.symm ⟨z, hz⟩ : Ambient).2 ∉ Z₂) := fun z hz => by
    have hC : Φ (e.symm ⟨z, hz⟩) ∉ C := by rw [hk z hz]; exact z.2
    rw [hcore, not_or] at hC
    exact hC
  let ℓ : (z : ↥Cᶜ) → (z : B) ∈ range Φ → ↥(B₁ \ Z₁) × ↥(B₂ \ Z₂) := fun z hz =>
    (⟨(e.symm ⟨z, hz⟩ : Ambient).1, (e.symm ⟨z, hz⟩).2.1, (hnZ z hz).1⟩,
      ⟨(e.symm ⟨z, hz⟩ : Ambient).2, (e.symm ⟨z, hz⟩).2.2, (hnZ z hz).2⟩)
  have hℓ : ∀ {z z' : ↥Cᶜ} (h : z = z') (hz : (z : B) ∈ range Φ) (hz' : (z' : B) ∈ range Φ), ℓ z hz = ℓ z' hz' := by
    rintro z _ rfl hz hz'
    rfl
  have hgℓ : ∀ (z : ↥Cᶜ) (hz : (z : B) ∈ range Φ), productMap ι Φ hΦ.continuous hcore (ℓ z hz) = ι z := by
    intro z hz
    rw [productMap_apply]
    congr 1
    exact Subtype.ext (hk z hz)
  have hcℓ : ∀ (γ : I → ↥Cᶜ) (hγc : Continuous γ) (hγ : ∀ t, (γ t : B) ∈ range Φ),
      Continuous fun t => ℓ (γ t) (hγ t) := by
    intro γ hγc hγ
    have hl : Continuous fun t => e.symm ⟨γ t, hγ t⟩ :=
      e.symm.continuous.comp ((continuous_subtype_val.comp hγc).subtype_mk _)
    exact ((continuous_fst.comp (continuous_subtype_val.comp hl)).subtype_mk _).prodMk
      ((continuous_snd.comp (continuous_subtype_val.comp hl)).subtype_mk _)
  intro x y α β hα hβ
  have hx : (x : B) ∈ range Φ := by have h := hα 0; rwa [α.source] at h
  have hy : (y : B) ∈ range Φ := by have h := hα 1; rwa [α.target] at h
  let lift : (γ : Path x y) → (∀ t, (γ t : B) ∈ range Φ) → Path (ℓ x hx) (ℓ y hy) := fun γ hγ =>
    { toFun := fun t => ℓ (γ t) (hγ t)
      continuous_toFun := hcℓ γ γ.continuous hγ
      source' := hℓ γ.source _ _
      target' := hℓ γ.target _ _ }
  have hmap : ∀ (γ : Path x y) (hγ : ∀ t, (γ t : B) ∈ range Φ),
      γ.map ι.continuous = ((lift γ hγ).map (productMap ι Φ hΦ.continuous hcore).continuous).cast
        (hgℓ x hx).symm (hgℓ y hy).symm := by
    intro γ hγ
    ext t
    exact (hgℓ (γ t) (hγ t)).symm
  rw [hmap α hα, hmap β hβ]
  exact (hg (lift α hα) (lift β hβ)).pathCast _ _

end Chart

end Poincare4D.ActualLowSpinePi1Proof

#print axioms Poincare4D.ActualLowSpinePi1Proof.loopDead_of_productChart
#print axioms Poincare4D.ActualLowSpinePi1Proof.nullhomotopic_punctured
#print axioms Poincare4D.ActualLowSpinePi1Proof.PathRigid.prod
