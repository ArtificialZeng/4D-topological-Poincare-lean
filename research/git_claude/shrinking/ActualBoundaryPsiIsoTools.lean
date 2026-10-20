import ActualBoundaryPsiSigmaCol

/-!
# E2.10b: isotopy tools — families of bijections of compact spaces, column maps, circle maps

Same task (CL-ACTUAL-BOUNDARY-PSI), the E2 mapping-class equation.

* **`exists_inv_family`**: a jointly continuous family of bijections of a compact Hausdorff space, over the unit
  interval, has a jointly continuous family of inverses (the map `(t, x) ↦ (t, F t x)` of the compact space
  `I × X` is a homeomorphism).
* `torHomeo`: the homeomorphism of the torus given by a continuous bijection.
* **`IsoRel.ofFam`**: a jointly continuous family of bijections of the torus over `I`, fixing the closed corner disk,
  is an isotopy rel the corner disk between its ends. No explicit inverses are needed.
* `strictMono_of_period`, `surjective_of_period`: lifts of degree-one circle maps.
* `colTor φ g`: the column map of the torus. **`colTor_bijective`** for strictly increasing `φ`.
* `circMap P`: the circle map `x ↦ x + P x`. **`circMap_bijective`** for a strictly increasing lift.

Not claimed: any specific isotopy of the torus chain, E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Topology
open TorusCore (π Tor torSurf TorIso)

/-! ### Inverse families by compactness -/

theorem exists_inv_family {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F : unitInterval → X → X) (hF : Continuous (fun q : unitInterval × X => F q.1 q.2))
    (hb : ∀ t, Function.Bijective (F t)) :
    ∃ G : unitInterval → X → X, Continuous (fun q : unitInterval × X => G q.1 q.2) ∧
      (∀ t x, G t (F t x) = x) ∧ (∀ t x, F t (G t x) = x) := by
  let Φ : unitInterval × X → unitInterval × X := fun q => (q.1, F q.1 q.2)
  have hΦb : Function.Bijective Φ := by
    constructor
    · rintro ⟨t, x⟩ ⟨t', x'⟩ h
      simp only [Φ, Prod.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      rw [(hb t).1 h2]
    · rintro ⟨t, y⟩
      obtain ⟨x, hx⟩ := (hb t).2 y
      exact ⟨(t, x), by simp [Φ, hx]⟩
  have hΦc : Continuous Φ := continuous_fst.prodMk hF
  let e : (unitInterval × X) ≃ₜ (unitInterval × X) :=
    (show Continuous (Equiv.ofBijective Φ hΦb) from hΦc).homeoOfEquivCompactToT2
  have he : ∀ q, e q = Φ q := fun q => rfl
  have hfst : ∀ q, (e.symm q).1 = q.1 := by
    intro q
    have h := congrArg Prod.fst (e.apply_symm_apply q)
    rw [he] at h
    exact h
  refine ⟨fun t y => (e.symm (t, y)).2, ?_, ?_, ?_⟩
  · exact continuous_snd.comp (e.symm.continuous.comp (continuous_fst.prodMk continuous_snd))
  · intro t x
    have : e.symm (t, F t x) = (t, x) := by rw [Homeomorph.symm_apply_eq, he]
    simp only [this]
  · intro t y
    have h := congrArg Prod.snd (e.apply_symm_apply (t, y))
    rw [he] at h
    have h1 := hfst (t, y)
    simp only [Φ] at h
    rw [h1] at h
    exact h

/-- The homeomorphism of the torus given by a continuous bijection. -/
def torHomeo (F : Tor → Tor) (hc : Continuous F) (hb : Function.Bijective F) : Tor ≃ₜ Tor :=
  (show Continuous (Equiv.ofBijective F hb) from hc).homeoOfEquivCompactToT2

theorem torHomeo_apply (F : Tor → Tor) (hc : Continuous F) (hb : Function.Bijective F) (x : Tor) :
    torHomeo F hc hb x = F x := rfl

/-- **A continuous family of bijections of the torus, fixing the closed corner disk, is an isotopy rel the corner
disk.** -/
theorem IsoRel.ofFam (F : unitInterval → Tor → Tor) (hF : Continuous (fun q : unitInterval × Tor => F q.1 q.2))
    (hb : ∀ t, Function.Bijective (F t)) (hfix : ∀ t, ∀ x ∈ closedCorner, F t x = x)
    {f g : Tor ≃ₜ Tor} (h0 : ∀ x, F 0 x = f x) (h1 : ∀ x, F 1 x = g x) : IsoRel f g := by
  obtain ⟨G, hG, -, hFG⟩ := exists_inv_family F hF hb
  let τc : ℝ → unitInterval := fun t => Set.projIcc 0 1 zero_le_one t
  have hτc : Continuous τc := continuous_projIcc
  have hτ0 : τc 0 = 0 := Subtype.ext (by simp [τc])
  have hτ1 : τc 1 = 1 := Subtype.ext (by simp [τc])
  have hc1 : ∀ t, Continuous (F t) := fun t => hF.comp (continuous_const.prodMk continuous_id)
  let H : TorIso :=
    { H := fun t => torHomeo (F (τc t)) (hc1 _) (hb _)
      cont := hF.comp ((hτc.comp continuous_fst).prodMk continuous_snd)
      cont_symm := by
        have : (fun q : ℝ × Tor => (torHomeo (F (τc q.1)) (hc1 _) (hb _)).symm q.2) =
            fun q => G (τc q.1) q.2 := by
          funext q
          rw [Homeomorph.symm_apply_eq, torHomeo_apply, hFG]
        rw [this]; exact hG.comp ((hτc.comp continuous_fst).prodMk continuous_snd) }
  refine ⟨H, ?_, ?_, ?_⟩
  · refine Homeomorph.ext fun x => ?_
    show F (τc 0) x = f x
    rw [hτ0, h0]
  · refine Homeomorph.ext fun x => ?_
    show F (τc 1) x = g x
    rw [hτ1, h1]
  · intro t x hx
    exact hfix (τc t) x hx

/-! ### Lifts of degree-one circle maps -/

theorem shift_int {f : ℝ → ℝ} (hf : ∀ x, f (x + 1) = f x + 1) (x : ℝ) (n : ℤ) : f (x + n) = f x + n := by
  have hf' : ∀ x, f (x + 1) = f x + ((1 : ℤ) : ℝ) := fun x => by rw [hf x]; norm_num
  have := TorusCore.shear_int hf' x n
  rw [this]; push_cast; ring

theorem strictMono_of_period {f : ℝ → ℝ} (hf : ∀ x, f (x + 1) = f x + 1) {a : ℝ}
    (h : StrictMonoOn f (Icc a (a + 1))) : StrictMono f := by
  have key : ∀ x, a ≤ x → x < a + 1 → ∀ y, x < y → f x < f y := by
    intro x hx1 hx2 y hxy
    set m := ⌊y - a⌋ with hm
    have hm1 : (m : ℝ) ≤ y - a := Int.floor_le _
    have hm2 : y - a < m + 1 := Int.lt_floor_add_one _
    have hy' : f y = f (y - m) + m := by rw [← shift_int hf]; ring_nf
    have hm0 : 0 ≤ m := Int.floor_nonneg.mpr (by linarith)
    rcases eq_or_lt_of_le hm0 with h0 | h0
    · rw [← h0] at hm1 hm2
      simp only [Int.cast_zero] at hm1 hm2
      exact h ⟨hx1, hx2.le⟩ ⟨by linarith, by linarith⟩ hxy
    · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast h0
      have hA : f x < f (a + 1) := h ⟨hx1, hx2.le⟩ ⟨by linarith, le_rfl⟩ hx2
      have hB : f a ≤ f (y - m) := h.monotoneOn ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      rw [hf a] at hA
      rw [hy']
      linarith
  intro x y hxy
  set n := ⌊x - a⌋ with hn
  have hn1 : (n : ℝ) ≤ x - a := Int.floor_le _
  have hn2 : x - a < n + 1 := Int.lt_floor_add_one _
  have hx : f x = f (x - n) + n := by rw [← shift_int hf]; ring_nf
  have hy : f y = f (y - n) + n := by rw [← shift_int hf]; ring_nf
  rw [hx, hy]
  have := key (x - n) (by linarith) (by linarith) (y - n) (by linarith)
  linarith

theorem surjective_of_period {f : ℝ → ℝ} (hc : Continuous f) (hf : ∀ x, f (x + 1) = f x + 1) :
    Function.Surjective f := by
  intro y
  set n := ⌈y - f 0⌉ with hn
  have hn1 : y - f 0 ≤ n := Int.le_ceil _
  have hn2 : (n : ℝ) - 1 < y - f 0 := by have := Int.ceil_lt_add_one (y - f 0); linarith
  have e1 : f ((n : ℝ) - 1) = f 0 + n - 1 := by
    have := shift_int hf 0 (n - 1); push_cast at this; rw [zero_add] at this; rw [this]; ring
  have e2 : f (n : ℝ) = f 0 + n := by have := shift_int hf 0 n; rw [zero_add] at this; rw [this]
  have hmem : y ∈ Icc (f ((n : ℝ) - 1)) (f n) := ⟨by rw [e1]; linarith, by rw [e2]; linarith⟩
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : (n : ℝ) - 1 ≤ n) hc.continuousOn hmem
  exact ⟨x, hx⟩

/-! ### Column maps of the torus -/

theorem colMap_eq (φ g : ℝ → ℝ) (z : ℂ) :
    colMap φ g z = ((φ z.re : ℝ) : ℂ) + ((z.im + g z.re : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [colMap]

theorem continuous_colMap {φ g : ℝ → ℝ} (hφ : Continuous φ) (hg : Continuous g) : Continuous (colMap φ g) := by
  have : (colMap φ g) = fun z => ((φ z.re : ℝ) : ℂ) + ((z.im + g z.re : ℝ) : ℂ) * Complex.I :=
    funext (colMap_eq φ g)
  rw [this]; fun_prop

/-- The column map of the torus. -/
def colTor (φ g : ℝ → ℝ) : Tor → Tor := TorusCore.descend (colMap φ g)

theorem colTor_π {φ g : ℝ → ℝ} {k : ℤ} (hφ : ∀ x, φ (x + 1) = φ x + 1) (hg : ∀ x, g (x + 1) = g x + k) (z : ℂ) :
    colTor φ g (π z) = π (colMap φ g z) :=
  TorusCore.descend_π (compat_colMap hφ hg) z

/-- **A column map with strictly increasing degree-one `φ` is a bijection of the torus.** -/
theorem colTor_bijective {φ g : ℝ → ℝ} {k : ℤ} (hφc : Continuous φ) (hφm : StrictMono φ)
    (hφ : ∀ x, φ (x + 1) = φ x + 1) (hg : ∀ x, g (x + 1) = g x + k) : Function.Bijective (colTor φ g) := by
  constructor
  · intro p p' h
    obtain ⟨z, rfl⟩ := TorusCore.π_surjective p
    obtain ⟨w, rfl⟩ := TorusCore.π_surjective p'
    rw [colTor_π hφ hg, colTor_π hφ hg] at h
    obtain ⟨m, n, hmn⟩ := TorusCore.π_eq_π_iff.mp h
    have hre := congrArg Complex.re hmn
    have him := congrArg Complex.im hmn
    simp [colMap] at hre him
    have hre' : z.re = w.re + m := hφm.injective (by rw [shift_int hφ]; exact hre)
    have hg' := TorusCore.shear_int hg w.re m
    rw [hre', hg'] at him
    apply TorusCore.π_eq_π_iff.mpr
    refine ⟨m, n - m * k, Complex.ext ?_ ?_⟩
    · simp [hre']
    · simp; linarith
  · intro p
    obtain ⟨z', rfl⟩ := TorusCore.π_surjective p
    obtain ⟨x, hx⟩ := surjective_of_period hφc hφ z'.re
    refine ⟨π ⟨x, z'.im - g x⟩, ?_⟩
    rw [colTor_π hφ hg]
    congr 1
    apply Complex.ext
    · simp [colMap, hx]
    · simp [colMap]

theorem continuous_colTor {φ g : ℝ → ℝ} {k : ℤ} (hφc : Continuous φ) (hgc : Continuous g)
    (hφ : ∀ x, φ (x + 1) = φ x + 1) (hg : ∀ x, g (x + 1) = g x + k) : Continuous (colTor φ g) :=
  TorusCore.continuous_descend (compat_colMap hφ hg) (continuous_colMap hφc hgc)

/-- Joint continuity of a descended family over any parameter space. -/
theorem continuous_descend_family' {T : Type*} [TopologicalSpace T] {F : T → ℂ → ℂ}
    (hF : ∀ t, TorusCore.Compat (F t)) (hc : Continuous (fun q : T × ℂ => F q.1 q.2)) :
    Continuous (fun q : T × Tor => TorusCore.descend (F q.1) q.2) := by
  have hq : IsOpenQuotientMap (Prod.map (id : T → T) π) :=
    IsOpenQuotientMap.id.prodMap TorusCore.isOpenQuotientMap_π
  rw [← hq.continuous_comp_iff]
  have : (fun q : T × Tor => TorusCore.descend (F q.1) q.2) ∘ Prod.map id π = fun q : T × ℂ => π (F q.1 q.2) := by
    funext q; exact TorusCore.descend_π (hF q.1) q.2
  rw [this]; exact TorusCore.continuous_π.comp hc

/-! ### Circle maps -/

/-- The circle map `x ↦ x + P x`. -/
def circMap (P : AddCircle (1 : ℝ) → ℝ) (x : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) := x + ((P x : ℝ) : AddCircle (1 : ℝ))

theorem circMap_coe (P : AddCircle (1 : ℝ) → ℝ) (u : ℝ) :
    circMap P (u : AddCircle (1 : ℝ)) = ((u + P u : ℝ) : AddCircle (1 : ℝ)) := by
  unfold circMap; rw [AddCircle.coe_add]

theorem lift_period (P : AddCircle (1 : ℝ) → ℝ) (u : ℝ) :
    (u + 1) + P ((u + 1 : ℝ) : AddCircle (1 : ℝ)) = (u + P u) + 1 := by
  rw [AddCircle.coe_add_period]; ring

/-- **A circle map with a strictly increasing continuous lift is bijective.** -/
theorem circMap_bijective {P : AddCircle (1 : ℝ) → ℝ} (hP : Continuous P)
    (hm : StrictMono (fun u : ℝ => u + P u)) : Function.Bijective (circMap P) := by
  constructor
  · intro x y h
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective y
    have h' : ((u + P u : ℝ) : AddCircle (1 : ℝ)) = ((v + P v : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← circMap_coe, ← circMap_coe]; exact h
    obtain ⟨k, hk⟩ := TorusCore.coe_eq_coe_iff_int.mp h'
    have hk' : u + P u = (v + k) + P ((v + k : ℝ) : AddCircle (1 : ℝ)) := by
      rw [coe_add_int]; rw [hk]; ring
    have := hm.injective hk'
    show (u : AddCircle (1 : ℝ)) = (v : AddCircle (1 : ℝ))
    rw [this, coe_add_int]
  · intro y
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hc : Continuous (fun u : ℝ => u + P u) := continuous_id.add (hP.comp (AddCircle.continuous_mk' 1))
    obtain ⟨u, hu⟩ := surjective_of_period hc (fun u => lift_period P u) w
    exact ⟨u, by rw [circMap_coe]; simp only at hu; rw [hu]⟩

end Poincare4D.ActualBoundaryPsi
