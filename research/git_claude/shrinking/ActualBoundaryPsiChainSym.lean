import ActualBoundaryPsiChainB

/-!
# E2.10e: symmetries of the torus chain — spirals commute with quarter turns and conjugation

Same task (CL-ACTUAL-BOUNDARY-PSI), the E2 mapping-class equation.

* **`spiral_qrot`**: a corner spiral whose angle vanishes from a radius `R ≤ 1/2` commutes with the quarter turns
  `qrot b`.
* **`spiral_conj`**: `conj ∘ spiral β = spiral (−β) ∘ conj`.
* `conjTor`: the reflection `(u, v) ↦ (u, −v)` of the torus. It maps the closed corner disk to itself.
* **`IsoRel.conj`**: isotopies rel the corner disk are carried to isotopies rel the corner disk by `conjTor`.

Not claimed: the instantiation of the chain for `Σ'_tor ∘ ρ`, E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Topology Complex
open TorusCore (π Tor torSurf TorIso)

/-! ### Spirals and lattice symmetries -/

theorem qrot_lat (b : Bool) (m n : ℤ) : ∃ m' n' : ℤ, TorusCore.qrot b ((m : ℂ) + n * I) = (m' : ℂ) + n' * I := by
  unfold TorusCore.qrot
  cases b
  · refine ⟨-n, m, ?_⟩; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring_nf; rw [I_sq]; ring
  · refine ⟨n, -m, ?_⟩; simp only [↓reduceIte]; push_cast; ring_nf; rw [I_sq]; ring

theorem norm_qrot' (b : Bool) (z : ℂ) : ‖TorusCore.qrot b z‖ = ‖z‖ := TorusCore.norm_qrot b z

theorem qrot_sub (b : Bool) (z w : ℂ) : TorusCore.qrot b (z - w) = TorusCore.qrot b z - TorusCore.qrot b w := by
  unfold TorusCore.qrot; ring

theorem qrot_rot (b : Bool) (α : ℝ) (v : ℂ) :
    TorusCore.qrot b (TorusCore.rot α v) = TorusCore.rot α (TorusCore.qrot b v) := by
  unfold TorusCore.qrot TorusCore.rot; ring

theorem qrot_qrot_not' (b : Bool) (w : ℂ) : TorusCore.qrot b (TorusCore.qrot (!b) w) = w := by
  have := TorusCore.qrot_qrot_not (!b) w; rwa [Bool.not_not] at this

theorem nearLat_far {z : ℂ} (L : ℂ) (hL : ∃ m n : ℤ, L = (m : ℂ) + n * I) :
    ‖z - TorusCore.nearLat z‖ ≤ ‖z - L‖ := by
  obtain ⟨m, n, rfl⟩ := hL; exact TorusCore.norm_sub_nearLat_le z m n

/-- **Corner spirals commute with the quarter turns.** -/
theorem spiral_qrot (β : ℝ → ℝ) {R : ℝ} (hR : R ≤ 1 / 2) (hβ : ∀ r, R ≤ r → β r = 0) (b : Bool) (z : ℂ) :
    TorusCore.spiral β (TorusCore.qrot b z) = TorusCore.qrot b (TorusCore.spiral β z) := by
  obtain ⟨m, n, hmn⟩ := TorusCore.nearLat_eq z
  set v := z - TorusCore.nearLat z with hv
  rcases lt_or_ge ‖v‖ (1 / 2) with hv2 | hv2
  · obtain ⟨m', n', hmn'⟩ := qrot_lat b m n
    have hz : TorusCore.qrot b z = (m' : ℂ) + n' * I + TorusCore.qrot b v := by
      rw [← hmn', hv, qrot_sub, hmn]; ring
    have hz' : z = (m : ℂ) + n * I + v := by rw [hv, hmn]; ring
    rw [hz, TorusCore.spiral_lat_add β m' n' (by rw [norm_qrot']; exact hv2), hz',
      TorusCore.spiral_lat_add β m n hv2, norm_qrot']
    unfold TorusCore.qrot TorusCore.rot at *
    rw [← hmn']; ring
  · have h1 : TorusCore.spiral β z = z :=
      TorusCore.spiral_of_far β hβ (by rw [← hv]; linarith)
    rw [h1]
    apply TorusCore.spiral_of_far β hβ
    obtain ⟨m', n', hmn'⟩ := TorusCore.nearLat_eq (TorusCore.qrot b z)
    obtain ⟨m'', n'', hmn''⟩ := qrot_lat (!b) m' n'
    have e : TorusCore.qrot b z - TorusCore.nearLat (TorusCore.qrot b z) =
        TorusCore.qrot b (z - ((m'' : ℂ) + n'' * I)) := by
      rw [qrot_sub, ← hmn'', qrot_qrot_not', hmn']
    rw [e, norm_qrot']
    have := nearLat_far (z := z) _ ⟨m'', n'', rfl⟩
    rw [← hv] at this
    linarith

theorem conj_rot (α : ℝ) (v : ℂ) :
    (starRingEnd ℂ) (TorusCore.rot α v) = TorusCore.rot (-α) ((starRingEnd ℂ) v) := by
  unfold TorusCore.rot
  rw [map_mul, ← Complex.exp_conj]
  congr 2
  simp [Complex.conj_ofReal]

/-- **Corner spirals are reversed by conjugation.** -/
theorem spiral_conj (β : ℝ → ℝ) {R : ℝ} (hR : R ≤ 1 / 2) (hβ : ∀ r, R ≤ r → β r = 0) (z : ℂ) :
    TorusCore.spiral β ((starRingEnd ℂ) z) = (starRingEnd ℂ) (TorusCore.spiral (fun r => -β r) z) := by
  obtain ⟨m, n, hmn⟩ := TorusCore.nearLat_eq z
  set v := z - TorusCore.nearLat z with hv
  have hz' : z = (m : ℂ) + n * I + v := by rw [hv, hmn]; ring
  rcases lt_or_ge ‖v‖ (1 / 2) with hv2 | hv2
  · have hz : (starRingEnd ℂ) z = (m : ℂ) + ((-n : ℤ) : ℂ) * I + (starRingEnd ℂ) v := by
      rw [hz']; simp [map_add, map_mul, Complex.conj_I]
    rw [hz, TorusCore.spiral_lat_add β m (-n) (by rw [Complex.norm_conj]; exact hv2), hz',
      TorusCore.spiral_lat_add _ m n hv2, Complex.norm_conj, map_add, conj_rot, neg_neg]
    simp [map_add, map_mul, Complex.conj_I]
  · have h1 : TorusCore.spiral (fun r => -β r) z = z :=
      TorusCore.spiral_of_far _ (fun r hr => by rw [hβ r hr, neg_zero]) (by rw [← hv]; linarith)
    rw [h1]
    apply TorusCore.spiral_of_far β hβ
    obtain ⟨m', n', hmn'⟩ := TorusCore.nearLat_eq ((starRingEnd ℂ) z)
    have e : (starRingEnd ℂ) z - TorusCore.nearLat ((starRingEnd ℂ) z) =
        (starRingEnd ℂ) (z - ((m' : ℂ) + ((-n' : ℤ) : ℂ) * I)) := by
      rw [hmn']; simp [map_sub, map_add, map_mul, Complex.conj_I]
    rw [e, Complex.norm_conj]
    have := nearLat_far (z := z) _ ⟨m', -n', rfl⟩
    rw [← hv] at this
    linarith

/-! ### The reflection of the torus -/

/-- The reflection `(u, v) ↦ (u, −v)` of the torus. -/
def conjTor : Tor ≃ₜ Tor := (Homeomorph.refl _).prodCongr (Homeomorph.neg _)

theorem conjTor_π (z : ℂ) : conjTor (π z) = π ((starRingEnd ℂ) z) := by
  show ((z.re : AddCircle (1 : ℝ)), -((z.im : ℝ) : AddCircle (1 : ℝ))) = π _
  rw [TorusCore.π_apply, ← AddCircle.coe_neg]
  simp

theorem conjTor_conjTor (x : Tor) : conjTor (conjTor x) = x := by
  obtain ⟨z, rfl⟩ := TorusCore.π_surjective x
  rw [conjTor_π, conjTor_π, Complex.conj_conj]

theorem conjTor_symm : conjTor.symm = conjTor := by
  refine Homeomorph.ext fun x => ?_
  rw [Homeomorph.symm_apply_eq, conjTor_conjTor]

theorem conjTor_corner {x : Tor} (hx : x ∈ closedCorner) : conjTor x ∈ closedCorner := by
  obtain ⟨v, hv, rfl⟩ := hx
  refine ⟨(starRingEnd ℂ) v, ?_, (conjTor_π v).symm⟩
  rw [mem_closedBall_zero_iff, Complex.norm_conj]; rw [mem_closedBall_zero_iff] at hv; exact hv

/-- Conjugation of a torus homeomorphism by the reflection. -/
def cj (f : Tor ≃ₜ Tor) : Tor ≃ₜ Tor := (conjTor.trans f).trans conjTor

theorem cj_apply (f : Tor ≃ₜ Tor) (x : Tor) : cj f x = conjTor (f (conjTor x)) := rfl

theorem cj_cj (f : Tor ≃ₜ Tor) : cj (cj f) = f := by
  refine Homeomorph.ext fun x => ?_
  rw [cj_apply, cj_apply, conjTor_conjTor, conjTor_conjTor]

/-- **Isotopies rel the corner disk are carried by the reflection.** -/
theorem IsoRel.conj {f g : Tor ≃ₜ Tor} (h : IsoRel f g) : IsoRel (cj f) (cj g) := by
  obtain ⟨H, h0, h1, hfix⟩ := h
  refine ⟨(TorIso.const conjTor).comp (H.comp (TorIso.const conjTor)), ?_, ?_, ?_⟩
  · show ((conjTor).trans ((H.H 0).trans conjTor)) = cj f
    rw [h0]; rfl
  · show ((conjTor).trans ((H.H 1).trans conjTor)) = cj g
    rw [h1]; rfl
  · intro t x hx
    show conjTor (H.H t (conjTor x)) = x
    rw [hfix t _ (conjTor_corner hx), conjTor_conjTor]

theorem IsoRel.of_conj {f g : Tor ≃ₜ Tor} (h : IsoRel (cj f) (cj g)) : IsoRel f g := by
  have := h.conj; rwa [cj_cj, cj_cj] at this

end Poincare4D.ActualBoundaryPsi
