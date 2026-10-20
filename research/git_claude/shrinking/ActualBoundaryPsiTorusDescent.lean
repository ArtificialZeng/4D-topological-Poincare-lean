import ActualBoundaryPsiTorusCore
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# E2.4: the torus `(ℝ/ℤ)²`, descent of lattice-compatible plane families, and the descended braid isotopy

Same task (CL-ACTUAL-BOUNDARY-PSI), route `E2-TORUS-ROUTE.md`. The torus is `Tor = AddCircle 1 × AddCircle 1` with
the covering `π z = (Re z, Im z) mod ℤ²`, an open quotient map.

* `Compat f`: `f` moves every lattice coset into a lattice coset. Such `f` descend (`descend`, `descend_π`,
  continuity); compatible jointly continuous families descend to jointly continuous families; compatible
  homeomorphisms with compatible inverses descend to homeomorphisms (`descendHomeo`).
* `PlaneIso.comp`, `PlaneIso.symm`, `PlaneIso.trans` (concatenation): the isotopy algebra on the plane.
* `TorIso`: jointly continuous families of homeomorphisms of the torus; `PlaneIso.descend`.
* `braidTor`: the descended braid isotopy. It runs from `T_a T_b T_a` to `T_b T_a T_b` and FIXES the closed corner disk
  `π (closedBall 0 ε)` pointwise at every time (`braidTor_fix_corner`).

Not claimed: the chart from the model surface, `Z`, E2.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TorusCore

open Complex Set

/-- The torus. -/
abbrev Tor := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- The covering map of the torus. -/
def π (z : ℂ) : Tor := ((z.re : AddCircle (1 : ℝ)), (z.im : AddCircle (1 : ℝ)))

theorem continuous_π : Continuous π :=
  (continuous_quotient_mk'.comp Complex.continuous_re).prodMk (continuous_quotient_mk'.comp Complex.continuous_im)

theorem isOpenQuotientMap_π : IsOpenQuotientMap π := by
  have h1 : IsOpenQuotientMap (Prod.map (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))
      (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))) :=
    QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  have h2 : IsOpenQuotientMap (fun z : ℂ => (z.re, z.im)) :=
    Complex.equivRealProdCLM.toHomeomorph.isOpenQuotientMap
  exact h1.comp h2

theorem π_surjective : Function.Surjective π := isOpenQuotientMap_π.surjective

theorem coe_eq_coe_iff_int {a b : ℝ} : (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ)) ↔ ∃ k : ℤ, a = b + k := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨-k, ?_⟩; simp only [zsmul_eq_mul, mul_one] at hk; push_cast; linarith
  · rintro ⟨k, hk⟩; refine ⟨-k, ?_⟩; simp only [zsmul_eq_mul, mul_one]; push_cast; linarith

theorem π_eq_π_iff {z w : ℂ} : π z = π w ↔ ∃ m n : ℤ, z = w + ((m : ℂ) + n * I) := by
  unfold π
  rw [Prod.mk.injEq, coe_eq_coe_iff_int, coe_eq_coe_iff_int]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨m, n, Complex.ext (by simp [hm]) (by simp [hn])⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨⟨m, by simp⟩, ⟨n, by simp⟩⟩

theorem π_add_lat (z : ℂ) (m n : ℤ) : π (z + ((m : ℂ) + n * I)) = π z := π_eq_π_iff.mpr ⟨m, n, rfl⟩

/-! ### Descent -/

/-- `f` maps lattice cosets into lattice cosets. -/
def Compat (f : ℂ → ℂ) : Prop :=
  ∀ (z : ℂ) (m n : ℤ), ∃ m' n' : ℤ, f (z + ((m : ℂ) + n * I)) = f z + ((m' : ℂ) + n' * I)

theorem Compat.π_eq {f : ℂ → ℂ} (hf : Compat f) {z w : ℂ} (h : π z = π w) : π (f z) = π (f w) := by
  obtain ⟨m, n, rfl⟩ := π_eq_π_iff.mp h
  obtain ⟨m', n', h'⟩ := hf w m n
  rw [h', π_add_lat]

/-- A section of the covering. -/
def sec (p : Tor) : ℂ := (π_surjective p).choose

theorem π_sec (p : Tor) : π (sec p) = p := (π_surjective p).choose_spec

/-- The descended map. -/
def descend (f : ℂ → ℂ) (p : Tor) : Tor := π (f (sec p))

theorem descend_π {f : ℂ → ℂ} (hf : Compat f) (z : ℂ) : descend f (π z) = π (f z) :=
  hf.π_eq (π_sec (π z))

theorem continuous_descend {f : ℂ → ℂ} (hf : Compat f) (hc : Continuous f) : Continuous (descend f) := by
  rw [← isOpenQuotientMap_π.continuous_comp_iff]
  have : descend f ∘ π = π ∘ f := funext (descend_π hf)
  rw [this]; exact continuous_π.comp hc

/-- Joint continuity of a descended family. -/
theorem continuous_descend_family {F : ℝ → ℂ → ℂ} (hF : ∀ t, Compat (F t))
    (hc : Continuous (fun q : ℝ × ℂ => F q.1 q.2)) : Continuous (fun q : ℝ × Tor => descend (F q.1) q.2) := by
  have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) π) := IsOpenQuotientMap.id.prodMap isOpenQuotientMap_π
  rw [← hq.continuous_comp_iff]
  have : (fun q : ℝ × Tor => descend (F q.1) q.2) ∘ Prod.map id π = fun q : ℝ × ℂ => π (F q.1 q.2) := by
    funext q; exact descend_π (hF q.1) q.2
  rw [this]; exact continuous_π.comp hc

theorem descend_comp {f g : ℂ → ℂ} (hf : Compat f) (hg : Compat g) (p : Tor) :
    descend g (descend f p) = descend (g ∘ f) p := by
  obtain ⟨z, rfl⟩ := π_surjective p
  have hgf : Compat (g ∘ f) := by
    intro z m n
    obtain ⟨m', n', h'⟩ := hf z m n
    obtain ⟨m'', n'', h''⟩ := hg (f z) m' n'
    exact ⟨m'', n'', by simp only [Function.comp, h', h'']⟩
  rw [descend_π hf, descend_π hg, descend_π hgf]; rfl

theorem descend_id (p : Tor) : descend id p = p := by
  obtain ⟨z, rfl⟩ := π_surjective p
  exact descend_π (fun z m n => ⟨m, n, rfl⟩) z

/-- **A compatible homeomorphism with a compatible inverse descends to a homeomorphism of the torus.** -/
def descendHomeo (e : ℂ ≃ₜ ℂ) (he : Compat e) (he' : Compat e.symm) : Tor ≃ₜ Tor where
  toFun := descend e
  invFun := descend e.symm
  left_inv p := by
    rw [descend_comp he he']
    have : (e.symm ∘ e : ℂ → ℂ) = id := funext e.symm_apply_apply
    rw [this, descend_id]
  right_inv p := by
    rw [descend_comp he' he]
    have : (e ∘ e.symm : ℂ → ℂ) = id := funext e.apply_symm_apply
    rw [this, descend_id]
  continuous_toFun := continuous_descend he e.continuous
  continuous_invFun := continuous_descend he' e.symm.continuous

theorem descendHomeo_π (e : ℂ ≃ₜ ℂ) (he : Compat e) (he' : Compat e.symm) (z : ℂ) :
    descendHomeo e he he' (π z) = π (e z) := descend_π he z

/-- An inverse of a map moving every coset by a lattice bijection is again compatible. -/
theorem Compat.symm_of_add {e : ℂ ≃ₜ ℂ} (L : ℤ × ℤ ≃ ℤ × ℤ)
    (hL : ∀ (z : ℂ) (m n : ℤ), e (z + ((m : ℂ) + n * I)) = e z + (((L (m, n)).1 : ℂ) + (L (m, n)).2 * I)) :
    Compat e.symm := by
  intro z m n
  obtain ⟨m₀, n₀⟩ := L.symm (m, n)
  refine ⟨(L.symm (m, n)).1, (L.symm (m, n)).2, ?_⟩
  apply e.injective
  rw [e.apply_symm_apply, hL, e.apply_symm_apply, Equiv.apply_symm_apply]

/-! ### Isotopy algebra on the plane and on the torus -/

namespace PlaneIso

/-- Pointwise composition at every time: first `A`, then `B`. -/
def comp (A B : PlaneIso) : PlaneIso where
  H t := (A.H t).trans (B.H t)
  cont := B.cont.comp (continuous_fst.prodMk A.cont)
  cont_symm := A.cont_symm.comp (continuous_fst.prodMk B.cont_symm)

/-- The inverse at every time. -/
def symm (A : PlaneIso) : PlaneIso where
  H t := (A.H t).symm
  cont := A.cont_symm
  cont_symm := by
    have : (fun q : ℝ × ℂ => (A.H q.1).symm.symm q.2) = fun q => A.H q.1 q.2 := by
      funext q; rfl
    rw [this]; exact A.cont

/-- Reparametrize time by a continuous map. -/
def reparam (A : PlaneIso) (f : ℝ → ℝ) (hf : Continuous f) : PlaneIso where
  H t := A.H (f t)
  cont := A.cont.comp ((hf.comp continuous_fst).prodMk continuous_snd)
  cont_symm := A.cont_symm.comp ((hf.comp continuous_fst).prodMk continuous_snd)

/-- The constant family. -/
def const (e : ℂ ≃ₜ ℂ) : PlaneIso where
  H _ := e
  cont := e.continuous.comp continuous_snd
  cont_symm := e.symm.continuous.comp continuous_snd

end PlaneIso

/-- A jointly continuous family of homeomorphisms of the torus with jointly continuous inverses. -/
structure TorIso where
  H : ℝ → Tor ≃ₜ Tor
  cont : Continuous (fun q : ℝ × Tor => H q.1 q.2)
  cont_symm : Continuous (fun q : ℝ × Tor => (H q.1).symm q.2)

/-- **Descent of a compatible plane isotopy.** -/
def PlaneIso.descend (A : PlaneIso) (hA : ∀ t, Compat (A.H t)) (hA' : ∀ t, Compat (A.H t).symm) : TorIso where
  H t := descendHomeo (A.H t) (hA t) (hA' t)
  cont := continuous_descend_family (F := fun t z => A.H t z) hA A.cont
  cont_symm := continuous_descend_family (F := fun t z => (A.H t).symm z) hA' A.cont_symm

theorem PlaneIso.descend_π (A : PlaneIso) (hA : ∀ t, Compat (A.H t)) (hA' : ∀ t, Compat (A.H t).symm)
    (t : ℝ) (z : ℂ) : (A.descend hA hA').H t (π z) = π (A.H t z) :=
  descendHomeo_π (A.H t) (hA t) (hA' t) z

/-! ### The descended braid isotopy -/

section BraidTor

variable {δ ε R : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hεR : ε < R) (hR : R < 1 / 8)
include hδ hδ2 hεR hR

/-- The lattice permutation of the braid isotopy, `(m, n) ↦ (n, -m)`. -/
def rotL : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, -p.1)
  invFun p := (-p.2, p.1)
  left_inv p := by simp
  right_inv p := by simp

omit hδ hδ2 hεR hR in
theorem rotL_apply (p : ℤ × ℤ) : rotL p = (p.2, -p.1) := rfl

theorem compat_braid (t : ℝ) : Compat ((braidIso hδ hδ2 hεR hR).H t) := by
  intro z m n
  exact ⟨n, -m, by rw [braidIso_add_lat]; push_cast; ring⟩

theorem compat_braid_symm (t : ℝ) : Compat ((braidIso hδ hδ2 hεR hR).H t).symm :=
  Compat.symm_of_add rotL (fun z m n => by
    rw [braidIso_add_lat, rotL_apply]; push_cast; ring)

/-- **The braid isotopy on the torus.** -/
def braidTor : TorIso :=
  (braidIso hδ hδ2 hεR hR).descend (compat_braid hδ hδ2 hεR hR) (compat_braid_symm hδ hδ2 hεR hR)

theorem braidTor_π (t : ℝ) (z : ℂ) :
    (braidTor hδ hδ2 hεR hR).H t (π z) = π ((braidIso hδ hδ2 hεR hR).H t z) :=
  PlaneIso.descend_π _ _ _ t z

/-- **Every map of the torus braid isotopy fixes the closed corner disk of radius `ε` pointwise.** -/
theorem braidTor_fix_corner (hεδ : ε ≤ δ / 4) (t : ℝ) {v : ℂ} (hv : ‖v‖ ≤ ε) :
    (braidTor hδ hδ2 hεR hR).H t (π v) = π v := by
  rw [braidTor_π]
  have h := braidIso_near hδ hδ2 hεR hR hεδ t 0 0 hv
  simp only [Int.cast_zero, zero_mul, add_zero, zero_add, sub_zero] at h
  rw [h]

end BraidTor

end Poincare4D.ActualBoundaryPsi.TorusCore
