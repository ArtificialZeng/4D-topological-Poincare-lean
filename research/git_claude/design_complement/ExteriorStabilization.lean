import DepthRootLift

/-!
# CL-ACTUAL-DESIGN-COMPLEMENT: stabilization of supported families on the exterior of the residual sets

Root dispatch `bce78d710`. This is a reusable, elementary topology lemma, with no nullity, diameter decay or limit
input. A `SupportedFamily` consists of:
- homeomorphisms `G D : X ≃ₜ Y`;
- CLOSED nested source sets `A D` and target sets `S D`;
- the image law `G D '' A D = S D`;
- support of every increment in the target set: `G (D+1) ((G D)⁻¹ y) = y` for `y ∉ S D`.

From these data:

* `stable` and `symm_stable`: outside `A D`, every later `G D'` agrees with `G D`. Outside `S D`, every later inverse
  agrees.
* **`exteriorHomeomorph F : extA ≃ₜ extS`**, where `extA = (⋂ D, A D)ᶜ` and `extS = (⋂ D, S D)ᶜ`,  is ONE homeomorphism of the exteriors of the residual sets:
  - `exteriorHomeomorph_apply`: the forward value is `G D x` at EVERY depth `D` where `x` has escaped;
  - `exteriorHomeomorph_symm_apply`: the inverse value is `(G D)⁻¹ y` at every depth where `y` has escaped;
  - both inverse identities hold;
  - both maps are continuous, because each is locally a finite `G D` on the OPEN exterior of the closed set `A D`
    (resp. `S D`);
  - `exteriorHomeomorph_image`: each finite exterior maps exactly onto its standard one.

Nothing is defined on the residual sets `⋂ A`, `⋂ S` themselves.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualDesignComplement

open Set Topology Function Filter

/-- **A supported family**: homeomorphisms matching closed nested source sets with closed nested target sets, whose
successive increments are supported in the target sets. -/
structure SupportedFamily (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  /-- The finite maps. -/
  G : ℕ → X ≃ₜ Y
  /-- The source sets (actual tubes). -/
  A : ℕ → Set X
  /-- The target sets (standard tubes). -/
  S : ℕ → Set Y
  isClosed_A : ∀ D, IsClosed (A D)
  isClosed_S : ∀ D, IsClosed (S D)
  A_succ : ∀ D, A (D + 1) ⊆ A D
  S_succ : ∀ D, S (D + 1) ⊆ S D
  image : ∀ D, G D '' A D = S D
  support : ∀ (D : ℕ) (y : Y), y ∉ S D → G (D + 1) ((G D).symm y) = y

namespace SupportedFamily

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (F : SupportedFamily X Y)

/-- The source residual set. -/
def endsA : Set X := ⋂ D, F.A D

/-- The target residual set. -/
def endsS : Set Y := ⋂ D, F.S D

/-- The exterior of the source residual set. -/
def extA : Set X := (F.endsA)ᶜ

/-- The exterior of the target residual set. -/
def extS : Set Y := (F.endsS)ᶜ

theorem A_antitone : Antitone F.A := antitone_nat_of_succ_le F.A_succ

theorem S_antitone : Antitone F.S := antitone_nat_of_succ_le F.S_succ

theorem mem_S_iff (D : ℕ) (x : X) : F.G D x ∈ F.S D ↔ x ∈ F.A D := by
  rw [← F.image D]
  exact (F.G D).injective.mem_set_image

/-- **Forward stabilization**: outside `A D`, all later maps agree with `G D`. -/
theorem stable {D : ℕ} {x : X} (hx : x ∉ F.A D) : ∀ D', D ≤ D' → F.G D' x = F.G D x := by
  intro D' hD'
  induction D', hD' using Nat.le_induction with
  | base => rfl
  | succ D' hle ih =>
    have hx' : x ∉ F.A D' := fun h => hx (F.A_antitone hle h)
    have hy : F.G D' x ∉ F.S D' := fun h => hx' ((F.mem_S_iff D' x).1 h)
    have hs := F.support D' (F.G D' x) hy
    rw [Homeomorph.symm_apply_apply] at hs
    rw [hs, ih]

/-- **Inverse stabilization**: outside `S D`, all later inverses agree with `(G D)⁻¹`. -/
theorem symm_stable {D : ℕ} {y : Y} (hy : y ∉ F.S D) : ∀ D', D ≤ D' → (F.G D').symm y = (F.G D).symm y := by
  intro D' hD'
  induction D', hD' using Nat.le_induction with
  | base => rfl
  | succ D' hle ih =>
    have hy' : y ∉ F.S D' := fun h => hy (F.S_antitone hle h)
    have hs := F.support D' y hy'
    rw [← ih, Homeomorph.symm_apply_eq, hs]

theorem stable_of_escape {x : X} {D₁ D₂ : ℕ} (h₁ : x ∉ F.A D₁) (h₂ : x ∉ F.A D₂) :
    F.G D₁ x = F.G D₂ x := by
  rcases le_total D₁ D₂ with h | h
  · exact (F.stable h₁ D₂ h).symm
  · exact F.stable h₂ D₁ h

theorem symm_stable_of_escape {y : Y} {D₁ D₂ : ℕ} (h₁ : y ∉ F.S D₁) (h₂ : y ∉ F.S D₂) :
    (F.G D₁).symm y = (F.G D₂).symm y := by
  rcases le_total D₁ D₂ with h | h
  · exact (F.symm_stable h₁ D₂ h).symm
  · exact F.symm_stable h₂ D₁ h

theorem exists_escape (x : F.extA) : ∃ D, x.val ∉ F.A D := by
  have hx := x.2
  simp only [extA, endsA, mem_compl_iff, mem_iInter, not_forall] at hx
  exact hx

theorem exists_escape_S (y : F.extS) : ∃ D, y.val ∉ F.S D := by
  have hy := y.2
  simp only [extS, endsS, mem_compl_iff, mem_iInter, not_forall] at hy
  exact hy

/-- The forward exterior value, at any escape depth. -/
def fwd (x : F.extA) : Y := F.G (Classical.choose (F.exists_escape x)) x.val

/-- The inverse exterior value, at any escape depth. -/
def bwd (y : F.extS) : X := (F.G (Classical.choose (F.exists_escape_S y))).symm y.val

theorem fwd_eq (x : F.extA) (D : ℕ) (hx : x.val ∉ F.A D) : F.fwd x = F.G D x.val :=
  F.stable_of_escape (Classical.choose_spec (F.exists_escape x)) hx

theorem bwd_eq (y : F.extS) (D : ℕ) (hy : y.val ∉ F.S D) : F.bwd y = (F.G D).symm y.val :=
  F.symm_stable_of_escape (Classical.choose_spec (F.exists_escape_S y)) hy

theorem fwd_not_mem (x : F.extA) (D : ℕ) (hx : x.val ∉ F.A D) : F.fwd x ∉ F.S D := by
  rw [F.fwd_eq x D hx]
  exact fun h => hx ((F.mem_S_iff D x.val).1 h)

theorem bwd_not_mem (y : F.extS) (D : ℕ) (hy : y.val ∉ F.S D) : F.bwd y ∉ F.A D := by
  rw [F.bwd_eq y D hy]
  intro h
  apply hy
  have h' := (F.mem_S_iff D _).2 h
  rwa [Homeomorph.apply_symm_apply] at h'

theorem fwd_mem (x : F.extA) : F.fwd x ∈ F.extS := by
  obtain ⟨D, hD⟩ := F.exists_escape x
  exact fun hmem => F.fwd_not_mem x D hD (mem_iInter.1 hmem D)

theorem bwd_mem (y : F.extS) : F.bwd y ∈ F.extA := by
  obtain ⟨D, hD⟩ := F.exists_escape_S y
  exact fun hmem => F.bwd_not_mem y D hD (mem_iInter.1 hmem D)

theorem continuous_fwd : Continuous F.fwd := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨D, hD⟩ := F.exists_escape x
  have hU : IsOpen {x' : F.extA | x'.val ∉ F.A D} :=
    (F.isClosed_A D).isOpen_compl.preimage continuous_subtype_val
  have hev : (fun x' : F.extA => F.G D x'.val) =ᶠ[𝓝 x] F.fwd :=
    eventually_of_mem (hU.mem_nhds hD) (fun x' hx' => (F.fwd_eq x' D hx').symm)
  exact ((F.G D).continuous.comp continuous_subtype_val).continuousAt.congr hev

theorem continuous_bwd : Continuous F.bwd := by
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨D, hD⟩ := F.exists_escape_S y
  have hU : IsOpen {y' : F.extS | y'.val ∉ F.S D} :=
    (F.isClosed_S D).isOpen_compl.preimage continuous_subtype_val
  have hev : (fun y' : F.extS => (F.G D).symm y'.val) =ᶠ[𝓝 y] F.bwd :=
    eventually_of_mem (hU.mem_nhds hD) (fun y' hy' => (F.bwd_eq y' D hy').symm)
  exact ((F.G D).symm.continuous.comp continuous_subtype_val).continuousAt.congr hev

/-- **The exterior homeomorphism** of a supported family: ONE homeomorphism between the exteriors of the residual
sets, with both inverse identities and both continuities. -/
def exteriorHomeomorph : F.extA ≃ₜ F.extS where
  toFun x := ⟨F.fwd x, F.fwd_mem x⟩
  invFun y := ⟨F.bwd y, F.bwd_mem y⟩
  left_inv x := by
    apply Subtype.ext
    obtain ⟨D, hD⟩ := F.exists_escape x
    change F.bwd ⟨F.fwd x, F.fwd_mem x⟩ = x.val
    rw [F.bwd_eq _ D (F.fwd_not_mem x D hD)]
    show (F.G D).symm (F.fwd x) = x.val
    rw [F.fwd_eq x D hD, Homeomorph.symm_apply_apply]
  right_inv y := by
    apply Subtype.ext
    obtain ⟨D, hD⟩ := F.exists_escape_S y
    change F.fwd ⟨F.bwd y, F.bwd_mem y⟩ = y.val
    rw [F.fwd_eq _ D (F.bwd_not_mem y D hD)]
    show F.G D (F.bwd y) = y.val
    rw [F.bwd_eq y D hD, Homeomorph.apply_symm_apply]
  continuous_toFun := F.continuous_fwd.subtype_mk _
  continuous_invFun := F.continuous_bwd.subtype_mk _

/-- **The forward formula at EVERY escape depth.** -/
theorem exteriorHomeomorph_apply (x : F.extA) (D : ℕ) (hx : x.val ∉ F.A D) :
    (F.exteriorHomeomorph x).val = F.G D x.val :=
  F.fwd_eq x D hx

/-- **The inverse formula at EVERY escape depth.** -/
theorem exteriorHomeomorph_symm_apply (y : F.extS) (D : ℕ) (hy : y.val ∉ F.S D) :
    (F.exteriorHomeomorph.symm y).val = (F.G D).symm y.val :=
  F.bwd_eq y D hy

/-- **Each finite exterior goes exactly onto its standard finite exterior.** -/
theorem exteriorHomeomorph_image (D : ℕ) :
    F.exteriorHomeomorph '' {x | x.val ∉ F.A D} = {y | y.val ∉ F.S D} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact F.fwd_not_mem x D hx
  · intro hy
    refine ⟨F.exteriorHomeomorph.symm y, ?_, F.exteriorHomeomorph.apply_symm_apply y⟩
    exact F.bwd_not_mem y D hy

end SupportedFamily

end Poincare4D.ActualDesignComplement
