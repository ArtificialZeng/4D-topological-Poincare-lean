import ProperExhaustionProductTarget

/-!
# CL-Q-CORE: compatible exhaustion homeomorphisms assemble to a homeomorphism

Proves the frozen `properExhaustionProductTarget` and its endpoint form
`sameWBareProductOfExhaustionTarget`.

The global map is `x ↦ e n x` for any stage containing `x`; it is well defined by iterated compatibility. Its inverse
is `y ↦ (e n).symm y`, using nestedness of `L` and inverse compatibility, which are DERIVED from forward
compatibility. Both are continuous because each point has a stage that is a neighbourhood of it (the interiors cover).
-/

noncomputable section
set_option autoImplicit false
open Set Topology

namespace Poincare4D.ProperExhaustionProduct

universe u v

namespace CompatibleExhaustionHomeomorphs

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  (E : CompatibleExhaustionHomeomorphs X Y)

theorem mono {n m : ℕ} (h : n ≤ m) : E.K n ⊆ E.K m :=
  monotone_nat_of_le_succ E.K_mono h

/-- Iterated forward compatibility. -/
theorem compat' {n m : ℕ} (h : n ≤ m) (x : X) (hx : x ∈ E.K n) :
    ((E.e m ⟨x, E.mono h hx⟩ : E.L m) : Y) = (E.e n ⟨x, hx⟩ : Y) := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hnm ih => exact (E.compat m x (E.mono hnm hx)).trans ih

/-- The target stages are nested (derived). -/
theorem L_mono {n m : ℕ} (h : n ≤ m) : E.L n ⊆ E.L m := by
  intro y hy
  have hx := ((E.e n).symm ⟨y, hy⟩).2
  have h1 : ((E.e m ⟨((E.e n).symm ⟨y, hy⟩ : X), E.mono h hx⟩ : E.L m) : Y) = y := by
    rw [E.compat' h _ hx]
    simp
  rw [← h1]
  exact (E.e m _).2

/-- Iterated inverse compatibility (derived). -/
theorem symm_compat' {n m : ℕ} (h : n ≤ m) (y : Y) (hy : y ∈ E.L n) :
    (((E.e m).symm ⟨y, E.L_mono h hy⟩ : E.K m) : X) = (((E.e n).symm ⟨y, hy⟩ : E.K n) : X) := by
  have hx := ((E.e n).symm ⟨y, hy⟩).2
  have h1 : ((E.e m ⟨((E.e n).symm ⟨y, hy⟩ : X), E.mono h hx⟩ : E.L m) : Y) = y := by
    rw [E.compat' h _ hx]
    simp
  have h2 : E.e m ⟨((E.e n).symm ⟨y, hy⟩ : X), E.mono h hx⟩ = ⟨y, E.L_mono h hy⟩ :=
    Subtype.ext h1
  rw [← h2, Homeomorph.symm_apply_apply]

/-- A stage containing `x` in its interior. -/
def N (x : X) : ℕ := (E.K_cover x).choose

theorem mem_N (x : X) : x ∈ E.K (E.N x) := interior_subset (E.K_cover x).choose_spec

/-- A stage containing `y` in its interior. -/
def M (y : Y) : ℕ := (E.L_cover y).choose

theorem mem_M (y : Y) : y ∈ E.L (E.M y) := interior_subset (E.L_cover y).choose_spec

/-- The assembled forward map. -/
def toFun (x : X) : Y := E.e (E.N x) ⟨x, E.mem_N x⟩

/-- The assembled inverse map. -/
def invFun (y : Y) : X := (E.e (E.M y)).symm ⟨y, E.mem_M y⟩

theorem toFun_eq {n : ℕ} (x : X) (hx : x ∈ E.K n) : E.toFun x = E.e n ⟨x, hx⟩ :=
  (E.compat' (le_max_left (E.N x) n) x (E.mem_N x)).symm.trans
    (E.compat' (le_max_right (E.N x) n) x hx)

theorem invFun_eq {n : ℕ} (y : Y) (hy : y ∈ E.L n) : E.invFun y = (E.e n).symm ⟨y, hy⟩ :=
  (E.symm_compat' (le_max_left (E.M y) n) y (E.mem_M y)).symm.trans
    (E.symm_compat' (le_max_right (E.M y) n) y hy)

theorem left_inv' (x : X) : E.invFun (E.toFun x) = x := by
  have hy : E.toFun x ∈ E.L (E.N x) := (E.e (E.N x) ⟨x, E.mem_N x⟩).2
  rw [E.invFun_eq _ hy]
  have h : (⟨E.toFun x, hy⟩ : E.L (E.N x)) = E.e (E.N x) ⟨x, E.mem_N x⟩ := rfl
  rw [h, Homeomorph.symm_apply_apply]

theorem right_inv' (y : Y) : E.toFun (E.invFun y) = y := by
  have hx : E.invFun y ∈ E.K (E.M y) := ((E.e (E.M y)).symm ⟨y, E.mem_M y⟩).2
  rw [E.toFun_eq _ hx]
  have h : (⟨E.invFun y, hx⟩ : E.K (E.M y)) = (E.e (E.M y)).symm ⟨y, E.mem_M y⟩ := rfl
  rw [h, Homeomorph.apply_symm_apply]

theorem continuous_toFun : Continuous E.toFun := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨n, hn⟩ := E.K_cover x
  have hcont : ContinuousOn E.toFun (E.K n) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : (E.K n).domRestrict E.toFun = fun z => ((E.e n z : E.L n) : Y) := by
      funext z
      exact E.toFun_eq z.1 z.2
    rw [h]
    exact continuous_subtype_val.comp (E.e n).continuous
  exact hcont.continuousAt (mem_interior_iff_mem_nhds.1 hn)

theorem continuous_invFun : Continuous E.invFun := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  obtain ⟨n, hn⟩ := E.L_cover y
  have hcont : ContinuousOn E.invFun (E.L n) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : (E.L n).domRestrict E.invFun = fun z => (((E.e n).symm z : E.K n) : X) := by
      funext z
      exact E.invFun_eq z.1 z.2
    rw [h]
    exact continuous_subtype_val.comp (E.e n).symm.continuous
  exact hcont.continuousAt (mem_interior_iff_mem_nhds.1 hn)

/-- **The assembled homeomorphism.** -/
def homeomorph : X ≃ₜ Y where
  toFun := E.toFun
  invFun := E.invFun
  left_inv := E.left_inv'
  right_inv := E.right_inv'
  continuous_toFun := E.continuous_toFun
  continuous_invFun := E.continuous_invFun

/-- The assembled homeomorphism restricts to every stage map. -/
theorem homeomorph_apply {n : ℕ} (x : X) (hx : x ∈ E.K n) :
    E.homeomorph x = E.e n ⟨x, hx⟩ := E.toFun_eq x hx

end CompatibleExhaustionHomeomorphs

/-- **CL-Q-CORE.** Compatible exhaustion homeomorphisms assemble to a homeomorphism. -/
theorem properExhaustionProductTarget_holds : properExhaustionProductTarget.{u, v} := by
  intro X Y _ _ E
  exact ⟨E.homeomorph⟩

/-- **CL-Q-CORE, endpoint form.** For the actual capped cylinder of the punctured space, compatible exhaustion
homeomorphisms give exactly the product binder of `poincare_of_actual_bare_proper_product`. -/
theorem sameWBareProductOfExhaustionTarget_holds : sameWBareProductOfExhaustionTarget.{u} := by
  intro M _ p U E
  exact ⟨E.homeomorph⟩

end Poincare4D.ProperExhaustionProduct

#print axioms Poincare4D.ProperExhaustionProduct.properExhaustionProductTarget_holds
#print axioms Poincare4D.ProperExhaustionProduct.sameWBareProductOfExhaustionTarget_holds
