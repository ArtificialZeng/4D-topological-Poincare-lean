import Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.CubicalExtensionInput
import Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.LashofHandleContract

noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap

namespace LashofCubeAdapter

variable {E : Type*} [TopologicalSpace E]

/-- The original nested-open source as an actual open subset of E. -/
def flattenOpen (Ω : TopologicalSpace.Opens E) (U : TopologicalSpace.Opens Ω) :
    TopologicalSpace.Opens E :=
  ⟨Subtype.val '' (U : Set Ω), Ω.isOpenEmbedding'.isOpenMap _ U.isOpen⟩

theorem flattenOpen_le (Ω : TopologicalSpace.Opens E) (U : TopologicalSpace.Opens Ω) :
    flattenOpen Ω U ≤ Ω := by
  rintro x ⟨y,hy,rfl⟩
  exact y.property

/-- This homeomorphism uses the same physical point in E in both directions;
no algebraic or smooth structure is imposed on the open subtype Ω. -/
def nestedOpenHomeomorph (Ω : TopologicalSpace.Opens E) (U : TopologicalSpace.Opens Ω) :
    U ≃ₜ flattenOpen Ω U := Ω.isOpenEmbedding'.isEmbedding.homeomorphImage (U : Set Ω)

@[simp] theorem nestedOpenHomeomorph_val (Ω : TopologicalSpace.Opens E)
    (U : TopologicalSpace.Opens Ω) (x : U) :
    (nestedOpenHomeomorph Ω U x).val = x.val.val := rfl

@[simp] theorem nestedOpenHomeomorph_symm_val (Ω : TopologicalSpace.Opens E)
    (U : TopologicalSpace.Opens Ω) (x : flattenOpen Ω U) :
    ((nestedOpenHomeomorph Ω U).symm x).val.val = x.val :=
  congrArg Subtype.val ((nestedOpenHomeomorph Ω U).apply_symm_apply x)

/-- A precise conditional consumer. The unproved all-k cubical input is an
explicit premise; this theorem constructs the actual nested-open/parameter
adapters and proves exactly the previously recorded Theorem C contract. -/
theorem theoremCOpenEuclidean_of_cubical
    (H : CubicalExtensionInput Poincare4D.Euclidean4) :
    LashofHandleContract.TheoremCOpenEuclideanInput := by
  intro k Ω C hC U hCU h hinj hzero
  let W := flattenOpen Ω U
  let e := nestedOpenHomeomorph Ω U
  have hWΩ : W ≤ Ω := flattenOpen_le Ω U
  let Cabs : Set Poincare4D.Euclidean4 := Subtype.val '' C
  have hCabs : IsCompact Cabs := hC.image continuous_subtype_val
  have hCabsW : Cabs ⊆ W := by
    rintro x ⟨y,hy,rfl⟩
    exact ⟨y,hCU hy,rfl⟩
  have hhi : ∀ p, Injective (fun x : U => h.eval (p,x)) := by
    intro p x y he
    have hh : h.total (p,x) = h.total (p,y) := Prod.ext rfl he
    exact congrArg Prod.snd (hinj hh)
  let g : C((Cube k × unitInterval) × W,Poincare4D.Euclidean4) :=
    ⟨fun z => (h.eval (z.1,e.symm z.2)).val,
      continuous_subtype_val.comp (h.eval.continuous.comp
        (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))⟩
  have hgi : ∀ p, Injective (fun x : W => g (p,x)) := by
    intro p x y he
    apply e.symm.injective
    exact hhi p (Subtype.ext he)
  have hgzero (x : W) : g ((0,0),x) = x.val := by
    exact (congrArg Subtype.val (hzero (e.symm x))).trans
      (nestedOpenHomeomorph_symm_val Ω U x)
  let f := mergeParameters k g
  have hfi : ∀ p, Injective (fun x : W => f (p,x)) := mergeParameters_injective k g hgi
  have hfvalues : ∀ p x, f (p,x) ∈ Ω := fun p x => (h.eval _).property
  have hfzero (x : W) : f (0,x) = x.val := by
    simpa only [f,mergeParameters_zero] using hgzero x
  obtain ⟨S,hS,R,hR,hRi,hRzero,hRfix,N,hCN,hNW,hagree⟩ :=
    H (k+1) Ω W hWΩ f hfi hfvalues hfzero Cabs hCabs hCabsW
  let A : Cube k × unitInterval → Ω ≃ₜ Ω := fun p => R (cubeProductHomeomorph k p)
  have hA : Continuous (fun z : (Cube k × unitInterval) × Ω => A z.1 z.2) :=
    hR.comp (((cubeProductHomeomorph k).continuous.comp continuous_fst).prodMk continuous_snd)
  have hAi : Continuous (fun z : (Cube k × unitInterval) × Ω => (A z.1).symm z.2) :=
    hRi.comp (((cubeProductHomeomorph k).continuous.comp continuous_fst).prodMk continuous_snd)
  let G : ((Cube k × unitInterval) × Ω) ≃ₜ ((Cube k × unitInterval) × Ω) :=
    { toFun := fun z => (z.1,A z.1 z.2)
      invFun := fun z => (z.1,(A z.1).symm z.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp
      continuous_toFun := continuous_fst.prodMk hA
      continuous_invFun := continuous_fst.prodMk hAi }
  let V : TopologicalSpace.Opens Ω :=
    ⟨Subtype.val ⁻¹' (N : Set Poincare4D.Euclidean4),
      N.isOpen.preimage continuous_subtype_val⟩
  have hCV : C ⊆ V := fun x hx => hCN ⟨x,hx,rfl⟩
  have hVU : V ≤ U := by
    intro x hx
    obtain ⟨y,hy,he⟩ := hNW hx
    have hxy : x = y := Subtype.ext he.symm
    exact hxy ▸ hy
  refine ⟨G,fun _ => rfl,?_,⟨S,hS,?_⟩,V,hCV,hVU,?_⟩
  · intro x
    change R (cubeProductHomeomorph k (0,0)) x = x
    rw [cubeProductHomeomorph_zero,hRzero]
    rfl
  · intro p x hx
    exact hRfix (cubeProductHomeomorph k p) x hx
  · intro p x
    apply Subtype.ext
    have he := hagree (cubeProductHomeomorph k p) ⟨x.val.val,x.property⟩
    have hs : e.symm ⟨x.val.val,hNW x.property⟩ = ⟨x.val,hVU x.property⟩ := by
      apply e.injective
      rw [e.apply_symm_apply]
      apply Subtype.ext
      rfl
    simp only [f,mergeParameters_apply,Homeomorph.symm_apply_apply] at he
    change (R (cubeProductHomeomorph k p) x.val).val =
      (h.eval (p,e.symm ⟨x.val.val,hNW x.property⟩)).val at he
    rw [hs] at he
    exact he

end LashofCubeAdapter
