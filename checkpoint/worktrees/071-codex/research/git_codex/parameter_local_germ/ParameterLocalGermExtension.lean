import FlatCollarGermTransport
import CompactModelWindow
import LocalRegularAmbientFactorization
import NormalizedHandleExtension

/-! Parameter-local extension from the original common attaching germ.
The spatial compression, compact-source factorization, normalized sample,
and restoration are all constructed; no sample/extension certificate is an input.
This does not perform finite assembly of incoming parameter faces. -/

noncomputable section
set_option autoImplicit false
open Set Topology Function Poincare4D LashofHandleContract LashofInitialPatch
open LashofSourceTransport LashofCollarGermTransport
open scoped ContinuousMap

namespace LashofParameterLocalGerm

private theorem M₁_le_expanded : M₁ ≤ expanded := by
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem core_subset_M₁ : handleCore ⊆ M₁ := by
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- A genuine original regular family admits a handle extension on a parameter
neighborhood, for every small cubical parameter map and every matching original
front. The result is restored to the original spatial coordinates. -/
theorem exists_parameter_local_germ_handle_extension
    {P : Type*} [TopologicalSpace P] [T2Space P]
    (U A : TopologicalSpace.Opens Euclidean4)
    (hA : attaching ⊆ A) (hAE : A ≤ expanded) (hAU : A ≤ U)
    (g : RegularFamily P U Euclidean4) (p₀ : P) :
    ∃ V : TopologicalSpace.Opens P, ∃ _hp₀ : p₀ ∈ V,
      ∀ (k : ℕ) (a : C(Cube k × unitInterval, V)),
        (a (0,0)).val = p₀ →
        ∀ (f : RegularFamily (Cube k) expanded Euclidean4),
          (∀ p (x : A),
            f.eval (p,⟨x.val,hAE x.property⟩) =
              g.eval ((a (p,0)).val,⟨x.val,hAU x.property⟩)) →
          ∃ (N : TopologicalSpace.Opens Euclidean4) (_ : handleCore ⊆ N)
            (hNE : N ≤ expanded)
            (F : RegularFamily (Cube k × unitInterval) N Euclidean4),
            (∀ p (x : N), F.eval ((p,0),x) =
              f.eval (p,⟨x.val,hNE x.property⟩)) ∧
            AgreeNear attaching F.eval
              (g.along ⟨fun u => (a u).val,
                continuous_subtype_val.comp a.continuous⟩) := by
  obtain ⟨e,hcore,hfix,hE,hcollar⟩ :=
    LashofCollarCompression.exists_collar_compression A hA
  let hU : MapsTo e collar U := fun x hx => hAU (hcollar hx)
  let G : RegularFamily P collar Euclidean4 := pullOpen e collar U hU g
  have h4 : Module.finrank ℝ Euclidean4 = 4 := by simp
  obtain ⟨V,hp₀,S,hS,R,hR,hRi,hRzero,hRfix,L,hCL,hLU,hfactor⟩ :=
    LashofLocalRegularAmbient.exists_local_regular_ambient_factorization
      h4 collar G p₀ (closure (W₀ : Set Euclidean4))
      isCompact_closure_W₀ closure_W₀_subset_collar
  refine ⟨V,hp₀,?_⟩
  intro k a ha f hfrontA
  let ar : C(Cube k × unitInterval, P) :=
    ⟨fun u => (a u).val,continuous_subtype_val.comp a.continuous⟩
  let gr : RegularFamily (Cube k × unitInterval) U Euclidean4 := g.reparam ar
  let τ : collar → Euclidean4 := fun x => G.eval (p₀,x)
  have hτ : IsLocalHomeomorph τ := IsLocalHomeomorph.fiber_of_prod G.regular p₀
  let j : C(W₀,collar) :=
    ⟨fun x => ⟨x.val,W₀_le_collar x.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let h : C(((Cube k × unitInterval) × W₀), Euclidean4) :=
    ⟨fun z => (R (a z.1) (j z.2)).val,
      continuous_subtype_val.comp (hR.comp
        ((a.continuous.comp continuous_fst).prodMk (j.continuous.comp continuous_snd)))⟩
  have hinj (u : Cube k × unitInterval) : Injective (fun x : W₀ => h (u,x)) := by
    intro x y hxy
    have heq : R (a u) (j x) = R (a u) (j y) := Subtype.ext hxy
    have hj : j x = j y := (R (a u)).injective heq
    exact Subtype.ext (congrArg (fun z : collar => z.val) hj)
  have hland (u : Cube k × unitInterval) (x : W₀) : h (u,x) ∈ collar :=
    (R (a u) (j x)).property
  have hzero (x : W₀) : h ((0,0),x) = x.val := by
    have haz : a (0,0) = ⟨p₀,hp₀⟩ := Subtype.ext ha
    change (R (a (0,0)) (j x)).val = x.val
    rw [haz,hRzero]
    rfl
  have hfactors (u : Cube k × unitInterval) (x : W₀) :
      τ ⟨h (u,x),hland u x⟩ = G.eval ((ar u),j x) := by
    let y : L := ⟨x.val,hCL (subset_closure x.property)⟩
    exact hfactor (a u) y
  let hME : MapsTo e M₁ expanded := fun x hx => hE (M₁_le_expanded hx)
  let fm : RegularFamily (Cube k) M₁ Euclidean4 := pullOpen e M₁ expanded hME f
  have hsample (p : Cube k) (x : W₀) (hx : x.val ∈ M₁) :
      fm.eval (p,⟨x.val,hx⟩) = τ ⟨h ((p,0),x),hland (p,0) x⟩ := by
    calc
      fm.eval (p,⟨x.val,hx⟩) =
          g.eval ((a (p,0)).val,⟨e x.val,hU (W₀_le_collar x.property)⟩) :=
        hfrontA p ⟨e x.val,hcollar (W₀_le_collar x.property)⟩
      _ = τ ⟨h ((p,0),x),hland (p,0) x⟩ := (hfactors (p,0) x).symm
  obtain ⟨B,hAB,hBM,hBW,H,hHzero,hH⟩ :=
    LashofNormalizedHandleExtension.exists_normalized_sample_handle_extension
      k W₀ W₀_le_collar closure_D₂_subset_W₀ fm τ hτ h hinj hland hzero hsample
  have hmodelFront (p : Cube k) (x : M₁) :
      H.eval ((p,0),x) = (pullOpen e expanded expanded hE f).eval
        (p,⟨x.val,M₁_le_expanded x.property⟩) := hHzero p x
  have hmodelGerm : AgreeNear attaching H.eval (pullOpen e collar U hU gr).eval := by
    refine ⟨B,hAB,hBM,hBW.trans W₀_le_collar,?_⟩
    intro u x
    exact (hH u.1 u.2 x).trans (hfactors u ⟨x.val,hBW x.property⟩)
  exact restore_handle_extension k U f gr e hcore hfix hE hU
    M₁ core_subset_M₁ M₁_le_expanded H hmodelFront hmodelGerm

end LashofParameterLocalGerm
