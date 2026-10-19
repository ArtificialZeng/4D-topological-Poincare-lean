import NeighborhoodLiftTransport
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! Actual source-restricted chart transport. No chart is assumed global. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open LashofHandleContract (RegularFamily Cube front AgreeNear)
open LashofNeighborhoodLiftTransport LashofSourceTransport

namespace LashofOpenChartTransfer

variable {E M Q P : Type*} [TopologicalSpace E] [TopologicalSpace M]
  [TopologicalSpace Q] [TopologicalSpace P]

/-- The actual open domain where the chart is defined and has values in V. -/
def preimageOpen (c : OpenPartialHomeomorph E M) (V : TopologicalSpace.Opens M) :
    TopologicalSpace.Opens E :=
  ⟨c.source ∩ c ⁻¹' V,c.isOpen_inter_preimage V.isOpen⟩

/-- The actual image of an open set contained in the chart source. -/
def imageOpen (c : OpenPartialHomeomorph E M) (N : TopologicalSpace.Opens E)
    (hNs : (N : Set E) ⊆ c.source) : TopologicalSpace.Opens M :=
  ⟨c '' (N : Set E),c.isOpen_image_of_subset_source N.isOpen hNs⟩

/-- Pulling along a source-restricted chart preserves TOTAL regularity. -/
def pullOpen (c : OpenPartialHomeomorph E M) (N : TopologicalSpace.Opens E)
    (V : TopologicalSpace.Opens M) (hNs : (N : Set E) ⊆ c.source)
    (hNV : MapsTo c N V) (f : RegularFamily P V Q) : RegularFamily P N Q :=
  let j : N → V := fun x => ⟨c x.val,hNV x.property⟩
  have hi : IsOpenEmbedding (fun x : N => (⟨x.val,hNs x.property⟩ : c.source)) :=
    IsOpenEmbedding.of_comp _ c.open_source.isOpenEmbedding_subtypeVal
      N.isOpen.isOpenEmbedding_subtypeVal
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.of_comp _ V.isOpen.isOpenEmbedding_subtypeVal
      (c.isOpenEmbedding_restrict.comp hi)
  precomposeOpen f j hj

@[simp] theorem pullOpen_eval (c : OpenPartialHomeomorph E M)
    (N : TopologicalSpace.Opens E) (V : TopologicalSpace.Opens M)
    (hNs : (N : Set E) ⊆ c.source) (hNV : MapsTo c N V)
    (f : RegularFamily P V Q) (p : P) (x : N) :
    (pullOpen c N V hNs hNV f).eval (p,x) =
      f.eval (p,⟨c x.val,hNV x.property⟩) := rfl

/-- A real local chart transfers arbitrary-neighborhood lifting to its original
ambient space. All families use only the chart's actual open source. -/
theorem of_openPartialHomeomorph (c : OpenPartialHomeomorph E M) {K X : Set E}
    (hlift : NeighborhoodLiftOn E Q K X)
    (hKS : K ⊆ c.source) (hXS : X ⊆ c.source) :
    NeighborhoodLiftOn M Q (c '' K) (c '' X) := by
  intro V hKV k U f g hfg
  let V₀ := preimageOpen c V
  let U₀ := preimageOpen c U
  have hK₀ : K ⊆ V₀ := fun x hx => ⟨hKS hx,hKV ⟨x,hx,rfl⟩⟩
  have hVs : (V₀ : Set E) ⊆ c.source := fun _ hx => hx.1
  have hUs : (U₀ : Set E) ⊆ c.source := fun _ hx => hx.1
  have hVV : MapsTo c V₀ V := fun _ hx => hx.2
  have hUU : MapsTo c U₀ U := fun _ hx => hx.2
  let f₀ := pullOpen c V₀ V hVs hVV f
  let g₀ := pullOpen c U₀ U hUs hUU g
  have hfg₀ : AgreeNear X f₀.eval (g₀.along (front k)) := by
    obtain ⟨A,hXA,hAV,hAU,heq⟩ := hfg
    let A₀ := preimageOpen c A
    have hXA₀ : X ⊆ A₀ := fun x hx => ⟨hXS hx,hXA ⟨x,hx,rfl⟩⟩
    have hA₀V : A₀ ≤ V₀ := fun _ hx => ⟨hx.1,hAV hx.2⟩
    have hA₀U : A₀ ≤ U₀ := fun _ hx => ⟨hx.1,hAU hx.2⟩
    refine ⟨A₀,hXA₀,hA₀V,hA₀U,?_⟩
    intro p x
    exact heq p ⟨c x.val,x.property.2⟩
  obtain ⟨N,hKN,hNV,F,hfront,hgerm⟩ := hlift V₀ hK₀ k U₀ f₀ g₀ hfg₀
  have hNs : (N : Set E) ⊆ c.source := fun _ hx => (hNV hx).1
  let N' := imageOpen c N hNs
  have hN't : (N' : Set M) ⊆ c.target := by
    rintro y ⟨x,hx,rfl⟩
    exact c.mapsTo (hNs hx)
  have hN'N : MapsTo c.symm N' N := by
    rintro y ⟨x,hx,rfl⟩
    simpa only [c.left_inv (hNs hx)] using hx
  have hKN' : c '' K ⊆ N' := by
    rintro y ⟨x,hx,rfl⟩
    exact ⟨x,hKN hx,rfl⟩
  have hN'V : N' ≤ V := by
    rintro y ⟨x,hx,rfl⟩
    exact (hNV hx).2
  let F' := pullOpen c.symm N' N hN't hN'N F
  refine ⟨N',hKN',hN'V,F',?_,?_⟩
  · intro p x
    have h := hfront p ⟨c.symm x.val,hN'N x.property⟩
    change F.eval ((p,0),⟨c.symm x.val,hN'N x.property⟩) =
      f.eval (p,⟨c (c.symm x.val),_⟩) at h
    change F.eval ((p,0),⟨c.symm x.val,hN'N x.property⟩) = _
    simpa only [c.right_inv (hN't x.property)] using h
  · obtain ⟨A,hXA,hAN,hAU,heq⟩ := hgerm
    have hAs : (A : Set E) ⊆ c.source := fun _ hx => hNs (hAN hx)
    let B := imageOpen c A hAs
    have hXB : c '' X ⊆ B := by
      rintro y ⟨x,hx,rfl⟩
      exact ⟨x,hXA hx,rfl⟩
    have hBN : B ≤ N' := by
      rintro y ⟨x,hx,rfl⟩
      exact ⟨x,hAN hx,rfl⟩
    have hBU : B ≤ U := by
      rintro y ⟨x,hx,rfl⟩
      exact (hAU hx).2
    refine ⟨B,hXB,hBN,hBU,?_⟩
    rintro p ⟨y,x,hx,rfl⟩
    have h := heq p ⟨x,hx⟩
    change F.eval (p,⟨x,hAN hx⟩) = g.eval (p,⟨c x,_⟩) at h
    change F.eval (p,⟨c.symm (c x),_⟩) = g.eval (p,⟨c x,_⟩)
    simpa only [c.left_inv (hAs hx)] using h

end LashofOpenChartTransfer
