import Submission.P4D.Port436
import Submission.P4D.FlatSourceOpenTransport

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Transport a cubical lifting property from one model open set to arbitrary
neighbourhoods using actual source compressions. The geometric compression
hypothesis remains explicit; all families are restored to the original coordinates. -/

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofHandleContract (RegularFamily Cube front AgreeNear)
open LashofSourceTransport

namespace LashofNeighborhoodLiftTransport

variable (M Q : Type*) [TopologicalSpace M] [TopologicalSpace Q]

/-- Cubical lifting on a model open set, without an outer-side or U≤E condition. -/
def CubicalLiftOn (E : TopologicalSpace.Opens M) (K X : Set M) : Prop :=
  ∀ (k : ℕ) (U : TopologicalSpace.Opens M)
    (f : RegularFamily (Cube k) E Q)
    (g : RegularFamily (Cube k × unitInterval) U Q),
    AgreeNear X f.eval (g.along (front k)) →
    ∃ (N : TopologicalSpace.Opens M) (_hKN : K ⊆ N) (hNE : N ≤ E)
      (F : RegularFamily (Cube k × unitInterval) N Q),
      (∀ (p : Cube k) (x : N), F.eval ((p,0),x) =
        f.eval (p,⟨x.val,hNE x.property⟩)) ∧ AgreeNear X F.eval g.eval

/-- The same exact lifting contract for every original open neighbourhood of K. -/
def NeighborhoodLiftOn (K X : Set M) : Prop :=
  ∀ (V : TopologicalSpace.Opens M), K ⊆ V → CubicalLiftOn M Q V K X

variable {M Q}

private def preimageOpen (e : M ≃ₜ M) (A : TopologicalSpace.Opens M) :
    TopologicalSpace.Opens M := ⟨e ⁻¹' A,A.isOpen.preimage e.continuous⟩

private def imageOpen (e : M ≃ₜ M) (A : TopologicalSpace.Opens M) :
    TopologicalSpace.Opens M := ⟨e '' (A : Set M),e.isOpenMap _ A.isOpen⟩

private theorem symm_mapsTo_imageOpen (e : M ≃ₜ M) (A : TopologicalSpace.Opens M) :
    MapsTo e.symm (imageOpen e A) A := by
  rintro y ⟨x,hx,rfl⟩
  simpa only [e.symm_apply_apply] using hx

/-- A genuine compression of the model source transfers the actual model lift
to every original neighbourhood, retaining the full front and same original g. -/
theorem of_compression {E : TopologicalSpace.Opens M} {K X : Set M}
    (hc : CubicalLiftOn M Q E K X) (hKE : K ⊆ E) (hXK : X ⊆ K)
    (hcomp : ∀ (V : TopologicalSpace.Opens M), K ⊆ V →
      ∃ e : M ≃ₜ M, (∀ x ∈ K,e x = x) ∧ MapsTo e E V) :
    NeighborhoodLiftOn M Q K X := by
  intro V hKV k U f g hfg
  obtain ⟨e,hfix,hEV⟩ := hcomp V hKV
  let U' := preimageOpen e U
  have hU : MapsTo e U' U := fun _ hx => hx
  let f' := pullOpen e E V hEV f
  let g' := pullOpen e U' U hU g
  have hfg' : AgreeNear X f'.eval (g'.along (front k)) := by
    obtain ⟨A,hXA,hAV,hAU,heq⟩ := hfg
    let B := E ⊓ preimageOpen e A
    have hXB : X ⊆ B := by
      intro x hx
      refine ⟨hKE (hXK hx),?_⟩
      change e x ∈ A
      rw [hfix x (hXK hx)]
      exact hXA hx
    have hBE : B ≤ E := fun _ hx => hx.1
    have hBU : B ≤ U' := fun _ hx => hAU hx.2
    refine ⟨B,hXB,hBE,hBU,?_⟩
    intro p x
    exact heq p ⟨e x.val,x.property.2⟩
  obtain ⟨N,hKN,hNE,F,hfront,hgerm⟩ := hc k U' f' g' hfg'
  let N' := imageOpen e N
  have hKN' : K ⊆ N' := by
    intro x hx
    exact ⟨x,hKN hx,hfix x hx⟩
  have hNV : N' ≤ V := by
    rintro y ⟨x,hx,rfl⟩
    exact hEV (hNE hx)
  let F' := pullOpen e.symm N' N (symm_mapsTo_imageOpen e N) F
  refine ⟨N',hKN',hNV,F',?_,?_⟩
  · intro p x
    simpa only [F',f',pullOpen_eval,e.apply_symm_apply] using
      hfront p ⟨e.symm x.val,symm_mapsTo_imageOpen e N x.property⟩
  · obtain ⟨A,hXA,hAN,hAU,heq⟩ := hgerm
    let B := imageOpen e A
    have hXB : X ⊆ B := by
      intro x hx
      exact ⟨x,hXA hx,hfix x (hXK hx)⟩
    have hBN : B ≤ N' := by
      rintro x ⟨y,hy,rfl⟩
      exact ⟨y,hAN hy,rfl⟩
    have hBU : B ≤ U := by
      rintro x ⟨y,hy,rfl⟩
      exact hAU hy
    refine ⟨B,hXB,hBN,hBU,?_⟩
    rintro p ⟨x,y,hy,rfl⟩
    simpa only [F',g',pullOpen_eval,e.symm_apply_apply] using heq p ⟨y,hy⟩

end LashofNeighborhoodLiftTransport
