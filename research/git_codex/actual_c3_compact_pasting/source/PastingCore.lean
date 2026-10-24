import PastingTarget

noncomputable section
set_option autoImplicit false
universe u v
namespace Poincare4D.ActualC3CompactPasting
open Set Topology unitInterval
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The actual two open pieces: the local domain, and the complement of support. -/
def pastingCover (U K : Set X) : Bool → Set (I × X)
  | false => Prod.snd ⁻¹' U
  | true => Prod.snd ⁻¹' Kᶜ

def localPiece (U K : Set X) (h : I × U → Y) (hh : Continuous h) :
    C(pastingCover U K false, Y) :=
  ⟨fun p => h (p.val.1, ⟨p.val.2,p.property⟩),
    hh.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _))⟩

def outsidePiece (U K : Set X) (f : X → Y) (hf : Continuous f) :
    C(pastingCover U K true, Y) :=
  ⟨fun p => f p.val.2, hf.comp (continuous_snd.comp continuous_subtype_val)⟩

def pastingMaps (f : X → Y) (U K : Set X) (h : I × U → Y)
    (hf : Continuous f) (hh : Continuous h) : ∀ b : Bool, C(pastingCover U K b,Y)
  | false => localPiece U K h hh
  | true => outsidePiece U K f hf

theorem pasting_compatible (f : X → Y) (U K : Set X) (h : I × U → Y)
    (hf : Continuous f) (hh : Continuous h)
    (hrel : ∀ (s : I) (x : U), (x:X) ∉ K → h (s,x) = f x) :
    ∀ (i j : Bool) (p : I × X) (hi : p ∈ pastingCover U K i) (hj : p ∈ pastingCover U K j),
      pastingMaps f U K h hf hh i ⟨p,hi⟩ = pastingMaps f U K h hf hh j ⟨p,hj⟩ := by
  intro i j p hi hj
  cases i <;> cases j
  · rfl
  · exact hrel p.1 ⟨p.2,hi⟩ hj
  · exact (hrel p.1 ⟨p.2,hj⟩ hi).symm
  · rfl

theorem pasting_cover_nhds (U K : Set X) (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) (p : I × X) : ∃ b : Bool, pastingCover U K b ∈ 𝓝 p := by
  by_cases hp : p.2 ∈ U
  · exact ⟨false, (hU.preimage continuous_snd).mem_nhds hp⟩
  · have hnot : p.2 ∉ K := fun h => hp (hKU h)
    exact ⟨true, (hK.isOpen_compl.preimage continuous_snd).mem_nhds hnot⟩

/-- The actual construction is the existing mathlib open-cover gluing operator. -/
def pastedHomotopy (f : X → Y) (U K : Set X) (h : I × U → Y)
    (hf : Continuous f) (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hh : Continuous h)
    (hrel : ∀ (s : I) (x : U), (x:X) ∉ K → h (s,x) = f x) : C(I × X,Y) :=
  ContinuousMap.liftCover (pastingCover U K) (pastingMaps f U K h hf hh)
    (pasting_compatible f U K h hf hh hrel) (pasting_cover_nhds U K hU hK hKU)

theorem pastedHomotopy_local (f : X → Y) (U K : Set X) (h : I × U → Y)
    (hf : Continuous f) (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hh : Continuous h)
    (hrel : ∀ (s : I) (x : U), (x:X) ∉ K → h (s,x) = f x)
    (s : I) (x : U) : pastedHomotopy f U K h hf hU hK hKU hh hrel (s,(x:X)) = h (s,x) := by
  exact ContinuousMap.liftCover_coe (i := false)
    (S := pastingCover U K) (φ := pastingMaps f U K h hf hh)
    (hφ := pasting_compatible f U K h hf hh hrel)
    (hS := pasting_cover_nhds U K hU hK hKU) ⟨(s,(x:X)),x.property⟩

theorem pastedHomotopy_outside (f : X → Y) (U K : Set X) (h : I × U → Y)
    (hf : Continuous f) (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hh : Continuous h)
    (hrel : ∀ (s : I) (x : U), (x:X) ∉ K → h (s,x) = f x)
    (s : I) (x : X) (hx : x ∉ K) :
    pastedHomotopy f U K h hf hU hK hKU hh hrel (s,x) = f x := by
  exact ContinuousMap.liftCover_coe (i := true)
    (S := pastingCover U K) (φ := pastingMaps f U K h hf hh)
    (hφ := pasting_compatible f U K h hf hh hrel)
    (hS := pasting_cover_nhds U K hU hK hKU) ⟨(s,x),hx⟩

theorem exists_pasted_homotopy (f : X → Y) (U K : Set X) (h : I × U → Y)
    (hf : Continuous f) (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hh : Continuous h) (hzero : ∀ x : U, h (0,x) = f x)
    (hrel : ∀ (s : I) (x : U), (x:X) ∉ K → h (s,x) = f x) :
    ∃ G : I × X → Y, Continuous G ∧
      (∀ (s : I) (x : U), G (s,(x:X)) = h (s,x)) ∧
      (∀ (s : I) (x : X), x ∉ K → G (s,x) = f x) ∧
      (∀ x : X, G (0,x) = f x) := by
  let G := pastedHomotopy f U K h hf hU hK hKU hh hrel
  refine ⟨G, G.continuous, pastedHomotopy_local f U K h hf hU hK hKU hh hrel,
    pastedHomotopy_outside f U K h hf hU hK hKU hh hrel, ?_⟩
  intro x
  by_cases hx : x ∈ U
  · exact (pastedHomotopy_local f U K h hf hU hK hKU hh hrel 0 ⟨x,hx⟩).trans (hzero ⟨x,hx⟩)
  · exact pastedHomotopy_outside f U K h hf hU hK hKU hh hrel 0 x (fun hk => hx (hKU hk))

end Poincare4D.ActualC3CompactPasting
