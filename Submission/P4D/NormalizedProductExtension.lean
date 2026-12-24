import Submission.P4D.Port436
import Submission.P4D.CubeExtensionProperty
import Submission.P4D.UniformLocalTimeExtension
import Submission.P4D.TimeCoverAssembly

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap

namespace LashofCubeExtension

variable {P E : Type*} [TopologicalSpace P] [CompactSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [LocallyCompactSpace E]

/-- Extend a product-parameter family whose entire distinguished parameter
slice is inclusion. The induction hypothesis constructs each actual time
slice; compactness produces uniform local time intervals, and finite pasting
produces a single common spatial neighborhood and compact support. -/
theorem exists_normalized_product_extension
    (h4 : Module.finrank ℝ E = 4) (p₀ : P)
    (ih : ExtensionProperty E P p₀)
    (Ω U : TopologicalSpace.Opens E) (hUΩ : U ≤ Ω)
    (f : C((P × unitInterval) × U,E))
    (hinj : ∀ p, Injective (fun x : U => f (p,x)))
    (hvalues : ∀ p x, f (p,x) ∈ Ω)
    (hzero : ∀ t (x : U), f ((p₀,t),x) = x.val)
    (C : Set E) (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ S : Set Ω, IsCompact S ∧ ∃ R : P × unitInterval → Ω ≃ₜ Ω,
      Continuous (fun z : (P × unitInterval) × Ω => R z.1 z.2) ∧
      Continuous (fun z : (P × unitInterval) × Ω => (R z.1).symm z.2) ∧
      (∀ t, R (p₀,t) = Homeomorph.refl Ω) ∧
      (∀ p x, x ∉ S → R p x = x) ∧
      ∃ N : TopologicalSpace.Opens E, C ⊆ N ∧
        ∃ hNU : (N : Set E) ⊆ U, ∀ p (x : N),
          (R p ⟨x.val,hUΩ (hNU x.property)⟩).val =
            f (p,⟨x.val,hNU x.property⟩) := by
  classical
  let fs (s : unitInterval) : C(P × U,E) := ⟨fun z => f ((z.1,s),z.2),
    f.continuous.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)⟩
  choose KB hKB B hB hBi hBzero hBfix N₀ hCN₀ hN₀U hBs using
    fun s : unitInterval => ih Ω U hUΩ (fs s) (fun p => hinj (p,s))
      (fun p => hvalues (p,s)) (hzero s) C hC hCU
  have hBs' (s : unitInterval) (p : P) (x : U) (hx : x.val ∈ N₀ s) :
      (B s p ⟨x.val,hUΩ x.property⟩).val = f ((p,s),x) :=
    hBs s p ⟨x.val,hx⟩
  choose V hv K hK N hCN hNN₀ A hA hAi _hAs hAfix hAa hAidentity using
    fun s : unitInterval =>
      LashofUniformLocalTime.exists_uniform_local_time_extension h4 Ω U (N₀ s)
        hUΩ (hN₀U s) f hinj hvalues C hC (hCN₀ s) s (B s) (hB s) (hBi s)
        (KB s) (hKB s) (hBfix s) (hBs' s)
  let Cs : Set U := Subtype.val ⁻¹' C
  let M₀ : TopologicalSpace.Opens U :=
    ⟨Subtype.val ⁻¹' (N₀ 0 : Set E),(N₀ 0).isOpen.preimage continuous_subtype_val⟩
  let Ms (s : unitInterval) : TopologicalSpace.Opens U :=
    ⟨Subtype.val ⁻¹' (N s : Set E),(N s).isOpen.preimage continuous_subtype_val⟩
  let j : P × U → Ω := fun z => ⟨z.2.val,hUΩ z.2.property⟩
  let g : (P × unitInterval) × U → Ω := fun z => ⟨f z,hvalues z.1 z.2⟩
  have hcover : univ ⊆ ⋃ s, (V s : Set unitInterval) := by
    intro t _
    exact mem_iUnion.mpr ⟨t,hv t⟩
  have hstart : ∀ p y, y ∈ M₀ → B 0 p (j (p,y)) = g ((p,0),y) := by
    intro p y hy
    exact Subtype.ext (hBs' 0 p y hy)
  have hagree : ∀ s p (t : V s) y, y ∈ Ms s →
      A s (p,t) (j (p,y)) = g ((p,t.val),y) := by
    intro s p t y hy
    exact Subtype.ext (hAa s (p,t) y hy)
  obtain ⟨S,hS,R,hR,hRi,hRfix,_hRstart,⟨M,hCsM,_hMM₀,hfinal⟩,hRidentity⟩ :=
    LashofTimeCoverAssembly.exists_family_of_open_cover Cs M₀ (fun _ hx => hCN₀ 0 hx)
      V hcover Ms (fun s _ hx => hCN s hx) (KB 0) (hKB 0) K hK (B 0) (hB 0) (hBi 0) (hBfix 0)
      A hA hAi (fun s p x hx => (hAfix s p x hx).1) j (fun _ => j) g hstart hagree
  let No : TopologicalSpace.Opens E :=
    ⟨Subtype.val '' (M : Set U),U.isOpenEmbedding'.isOpenMap _ M.isOpen⟩
  have hNoU : (No : Set E) ⊆ U := by
    rintro x ⟨y,_,rfl⟩
    exact y.property
  refine ⟨S,hS,R,hR,hRi,?_,hRfix,No,?_,hNoU,?_⟩
  · exact hRidentity p₀ (hBzero 0)
      (fun s => hAidentity s p₀ (hBzero s) (fun t x _ => hzero t x))
  · intro x hx
    exact ⟨⟨x,hCU hx⟩,hCsM hx,rfl⟩
  · intro p x
    have hxM : (⟨x.val,hNoU x.property⟩ : U) ∈ M := by
      obtain ⟨y,hy,he⟩ := x.property
      have hxy : (⟨x.val,hNoU x.property⟩ : U) = y := Subtype.ext he.symm
      exact hxy ▸ hy
    exact congrArg Subtype.val (hfinal p.1 p.2 _ hxM)

end LashofCubeExtension
