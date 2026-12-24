import Submission.P4D.Port436
import Submission.P4D.CompactLocalHomeomorph
import Submission.P4D.LashofHandleContract

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! A regular family over compact parameters is simultaneously injective on
one actual open spatial neighborhood of any specified source point. -/
noncomputable section
set_option autoImplicit false
open Set Topology Function
open LashofHandleContract (RegularFamily)

namespace LashofUniformPointEmbedding

variable {P M Q : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
  [TopologicalSpace M] [TopologicalSpace Q] [T2Space Q]

/-- Compactness is used on the whole parameter-by-point slice of the actual
total local homeomorphism. The resulting open neighborhood is independent
of the parameter, with no global injectivity assumption on the family. -/
theorem exists_uniform_point_embedding
    (U : TopologicalSpace.Opens M) (g : RegularFamily P U Q)
    (x₀ : M) (hx₀ : x₀ ∈ U) :
    ∃ W : TopologicalSpace.Opens M, x₀ ∈ W ∧
      ∃ hWU : W ≤ U, ∀ p : P,
        Injective (fun x : W => g.eval (p, ⟨x.val, hWU x.property⟩)) := by
  let xU : U := ⟨x₀, hx₀⟩
  have hK : IsCompact (univ ×ˢ {xU} : Set (P × U)) :=
    isCompact_univ.prod isCompact_singleton
  have hiK : InjOn g.total (univ ×ˢ {xU} : Set (P × U)) := by
    intro x hx y hy hxy
    apply Prod.ext
    · exact congrArg (fun z : P × Q => z.1) hxy
    · exact (mem_singleton_iff.mp hx.2).trans (mem_singleton_iff.mp hy.2).symm
  obtain ⟨O, hO, hKO, hiO⟩ :=
    g.regular.isLocallyInjective.exists_open_injOn_of_isCompact
      g.total.continuous hK hiK
  obtain ⟨A, V, _hA, hV, hPA, hxV, hAV⟩ :=
    generalized_tube_lemma (isCompact_univ : IsCompact (univ : Set P))
      (isCompact_singleton : IsCompact ({xU} : Set U)) hO hKO
  let W : TopologicalSpace.Opens M :=
    ⟨Subtype.val '' V, U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hV⟩
  have hWU : W ≤ U := by
    rintro x ⟨y, _hy, rfl⟩
    exact y.property
  have hWV (x : W) : (⟨x.val, hWU x.property⟩ : U) ∈ V := by
    obtain ⟨y, hy, he⟩ := x.property
    have hyx : y = (⟨x.val, hWU x.property⟩ : U) := Subtype.ext he
    exact hyx ▸ hy
  refine ⟨W, ⟨xU, hxV (mem_singleton xU), rfl⟩, hWU, ?_⟩
  intro p x y hxy
  have hxO : (p, (⟨x.val, hWU x.property⟩ : U)) ∈ O :=
    hAV ⟨hPA (mem_univ p), hWV x⟩
  have hyO : (p, (⟨y.val, hWU y.property⟩ : U)) ∈ O :=
    hAV ⟨hPA (mem_univ p), hWV y⟩
  have he := hiO hxO hyO (Prod.ext rfl hxy)
  apply Subtype.ext
  exact congrArg (fun z : P × U => z.2.val) he

end LashofUniformPointEmbedding

#print axioms LashofUniformPointEmbedding.exists_uniform_point_embedding
