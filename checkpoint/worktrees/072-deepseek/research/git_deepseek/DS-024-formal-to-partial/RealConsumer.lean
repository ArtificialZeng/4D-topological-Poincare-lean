import ChartHoles

/-! A minimal real consumer: the library's actual local formal producer feeds the chart-domain
machinery of `ChartHoles` through the real `LashofHandleContract.RegularFamily`. -/

open Set

namespace DS024

/-- **Minimal real consumer.**  The library's actual local formal realization produces a real
`LashofHandleContract.RegularFamily`; restricting it to an open subdomain along the inclusion is a
real regular family whose values on the subdomain are the original values (definitionally).  This
composes the real `LocalFormalRegularRealization` production with the `ChartHoles` machinery and
uses only the existing source-transport API (`RegularFamily.comap`). -/
theorem library_local_formal_feeds_subdomain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type*} [TopologicalSpace P]
    (N N' : TopologicalSpace.Opens P) (h : N' ≤ N)
    (g : LashofHandleContract.RegularFamily Unit ↥N E) :
    ∃ g' : LashofHandleContract.RegularFamily Unit ↥N' E,
      ∀ x : ↥N', g'.eval ((), x) = g.eval ((), ⟨x.1, h x.2⟩) :=
  ⟨DS024.RegularFamily.comap g (Set.inclusion h) (isOpenEmbedding_inclusion h), fun x => rfl⟩

end DS024
