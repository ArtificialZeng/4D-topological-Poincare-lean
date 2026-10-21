import NativeDistinctShift

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeDistinctFinite
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ActualNativeCriticalValueShift NativeDistinctTargets NativeDistinctShift
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- TRUE CP1, with arbitrary quantitative budget. Finite induction shifts
one actual original critical point at a time, avoiding all values already
selected. The whole original native critical locus and indices are retained. -/
theorem nativeFiniteDistinctTarget_holds :
    nativeFiniteDistinctTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ S
  induction S using Finset.induction_on with
  | empty =>
    intro hS η hη
    refine ⟨g,D₀,∅,isCompact_empty,by simp,by simp,?_,?_,by simp,by simp,rfl,by simp,by simp⟩
    · exact ⟨fun _=>Iff.rfl,fun _ _=>rfl,univ,isOpen_univ,subset_univ _,by simp⟩
    · intro x
      simpa using hη
  | @insert p S hp ih =>
    intro hS η hη
    have hsub : (S:Set _)⊆criticalSet g := fun x hx=>hS (Finset.mem_insert_of_mem hx)
    have hpc : IsCriticalPointAt nativeModel g p := hS (by simp)
    obtain ⟨h,Dh,K,hK,hKi,heq,H,hsmall,hinj,hothers,hN,hB,hT⟩ := ih hsub (η/2) (half_pos hη)
    have hc : IsCriticalPointAt nativeModel h p := (H.critical p).mpr hpc
    have hev := eventually_supported_shift Dh p hc univ isOpen_univ (mem_univ p) (η/2) (half_pos hη)
    have hforbid : ((fun x=>h x-h p) '' (S:Set _)).Finite := S.finite_toSet.image _
    obtain ⟨ε,⟨h',Dh',K',H'⟩,havoid⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (eventually_avoid_finite hforbid)).exists
    have hSon : ∀ x∈S,h' x=h x := by
      intro x hx
      exact H'.others x ((H.critical x).mpr (hsub hx)) (fun he=>hp (he ▸ hx))
    have hKall : IsCompact (K∪K') := hK.union H'.compact
    have hKiall : ∀ x∈K∪K',nativeModel.IsInteriorPoint x := by
      intro x hx
      exact hx.elim (hKi x) (H'.interior x)
    have heqall : EqOn h' g (K∪K')ᶜ := by
      intro x hx
      exact (H'.outside (fun h=>hx (Or.inr h))).trans (heq (fun h=>hx (Or.inl h)))
    refine ⟨h',Dh',K∪K',hKall,hKiall,heqall,?_,?_,?_,?_,?_,?_,?_⟩
    · exact ⟨fun x=>(H'.preserved.critical x).trans (H.critical x),
        fun x hx=>(H'.preserved.index x ((H.critical x).mpr hx)).trans (H.index x hx),
        (K∪K')ᶜ,hKall.isClosed.isOpen_compl,
        fun x hx=>interior_support_avoids_ends hKiall x hx,heqall⟩
    · intro x
      calc |h' x-g x|=|(h' x-h x)+(h x-g x)| := by congr 1;ring
        _ ≤ |h' x-h x|+|h x-g x| := abs_add_le _ _
        _ < η := by linarith [H'.small x,hsmall x]
    · rw [Finset.coe_insert,Set.injOn_insert (by simpa using hp)]
      refine ⟨?_,?_⟩
      · intro x hx y hy he
        exact hinj hx hy (by rwa [hSon x hx,hSon y hy] at he)
      · rintro ⟨q,hq,he⟩
        rw [hSon q hq,H'.value] at he
        exact havoid ⟨q,hq,by linarith⟩
    · intro x hx hnot
      have hxp : x≠p := fun he=>hnot (by simp [he])
      have hxS : x∉S := fun hm=>hnot (Finset.mem_insert_of_mem hm)
      exact (H'.others x ((H.critical x).mpr hx) hxp).trans (hothers x hx hxS)
    · exact H'.neighborhood.trans hN
    · rw [H'.bottom,hB]
      ext x
      simp only [Set.mem_sdiff,mem_union,not_or,and_assoc]
    · rw [H'.top,hT]
      ext x
      simp only [Set.mem_sdiff,mem_union,not_or,and_assoc]

#print axioms nativeFiniteDistinctTarget_holds
end Poincare4D.NativeDistinctFinite
