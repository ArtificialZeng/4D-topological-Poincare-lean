import ActualControlledEndComponentPaths

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualControlledOpenEndPaths
open ProperCobordism OriginalCountableMorseDecomposition ProperEndExhaustion
  ActualClosedTailCompactRegion ActualControlledClosedTailExhaustion
  ActualControlledEndComponentPaths

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Reserve a genuine intervening compact layer. The actual retracted paths
then lie in OPEN physical-end regions, as needed for smooth embedded arcs. -/
theorem exists_original_controlled_open_end_paths (R : OriginalRealization U) :
    ∃j:ℕ→ℕ, j 0=0 ∧ StrictMono j ∧ (∀m:ℕ,∃n:ℕ,m<j n) ∧
      ∀n:ℕ,
        IsOpen {z:P | bottom (U:Set P) z∈interior (retainedSet R (j n))} ∧
        IsOpen {z:U | top (U:Set P) z∈interior (retainedSet R (j n))} ∧
        (∀p q:P, bottom (U:Set P) p∈retainedSet R (j (n+1)) →
          bottom (U:Set P) q∈connectedComponentIn
            (retainedSet R (j (n+1))) (bottom (U:Set P) p) →
          JoinedIn {z:P | bottom (U:Set P) z∈interior (retainedSet R (j n))} p q) ∧
        (∀p q:U, top (U:Set P) p∈retainedSet R (j (n+1)) →
          top (U:Set P) q∈connectedComponentIn
            (retainedSet R (j (n+1))) (top (U:Set P) p) →
          JoinedIn {z:U | top (U:Set P) z∈interior (retainedSet R (j n))} p q) := by
  obtain ⟨k,F,T,hk0,hkmono,hkcofinal,_hF,_hdom,_hnested,_hcover,
    hactual,hT,_hgeometry,hcontrol⟩ := exists_original_controlled_closed_tail_exhaustion R
  have htail (m:ℕ) : retainedSet R (k m)=(interior (F m))ᶜ :=
    (hactual m).symm.trans (hT m)
  have hbuffer (m:ℕ) : (interior (F (m+1)))ᶜ⊆interior (retainedSet R (k m)) := by
    have hopen : IsOpen ((F m)ᶜ) := (F.isCompact m).isClosed.isOpen_compl
    have hsubset : (F m)ᶜ⊆retainedSet R (k m) := by
      rw [htail m]
      exact compl_subset_compl.mpr interior_subset
    have hinside := interior_maximal hsubset hopen
    intro x hx
    apply hinside
    intro hxm
    exact hx (F.subset_interior_succ m hxm)
  let j:ℕ→ℕ := fun n=>k (2*n)
  refine ⟨j,by simpa only [j,Nat.mul_zero] using hk0,?_,?_,?_⟩
  · intro m n hmn
    exact hkmono (by omega:2*m<2*n)
  · intro m
    obtain ⟨n,hn⟩ := hkcofinal m
    exact ⟨n,hn.trans_le (hkmono.monotone (by omega:n≤2*n))⟩
  · intro n
    refine ⟨isOpen_interior.preimage (bottom (U:Set P)).continuous,
      isOpen_interior.preimage (top (U:Set P)).continuous,?_,?_⟩
    · intro p q hp hq
      have he : 2*n+1+1=2*(n+1) := by omega
      have hc := hcontrol (2*n+1)
      rw [he] at hc
      have hpath := original_controlled_bottom_joinedIn R (k (2*(n+1))) hc
        (by rw [htail (2*(n+1))]) p q hp hq
      exact hpath.mono (fun z hz=>hbuffer (2*n) hz)
    · intro p q hp hq
      have he : 2*n+1+1=2*(n+1) := by omega
      have hc := hcontrol (2*n+1)
      rw [he] at hc
      have hpath := original_controlled_top_joinedIn R (k (2*(n+1))) hc
        (by rw [htail (2*(n+1))]) p q hp hq
      exact hpath.mono (fun z hz=>hbuffer (2*n) hz)

end Poincare4D.ActualControlledOpenEndPaths
