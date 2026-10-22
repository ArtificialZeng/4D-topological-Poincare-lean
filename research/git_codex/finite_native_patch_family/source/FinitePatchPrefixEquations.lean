import FinitePatchAlgebra

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.FiniteNativePatchFamily
open ManifoldRelativeImmersion CoreReembedding.WhitneyGeneralPosition
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
variable {n : ℕ} (e : Fin n→PartialDiffeomorph JFour ICoord X Ambient ∞)
  (ρ : Fin n→ℂ→ℝ) (d : ℂ→X)

theorem mem_take_finRange_val_lt {k : ℕ} {i : Fin n}
    (hi : i∈(List.finRange n).take k) : i.val<k := by
  obtain ⟨j,hj,he⟩ := List.mem_take_iff_getElem.mp hi
  have hval : j=i.val := by simpa using congrArg Fin.val he
  have hjk : j<k := lt_of_lt_of_le hj (min_le_left _ _)
  omega

theorem mem_drop_finRange_le_val {k : ℕ} {i : Fin n}
    (hi : i∈(List.finRange n).drop k) : k≤ i.val := by
  obtain ⟨j,hj,he⟩ := List.mem_drop_iff_getElem.mp hi
  have hval : k+j=i.val := by simpa using congrArg Fin.val he
  omega

theorem prefix_length : prefixFamily e ρ d n=masterFamily e ρ d := by
  simp only [prefixFamily,masterFamily,List.take_of_length_le (by simp : (List.finRange n).length≤n)]

theorem prefix_succ (i : Fin n) (v : Parameters n) :
    prefixFamily e ρ d (i.val+1) v=patchStep e ρ i v (prefixFamily e ρ d i.val v) := by
  have hi : i.val<(List.finRange n).length := by simpa using i.isLt
  have he : (List.finRange n)[i.val]=i := by apply Fin.ext; simp
  simp only [prefixFamily,List.take_succ_eq_append_getElem hi,ordered_append_singleton,he]

theorem master_eq_prefix_of_tail_zero (k : ℕ) (v : Parameters n)
    (hv : ∀i,k≤ i.val → v i=0) : masterFamily e ρ d v=prefixFamily e ρ d k v := by
  change orderedFamily e ρ d (List.finRange n) v=orderedFamily e ρ d ((List.finRange n).take k) v
  calc
    orderedFamily e ρ d (List.finRange n) v =
        orderedFamily e ρ d ((List.finRange n).take k ++ (List.finRange n).drop k) v := by
      rw [List.take_append_drop]
    _ = orderedFamily e ρ d ((List.finRange n).take k) v :=
      ordered_append_zero_suffix e ρ d _ _ v (fun i hi=>hv i (mem_drop_finRange_le_val hi))

theorem prefix_update_before (i : Fin n) (v : Parameters n) (w : Ambient) :
    prefixFamily e ρ d i.val (Function.update v i w)=prefixFamily e ρ d i.val v := by
  apply ordered_parameter_congr
  intro j hj
  have hlt := mem_take_finRange_val_lt hj
  have hne : j≠i := by intro he; subst j; exact (Nat.lt_irrefl _) hlt
  exact Function.update_of_ne hne w v

/-- The exact final-chooser equation: updating one coordinate while later
entries remain zero is literally the corresponding fixed-bump chart patch
of the OLD prefix. No abstract perturbation-family certificate appears. -/
theorem master_after_coordinate_update (i : Fin n) (v : Parameters n) (w : Ambient)
    (hfuture : ∀j,i.val<j.val → v j=0) :
    masterFamily e ρ d (Function.update v i w)=
      (e i).patchMap (prefixFamily e ρ d i.val v)
        (fun x=>e i (prefixFamily e ρ d i.val v x)-ρ i x • w) := by
  have htail : ∀j,i.val+1≤j.val → Function.update v i w j=0 := by
    intro j hj
    have hji : j≠i := by intro he; subst j; omega
    rw [Function.update_of_ne hji]
    exact hfuture j (by omega)
  rw [master_eq_prefix_of_tail_zero e ρ d (i.val+1) _ htail,
    prefix_succ,prefix_update_before]
  unfold patchStep
  simp only [Function.update_self]
end Poincare4D.FiniteNativePatchFamily
