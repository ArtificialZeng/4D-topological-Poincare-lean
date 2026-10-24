import ClosedReadoutTransitionsTarget
import ClosedPortTransitions


/-!
# CL-ACTUAL-CLOSED-READOUT-TRANSITIONS: proof

Any two actual `PhysicalReadout`s (root's frozen `b121dbdd4`) of the SAME original finite quotient point differ by
one of finitely many global affine changes. These are `id`, my `portTransition`, and my `portTransitionInv`
(`5c0cb5b04`).

- **Changes.** Smoothness, injectivity, the forward derivative and both inverse laws are my sealed closed-port lemmas.
  The inverse derivative (`hasFDerivAt_portTransitionInv`, the same canonical switch) was not supplied before and is
  proved here. `flip` (direction negation) is the explicit index involution.
- **Relation**, by cases on the two readouts:
  - local/local: `isClosedEmbedding_localsInclusion` and `Sigma.mk.inj` give the SAME kink and the SAME patch point,
    hence `id`; different kinks cannot be equal;
  - outside/outside: `isClosedEmbedding_outsideInclusion`, hence `id`;
  - local/outside: my `equality_clause`, which covers every actual equality, closed normal rim included; this gives
    `portTransition`;
  - outside/local: the same clause plus `portTransition_leftInverse`; this gives `portTransitionInv`.

  The port geometry is not re-proved.
- **Refinement.** The equality sets are closed (`isClosed_eq`, continuity of the changes) and cover `univ` (the
  relation), for an arbitrary topological parameter space.

NOT claimed: global smoothness across seams, chart-overlap regularity (root's assembly), Stage PS, K4, DET.
-/
noncomputable section
set_option autoImplicit false
universe u
namespace Poincare4D.ActualClosedReadoutTransitionsProof
open Set Topology Function
open scoped ContDiff
open GlobalSelfPlumbing (Ambient)
open ActualFiniteRegularBoundaryAtlas (PhysicalReadout)
open ActualClosedReadoutTransitionsNext
open ActualClosedPortTransitionsNext (portTransition portTransitionInv)
open ActualClosedPortTransitionsProof (contDiff_portTransition contDiff_portTransitionInv portTransition_leftInverse
  portTransition_rightInverse injective_fderiv_portTransition equality_clause)
open PlumbingOrientationTransitions (localChange)

section Changes
variable {n : ℕ} (sign : Fin n → Bool)

/-- The inverse change's derivative is the same canonical switch (not supplied in `5c0cb5b04`). -/
theorem hasFDerivAt_portTransitionInv (k : Fin n) (b : Bool) (x : Ambient) :
    HasFDerivAt (portTransitionInv sign k b) (localChange (sign k) b : Ambient →L[ℝ] Ambient) x := by
  have h := ((localChange (sign k) b : Ambient →L[ℝ] Ambient).hasFDerivAt
    (x := x - ((FiniteKinkPorts.center (k, b), 0) : Ambient))).comp x
      ((hasFDerivAt_id x).sub_const ((FiniteKinkPorts.center (k, b), 0) : Ambient))
  rw [ContinuousLinearMap.comp_id] at h
  exact h

theorem injective_fderiv_portTransitionInv (k : Fin n) (b : Bool) (x : Ambient) :
    Injective (fderiv ℝ (portTransitionInv sign k b) x) := by
  rw [(hasFDerivAt_portTransitionInv sign k b x).fderiv]
  exact (localChange (sign k) b).injective

theorem change_contDiff (i : Index n) : ContDiff ℝ ∞ (change sign i) := by
  rcases i with _ | ⟨⟨k, b⟩, _ | _⟩
  · exact contDiff_id
  · exact contDiff_portTransition sign k b
  · exact contDiff_portTransitionInv sign k b

theorem change_injective (i : Index n) : Injective (change sign i) := by
  rcases i with _ | ⟨⟨k, b⟩, _ | _⟩
  · exact injective_id
  · exact (portTransition_leftInverse sign k b).injective
  · exact LeftInverse.injective (portTransition_rightInverse sign k b)

theorem change_fderiv_injective (i : Index n) (v : Ambient) : Injective (fderiv ℝ (change sign i) v) := by
  rcases i with _ | ⟨⟨k, b⟩, _ | _⟩
  · change Injective (fderiv ℝ (id : Ambient → Ambient) v)
    rw [fderiv_id]
    exact injective_id
  · exact injective_fderiv_portTransition sign k b v
  · exact injective_fderiv_portTransitionInv sign k b v

theorem flip_flip (i : Index n) : flip (flip i) = i := by
  rcases i with _ | ⟨l, _ | _⟩ <;> rfl

theorem change_flip_left (i : Index n) (v : Ambient) : change sign (flip i) (change sign i v) = v := by
  rcases i with _ | ⟨⟨k, b⟩, _ | _⟩
  · rfl
  · exact portTransition_leftInverse sign k b v
  · exact portTransition_rightInverse sign k b v

theorem change_flip_right (i : Index n) (v : Ambient) : change sign i (change sign (flip i) v) = v := by
  rcases i with _ | ⟨⟨k, b⟩, _ | _⟩
  · rfl
  · exact portTransition_rightInverse sign k b v
  · exact portTransition_leftInverse sign k b v

end Changes

section Readouts
variable {n : ℕ} (sign : Fin n → Bool)

/-- **(2)** Any two actual readouts of the SAME original point differ by one finite change. -/
theorem readout_relation (x : FiniteKinkPlumbing.Space sign) (v w : ℂ × ℂ)
    (hv : PhysicalReadout sign x v) (hw : PhysicalReadout sign x w) : ∃ i : Index n, w = change sign i v := by
  rcases hv with ⟨k, q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;> rcases hw with ⟨k', q', hq', rfl⟩ | ⟨q', hq', rfl⟩
  · -- local / local: the SAME kink and the SAME local point
    have he : (⟨k, q⟩ : FiniteKinkPlumbing.LocalPatches sign) = ⟨k', q'⟩ :=
      (FiniteKinkPlumbing.isClosedEmbedding_localsInclusion sign).injective (hq.trans hq'.symm)
    obtain ⟨rfl, hqq⟩ := Sigma.mk.inj he
    exact ⟨none, by rw [eq_of_heq hqq]; rfl⟩
  · -- local / outside: my closed-port equality clause, side `b`, forward direction
    obtain ⟨b, hb, -⟩ := equality_clause sign k q q' (hq.trans hq'.symm)
    exact ⟨some ((k, b), false), hb⟩
  · -- outside / local: the same clause, inverse direction
    obtain ⟨b, hb, -⟩ := equality_clause sign k' q' q (hq'.trans hq.symm)
    refine ⟨some ((k', b), true), ?_⟩
    change _ = portTransitionInv sign k' b (ActualClosedPortTransitionsNext.portPair q)
    rw [hb]
    exact (portTransition_leftInverse sign k' b _).symm
  · -- outside / outside: the SAME outside point
    have he : q = q' := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective (hq.trans hq'.symm)
    subst he
    exact ⟨none, rfl⟩

/-- **(3)** Closed equality refinement over an arbitrary parameter space. -/
theorem refinement (S : Type u) [TopologicalSpace S] (x : S → FiniteKinkPlumbing.Space sign) (f g : S → ℂ × ℂ)
    (hf : Continuous f) (hg : Continuous g)
    (hrf : ∀ s, PhysicalReadout sign (x s) (f s)) (hrg : ∀ s, PhysicalReadout sign (x s) (g s)) :
    (∀ i : Index n, IsClosed {s | g s = change sign i (f s)}) ∧
      (⋃ i : Index n, {s | g s = change sign i (f s)}) = univ := by
  refine ⟨fun i => isClosed_eq hg ((change_contDiff sign i).continuous.comp hf), eq_univ_of_forall fun s => ?_⟩
  obtain ⟨i, hi⟩ := readout_relation sign (x s) (f s) (g s) (hrf s) (hrg s)
  exact mem_iUnion.mpr ⟨i, hi⟩

end Readouts

/-- **The frozen target.** -/
theorem closedReadoutTransitionsTarget_holds : closedReadoutTransitionsTarget.{u} :=
  ⟨fun _ => inferInstance,
    fun _ sign i => ⟨change_contDiff sign i, change_injective sign i, change_fderiv_injective sign i, flip_flip i,
      change_flip_left sign i, change_flip_right sign i⟩,
    fun _ sign x v w hv hw => readout_relation sign x v w hv hw,
    fun _ sign S _ x f g hf hg hrf hrg => refinement sign S x f g hf hg hrf hrg⟩

end Poincare4D.ActualClosedReadoutTransitionsProof

#print axioms Poincare4D.ActualClosedReadoutTransitionsProof.closedReadoutTransitionsTarget_holds
