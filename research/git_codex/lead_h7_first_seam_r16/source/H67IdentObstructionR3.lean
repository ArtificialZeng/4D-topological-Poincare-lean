import H345LeavesR3
import H3XReflectMiddle

/-! Carry the accepted IDENT refutation to the literal master R3 input. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContDiff Manifold
namespace Poincare4D.H67.R3

open OriginalCountableMorseDecomposition Section10Skeleton H1.Handle.H1F H2F H345 H3

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {labels : Diagram106Labels} {C : H2Read O labels}

theorem live_no_K (I : H345CertificateR3 C) (i : ℕ) :
    IsEmpty (ConnectedComponents (I.h3.T.K.plus i) ⊕
      ConnectedComponents (I.h3.T.K.minus (i + 1))) := by
  refine ⟨fun α => ?_⟩
  obtain ⟨v, hv⟩ := (H345.R3.h3b_of_export C I.joint I.checked I.h3.T I.h3.a I.h3.prov.1 i).2
    (fun _ => 1)
  have h := I.checked.identified I.h3.T I.h3.a I.h3.prov.1 i v (.inr α)
  have hr := I.checked.identified (H3X.reflectedMiddle I.h3.T)
    (H3X.reflectedCertificate I.h3.a) (H3X.reflected_g0 I.h3.a I.h3.prov.1) i v (.inr α)
  change (H3X.reflectedCoefficients (I.h3.T.unverifiedCoefficients i)).intersectionMap v (.inr α) =
    I.joint.cellular.boundary i v (aIndexEquivR3 I.h3.a i (.inr α)) at hr
  rw [H3X.reflected_map_augmented, ← h] at hr
  have hzero : (I.h3.T.unverifiedCoefficients i).intersectionMap v (.inr α) = 0 := by omega
  have hpoint := congrFun hv (.inr α)
  rw [hzero] at hpoint
  exact zero_ne_one hpoint

theorem live_no_B_three (I : H345CertificateR3 C) (i : ℕ) :
    IsEmpty (Fin (C.blueprint.core.raw.Bhandles i).three) := by
  cases i with
  | zero => exact ⟨no_B0_threeR4 I.live.cellular⟩
  | succ j => exact ⟨fun k => (live_no_K I j).false (.inr ((I.h3.a.ksrc (j + 1)).minusIndex.symm k))⟩

theorem live_no_B_tower (I : H345CertificateR3 C) (i : ℕ) :
    IsEmpty (Fin (I.h3.T.Bconstructed i).count) :=
  ⟨fun j => (live_no_B_three I i).false ((I.h3.a.bsys i).cover.pair j).k⟩

theorem live_removed_eq_empty (I : H345CertificateR3 C) (i : ℕ) : I.live.removed i = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨j, _⟩ := mem_iUnion.mp hx
  exact (live_no_B_three I i).false j

theorem live_added_eq_empty (I : H345CertificateR3 C) (i : ℕ) : I.live.added i = ∅ :=
  live_removed_eq_empty I (i + 1)

theorem live_active_empty :
    IsEmpty {I : H345CertificateR3 C // ∃ i, Nonempty (Fin (I.h3.T.Bconstructed i).count)} :=
  ⟨fun ⟨I, i, hi⟩ => hi.elim (live_no_B_tower I i).false⟩

theorem live_carrier_eq_preChunk (I : H345CertificateR3 C) (i : ℕ) :
    Section10H6.exchangedCarrier (C.blueprint.core.raw.z i).carrier
      (I.live.removed i) (I.live.added i) = (C.blueprint.core.raw.z i).carrier := by
  simp [Section10H6.exchangedCarrier, live_removed_eq_empty I, live_added_eq_empty I,
    (C.blueprint.core.raw.z i).compact.isClosed.closure_eq]

/-- Removing literal X three-cells is a different operation on inputs where an X row exists. -/
def movedXThree (I : H345CertificateR3 C) (i : ℕ) : Set (W U) :=
  ⋃ k : Fin (C.blueprint.core.raw.Xhandles i).three,
    (I.h5.x.Xmove i).map 1 ''
      (C.blueprint.Xexport i).canonical.threeTrace ((C.blueprint.Xexport i).d k)

theorem movedXThree_ne_removed (I : H345CertificateR3 C) (i : ℕ)
    (k : Fin (C.blueprint.core.raw.Xhandles i).three) :
    movedXThree I i ≠ I.live.removed i := by
  rw [live_removed_eq_empty I i]
  let Q := (C.blueprint.Xexport i).canonical
  let j := (C.blueprint.Xexport i).d k
  have hx : Q.final (Q.threeCenter j) ∈ Q.threeTrace j :=
    ⟨(CompactTriadInterface.zeroDisk 3, CompactTriadInterface.zeroDisk 2), rfl⟩
  have hx' : (I.h5.x.Xmove i).map 1 (Q.final (Q.threeCenter j)) ∈ movedXThree I i :=
    mem_iUnion.mpr ⟨k, mem_image_of_mem _ hx⟩
  intro h
  exact (h ▸ hx' : _ ∈ (∅ : Set (W U))).elim

end Poincare4D.H67.R3
