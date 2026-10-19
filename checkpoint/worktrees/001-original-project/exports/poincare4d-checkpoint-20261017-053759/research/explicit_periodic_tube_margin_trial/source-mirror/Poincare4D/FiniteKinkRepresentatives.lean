import Poincare4D.FiniteKinkQuotient

/-! Complete representative equations for the finite plumbing quotient,
and its genuine zero-kink disk-bundle specialization. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkPlumbing
open Set Metric Topology Function DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane)
variable {n:ℕ}

theorem locals_eq_outside_iff (sign:Fin n→Bool) (q:LocalPatches sign) (p:FiniteKinkPorts.Outside n):
    localsInclusion sign q=outsideInclusion sign p ↔
      ∃a:FiniteKinkPorts.Trace n,localPorts sign a=q ∧ FiniteKinkPorts.outsidePort a=p:=
  Manifold.Attachment.adjunctionCell_eq_lower_iff _ _ (injective_localPorts sign) q p

theorem preimage_image_localsInclusion (sign:Fin n→Bool) (S:Set (LocalPatches sign)):
    adjunctionMk (localPorts sign) FiniteKinkPorts.outsidePort ⁻¹' (localsInclusion sign '' S)=
      Sum.inl '' S ∪ Sum.inr '' (FiniteKinkPorts.outsidePort '' (localPorts sign ⁻¹' S)):=by
  ext z
  constructor
  · rintro ⟨q,hq,he⟩
    cases z with
    | inl b=>
      have hqb:q=b:=(isClosedEmbedding_localsInclusion sign).injective he
      exact Or.inl ⟨q,hq,congrArg Sum.inl hqb⟩
    | inr p=>
      obtain ⟨a,ha,hf⟩:=(locals_eq_outside_iff sign q p).mp he
      refine Or.inr ⟨p,⟨a,?_,hf⟩,rfl⟩
      change localPorts sign a∈S
      rw [ha]
      exact hq
  · rintro (⟨q,hq,rfl⟩|⟨p,⟨a,ha,rfl⟩,rfl⟩)
    · exact ⟨q,hq,rfl⟩
    · exact ⟨localPorts sign a,ha,adjunction_coherence _ _ a⟩

theorem preimage_image_outsideInclusion (sign:Fin n→Bool) (S:Set (FiniteKinkPorts.Outside n)):
    adjunctionMk (localPorts sign) FiniteKinkPorts.outsidePort ⁻¹' (outsideInclusion sign '' S)=
      Sum.inr '' S ∪ Sum.inl '' (localPorts sign '' (FiniteKinkPorts.outsidePort ⁻¹' S)):=by
  ext z
  constructor
  · rintro ⟨p,hp,he⟩
    cases z with
    | inl q=>
      obtain ⟨a,ha,hf⟩:=(locals_eq_outside_iff sign q p).mp he.symm
      refine Or.inr ⟨q,⟨a,?_,ha⟩,rfl⟩
      change FiniteKinkPorts.outsidePort a∈S
      rw [hf]
      exact hp
    | inr x=>
      have hpx:p=x:=(isClosedEmbedding_outsideInclusion sign).injective he
      exact Or.inl ⟨p,hp,congrArg Sum.inr hpx⟩
  · rintro (⟨p,hp,rfl⟩|⟨q,⟨a,ha,rfl⟩,rfl⟩)
    · exact ⟨p,hp,rfl⟩
    · exact ⟨FiniteKinkPorts.outsidePort a,ha,(adjunction_coherence _ _ a).symm⟩

theorem preimage_image_trace (sign:Fin n→Bool) (S:Set (FiniteKinkPorts.Trace n)):
    adjunctionMk (localPorts sign) FiniteKinkPorts.outsidePort ⁻¹'
        (localsInclusion sign '' (localPorts sign '' S))=
      Sum.inl '' (localPorts sign '' S) ∪ Sum.inr '' (FiniteKinkPorts.outsidePort '' S):=by
  rw [preimage_image_localsInclusion,preimage_image_eq _ (injective_localPorts sign)]

theorem preimage_image_outerOpenMap (sign:Fin n→Bool) (S:Set (outerOpen n)):
    adjunctionMk (localPorts sign) FiniteKinkPorts.outsidePort ⁻¹' (outerOpenMap sign '' S)=
      Sum.inr '' (Subtype.val '' S):=by
  ext z
  constructor
  · rintro ⟨p,hp,he⟩
    cases z with
    | inl q=>
      obtain ⟨a,_,ha⟩:=(locals_eq_outside_iff sign q p).mp he.symm
      exact (disjoint_left.mp (outerOpen_misses_ports n) p.2 ⟨a,ha⟩).elim
    | inr x=>
      have hpx:p.val=x:=(isClosedEmbedding_outsideInclusion sign).injective he
      exact ⟨p.val,⟨p,hp,rfl⟩,congrArg Sum.inr hpx⟩
  · rintro ⟨p,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,rfl⟩

theorem outsideBase_zero:FiniteKinkPorts.outsideBase 0=closedBall (0:Plane) 4:=by
  ext z
  simp [FiniteKinkPorts.outsideBase,FiniteKinkPorts.outerRadius]

def zeroOutsideHomeomorph:FiniteKinkPorts.Outside 0≃ₜ
    closedBall (0:Plane) 4 × closedBall (0:Plane) GlobalSelfPlumbing.normalRadius:=
  (Homeomorph.setCongr outsideBase_zero).prodCongr (Homeomorph.refl _)

theorem surjective_outsideInclusion_zero (sign:Fin 0→Bool):Surjective (outsideInclusion sign):=by
  intro q
  induction q using Quot.ind with
  | mk q=>
    cases q with
    | inl q=>exact Fin.elim0 q.1
    | inr p=>exact ⟨p,rfl⟩

def zeroHomeomorph (sign:Fin 0→Bool):Space sign≃ₜ
    closedBall (0:Plane) 4 × closedBall (0:Plane) GlobalSelfPlumbing.normalRadius:=by
  let e:=Equiv.ofBijective (outsideInclusion sign)
    ⟨(isClosedEmbedding_outsideInclusion sign).injective,surjective_outsideInclusion_zero sign⟩
  exact (e.toHomeomorphOfContinuousClosed (isClosedEmbedding_outsideInclusion sign).continuous
    (isClosedEmbedding_outsideInclusion sign).isClosedMap).symm.trans zeroOutsideHomeomorph
end Poincare4D.FiniteKinkPlumbing
