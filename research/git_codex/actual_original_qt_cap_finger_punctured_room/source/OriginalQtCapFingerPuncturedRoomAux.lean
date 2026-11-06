import NativeCapFingerSurvivorRoomCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology

namespace Poincare4D.ActualOriginalQtCapFingerPuncturedRoom
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeCapFingerSurvivorRoom (nativeCapFingerSurvivorRoomTarget_holds)

/-- The exact selected-pair deletion determines both punctured lens reads. -/
theorem punctured_room_of_exact_finger_ledger
    {X : Type} [TopologicalSpace X] [T2Space X]
    (β g : ℂ → X) (G : ℝ → ℂ → X) (R : ℝ) (A Pmove : Set ℂ)
    (p y : ℂ) (hPC : IsCompact Pmove) (hPA : Pmove ⊆ A) (hAB : A ⊆ ball (0 : ℂ) R)
    (hg : Continuous g) (hG : ∀ t : ℝ, Continuous (G t))
    (hFixed : ∀ t : ℝ, EqOn (G t) g Pmoveᶜ)
    (hFront : Disjoint A (g ⁻¹' (β '' frontier complexLens)))
    (hLens : ∀ x ∈ closedBall (0 : ℂ) R, ∀ z ∈ complexLens,
      G 1 x = β z ↔ x ∉ A ∧ g x = β z)
    (hDelete : {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧
        q.2 ∈ closedBall (0 : ℂ) R ∧ β q.1 = G 1 q.2} =
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧
        q.2 ∈ closedBall (0 : ℂ) R ∧ β q.1 = g q.2} \ {(p,y)})
    (hSelected : β p = g y) (hyP : y ∈ Pmove) :
    let K := closedBall (0 : ℂ) R
    let W := (g '' Pmove ∪ (G 1) '' Pmove)ᶜ
    IsOpen W ∧ β '' frontier complexLens ⊆ W ∧
    complexLens ∩ β ⁻¹' W = complexLens \ {p} ∧
    (β '' complexLens) ∩ W = β '' complexLens \ {β p} ∧
    (∀ q ∈ W, ∀ x : ℂ, G 1 x = q ↔ g x = q) ∧
    (∀ q ∈ W, (G 1) ⁻¹' {q} = g ⁻¹' {q} ∧
      K ∩ (G 1) ⁻¹' {q} = K ∩ g ⁻¹' {q}) ∧
    (∀ q ∈ W, ∀ x : ℂ, g x = q → ∀ t : ℝ, (G t) =ᶠ[𝓝 x] g) := by
  intro K W
  obtain ⟨hW,hFrontW,hRead,_,_,_,hGerm,_⟩ :=
    nativeCapFingerSurvivorRoomTarget_holds X β g G R A Pmove hPC hPA hAB hg hG hFixed hFront hLens
  have hPK : Pmove ⊆ K := hPA.trans (hAB.trans ball_subset_closedBall)
  have hpOutside : β p ∉ W := by
    intro hpW
    exact hpW (Or.inl ⟨y,hyP,hSelected.symm⟩)
  have hInside (z : ℂ) (hz : z ∈ complexLens) (hzp : z ≠ p) : β z ∈ W := by
    by_cases hzInt : z ∈ interior complexLens
    · change β z ∉ g '' Pmove ∪ (G 1) '' Pmove
      rintro (⟨x,hx,he⟩ | ⟨x,hx,he⟩)
      · have hPairNe : (z,x) ∉ ({(p,y)} : Set (ℂ × ℂ)) := by
          intro hp
          exact hzp (congrArg Prod.fst (mem_singleton_iff.mp hp))
        have hTerm : (z,x) ∈ {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧
            q.2 ∈ K ∧ β q.1 = G 1 q.2} := by
          change (z,x) ∈ {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧
            q.2 ∈ closedBall (0 : ℂ) R ∧ β q.1 = G 1 q.2}
          rw [hDelete]
          exact ⟨⟨hzInt,hPK hx,he.symm⟩,hPairNe⟩
        exact ((hLens x (hPK hx) z hz).mp hTerm.2.2.symm).1 (hPA hx)
      · exact ((hLens x (hPK hx) z hz).mp he).1 (hPA hx)
    · exact hFrontW ⟨z,⟨subset_closure hz,hzInt⟩,rfl⟩
  refine ⟨hW,hFrontW,?_,?_,fun q hq x => hRead x q hq,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨hz,hzW⟩
      refine ⟨hz,?_⟩
      intro hp
      exact hpOutside ((mem_singleton_iff.mp hp) ▸ hzW)
    · rintro ⟨hz,hzp⟩
      exact ⟨hz,hInside z hz (fun h => hzp (mem_singleton_iff.mpr h))⟩
  · ext q
    constructor
    · rintro ⟨hq,hqW⟩
      refine ⟨hq,?_⟩
      intro hqp
      exact hpOutside ((mem_singleton_iff.mp hqp) ▸ hqW)
    · rintro ⟨⟨z,hz,rfl⟩,hq⟩
      have hzp : z ≠ p := fun h => hq (mem_singleton_iff.mpr (congrArg β h))
      exact ⟨⟨z,hz,rfl⟩,hInside z hz hzp⟩
  · intro q hq
    have hFiber : (G 1) ⁻¹' {q} = g ⁻¹' {q} := by
      ext x
      exact hRead x q hq
    exact ⟨hFiber,congrArg (K ∩ ·) hFiber⟩
  · intro q hq x he t
    exact hGerm x (he.symm ▸ hq) t

end Poincare4D.ActualOriginalQtCapFingerPuncturedRoom

#print axioms Poincare4D.ActualOriginalQtCapFingerPuncturedRoom.punctured_room_of_exact_finger_ledger
