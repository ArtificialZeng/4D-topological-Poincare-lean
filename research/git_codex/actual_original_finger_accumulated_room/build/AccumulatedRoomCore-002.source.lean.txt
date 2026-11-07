import AccumulatedRoomTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology

namespace Poincare4D.ActualOriginalFingerAccumulatedRoom
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualOriginalQtCapFingerPuncturedRoom (punctured_room_of_exact_finger_ledger)

/-- An actual protected finger updates the cumulative support and the exact punctured room. -/
theorem accumulatedRoomTarget_holds : accumulatedRoomTarget := by
  classical
  intro X _ _ g f β₀ βbefore βafter G R Pacc Pnew A Rm p y K M₀ Mcurrent Bacc
    hg hf hG hPC hPB hfg hRm hRmFinite hCurrent hSelected hOldRoom hDetour
    hNC hNA hAB hyN hZero hFixed hProtected hFront hLens hDelete
    f' P' Rm' Z' B' W'
  have hSelectedOld : (p,y) ∈ M₀ ∧ (p,y) ∉ Rm := by
    rw [hCurrent] at hSelected
    exact hSelected
  have hDisjoint : Disjoint Pnew Pacc := by
    refine disjoint_left.mpr ?_
    intro x hxN hxP
    exact disjoint_left.mp (hProtected 0) ⟨x,hxN,congrFun hZero x⟩
      (Or.inr ⟨x,hxP,rfl⟩)
  have hOldFixed (t : ℝ) : EqOn (G t) f Pacc := by
    intro x hx
    exact hFixed t (fun hn => disjoint_left.mp hDisjoint hn hx)
  have hNewOld : EqOn f g Pnew := by
    intro x hx
    exact hfg (fun hp => disjoint_left.mp hDisjoint hx hp)
  have hPC' : IsCompact P' := hPC.union hNC
  have hPB' : P' ⊆ ball (0 : ℂ) R := union_subset hPB (hNA.trans hAB)
  have hFixed' (t : ℝ) : EqOn (G t) g P'ᶜ := by
    intro x hx
    exact (hFixed t (fun hn => hx (Or.inr hn))).trans
      (hfg (fun hp => hx (Or.inl hp)))
  have hOldImage : f' '' Pacc = f '' Pacc := image_congr (hOldFixed 1)
  have hNewImage : g '' Pnew = f '' Pnew := image_congr (fun x hx => (hNewOld hx).symm)
  have hObstacle : B' = Bacc ∪ (f '' Pnew ∪ f' '' Pnew) := by
    change (g '' (Pacc ∪ Pnew)) ∪ (f' '' (Pacc ∪ Pnew)) = _
    rw [image_union,image_union,hOldImage,hNewImage]
    ext q
    constructor
    · rintro ((h | h) | (h | h))
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    · rintro ((h | h) | (h | h))
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  have hBC : IsCompact B' := (hPC'.image hg).union (hPC'.image (hG 1))
  have hWO : IsOpen W' := hBC.isClosed.isOpen_compl
  have hRm' : Rm' ⊆ M₀ := insert_subset_iff.mpr ⟨hSelectedOld.1,hRm⟩
  have hZ : Z' ⊆ interior complexLens := by
    rintro z ⟨q,hq,rfl⟩
    exact (hRm' hq).1
  have hFinalLedger :
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ βafter q.1 = f' q.2} =
        M₀ \ Rm' := by
    rw [hDelete,hCurrent]
    ext q
    constructor
    · rintro ⟨⟨hq,hn⟩,hp⟩
      exact ⟨hq,fun h => (mem_insert_iff.mp h).elim (fun h => hp h) hn⟩
    · rintro ⟨hq,hn⟩
      exact ⟨⟨hq,fun h => hn (mem_insert_of_mem _ h)⟩,
        fun h => hn (mem_insert_iff.mpr (Or.inl h))⟩
  have hValue (z : ℂ) : βafter z ∈ Bacc ↔ βbefore z ∈ Bacc := by
    constructor
    · intro hz
      exact ((hDetour z (βafter z) hz).mp rfl) ▸ hz
    · intro hz
      exact ((hDetour z (βbefore z) hz).mpr rfl) ▸ hz
  have hOldAfter : complexLens ∩ βafter ⁻¹' Baccᶜ = complexLens \ (Prod.fst '' Rm) := by
    ext z
    calc
      (z ∈ complexLens ∩ βafter ⁻¹' Baccᶜ) ↔ z ∈ complexLens ∩ βbefore ⁻¹' Baccᶜ :=
        and_congr Iff.rfl (not_congr (hValue z))
      _ ↔ z ∈ complexLens \ (Prod.fst '' Rm) := by rw [hOldRoom]
  obtain ⟨_,_,hLocal,_,_,_,_⟩ := punctured_room_of_exact_finger_ledger
    βafter f G R A Pnew p y hNC hNA hAB hf hG hFixed hFront hLens hDelete
      hSelected.2.2 hyN
  have hZInsert : Z' = insert p (Prod.fst '' Rm) := by
    dsimp only [Z',Rm']
    rw [image_insert_eq]
  have hSource : complexLens ∩ βafter ⁻¹' W' = complexLens \ Z' := by
    ext z
    constructor
    · rintro ⟨hz,hw⟩
      have hNo : βafter z ∉ Bacc ∪ (f '' Pnew ∪ f' '' Pnew) := by
        rwa [← hObstacle]
      have hOld : z ∈ complexLens \ (Prod.fst '' Rm) := by
        rw [← hOldAfter]
        exact ⟨hz,fun h => hNo (Or.inl h)⟩
      have hNew : z ∈ complexLens \ {p} := by
        rw [← hLocal]
        exact ⟨hz,fun h => hNo (Or.inr h)⟩
      refine ⟨hz,?_⟩
      rw [hZInsert]
      intro h
      exact (mem_insert_iff.mp h).elim (fun h => hNew.2 h) hOld.2
    · rintro ⟨hz,hn⟩
      have hOld : z ∈ complexLens ∩ βafter ⁻¹' Baccᶜ := by
        rw [hOldAfter]
        exact ⟨hz,fun h => hn (hZInsert.symm ▸ mem_insert_of_mem p h)⟩
      have hNew : z ∈ complexLens ∩ βafter ⁻¹' (f '' Pnew ∪ f' '' Pnew)ᶜ := by
        rw [hLocal]
        exact ⟨hz,fun h => hn (hZInsert.symm ▸ mem_insert_iff.mpr (Or.inl h))⟩
      refine ⟨hz,?_⟩
      change βafter z ∉ B'
      rw [hObstacle]
      exact fun h => h.elim hOld.2 hNew.2
  have hFrontW : βafter '' frontier complexLens ⊆ W' := by
    rintro q ⟨z,hz,rfl⟩
    have hzL : z ∈ complexLens := ActualOriginalDiskIsolation.compact_complexLens.isClosed.frontier_subset hz
    have hzN : z ∉ Z' := fun h => hz.2 (hZ h)
    have hs : z ∈ complexLens ∩ βafter ⁻¹' W' := by rw [hSource]; exact ⟨hzL,hzN⟩
    exact hs.2
  have hImage : (βafter '' complexLens) ∩ W' = (βafter '' complexLens) \ (βafter '' Z') := by
    ext q
    constructor
    · rintro ⟨hq,hw⟩
      refine ⟨hq,?_⟩
      rintro ⟨z,hz,hzq⟩
      have hzW : βafter z ∈ W' := by rw [hzq]; exact hw
      have hs : z ∈ complexLens ∩ βafter ⁻¹' W' := ⟨interior_subset (hZ hz),hzW⟩
      rw [hSource] at hs
      exact hs.2 hz
    · rintro ⟨⟨z,hz,rfl⟩,hn⟩
      have hs : z ∈ complexLens ∩ βafter ⁻¹' W' := by
        rw [hSource]
        exact ⟨hz,fun h => hn ⟨z,h,rfl⟩⟩
      exact ⟨⟨z,hz,rfl⟩,hs.2⟩
  have hRead (q : X) (hq : q ∈ W') (x : ℂ) : f' x = q ↔ g x = q := by
    constructor
    · intro hx
      have hout : x ∉ P' := fun hp => hq (Or.inr ⟨x,hp,hx⟩)
      exact (hFixed' 1 hout).symm.trans hx
    · intro hx
      have hout : x ∉ P' := fun hp => hq (Or.inl ⟨x,hp,hx⟩)
      exact (hFixed' 1 hout).trans hx
  have hGerm (q : X) (hq : q ∈ W') (x : ℂ) (hx : g x = q) (t : ℝ) :
      G t =ᶠ[𝓝 x] g := by
    have hout : x ∈ P'ᶜ := fun hp => hq (Or.inl ⟨x,hp,hx⟩)
    filter_upwards [hPC'.isClosed.isOpen_compl.mem_nhds hout] with z hz
    exact hFixed' t hz
  refine ⟨hDisjoint,hOldFixed 1,hNewOld,hPC',hPB',hFixed',hObstacle,hBC,hWO,
    hRm',hRmFinite.insert _,hSelectedOld.2,hFinalLedger,hZ,hSource,hFrontW,hImage,hRead,?_,hGerm,?_⟩
  · intro q hq
    have hh : f' ⁻¹' {q} = g ⁻¹' {q} := by ext x; exact hRead q hq x
    exact ⟨hh,congrArg (K ∩ ·) hh⟩
  · rintro q ⟨x,hx,rfl⟩
    by_cases hp : x ∈ P'
    · exact Or.inr (Or.inl ⟨x,hp,rfl⟩)
    · exact Or.inl ⟨x,hx,hFixed' 1 hp⟩

end Poincare4D.ActualOriginalFingerAccumulatedRoom

#print axioms Poincare4D.ActualOriginalFingerAccumulatedRoom.accumulatedRoomTarget_holds
