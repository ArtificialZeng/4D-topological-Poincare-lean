import NativeWhitneyCapFingerDoubleLedgerTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Manifold
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyCapFingerDoubleLedger
open ManifoldRelativeImmersion (IPlane JFour)
open ActualImmersionSelfPairs (selfPairs doublePointImages)
open ActualFiniteTripleExclusion (selfTriples)
open CoreReembedding
open CoreReembedding.ActualArcCassonTransport (startAxis exitAxis)
open CoreReembedding.StraightArcWholeMove (crossingPair)

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]

/-- Whole-cap isolation makes both original source sheets simple fibers. -/
private theorem original_fiber_singleton (g : ℂ → X) (K : Set ℂ)
    (a b : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
    (B : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞)
    (hClean : K ∩ g ⁻¹' B.target ⊆ a.source ∪ b.source)
    (hStart : ∀ x ∈ a.source, startAxis (a x) ∈ B.source ∧ g x = B (startAxis (a x)))
    (hExit : ∀ x ∈ b.source, exitAxis (b x) ∈ B.source ∧ g x = B (exitAxis (b x)))
    {x y : ℂ} (hx : x ∈ a.source ∪ b.source) (hy : y ∈ K) (he : g x = g y) : x = y := by
  have hyTarget : g y ∈ B.target := by
    rw [← he]
    rcases hx with hxa | hxb
    · rw [(hStart x hxa).2]
      exact B.map_source (hStart x hxa).1
    · rw [(hExit x hxb).2]
      exact B.map_source (hExit x hxb).1
  rcases hx with hxa | hxb <;> rcases hClean ⟨hy,hyTarget⟩ with hya | hyb
  · have hc := B.injOn (hStart x hxa).1 (hStart y hya).1
      ((hStart x hxa).2.symm.trans (he.trans (hStart y hya).2))
    exact a.injOn hxa hya (congrArg Prod.snd hc)
  · have hc := B.injOn (hStart x hxa).1 (hExit y hyb).1
      ((hStart x hxa).2.symm.trans (he.trans (hExit y hyb).2))
    have h := congrArg (fun w : ℂ × ℂ => w.1.re) hc
    norm_num [startAxis, exitAxis] at h
  · have hc := B.injOn (hExit x hxb).1 (hStart y hya).1
      ((hExit x hxb).2.symm.trans (he.trans (hStart y hya).2))
    have h := congrArg (fun w : ℂ × ℂ => w.1.re) hc
    norm_num [startAxis, exitAxis] at h
  · have hc := B.injOn (hExit x hxb).1 (hExit y hyb).1
      ((hExit x hxb).2.symm.trans (he.trans (hExit y hyb).2))
    apply b.injOn hxb hyb
    apply Complex.ext
    · simpa [exitAxis] using congrArg (fun w : ℂ × ℂ => w.1.im) hc
    · simpa [exitAxis] using congrArg (fun w : ℂ × ℂ => w.2.re) hc

private theorem three_distinct_not_in_two {x y z u v : ℂ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ∈ ({u,v} : Set ℂ)) (hy : y ∈ ({u,v} : Set ℂ))
    (hz : z ∈ ({u,v} : Set ℂ)) : False := by
  simp only [mem_insert_iff, mem_singleton_iff] at hx hy hz
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    contradiction

/-- The two forward coordinate crossings yield exactly two physical double
points, with their full old and new fibers controlled on the actual cap. -/
theorem doubleLedger_of_fingerRead
    (g f β : ℂ → X) (K L : Set ℂ) (Q : Set X)
    (a b : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
    (B : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞)
    (Rsrc r : ℝ) (hr : 0 < r) (Pmove : Set ℂ)
    (haK : a.source ⊆ K) (hbK : b.source ⊆ K)
    (hab : Disjoint a.source b.source)
    (hClean : K ∩ g ⁻¹' B.target ⊆ a.source ∪ b.source)
    (hStart : ∀ x ∈ a.source, startAxis (a x) ∈ B.source ∧ g x = B (startAxis (a x)))
    (hExit : ∀ x ∈ b.source, exitAxis (b x) ∈ B.source ∧ g x = B (exitAxis (b x)))
    (hRadius : 4*r < Rsrc) (hBall : closedBall (0 : ℂ) Rsrc ⊆ a.target ∩ b.target)
    (hTube : ∀ s ∈ Icc (0 : ℝ) (1+r^2), ∀ w : ℂ, ‖w‖ ≤ 4*r → ((s : ℂ),w) ∈ B.source)
    (hMoveSet : Pmove = a.symm '' closedBall (0 : ℂ) (4*r)) (hMoveSource : Pmove ⊆ a.source)
    (hFixed : EqOn f g Pmoveᶜ)
    (hMove : ∀ x ∈ a.source, f x = B (StraightArcCassonMove.move r hr 1 (a x)))
    (hFinal : ∀ x ∈ K, ∀ y ∈ K, f x = f y ↔ g x = g y ∨
      crossingPair a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph r x y ∨
      crossingPair a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph r y x)
    (hLens : ∀ x ∈ K, ∀ z ∈ L, f x = β z ↔ x ∉ a.source ∧ g x = β z)
    (hQ : Disjoint (f '' Pmove) Q) :
    let uPlus := a.symm (r : ℂ)
    let uMinus := a.symm ((-r : ℝ) : ℂ)
    let vPlus := b.symm ((r : ℂ) * Complex.I)
    let vMinus := b.symm (((-r : ℝ) : ℂ) * Complex.I)
    let qPlus := B (1, (r : ℂ))
    let qMinus := B (1, ((-r : ℝ) : ℂ))
    let newPairs : Set (ℂ × ℂ) := {(uPlus,vPlus), (vPlus,uPlus), (uMinus,vMinus), (vMinus,uMinus)}
    let newImages : Set X := {qPlus, qMinus}
    uPlus ∈ K ∧ uMinus ∈ K ∧ vPlus ∈ K ∧ vMinus ∈ K ∧
    uPlus ≠ uMinus ∧ uPlus ≠ vPlus ∧ uPlus ≠ vMinus ∧
    uMinus ≠ vPlus ∧ uMinus ≠ vMinus ∧ vPlus ≠ vMinus ∧ qPlus ≠ qMinus ∧
    f uPlus = qPlus ∧ f vPlus = qPlus ∧ f uMinus = qMinus ∧ f vMinus = qMinus ∧
    K ∩ f ⁻¹' {qPlus} = {uPlus,vPlus} ∧
    K ∩ f ⁻¹' {qMinus} = {uMinus,vMinus} ∧
    selfPairs f K = selfPairs g K ∪ newPairs ∧
    doublePointImages f K = doublePointImages g K ∪ newImages ∧
    Disjoint newPairs (selfPairs g K) ∧
    Disjoint newImages (doublePointImages g K ∪ (Q ∪ β '' L)) ∧
    selfTriples f K = selfTriples g K ∧
    ((selfPairs g K).Finite → (selfPairs f K).Finite) ∧
    ((doublePointImages g K).Finite → (doublePointImages f K).Finite) ∧
    (selfTriples g K = ∅ → selfTriples f K = ∅) := by
  classical
  dsimp only
  let u (s : ℝ) := a.symm (s : ℂ)
  let v (s : ℝ) := b.symm ((s : ℂ) * Complex.I)
  let q (s : ℝ) := B (1, (s : ℂ))
  let newPairs : Set (ℂ × ℂ) := {(u r,v r), (v r,u r), (u (-r),v (-r)), (v (-r),u (-r))}
  let newImages : Set X := {q r, q (-r)}
  have hNorm (s : ℝ) (hs : s = r ∨ s = -r) : ‖(s : ℂ)‖ = r := by
    rcases hs with h | h <;> rw [h, Complex.norm_real, Real.norm_eq_abs]
    · exact abs_of_pos hr
    · rw [abs_neg, abs_of_pos hr]
  have hClosed (s : ℝ) (hs : s = r ∨ s = -r) : (s : ℂ) ∈ closedBall (0 : ℂ) (4*r) := by
    rw [mem_closedBall, dist_zero_right, hNorm s hs]
    linarith
  have hATarget (s : ℝ) (hs : s = r ∨ s = -r) : (s : ℂ) ∈ a.target :=
    (hBall (closedBall_subset_closedBall hRadius.le (hClosed s hs))).1
  have hBTarget (s : ℝ) (hs : s = r ∨ s = -r) : (s : ℂ) * Complex.I ∈ b.target := by
    apply (hBall ?_).2
    rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_I, mul_one, hNorm s hs]
    linarith
  have hu (s : ℝ) (hs : s = r ∨ s = -r) : u s ∈ a.source := a.map_target (hATarget s hs)
  have hv (s : ℝ) (hs : s = r ∨ s = -r) : v s ∈ b.source := b.map_target (hBTarget s hs)
  have huRead (s : ℝ) (hs : s = r ∨ s = -r) : a (u s) = (s : ℂ) :=
    a.toOpenPartialHomeomorph.right_inv (hATarget s hs)
  have hvRead (s : ℝ) (hs : s = r ∨ s = -r) : b (v s) = (s : ℂ) * Complex.I :=
    b.toOpenPartialHomeomorph.right_inv (hBTarget s hs)
  have hPlus : r = r ∨ r = -r := Or.inl rfl
  have hMinus : -r = r ∨ -r = -r := Or.inr rfl
  have hKPlus := haK (hu r hPlus)
  have hKMinus := haK (hu (-r) hMinus)
  have hVPlus := hbK (hv r hPlus)
  have hVMinus := hbK (hv (-r) hMinus)
  have hrne : r ≠ -r := by linarith
  have hsne : (r : ℂ) ≠ ((-r : ℝ) : ℂ) := by
    intro h
    exact hrne (by simpa using congrArg Complex.re h)
  have huu : u r ≠ u (-r) := by
    intro h
    have hCoord := congrArg (fun w : ℂ => a w) h
    rw [huRead r hPlus, huRead (-r) hMinus] at hCoord
    exact hsne hCoord
  have hvv : v r ≠ v (-r) := by
    intro h
    have hCoord := congrArg (fun w : ℂ => b w) h
    rw [hvRead r hPlus, hvRead (-r) hMinus] at hCoord
    exact hrne (by simpa using congrArg Complex.im hCoord)
  have huv {s t : ℝ} (hs : s = r ∨ s = -r) (ht : t = r ∨ t = -r) : u s ≠ v t := by
    intro h
    exact Set.disjoint_left.1 hab (h ▸ hu s hs) (hv t ht)
  have hCoord (s : ℝ) (hs : s = r ∨ s = -r) : (1,(s : ℂ)) ∈ B.source := by
    apply hTube 1 (by constructor <;> nlinarith [sq_nonneg r])
    rw [hNorm s hs]
    linarith
  have hqq : q r ≠ q (-r) := by
    intro h
    exact hsne (congrArg Prod.snd (B.injOn (hCoord r hPlus) (hCoord (-r) hMinus) h))
  have hExitModel (s : ℝ) : exitAxis ((s : ℂ) * Complex.I) = (1,(s : ℂ)) := by
    simp [exitAxis]
  have hGV (s : ℝ) (hs : s = r ∨ s = -r) : g (v s) = q s := by
    rw [(hExit _ (hv s hs)).2]
    rw [hvRead s hs, hExitModel]
  have hFixedB (x : ℂ) (hx : x ∈ b.source) : f x = g x :=
    hFixed (fun hp => Set.disjoint_left.1 hab (hMoveSource hp) hx)
  have hFV (s : ℝ) (hs : s = r ∨ s = -r) : f (v s) = q s :=
    (hFixedB _ (hv s hs)).trans (hGV s hs)
  have hFU (s : ℝ) (hs : s = r ∨ s = -r) : f (u s) = q s := by
    rw [hMove _ (hu s hs)]
    rw [huRead s hs]
    have he := (StraightArcCassonMove.final_intersections r hr (s : ℂ)
      ((s : ℂ) * Complex.I)).2 (by rcases hs with h | h <;> subst s <;> simp)
    rw [he]
    exact congrArg B (hExitModel s)
  have hOldUnique {x y : ℂ} (hx : x ∈ a.source ∪ b.source) (hy : y ∈ K)
      (he : g x = g y) : x = y :=
    original_fiber_singleton g K a b B hClean hStart hExit hx hy he
  have hOldFixed {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) (hne : x ≠ y) (he : g x = g y) :
      f x = g x ∧ f y = g y := by
    exact ⟨hFixed (fun h => hne (hOldUnique (Or.inl (hMoveSource h)) hy he)),
      hFixed (fun h => hne (hOldUnique (Or.inl (hMoveSource h)) hx he.symm).symm)⟩
  have hCP (x y : ℂ) : crossingPair a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph r x y ↔
      (x = u r ∧ y = v r) ∨ (x = u (-r) ∧ y = v (-r)) := by
    have hNeg : ((-r : ℝ) : ℂ) = -(r : ℂ) := Complex.ofReal_neg r
    have hNegI := congrArg (fun w : ℂ => w * Complex.I) hNeg
    constructor
    · rintro ⟨hx,hy,h | h⟩
      · exact Or.inl ⟨(a.left_inv hx).symm.trans (congrArg a.symm h.1),
          (b.left_inv hy).symm.trans (congrArg b.symm h.2)⟩
      · have haRead : a x = -(r : ℂ) := h.1
        have hbRead : b y = -(r : ℂ) * Complex.I := h.2
        exact Or.inr ⟨(a.left_inv hx).symm.trans (congrArg a.symm (haRead.trans hNeg.symm)),
          (b.left_inv hy).symm.trans (congrArg b.symm (hbRead.trans hNegI.symm))⟩
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact ⟨hu r hPlus,hv r hPlus,Or.inl ⟨huRead r hPlus,hvRead r hPlus⟩⟩
      · exact ⟨hu (-r) hMinus,hv (-r) hMinus,Or.inr
          ⟨(huRead (-r) hMinus).trans hNeg, (hvRead (-r) hMinus).trans hNegI⟩⟩
  have hNew (x y : ℂ) : (x,y) ∈ newPairs ↔
      crossingPair a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph r x y ∨
      crossingPair a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph r y x := by
    rw [hCP, hCP]
    simp only [newPairs, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
    tauto
  have hPairs : selfPairs f K = selfPairs g K ∪ newPairs := by
    ext z
    obtain ⟨x,y⟩ := z
    constructor
    · rintro ⟨hx,hy,hne,he⟩
      rcases (hFinal x hx y hy).1 he with ho | hn
      · exact Or.inl ⟨hx,hy,hne,ho⟩
      · exact Or.inr ((hNew x y).2 hn)
    · rintro (⟨hx,hy,hne,he⟩ | hn)
      · exact ⟨hx,hy,hne,(hFinal x hx y hy).2 (Or.inl he)⟩
      · simp only [newPairs, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hn
        rcases hn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨hKPlus,hVPlus,huv hPlus hPlus,(hFU r hPlus).trans (hFV r hPlus).symm⟩
        · exact ⟨hVPlus,hKPlus,(huv hPlus hPlus).symm,(hFV r hPlus).trans (hFU r hPlus).symm⟩
        · exact ⟨hKMinus,hVMinus,huv hMinus hMinus,(hFU (-r) hMinus).trans (hFV (-r) hMinus).symm⟩
        · exact ⟨hVMinus,hKMinus,(huv hMinus hMinus).symm,(hFV (-r) hMinus).trans (hFU (-r) hMinus).symm⟩
  have hPairDisjoint : Disjoint newPairs (selfPairs g K) := by
    refine Set.disjoint_left.2 ?_
    rintro ⟨x,y⟩ hn ⟨hx,hy,hne,he⟩
    rcases (hNew x y).1 hn with h | h
    · exact hne (hOldUnique (Or.inl h.1) hy he)
    · exact hne (hOldUnique (Or.inl h.1) hx he.symm).symm
  have hImageOfNew {x y : ℂ} (h : (x,y) ∈ newPairs) :
      (f x = q r ∧ f y = q r) ∨ (f x = q (-r) ∧ f y = q (-r)) := by
    simp only [newPairs, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨hFU r hPlus,hFV r hPlus⟩
    · exact Or.inl ⟨hFV r hPlus,hFU r hPlus⟩
    · exact Or.inr ⟨hFU (-r) hMinus,hFV (-r) hMinus⟩
    · exact Or.inr ⟨hFV (-r) hMinus,hFU (-r) hMinus⟩
  have hFiber (s : ℝ) (hs : s = r ∨ s = -r) :
      K ∩ f ⁻¹' {q s} = {u s,v s} := by
    ext x
    change (x ∈ K ∧ f x = q s) ↔ x ∈ ({u s,v s} : Set ℂ)
    constructor
    · rintro ⟨hx,he⟩
      rcases (hFinal (u s) (haK (hu s hs)) x hx).1 ((hFU s hs).trans he.symm) with ho | hp | hp
      · exact Or.inl (hOldUnique (Or.inl (hu s hs)) hx ho).symm
      · rcases (hCP (u s) x).1 hp with ⟨h,hh⟩ | ⟨h,hh⟩
        · rcases hs with e | e
          · subst s
            exact Or.inr hh
          · subst s
            exact (huu h.symm).elim
        · rcases hs with e | e
          · subst s
            exact (huu h).elim
          · subst s
            exact Or.inr hh
      · exact (Set.disjoint_left.1 hab (hu s hs) hp.2.1).elim
    · simp only [mem_insert_iff, mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨haK (hu s hs),hFU s hs⟩
      · exact ⟨hbK (hv s hs),hFV s hs⟩
  have hImages : doublePointImages f K = doublePointImages g K ∪ newImages := by
    ext w
    constructor
    · rintro ⟨_,⟨⟨x,y⟩,hxy,rfl⟩,rfl⟩
      rw [hPairs] at hxy
      rcases hxy with ho | hn
      · exact Or.inl ⟨x,⟨(x,y),ho,rfl⟩,(hOldFixed ho.1 ho.2.1 ho.2.2.1 ho.2.2.2).1.symm⟩
      · rcases hImageOfNew hn with hh | hh
        · exact Or.inr (Or.inl hh.1)
        · exact Or.inr (Or.inr hh.1)
    · rintro (⟨_,⟨⟨x,y⟩,hxy,rfl⟩,rfl⟩ | hn)
      · exact ⟨x,⟨(x,y),hPairs.symm ▸ Or.inl hxy,rfl⟩,
          (hOldFixed hxy.1 hxy.2.1 hxy.2.2.1 hxy.2.2.2).1⟩
      · simp only [newImages, mem_insert_iff, mem_singleton_iff] at hn
        rcases hn with rfl | rfl
        · exact ⟨u r,⟨(u r,v r),hPairs.symm ▸ Or.inr (Or.inl rfl),rfl⟩,hFU r hPlus⟩
        · exact ⟨u (-r),⟨(u (-r),v (-r)),hPairs.symm ▸ Or.inr (Or.inr (Or.inr (Or.inl rfl))),rfl⟩,
            hFU (-r) hMinus⟩
  have hImageAvoid (s : ℝ) (hs : s = r ∨ s = -r) :
      q s ∉ doublePointImages g K ∪ (Q ∪ β '' L) := by
    rintro (⟨_,⟨⟨x,y⟩,hxy,rfl⟩,he⟩ | h | ⟨z,hz,he⟩)
    · have hx := hOldUnique (Or.inr (hv s hs)) hxy.1 ((hGV s hs).trans he.symm)
      have hy := hOldUnique (Or.inr (hv s hs)) hxy.2.1 ((hGV s hs).trans (he.symm.trans hxy.2.2.2))
      exact hxy.2.2.1 (hx.symm.trans hy)
    · exact Set.disjoint_left.1 hQ ⟨u s, hMoveSet.symm ▸ ⟨(s : ℂ),hClosed s hs,rfl⟩,hFU s hs⟩ h
    · exact ((hLens _ (haK (hu s hs)) z hz).1 ((hFU s hs).trans he.symm)).1 (hu s hs)
  have hImagesDisjoint : Disjoint newImages (doublePointImages g K ∪ (Q ∪ β '' L)) := by
    refine Set.disjoint_left.2 ?_
    intro w hw
    simp only [newImages, mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact hImageAvoid r hPlus
    · exact hImageAvoid (-r) hMinus
  have hNotTriple (s : ℝ) (hs : s = r ∨ s = -r)
      {x y z : ℂ} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (ex : f x = q s) (ey : f y = q s) (ez : f z = q s) : False := by
    exact three_distinct_not_in_two hxy hxz hyz
      (by rw [← hFiber s hs]; exact ⟨hx,ex⟩)
      (by rw [← hFiber s hs]; exact ⟨hy,ey⟩)
      (by rw [← hFiber s hs]; exact ⟨hz,ez⟩)
  have hTriples : selfTriples f K = selfTriples g K := by
    ext w
    obtain ⟨x,y,z⟩ := w
    constructor
    · rintro ⟨hx,hy,hz,hxy,hxz,hyz,e1,e2⟩
      have h1 : (x,y) ∈ selfPairs f K := ⟨hx,hy,hxy,e1⟩
      have h2 : (x,z) ∈ selfPairs f K := ⟨hx,hz,hxz,e2⟩
      rw [hPairs] at h1 h2
      rcases h1 with ho1 | hn1
      · rcases h2 with ho2 | hn2
        · exact ⟨hx,hy,hz,hxy,hxz,hyz,ho1.2.2.2,ho2.2.2.2⟩
        · rcases hImageOfNew hn2 with h | h
          · exact (hNotTriple r hPlus hx hy hz hxy hxz hyz h.1 (e1.symm.trans h.1) h.2).elim
          · exact (hNotTriple (-r) hMinus hx hy hz hxy hxz hyz h.1 (e1.symm.trans h.1) h.2).elim
      · rcases hImageOfNew hn1 with h | h
        · exact (hNotTriple r hPlus hx hy hz hxy hxz hyz h.1 h.2 (e2.symm.trans h.1)).elim
        · exact (hNotTriple (-r) hMinus hx hy hz hxy hxz hyz h.1 h.2 (e2.symm.trans h.1)).elim
    · rintro ⟨hx,hy,hz,hxy,hxz,hyz,e1,e2⟩
      exact ⟨hx,hy,hz,hxy,hxz,hyz,(hFinal x hx y hy).2 (Or.inl e1),
        (hFinal x hx z hz).2 (Or.inl e2)⟩
  refine ⟨hKPlus,hKMinus,hVPlus,hVMinus,huu,huv hPlus hPlus,huv hPlus hMinus,
    huv hMinus hPlus,huv hMinus hMinus,hvv,hqq,hFU r hPlus,hFV r hPlus,hFU (-r) hMinus,
    hFV (-r) hMinus,hFiber r hPlus,hFiber (-r) hMinus,hPairs,hImages,hPairDisjoint,
    hImagesDisjoint,hTriples,?_,?_,fun h => hTriples.trans h⟩
  · intro h
    rw [hPairs]
    exact h.union (by simp [newPairs])
  · intro h
    rw [hImages]
    exact h.union (by simp [newImages])

end Poincare4D.ActualNativeWhitneyCapFingerDoubleLedger

#print axioms Poincare4D.ActualNativeWhitneyCapFingerDoubleLedger.doubleLedger_of_fingerRead
