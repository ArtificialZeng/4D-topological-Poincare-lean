import InteriorSelfPlumbingTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalInteriorSelfPlumbing
open Set Function Filter Metric Topology
open scoped Classical

/-- Actual disjoint compact source branches and an open target neighborhood
excluding the image of EVERY remaining part of the whole compact source. -/
theorem self_source_separation {X : Type} [TopologicalSpace X] [T2Space X]
    (f : ℂ → X) (hf : Continuous f) (S : Set ℂ) (hS : IsCompact S)
    (x y : ℂ) (q : X) (hxy : x≠y) (hx : x∈interior S) (hy : y∈interior S)
    (hTwo : ∀ z∈S, f z=q → z=x ∨ z=y) :
    ∃ L R : Set ℂ, ∃ U : Set X,
      L⊆S ∧ R⊆S ∧ IsCompact L ∧ IsCompact R ∧ Disjoint L R ∧
      x∈interior L ∧ y∈interior R ∧
      (∀ z∈L, f z=q → z=x) ∧ (∀ z∈R, f z=q → z=y) ∧
      IsOpen U ∧ q∈U ∧ (∀ z∈S, f z∈U → z∈L∪R) := by
  let δ := dist x y/4
  have hδ : 0<δ := div_pos (dist_pos.mpr hxy) (by norm_num)
  have hδ2 : δ+δ<dist x y := by dsimp [δ]; linarith [dist_pos.mpr hxy]
  let L := S∩closedBall x δ
  let R := S∩closedBall y δ
  have hL : L⊆S := inter_subset_left
  have hR : R⊆S := inter_subset_left
  have hLc : IsCompact L := hS.inter_right isClosed_closedBall
  have hRc : IsCompact R := hS.inter_right isClosed_closedBall
  have hD : Disjoint L R := by
    apply Set.disjoint_left.mpr
    intro z hzL hzR
    have hxz : dist x z≤δ := by rw [dist_comm]; exact mem_closedBall.mp hzL.2
    have hzy : dist z y≤δ := mem_closedBall.mp hzR.2
    have ht := dist_triangle x z y
    linarith
  have hxL : x∈interior L := by
    change x∈interior (S∩closedBall x δ)
    rw [interior_inter,interior_closedBall (hr:=hδ.ne')]
    exact ⟨hx,mem_ball_self hδ⟩
  have hyR : y∈interior R := by
    change y∈interior (S∩closedBall y δ)
    rw [interior_inter,interior_closedBall (hr:=hδ.ne')]
    exact ⟨hy,mem_ball_self hδ⟩
  have hLeft : ∀ z∈L, f z=q → z=x := by
    intro z hz heq
    rcases hTwo z hz.1 heq with hzx|hzy
    · exact hzx
    · exact False.elim (Set.disjoint_left.mp hD (hzy ▸ hz) (interior_subset hyR))
  have hRight : ∀ z∈R, f z=q → z=y := by
    intro z hz heq
    rcases hTwo z hz.1 heq with hzx|hzy
    · exact False.elim (Set.disjoint_left.mp hD (interior_subset hxL) (hzx ▸ hz))
    · exact hzy
  let Z := f '' (S\(ball x δ∪ball y δ))
  have hZ : IsClosed Z := ((hS.diff (isOpen_ball.union isOpen_ball)).image hf).isClosed
  have hqZ : q∉Z := by
    rintro ⟨z,hz,heq⟩
    apply hz.2
    rcases hTwo z hz.1 heq with hzx|hzy
    · rw [hzx]
      exact Or.inl (mem_ball_self hδ)
    · rw [hzy]
      exact Or.inr (mem_ball_self hδ)
  refine ⟨L,R,Zᶜ,hL,hR,hLc,hRc,hD,hxL,hyR,hLeft,hRight,hZ.isOpen_compl,hqZ,?_⟩
  intro z hz hzU
  by_contra hn
  apply hzU
  refine ⟨z,⟨hz,?_⟩,rfl⟩
  intro hball
  apply hn
  rcases hball with hxz|hyz
  · exact Or.inl ⟨hz,ball_subset_closedBall hxz⟩
  · exact Or.inr ⟨hz,ball_subset_closedBall hyz⟩

end Poincare4D.ActualOriginalInteriorSelfPlumbing
#print axioms Poincare4D.ActualOriginalInteriorSelfPlumbing.self_source_separation
