import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.HandleImageConstancy
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CompactEmbeddingFamily

noncomputable section

/-! Actual source homeomorphisms of a fixed-boundary compact-disk isotopy.
Its image constancy is derived first; the inverse is taken only on the
actual compact-family image. Neither onto nor reparametrization is input. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyFiniteGluing
open Set Topology Function
open scoped ContinuousMap

variable {P E : Type*} [TopologicalSpace P] [T2Space P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance : CompactSpace (ClosedDisk E) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) 1)

private def timeSlice (F : C(P × unitInterval × ClosedDisk E, E)) (p : P) :
    C(unitInterval × ClosedDisk E, E) :=
  ⟨fun q => F (p,q), F.continuous.comp (continuous_const.prodMk continuous_id)⟩

omit [T2Space P] in
private theorem ranges_equal (F : C(P × unitInterval × ClosedDisk E, E))
    (hinj : ∀p t, Injective (fun x => F (p,t,x)))
    (hfix : ∀p t x, x ∈ diskBoundary → F (p,t,x) = F (p,0,x))
    (p : P) (t : unitInterval) :
    range (fun x : ClosedDisk E => F (p,t,x)) = range (fun x : ClosedDisk E => F (p,0,x)) :=
  range_eq_zero_of_boundary_fixed (timeSlice F p) (hinj p) (hfix p) t

private def evalZero (F : C(P × unitInterval × ClosedDisk E, E)) : C(P × ClosedDisk E, E) :=
  ⟨fun q => F (q.1,0,q.2),
    F.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩

private def evalTime (F : C(P × unitInterval × ClosedDisk E, E)) :
    C((P × unitInterval) × ClosedDisk E,E) :=
  ⟨fun q => F (q.1.1,q.1.2,q.2), F.continuous.comp
    ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩

variable (F : C(P × unitInterval × ClosedDisk E, E))
  (hinj : ∀p t, Injective (fun x => F (p,t,x)))
  (hfix : ∀p t x, x ∈ diskBoundary → F (p,t,x) = F (p,0,x))
include hinj hfix

omit [T2Space P] in
private theorem mem_zero_image (p : P) (t : unitInterval) (x : ClosedDisk E) :
    (p,F (p,t,x)) ∈ CompactEmbeddingFamily.Image (evalZero F) := by
  have hm : F (p,t,x) ∈ range (fun y : ClosedDisk E => F (p,0,y)) := by
    rw [← ranges_equal F hinj hfix p t]
    exact ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := hm
  exact ⟨(p,y),Prod.ext rfl hy⟩

omit [T2Space P] in
private theorem mem_time_image (p : P) (t : unitInterval) (x : ClosedDisk E) :
    ((p,t),F (p,0,x)) ∈ CompactEmbeddingFamily.Image (evalTime F) := by
  have hm : F (p,0,x) ∈ range (fun y : ClosedDisk E => F (p,t,y)) := by
    rw [ranges_equal F hinj hfix p t]
    exact ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := hm
  exact ⟨((p,t),y),Prod.ext rfl hy⟩

private def reparamForward : C(P × unitInterval × ClosedDisk E, ClosedDisk E) :=
  (CompactEmbeddingFamily.inverse (evalZero F) (fun p => hinj p 0)).comp
    ⟨fun q => ⟨(q.1,F q),mem_zero_image F hinj hfix q.1 q.2.1 q.2.2⟩,
      (continuous_fst.prodMk F.continuous).subtype_mk _⟩

private def reparamBackward : C(P × unitInterval × ClosedDisk E, ClosedDisk E) :=
  (CompactEmbeddingFamily.inverse (evalTime F) (fun p => hinj p.1 p.2)).comp
    ⟨fun q => ⟨((q.1,q.2.1),F (q.1,0,q.2.2)),
      mem_time_image F hinj hfix q.1 q.2.1 q.2.2⟩,
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
        (F.continuous.comp (continuous_fst.prodMk
          (continuous_const.prodMk (continuous_snd.comp continuous_snd))))).subtype_mk _⟩

private theorem forward_formula (p : P) (t : unitInterval) (x : ClosedDisk E) :
    F (p,0,reparamForward F hinj hfix (p,t,x)) = F (p,t,x) :=
  CompactEmbeddingFamily.apply_inverse (evalZero F) (fun p => hinj p 0)
    ⟨(p,F (p,t,x)),mem_zero_image F hinj hfix p t x⟩

private theorem backward_formula (p : P) (t : unitInterval) (x : ClosedDisk E) :
    F (p,t,reparamBackward F hinj hfix (p,t,x)) = F (p,0,x) :=
  CompactEmbeddingFamily.apply_inverse (evalTime F) (fun p => hinj p.1 p.2)
    ⟨((p,t),F (p,0,x)),mem_time_image F hinj hfix p t x⟩

/-- A real source homeomorphism is constructed on the same closed disk. -/
def diskSourceReparametrization (p : P) (t : unitInterval) : ClosedDisk E ≃ₜ ClosedDisk E where
  toFun x := reparamForward F hinj hfix (p,t,x)
  invFun x := reparamBackward F hinj hfix (p,t,x)
  left_inv x := hinj p t ((backward_formula F hinj hfix p t _).trans
    (forward_formula F hinj hfix p t x))
  right_inv x := hinj p 0 ((forward_formula F hinj hfix p t _).trans
    (backward_formula F hinj hfix p t x))
  continuous_toFun := (reparamForward F hinj hfix).continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  continuous_invFun := (reparamBackward F hinj hfix).continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))

theorem continuous_diskSourceReparametrization : Continuous
    (fun q : P × unitInterval × ClosedDisk E => diskSourceReparametrization F hinj hfix q.1 q.2.1 q.2.2) :=
  (reparamForward F hinj hfix).continuous

theorem continuous_diskSourceReparametrization_symm : Continuous
    (fun q : P × unitInterval × ClosedDisk E =>
      (diskSourceReparametrization F hinj hfix q.1 q.2.1).symm q.2.2) :=
  (reparamBackward F hinj hfix).continuous

/-- The modified embedding is the original embedding precomposed with the
constructed source homeomorphism, not merely a map with the same boundary. -/
theorem diskSourceReparametrization_formula (p : P) (t : unitInterval) (x : ClosedDisk E) :
    F (p,0,diskSourceReparametrization F hinj hfix p t x) = F (p,t,x) :=
  forward_formula F hinj hfix p t x

theorem diskSourceReparametrization_zero (p : P) :
    diskSourceReparametrization F hinj hfix p 0 = Homeomorph.refl (ClosedDisk E) := by
  apply Homeomorph.ext
  intro x
  exact hinj p 0 (forward_formula F hinj hfix p 0 x)

theorem diskSourceReparametrization_fixes_boundary (p : P) (t : unitInterval)
    (x : ClosedDisk E) (hx : x ∈ diskBoundary) :
    diskSourceReparametrization F hinj hfix p t x = x :=
  hinj p 0 ((forward_formula F hinj hfix p t x).trans (hfix p t x hx))

theorem diskSourceReparametrization_identity_parameter (p : P)
    (hp : ∀t x, F (p,t,x) = F (p,0,x)) (t : unitInterval) :
    diskSourceReparametrization F hinj hfix p t = Homeomorph.refl (ClosedDisk E) := by
  apply Homeomorph.ext
  intro x
  exact hinj p 0 ((forward_formula F hinj hfix p t x).trans (hp t x))

end EdwardsKirbyFiniteGluing
