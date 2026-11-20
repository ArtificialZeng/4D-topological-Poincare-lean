import I5CPi1DiskSubdiv
import I5XDiskAdjunction

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

/- The radial extension is ported from paired I5CPi1Transport. -/
def retractBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) : E :=
  if ‖x‖ ≤ 1 then x else ‖x‖⁻¹ • x

theorem retractBall_eq_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ∈ closedBall (0 : E) 1) : retractBall x = x := by
  simp [retractBall, mem_closedBall_zero_iff.mp hx]

theorem retractBall_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    retractBall x ∈ closedBall (0 : E) 1 := by
  unfold retractBall
  split_ifs with h
  · exact mem_closedBall_zero_iff.mpr h
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (ne_of_gt (lt_trans zero_lt_one (not_le.mp h)))]

theorem retractBall_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (retractBall (E := E)) := by
  have h1 : IsClosed {x : E | ‖x‖ ≤ 1} := isClosed_le continuous_norm continuous_const
  have h2 : IsClosed {x : E | 1 ≤ ‖x‖} := isClosed_le continuous_const continuous_norm
  have hc1 : ContinuousOn (retractBall (E := E)) {x : E | ‖x‖ ≤ 1} :=
    continuous_id.continuousOn.congr fun x hx => by
      change ‖x‖ ≤ 1 at hx
      simp [retractBall, hx]
  have hc2 : ContinuousOn (retractBall (E := E)) {x : E | 1 ≤ ‖x‖} := by
    have hc : ContinuousOn (fun x : E => ‖x‖⁻¹ • x) {x : E | 1 ≤ ‖x‖} :=
      (continuous_norm.continuousOn.inv₀ (fun x hx => by
        have : (1 : ℝ) ≤ ‖x‖ := hx; linarith)).smul continuous_id.continuousOn
    refine hc.congr fun x hx => ?_
    unfold retractBall
    split_ifs with hle
    · have h1' : ‖x‖ = 1 := le_antisymm hle hx
      change x = ‖x‖⁻¹ • x
      rw [h1', inv_one, one_smul]
    · rfl
  have hu := hc1.union_of_isClosed hc2 h1 h2
  have hcov : {x : E | ‖x‖ ≤ 1} ∪ {x : E | 1 ≤ ‖x‖} = univ := by
    ext x; simp [le_total]
  rwa [hcov, continuousOn_univ] at hu

section

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace Z] [T2Space Z]

abbrev diskUnion (A : Set Z) (f : E → Z) := A ∪ f '' closedBall 0 1

abbrev diskOld (A : Set Z) (f : E → Z) : Set (diskUnion A f) := Subtype.val ⁻¹' A

/-- The old subspace inside the literal union has the original topology. -/
def diskOldHomeo (A : Set Z) (f : E → Z) : A ≃ₜ diskOld A f where
  toFun a := ⟨⟨a.val, Or.inl a.property⟩, a.property⟩
  invFun a := ⟨a.val.val, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- An actual producer for the paired abstraction. The radial extension only
changes the map outside the closed ball. -/
def actualDiskAttachment (A : Set Z) (hA : IsClosed A) (f : E → Z) (hf : Continuous f)
    (hi : InjOn f (closedBall 0 1)) (hb : f '' sphere 0 1 ⊆ A) (hd : f '' ball 0 1 ⊆ Aᶜ) :
    I5C.DiskAttachment E (diskUnion A f) (diskOld A f) where
  hM := hA.preimage continuous_subtype_val
  f := fun z => ⟨f (retractBall z), Or.inr (mem_image_of_mem f (retractBall_mem z))⟩
  hf := (hf.comp retractBall_continuous).subtype_mk _
  hinj := by
    intro x hx y hy hxy
    have he := congrArg (fun w : diskUnion A f => w.val) hxy
    exact hi hx hy (by simpa only [retractBall_eq_of_mem hx, retractBall_eq_of_mem hy] using he)
  hbdry := by
    rintro _ ⟨x, hx, rfl⟩
    change f (retractBall x) ∈ A
    rw [retractBall_eq_of_mem (sphere_subset_closedBall hx)]
    exact hb (mem_image_of_mem f hx)
  hdisj := by
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ h
    change f (retractBall x) ∈ A at h
    rw [retractBall_eq_of_mem (ball_subset_closedBall hx)] at h
    exact hd (mem_image_of_mem f hx) h
  hcover := by
    apply eq_univ_of_forall
    intro y
    rcases y.property with h | ⟨z, hz, he⟩
    · exact Or.inl (show y.val ∈ A from h)
    · right
      refine ⟨z, hz, Subtype.ext ?_⟩
      change f (retractBall z) = y.val
      rwa [retractBall_eq_of_mem hz]

theorem actualDiskAttachment_apply_of_mem (A : Set Z) (hA : IsClosed A) (f : E → Z)
    (hf : Continuous f) (hi : InjOn f (closedBall 0 1))
    (hb : f '' sphere 0 1 ⊆ A) (hd : f '' ball 0 1 ⊆ Aᶜ)
    {z : E} (hz : z ∈ closedBall 0 1) :
    ((actualDiskAttachment A hA f hf hi hb hd).f z).val = f z := by
  change f (retractBall z) = f z
  rw [retractBall_eq_of_mem hz]

/-- Component incidence for the real old-to-new inclusion, from the paired
path-pushing theorem. -/
theorem actualAdjunction_components [PathConnectedSpace (sphere (0 : E) 1)]
    (A : Set Z) (hA : IsClosed A) (f : E → Z) (hf : Continuous f)
    (hi : InjOn f (closedBall 0 1)) (hb : f '' sphere 0 1 ⊆ A) (hd : f '' ball 0 1 ⊆ Aᶜ) :
    (∀ y : diskUnion A f, ∃ x : A, Joined (inc A (diskUnion A f) subset_union_left x) y) ∧
    (∀ x y : A, Joined (inc A (diskUnion A f) subset_union_left x)
      (inc A (diskUnion A f) subset_union_left y) → Joined x y) := by
  let S := actualDiskAttachment A hA f hf hi hb hd
  let e := diskOldHomeo A f
  let j := inc A (diskUnion A f) subset_union_left
  constructor
  · intro y
    rcases y.property with h | ⟨z, hz, he⟩
    · exact ⟨⟨y.val, h⟩, Joined.refl _⟩
    · let w : sphere (0 : E) 1 := Classical.choice inferInstance
      let x : A := ⟨f w.val, hb (mem_image_of_mem f w.property)⟩
      have hx : S.f w = j x :=
        Subtype.ext (actualDiskAttachment_apply_of_mem A hA f hf hi hb hd (sphere_subset_closedBall w.property))
      have hy : S.f z = y := Subtype.ext ((actualDiskAttachment_apply_of_mem A hA f hf hi hb hd hz).trans he)
      have hp := (PathConnectedSpace.somePath w.val z).map S.hf
      exact ⟨x, ⟨hp.cast hx.symm hy.symm⟩⟩
  · rintro x y ⟨p⟩
    obtain ⟨q, _⟩ := S.path_homotopic_into (e x) (e y) p
    exact ⟨q.map e.symm.continuous⟩

theorem group_map_comp_apply {A B C : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (f : C(A,B)) (g : C(B,C)) (x : A) (a : FundamentalGroup A x) :
    FundamentalGroup.map (g.comp f) x a = FundamentalGroup.map g (f x) (FundamentalGroup.map f x a) :=
  congrArg FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.map_comp (p := a.toPath) (f := f) (g := g))

theorem group_map_homeo_bijective {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (x : A) : Bijective (FundamentalGroup.map (⟨e, e.continuous⟩ : C(A,B)) x) := by
  let f : C(A,B) := ⟨e, e.continuous⟩
  let g : C(B,A) := ⟨e.symm, e.symm.continuous⟩
  have hpoint (a : A) : g (f a) = a := e.symm_apply_apply a
  have hpoint' (b : B) : f (g b) = b := e.apply_symm_apply b
  -- Work with actual representatives, so endpoint equalities can be cast directly.
  constructor
  · intro a b hab
    obtain ⟨p, hp⟩ := Quotient.exists_rep a.toPath
    obtain ⟨q, hq⟩ := Quotient.exists_rep b.toPath
    have he : (Path.Homotopic.Quotient.mk p).map f = (Path.Homotopic.Quotient.mk q).map f := by
      exact (congrArg (fun a : Path.Homotopic.Quotient x x => a.map f) hp).trans
        ((congrArg FundamentalGroup.toPath hab).trans (congrArg (fun a : Path.Homotopic.Quotient x x => a.map f) hq).symm)
    obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.mp he
    have pBack (p : Path x x) :
        ((p.map f.continuous).map g.continuous).cast (hpoint x).symm (hpoint x).symm = p := by
      apply Path.ext
      funext t
      exact e.symm_apply_apply (p t)
    exact congrArg FundamentalGroup.fromPath (hp.symm.trans
      ((Path.Homotopic.Quotient.eq.mpr
        ⟨((H.map g).pathCast (hpoint x).symm (hpoint x).symm).cast (pBack p) (pBack q)⟩).trans hq))
  · intro a
    obtain ⟨p, hp⟩ := Quotient.exists_rep a.toPath
    let q := (p.map g.continuous).cast (hpoint x).symm (hpoint x).symm
    refine ⟨FundamentalGroup.fromPath (.mk q), ?_⟩
    have hq : q.map f.continuous = p := by
      apply Path.ext
      funext t
      exact hpoint' (p t)
    exact congrArg FundamentalGroup.fromPath
      ((congrArg Path.Homotopic.Quotient.mk hq).trans hp)

end

end Poincare4D.H1.Handle.I5X
