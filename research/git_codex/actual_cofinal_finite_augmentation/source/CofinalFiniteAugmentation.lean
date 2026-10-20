import OriginalFinitePi0Augmentation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualCofinalFiniteAugmentation
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  OriginalFinitePi0Augmentation ActualPhysicalForestConnectivity
  ActualFilledRegularTailIdentity

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- One simultaneously selected original family, with every actual finite
augmentation retained. No nesting or component improvement is a field: those
are proved below from the original finite control. -/
structure CofinalFamily (R : OriginalRealization U) where
  j : ℕ → ℕ
  k : ℕ → ℕ
  zero : j 0 = 0
  strict : StrictMono j
  cofinal : ∀ m : ℕ, ∃ n : ℕ, m < j n
  interleaved : ∀ n : ℕ, j n < k n ∧ k n < j (n+1)
  stage : ∀ n : ℕ, FiniteStageGeometry R (j n) (k n) (j (n+1)) (interleaved n).2.le
  control : ∀ n : ℕ, FiniteStageControl R (stage n)

/-- The original R supplies this simultaneous family internally. -/
theorem exists_cofinal_family (R : OriginalRealization U) : Nonempty (CofinalFamily R) := by
  classical
  obtain ⟨j,k,hj0,hjmono,hjcofinal,hjk,hD⟩ := exists_original_finite_pi0_augmentation R
  let D := fun n => Classical.choose (hD n)
  exact ⟨⟨j,k,hj0,hjmono,hjcofinal,hjk,D,fun n => Classical.choose_spec (hD n)⟩⟩

namespace CofinalFamily
variable {R : OriginalRealization U} (F : CofinalFamily R)

/-- The literal already chosen common Aplus, not a replacement model. -/
def tail (n : ℕ) : Set (CappedCylinder (U:Set P)) := (F.stage n).Aplus

theorem tail_closed (n : ℕ) : IsClosed (F.tail n) := (F.stage n).Aplus_closed

theorem middle_subset (n : ℕ) : retainedSet R (F.k n) ⊆ F.tail n :=
  (F.stage n).middle_subset_Aplus

theorem deep_subset (n : ℕ) : retainedSet R (F.j (n+1)) ⊆ F.tail n :=
  (F.stage n).deep_subset_Aplus

theorem lower_subset (n : ℕ) : F.tail n ⊆ retainedSet R (F.j n) :=
  (F.stage n).Aplus_subset_lower (F.interleaved n).1.le

/-- Actual consecutive nesting; no recursive new choice or assumed nesting. -/
theorem next_subset (n : ℕ) : F.tail (n+1) ⊆ F.tail n :=
  (F.lower_subset (n+1)).trans (F.deep_subset n)

/-- The entire actual family is antitone on its SAME W. -/
theorem antitone_tail : Antitone F.tail :=
  antitone_nat_of_succ_le F.next_subset

/-- Every original retained stage contains a member of this actual sequence. -/
theorem cofinal_original (m : ℕ) : ∃ n : ℕ, F.tail n ⊆ retainedSet R m := by
  obtain ⟨n,hn⟩ := F.cofinal m
  exact ⟨n,(F.lower_subset n).trans (original_retained_stage_antitone R hn.le)⟩

/-- Each finite augmentation remains a closed neighborhood of infinity:
its complement closure is compact in the literal W. -/
theorem compact_complement_closure (n : ℕ) : IsCompact (closure ((F.tail n)ᶜ)) :=
  (isCompact_closure_retained_compl R (F.k n)).of_isClosed_subset
    isClosed_closure (closure_mono (compl_subset_compl.mpr (F.middle_subset n)))

theorem tail_nonempty (n : ℕ) : (F.tail n).Nonempty :=
  (retainedSet_nonempty R (F.j (n+1))).mono (F.deep_subset n)

/-- Cofinality against EVERY compact subset, proved from the original
exhaustion and the filled-hull identity, including the deleted compact holes. -/
theorem eventually_disjoint_compact (K : Set (CappedCylinder (U:Set P))) (hK : IsCompact K) :
    ∃ n : ℕ, Disjoint K (F.tail n) := by
  obtain ⟨m,hKm⟩ := R.exhaustion.exists_superset_of_isCompact hK
  obtain ⟨n,hmn⟩ := F.cofinal m
  refine ⟨n,Set.disjoint_left.mpr ?_⟩
  intro x hxK hxA
  have hxold := F.lower_subset n hxA
  rw [original_retained_eq_compl_interior_filledHull R (F.j n)] at hxold
  exact hxold ((interior_mono (FilledCompactHull.subset_filledHull (R.exhaustion (F.j n))))
    (R.exhaustion.subset_interior hmn (hKm hxK)))

variable {X : Type} [TopologicalSpace X]

/-- Literal physical trace of the new actual tail. -/
def endTrace (e : C(X,CappedCylinder (U:Set P))) (n : ℕ) : Set X :=
  e ⁻¹' F.tail n

/-- The real physical inclusion into the SAME new actual W tail. -/
def endToTail (e : C(X,CappedCylinder (U:Set P))) (n : ℕ) :
    C(F.endTrace e n,F.tail n) where
  toFun x := ⟨e x.val,x.property⟩
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _

/-- The actual new tail is contained in the original lower stage. -/
def toOriginal (n : ℕ) : C(F.tail n,retainedSet R (F.j n)) where
  toFun x := ⟨x.val,F.lower_subset n x.property⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- A genuine adjacent trace inclusion, induced by proved actual nesting. -/
def endToPrevious (e : C(X,CappedCylinder (U:Set P))) (n : ℕ) :
    C(F.endTrace e (n+1),F.endTrace e n) where
  toFun x := ⟨x.val,F.next_subset n x.property⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- Transport a SAME-new-tail component equality to the genuine original
deep tail. Only the covariant map along actual subset inclusion is used. -/
theorem next_component_to_original (e : C(X,CappedCylinder (U:Set P))) (n : ℕ)
    (x y : F.endTrace e (n+1))
    (hxy : componentMap (F.endToTail e (n+1)) (ConnectedComponents.mk x) =
      componentMap (F.endToTail e (n+1)) (ConnectedComponents.mk y)) :
    physicalComponentToW R e (F.j (n+1))
      (ConnectedComponents.mk ⟨x.val,F.lower_subset (n+1) x.property⟩) =
    physicalComponentToW R e (F.j (n+1))
      (ConnectedComponents.mk ⟨y.val,F.lower_subset (n+1) y.property⟩) := by
  have h := congrArg (componentMap (F.toOriginal (n+1))) hxy
  simp only [componentMap_mk] at h
  change ConnectedComponents.mk (⟨e x.val, F.lower_subset (n+1) x.property⟩ :
    retainedSet R (F.j (n+1))) = ConnectedComponents.mk ⟨e y.val, F.lower_subset (n+1) y.property⟩ at h
  change ConnectedComponents.mk (⟨e x.val, F.lower_subset (n+1) x.property⟩ :
    retainedSet R (F.j (n+1))) = ConnectedComponents.mk ⟨e y.val, F.lower_subset (n+1) y.property⟩
  exact h

/-- One genuine step kills the bottom kernel: equality in the deeper NEW W
tail gives a path in the previous NEW physical trace. This is a pro-system
statement, not injectivity at either individual level. -/
theorem bottom_next_kernel_joined (n : ℕ)
    (x y : F.endTrace (bottom (U:Set P)) (n+1))
    (hxy : componentMap (F.endToTail (bottom (U:Set P)) (n+1)) (ConnectedComponents.mk x) =
      componentMap (F.endToTail (bottom (U:Set P)) (n+1)) (ConnectedComponents.mk y)) :
    JoinedIn (F.endTrace (bottom (U:Set P)) n) x.val y.val :=
  (F.stage n).bottom_uniform_connectivity
    ⟨x.val,F.lower_subset (n+1) x.property⟩
    ⟨y.val,F.lower_subset (n+1) y.property⟩
    (F.next_component_to_original _ n x y hxy)

/-- The identical genuine step on the U-valued top trace of the SAME family. -/
theorem top_next_kernel_joined (n : ℕ)
    (x y : F.endTrace (top (U:Set P)) (n+1))
    (hxy : componentMap (F.endToTail (top (U:Set P)) (n+1)) (ConnectedComponents.mk x) =
      componentMap (F.endToTail (top (U:Set P)) (n+1)) (ConnectedComponents.mk y)) :
    JoinedIn (F.endTrace (top (U:Set P)) n) x.val y.val :=
  (F.stage n).top_uniform_connectivity
    ⟨x.val,F.lower_subset (n+1) x.property⟩
    ⟨y.val,F.lower_subset (n+1) y.property⟩
    (F.next_component_to_original _ n x y hxy)


/-- A path in an actual physical trace identifies its intrinsic connected
components; no local path connectedness of a new Aplus is assumed. -/
theorem component_eq_of_joinedIn {S : Set X} {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    (h : JoinedIn S x y) :
    ConnectedComponents.mk (⟨x,hx⟩ : S) = ConnectedComponents.mk ⟨y,hy⟩ := by
  have hj : Joined (⟨x,hx⟩ : S) ⟨y,hy⟩ := (joinedIn_iff_joined hx hy).mp h
  apply ConnectedComponents.coe_eq_coe.mpr
  exact connectedComponent_eq (pathComponent_subset_component _ hj)

/-- The full natural component-map kernel, on arbitrary quotient classes,
is annihilated by ONE adjacent physical trace inclusion. -/
def OneStepKernelControl (e : C(X,CappedCylinder (U:Set P))) (n : ℕ) : Prop :=
  ∀ c d : ConnectedComponents (F.endTrace e (n+1)),
    componentMap (F.endToTail e (n+1)) c = componentMap (F.endToTail e (n+1)) d →
    componentMap (F.endToPrevious e n) c = componentMap (F.endToPrevious e n) d

theorem bottom_one_step_kernel (n : ℕ) : F.OneStepKernelControl (bottom (U:Set P)) n := by
  intro c d hcd
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe d
  have h := F.bottom_next_kernel_joined n x y hcd
  change ConnectedComponents.mk (⟨x.val,F.next_subset n x.property⟩ :
    F.endTrace (bottom (U:Set P)) n) = ConnectedComponents.mk ⟨y.val,F.next_subset n y.property⟩
  exact component_eq_of_joinedIn _ _ h

theorem top_one_step_kernel (n : ℕ) : F.OneStepKernelControl (top (U:Set P)) n := by
  intro c d hcd
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe d
  have h := F.top_next_kernel_joined n x y hcd
  change ConnectedComponents.mk (⟨x.val,F.next_subset n x.property⟩ :
    F.endTrace (top (U:Set P)) n) = ConnectedComponents.mk ⟨y.val,F.next_subset n y.property⟩
  exact component_eq_of_joinedIn _ _ h

/-- The genuine new W-tail bonding map, not an assumed correspondence. -/
def toPrevious (n : ℕ) : C(F.tail (n+1),F.tail n) where
  toFun x := ⟨x.val,F.next_subset n x.property⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The actual component systems commute under the two literal inclusions. -/
theorem component_square (e : C(X,CappedCylinder (U:Set P))) (n : ℕ)
    (c : ConnectedComponents (F.endTrace e (n+1))) :
    componentMap (F.endToTail e n) (componentMap (F.endToPrevious e n) c) =
      componentMap (F.toPrevious n) (componentMap (F.endToTail e (n+1)) c) := by
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  rfl

end CofinalFamily

/-- ONLY the original R supplies a literal nested cofinal family with compact
complement closures and both one-step physical component-kernel controls.
This does not assert pointwise component injectivity, a manifold/rounding
of its new boundaries, relative handle exchange, DET or a product. -/
theorem exists_original_nested_cofinal_kernel_control (R : OriginalRealization U) :
    ∃ F : CofinalFamily R, Antitone F.tail ∧
      (∀ n : ℕ, IsClosed (F.tail n) ∧ (F.tail n).Nonempty ∧
        IsCompact (closure ((F.tail n)ᶜ))) ∧
      (∀ K : Set (CappedCylinder (U:Set P)), IsCompact K →
        ∃ n : ℕ, Disjoint K (F.tail n)) ∧
      ∀ n : ℕ, F.OneStepKernelControl (bottom (U:Set P)) n ∧
        F.OneStepKernelControl (top (U:Set P)) n := by
  obtain ⟨F⟩ := exists_cofinal_family R
  exact ⟨F,F.antitone_tail,fun n => ⟨F.tail_closed n,F.tail_nonempty n,
    F.compact_complement_closure n⟩,F.eventually_disjoint_compact,
    fun n => ⟨F.bottom_one_step_kernel n,F.top_one_step_kernel n⟩⟩

end Poincare4D.ActualCofinalFiniteAugmentation
