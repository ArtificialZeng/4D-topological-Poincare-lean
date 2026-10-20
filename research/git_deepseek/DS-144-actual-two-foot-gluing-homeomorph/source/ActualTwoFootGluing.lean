import ActualHalfhandleAdjunctionMap
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Logic.Relation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualHalfhandleAdjunction
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualWholeCalibratedHalfhandle ActualSmoothRetainedHalfhandle
  ActualClosedTailCompactRegion ActualWholeHalfhandleTailAdjunction
  ActualWholeHalfhandleSeparation ActualWholeHalfhandleNativeExtension
  ActualFiniteSmoothRetainedHalfhandles

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

variable {Ib Jt : Type} [Fintype Ib] [Fintype Jt]
variable {m : ℕ}
variable {Db : Ib → Set P} {pb qb : Ib → P}
variable {Tb : ∀ i, RegularArcTube (Db i) (pb i) (qb i)}
variable {Cb : ∀ i, CollaredNeatTube (Tb i) R.bottom_function (R.inputs.level m)
  {x | bottom (U:Set P) x ∈ retainedSet R m}}
variable {Hb : ∀ i, RetainedHalfspaceChart (Cb i) R.function (bottom (U:Set P))}
variable {Dt : Jt → Set U} {pt qt : Jt → U}
variable {Tt : ∀ j, RegularArcTube (Dt j) (pt j) (qt j)}
variable {Ct : ∀ j, CollaredNeatTube (Tt j) R.top_function (R.inputs.level m)
  {x | top (U:Set P) x ∈ retainedSet R m}}
variable {Ht : ∀ j, RetainedHalfspaceChart (Ct j) R.function (top (U:Set P))}

variable (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht)


/-- The GEOMETRIC attachment relation only glues a whole halfhandle FOOT to
its actual old-tail point; it is deliberately not defined by the kernel. -/
def glueRel (x y : TotalSpace F) : Prop :=
  ∃ (a : Aold R m) (s : Sum Ib Jt)
    (z : WholeHalfHandleDomain (handleRadius F s)),
    ((z.1.1 : ℝ) = 0 ∨ (z.1.1 : ℝ) = 1) ∧
    a.val = totalHandleMap F ⟨s,z⟩ ∧ x = Sum.inl a ∧ y = Sum.inr ⟨s,z⟩

/-- Genuine two-foot gluing, prior to identifying its relation with a kernel. -/
def glueSetoid : Setoid (TotalSpace F) := Relation.EqvGen.setoid (glueRel F)

omit [Fintype Ib] [Fintype Jt] in
/-- The actual comparison map is the old-tail inclusion on the left summand. -/
@[simp] theorem totalMap_inl (a : Aold R m) :
    totalMap F (Sum.inl a) = a.val := rfl

omit [Fintype Ib] [Fintype Jt] in
/-- The actual comparison map is the actual whole branch map on the right summand. -/
@[simp] theorem totalMap_inr
    (p : Σ s : Sum Ib Jt, WholeHalfHandleDomain (handleRadius F s)) :
    totalMap F (Sum.inr p) = totalHandleMap F p := rfl

/-! ## CP1: the actual branch map is injective and the geometric relation is
exactly the kernel of the actual comparison map. -/

omit [Fintype Ib] [Fintype Jt] in
/-- The actual whole branch map is globally injective on the disjoint sum of the
actual whole handle domains. -/
theorem totalHandleMap_injective :
    Function.Injective (totalHandleMap F) := by
  rintro ⟨s, z⟩ ⟨t, w⟩ h
  by_cases hst : s = t
  · subst t
    have hzw : z = w := (handleClosedEmbedding F s).injective h
    subst w
    rfl
  · exfalso
    have hz : totalHandleMap F ⟨s, z⟩ ∈ handleRange F s := by
      rw [← range_handle F s]
      exact mem_range_self z
    have hw : totalHandleMap F ⟨s, z⟩ ∈ handleRange F t := by
      rw [h, ← range_handle F t]
      exact mem_range_self w
    exact (Set.disjoint_left.mp
      (pairwiseDisjoint_handleRange F (mem_univ s) (mem_univ t) hst) hz) hw

omit [Fintype Ib] [Fintype Jt] in
/-- An actual whole handle point lands in the old tail exactly when it lies on
one of the two geometric feet. -/
theorem handle_mem_Aold_iff_foot (s : Sum Ib Jt)
    (z : WholeHalfHandleDomain (handleRadius F s)) :
    totalHandleMap F ⟨s, z⟩ ∈ Aold R m ↔
      ((z.1.1 : ℝ) = 0 ∨ (z.1.1 : ℝ) = 1) := by
  cases s with
  | inl i => simpa only [Aold, totalHandleMap] using (F.Sb i).retained z
  | inr j => simpa only [Aold, totalHandleMap] using (F.St j).retained z

omit [Fintype Ib] [Fintype Jt] in
/-- A single geometric gluing step preserves the actual comparison map. -/
theorem glueRel_totalMap_eq {x y : TotalSpace F} (h : glueRel F x y) :
    totalMap F x = totalMap F y := by
  rcases h with ⟨a, s, z, _hfoot, ha, hx, hy⟩
  subst hx
  subst hy
  exact ha

omit [Fintype Ib] [Fintype Jt] in
/-- The equivalence closure of the geometric two-foot gluing relation is exactly
the kernel of the actual comparison map. -/
theorem eqvGen_glue_iff (x y : TotalSpace F) :
    Relation.EqvGen (glueRel F) x y ↔ totalMap F x = totalMap F y := by
  constructor
  · intro h
    induction h with
    | rel x y hxy => exact glueRel_totalMap_eq F hxy
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ihxy ihyz => exact ihxy.trans ihyz
  · intro h
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have hab : a = b := Subtype.ext h
        subst hab
        exact Relation.EqvGen.refl _
      | inr p =>
        rcases p with ⟨s, z⟩
        have hmem : totalHandleMap F ⟨s, z⟩ ∈ Aold R m := by
          have h1 : totalMap F (Sum.inr ⟨s, z⟩) ∈ Aold R m := by
            rw [← h]
            exact a.2
          simpa only [totalMap_inr] using h1
        have hfoot := (handle_mem_Aold_iff_foot F s z).mp hmem
        refine Relation.EqvGen.rel (Sum.inl a)
          (Sum.inr (⟨s, z⟩ : Σ s : Sum Ib Jt,
            WholeHalfHandleDomain (handleRadius F s))) ?_
        refine ⟨a, s, z, hfoot, ?_, rfl, rfl⟩
        simpa only [totalMap_inl, totalMap_inr] using h
    | inr p =>
      rcases p with ⟨s, z⟩
      cases y with
      | inl a =>
        have hmem : totalHandleMap F ⟨s, z⟩ ∈ Aold R m := by
          have h1 : totalMap F (Sum.inr ⟨s, z⟩) ∈ Aold R m := by
            rw [h]
            exact a.2
          simpa only [totalMap_inr] using h1
        have hfoot := (handle_mem_Aold_iff_foot F s z).mp hmem
        refine Relation.EqvGen.symm (Sum.inl a)
          (Sum.inr (⟨s, z⟩ : Σ s : Sum Ib Jt,
            WholeHalfHandleDomain (handleRadius F s))) ?_
        refine Relation.EqvGen.rel (Sum.inl a)
          (Sum.inr (⟨s, z⟩ : Σ s : Sum Ib Jt,
            WholeHalfHandleDomain (handleRadius F s))) ?_
        refine ⟨a, s, z, hfoot, ?_, rfl, rfl⟩
        simpa only [totalMap_inl, totalMap_inr] using h.symm
      | inr q =>
        rcases q with ⟨t, w⟩
        have hpair : (⟨s, z⟩ : Σ s : Sum Ib Jt,
            WholeHalfHandleDomain (handleRadius F s)) = ⟨t, w⟩ :=
          totalHandleMap_injective F h
        cases hpair
        exact Relation.EqvGen.refl _

/-! ## CP2: the genuine geometric gluing quotient is homeomorphic to the same
literal actual `Aplus`. -/

/-- The quotient by the genuine geometric two-foot relation is homeomorphic to
the literal actual enlarged tail `Aplus` built from the same chosen actual whole
calibrated half-handles. -/
noncomputable def glueHomeomorph :
    Quotient (glueSetoid F) ≃ₜ
      ↑(Aplus R m (fun i => (F.Sb i).calibrated)
        (fun j => (F.St j).calibrated)) :=
  (Homeomorph.Quotient.congrRight (fun x y => eqvGen_glue_iff F x y)).trans
    ((Homeomorph.quotientKerEquivRange (isStrictMap_totalMap F)).trans
      (Homeomorph.setCongr (range_totalMap F)))

/-- The homeomorphism sends the class of every actual old-tail point to that
same actual point. -/
@[simp] theorem glueHomeomorph_mk_inl_val (a : Aold R m) :
    ((glueHomeomorph F) (Quotient.mk (glueSetoid F) (Sum.inl a))).val = a.val :=
  rfl

/-- The homeomorphism sends the class of every actual whole handle point to its
same actual whole branch value. -/
@[simp] theorem glueHomeomorph_mk_inr_val
    (p : Σ s : Sum Ib Jt, WholeHalfHandleDomain (handleRadius F s)) :
    ((glueHomeomorph F) (Quotient.mk (glueSetoid F) (Sum.inr p))).val =
      totalHandleMap F p :=
  rfl

/-- Pointwise old-tail preservation, as an equality of actual `Aplus` points. -/
theorem glueHomeomorph_mk_inl (a : Aold R m) :
    (glueHomeomorph F) (Quotient.mk (glueSetoid F) (Sum.inl a)) =
      ⟨a.val, Aold_subset_Aplus R m (fun i => (F.Sb i).calibrated)
        (fun j => (F.St j).calibrated) a.2⟩ :=
  Subtype.ext (glueHomeomorph_mk_inl_val F a)

/-- Pointwise whole-handle preservation, as an equality of actual `Aplus` points. -/
theorem glueHomeomorph_mk_inr
    (p : Σ s : Sum Ib Jt, WholeHalfHandleDomain (handleRadius F s)) :
    (glueHomeomorph F) (Quotient.mk (glueSetoid F) (Sum.inr p)) =
      ⟨totalHandleMap F p, by
        rw [← range_totalMap F]
        exact mem_range_self (Sum.inr p)⟩ :=
  Subtype.ext (glueHomeomorph_mk_inr_val F p)

end Poincare4D.ActualHalfhandleAdjunction
