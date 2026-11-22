import R11FModelLift
import R11FEndpoint

noncomputable section

namespace Poincare4D.R11F

open Set Function Metric Topology
open scoped Manifold ContinuousMap unitInterval
open ReferenceWhitneyIsotopy Section10Skeleton
open Section10SkeletonR2 (PlaneR2)

private theorem room_contains_compact {K : Set Standard} (hK : IsCompact K) :
    ∃ η : ℝ, 0 < η ∧ K ⊆ whitneyDom 4 η := by
  obtain ⟨A,hA⟩ := hK.isBounded.exists_norm_le
  let b := max A 1
  have hb : 1 ≤ b := le_max_right _ _
  refine ⟨2*b+1,by linarith,?_⟩
  intro x hx
  have h (j : ℕ) : |coordN x j| ≤ b := by
    by_cases hj : j < 4
    · rw [coordN,dite_eq_left hj,← Real.norm_eq_abs]
      exact (norm_le_pi_norm x ⟨j,hj⟩).trans ((hA _ hx).trans (le_max_left _ _))
    · rw [coordN,dite_eq_right hj,abs_zero]
      linarith
  have hsq (j : ℕ) : coordN x j ^ 2 ≤ b^2 := by
    have hj := abs_le.mp (h j)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hj.2) (by linarith [hj.1] : 0 ≤ b + coordN x j)]
  change coordN x 0 ^ 2 + coordN x 1 ^ 2 < (1+(2*b+1))^2 ∧
    -(2*b+1) < coordN x 1 ∧ ∀ j, 2 ≤ j → |coordN x j| < 2*b+1
  refine ⟨?_,?_,fun j _ => by linarith [h j]⟩
  · nlinarith [hsq 0,hsq 1,sq_nonneg b]
  · linarith [(abs_le.mp (h 1)).1]

private theorem ActiveMarkedModel.glue_eq_param (M : ActiveMarkedModel)
    (z : disk (2 * (1/2 : ℝ))) :
    M.coreShadow.glue z = M.param (z.val,0) := by
  let d := M.coreShadow
  change d.glue z = M.param (z.val,0)
  by_cases hz : ‖z.val‖ ≤ (1/2 : ℝ)
  · let u : disk (1/2 : ℝ) := ⟨z.val,mem_closedBall_zero_iff.mpr hz⟩
    exact (d.glue_core u).trans (M.core_read u)
  · let u : annulus (1/2 : ℝ) := ⟨z.val,(le_of_not_ge hz),mem_closedBall_zero_iff.mp z.property⟩
    obtain ⟨st,he⟩ := d.root.annulusMap_surjective u
    have hk : d.root.radial st = z.val := congrArg (fun p : annulus (1/2 : ℝ) => p.val) he
    have ht : annulusInDisk (d.root.annulusMap st) = z := Subtype.ext hk
    have hr : d.root.radial st = modelRoot.radial st :=
      congrArg (fun q : RootRead (1/2 : ℝ) => q.radial st) M.exact_root
    have hglue : d.glue z = d.shadow st := by rw [← ht,d.glue_shadow]
    exact hglue.trans ((M.shadow_read st).trans (congrArg (fun w => M.param (w,0)) (hr.symm.trans hk)))

/-- The entire marked product and the actual active model move share one
Whitney room. The zero section is the proved centerline gluing on that model. -/
structure FittedAmbientModel where
  localModel : ActiveAmbientModel
  η : ℝ
  positive : 0 < η
  product_room : MapsTo localModel.marked.param
    (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) (1/2 : ℝ)) (whitneyDom 4 η)
  same_support : localModel.marked.move.support ⊆ whitneyDom 4 η
  glued_center : ∀ z : disk (2 * (1/2 : ℝ)),
    localModel.marked.coreShadow.glue z = localModel.marked.param (z.val,0)

theorem fittedAmbientModel_nonempty : Nonempty FittedAmbientModel := by
  obtain ⟨M⟩ := activeAmbientModel_nonempty
  let K := M.marked.param '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) (1/2 : ℝ))
  have hK : IsCompact K := (isCompact_closedBall _ _ |>.prod
    (isCompact_closedBall _ _)).image M.marked.param.continuous
  obtain ⟨η,hη,hmap⟩ := room_contains_compact (hK.union M.marked.move.compact)
  exact ⟨⟨M,η,hη,fun _ h => hmap (Or.inl (mem_image_of_mem _ h)),fun _ h => hmap (Or.inr h),
    M.marked.glue_eq_param⟩⟩

/-- A separate genuine honest-belt column in a product four-level.
The two embedded spheres have one true transverse retained point. -/
structure ReferenceBeltsModel where
  parallel : Sphere2
  a : C(Sphere2,Sphere2 × Sphere2)
  d : C(Sphere2,Sphere2 × Sphere2)
  a_embed : IsClosedEmbedding a
  d_embed : IsClosedEmbedding d
  exact_pair : range d ∩ range a = {(parallel,parallel)}
  kept_germ : EndpointRead (Sphere2 × Sphere2) (range d) (range a) (parallel,parallel)

theorem referenceBeltsModel_nonempty : Nonempty ReferenceBeltsModel := by
  let p : Sphere2 := ⟨EuclideanSpace.single (0 : Fin 3) 1,
    mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let a : C(Sphere2,Sphere2 × Sphere2) := ⟨fun x => (x,p),continuous_id.prodMk continuous_const⟩
  let d : C(Sphere2,Sphere2 × Sphere2) := ⟨fun x => (p,x),continuous_const.prodMk continuous_id⟩
  have ha : IsClosedEmbedding a := a.continuous.isClosedEmbedding (fun _ _ h => congrArg Prod.fst h)
  have hd : IsClosedEmbedding d := d.continuous.isClosedEmbedding (fun _ _ h => congrArg Prod.snd h)
  have hA (x : Sphere2 × Sphere2) : x ∈ range a ↔ x.2 = p :=
    ⟨fun ⟨q,h⟩ => (congrArg Prod.snd h).symm,fun h => ⟨x.1,Prod.ext rfl h.symm⟩⟩
  have hD (x : Sphere2 × Sphere2) : x ∈ range d ↔ x.1 = p :=
    ⟨fun ⟨q,h⟩ => (congrArg Prod.fst h).symm,fun h => ⟨x.2,Prod.ext h.symm rfl⟩⟩
  let e := chartAt PlaneR2 p
  let k := e.trans (Homeomorph.addRight (-e p)).toOpenPartialHomeomorph
  have hk : k.source = e.source := by simp [k]
  have hs : p ∈ k.source := by rw [hk]; exact mem_chart_source _ _
  have hzero : k p = 0 := by change e p + -e p = 0; simp
  have hk0 (x : Sphere2) (hx : x ∈ k.source) : x = p ↔ k x = 0 :=
    ⟨fun h => h.symm ▸ hzero,fun h => k.injOn hx hs (h.trans hzero.symm)⟩
  refine ⟨⟨p,a,d,ha,hd,?_,⟨k.prod k,⟨hs,hs⟩,Prod.ext hzero hzero,?_⟩⟩⟩
  · ext x
    rw [mem_inter_iff,hD,hA,mem_singleton_iff]
    exact ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩
  · intro x hx
    exact ⟨(hA x).trans (hk0 x.2 hx.2),(hD x).trans (hk0 x.1 hx.1)⟩

/-- Tests both the active marked B operation and a nonempty transverse
honest-belt column. This Euclidean/product model carries no anchored H3/H4 data. -/
theorem active_local_and_honest_belt_model :
    Nonempty (FittedAmbientModel × ReferenceBeltsModel) :=
  fittedAmbientModel_nonempty.elim fun a => referenceBeltsModel_nonempty.elim fun b => ⟨(a,b)⟩

end Poincare4D.R11F
