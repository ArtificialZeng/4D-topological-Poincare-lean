import Poincare4D.BoundaryTubeMarking
import Poincare4D.GlobalPlumbingInwardCollar

/-! An actual inward four-dimensional product collar on the protected
attaching tube. Its whole closed marking lies in a proved ambient open
collar neighborhood. Positive times lie in the actual four-dimensional
interior; the half-length compact product is a closed embedding. -/

noncomputable section

namespace Poincare4D.AttachingTubeInwardCollar

open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing BoundaryTubeMarking
open GlobalPlumbingInwardHeight LocalPlumbingInwardCollar

def sideMark (negative : Bool) : OuterTorus → GlobalPlumbingInwardCollar.Side negative :=
  fun p => ⟨attachMap negative p, (boundaryMark negative p).2, attachMap_avoids_collar negative p⟩

theorem continuous_sideMark (negative : Bool) : Continuous (sideMark negative) :=
  (isClosedEmbedding_attachMap negative).continuous.subtype_mk _

theorem isClosedEmbedding_sideMark (negative : Bool) : IsClosedEmbedding (sideMark negative) :=
  (continuous_sideMark negative).isClosedEmbedding (by
    intro p q h
    apply (isClosedEmbedding_attachMap negative).injective
    exact congrArg (fun x : GlobalPlumbingInwardCollar.Side negative => (x:Space negative)) h)

abbrev Source := OuterTorus × Time

def collar (negative : Bool) : Source → Space negative :=
  GlobalPlumbingInwardCollar.collarToSpace negative ∘ Prod.map (sideMark negative) id

theorem isEmbedding_collar (negative : Bool) : IsEmbedding (collar negative) :=
  (GlobalPlumbingInwardCollar.isOpenEmbedding_collarToSpace negative).isEmbedding.comp
    ((isClosedEmbedding_sideMark negative).isEmbedding.prodMap IsEmbedding.id)

theorem collar_zero (negative : Bool) (p : OuterTorus) :
    collar negative (p,zeroTime) = attachMap negative p :=
  GlobalPlumbingInwardCollar.collarToSpace_zero negative (sideMark negative p)

theorem range_mark_subset_open_collar (negative : Bool) :
    range (attachMap negative) ⊆ offCoreAndCollar negative := by
  rintro _ ⟨p,rfl⟩
  exact sideBoundary_subset_offCoreAndCollar negative (sideMark negative p).2

/-- Away from the old outer collar, height below one gives an interior
condition in the actual local and outside pieces. -/
theorem mem_interior_of_height_lt_one (negative : Bool) (p : Space negative)
    (hp : height negative p < 1) (hc : p ∉ range (GlobalPlumbingCollar.collar negative)) :
    p ∈ GlobalPlumbingInterior.interiorSet negative := by
  induction p using Quot.ind with
  | mk p =>
    cases p with
    | inl p =>
      apply (GlobalPlumbingInterior.localInclusion_mem_iff negative p).mpr
      change _ < normalRadius ∨ _ < normalRadius
      change min
        ‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) p).1‖
        ‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) p).2‖ /
          normalRadius < 1 at hp
      exact min_lt_iff.mp ((div_lt_one (by norm_num : (0:ℝ) < normalRadius)).mp hp)
    | inr p =>
      apply (GlobalPlumbingInterior.outsideInclusion_mem_iff negative p).mpr
      have hbase : ‖(p.1:Plane)‖ < 2 := lt_of_not_ge
        (fun h => hc ((outside_mem_collar_iff negative p).mpr h))
      refine ⟨hbase.trans (by norm_num),?_⟩
      change ‖(p.2:Plane)‖ / normalRadius < 1 at hp
      exact (div_lt_one (by norm_num : (0:ℝ) < normalRadius)).mp hp

theorem collar_mem_interior (negative : Bool) (p : Source) (ht : 0 < (p.2:ℝ)) :
    collar negative p ∈ GlobalPlumbingInterior.interiorSet negative := by
  have hh := height_homotopy negative (timeToInterval p.2) (attachMap negative p.1)
  have hs : height negative (attachMap negative p.1) = 1 :=
    height_sideBoundary negative _ (sideMark negative p.1).2
  rw [hs] at hh
  have hlt : height negative (collar negative p) < 1 := by
    change height negative (GlobalPlumbingRetraction.homotopyFun negative
      (timeToInterval p.2,attachMap negative p.1)) < 1
    rw [hh]
    change (1-(p.2:ℝ))*1 < 1
    linarith
  apply mem_interior_of_height_lt_one negative _ hlt
  have hq := (GlobalPlumbingInwardCollar.collar negative (sideMark negative p.1,p.2)).2
  exact fun h => hq (Or.inr h)

abbrev HalfTime := Icc (0:ℝ) (1/2)

def halfTime (t : HalfTime) : Time := ⟨t,t.2.1,t.2.2.trans_lt (by norm_num)⟩

theorem continuous_halfTime : Continuous halfTime := continuous_subtype_val.subtype_mk _

def compactCollar (negative : Bool) : C(OuterTorus × HalfTime, Space negative) :=
  ⟨fun p => collar negative (p.1,halfTime p.2),
    (isEmbedding_collar negative).continuous.comp (continuous_fst.prodMk (continuous_halfTime.comp continuous_snd))⟩

theorem isClosedEmbedding_compactCollar (negative : Bool) : IsClosedEmbedding (compactCollar negative) := by
  apply (compactCollar negative).continuous.isClosedEmbedding
  intro p q h
  have he := (isEmbedding_collar negative).injective h
  refine Prod.ext ?_ ?_
  · exact congrArg (fun p : Source => p.1) he
  · apply Subtype.ext
    exact congrArg (fun p : Source => (p.2:ℝ)) he

theorem compactCollar_zero (negative : Bool) (p : OuterTorus) :
    compactCollar negative (p,⟨0,by constructor <;> norm_num⟩) = attachMap negative p :=
  collar_zero negative p

end Poincare4D.AttachingTubeInwardCollar
