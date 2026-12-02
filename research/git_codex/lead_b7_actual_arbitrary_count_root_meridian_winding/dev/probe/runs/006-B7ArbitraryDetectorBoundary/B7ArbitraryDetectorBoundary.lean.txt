import B7ArbitraryDetectorRim

/-! Closed-cover pasting on the actual raw boundary after deleting its original outer core. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.B7ArbitraryDetector

open GlobalSelfPlumbing (Plane normalRadius LocalPatch)
open FramingInvariant
open DifferentialGeometry.Topology (loopCircle)
open FiniteKinkPorts (Outside outsidePort)
open PreferredFramingTraceObligation
variable {n : ℕ} (s : Fin n → Bool)

theorem maps_on_actual_overlap (k : Fin n) (q : LocalBoundary (s k))
    (p : OutsideExterior s) (h : FiniteKinkPlumbing.localInclusion s k q.val = FiniteKinkPlumbing.outsideInclusion s p.val) :
    localMap s k q = outsideMap s p := by
  obtain ⟨⟨⟨j,b⟩,z,w⟩,hl,hp⟩ :=
    (FiniteKinkPlumbing.locals_eq_outside_iff s ⟨k,q.val⟩ p.val).mp h
  have hj : j = k := congrArg Sigma.fst hl
  subst j
  have hb : FiniteKinkPlumbing.localPorts s ⟨(k,b),z,w⟩ ∈ FiniteKinkBoundary.localBoundary s := by
    rw [hl]
    exact q.property
  have hw := (FiniteKinkBoundary.localPorts_mem_boundary_iff s ⟨(k,b),z,w⟩).mp hb
  change ‖(w : Plane)‖ = normalRadius at hw
  let r : PortRim := (z,⟨w,mem_sphere_zero_iff_norm.mpr hw⟩)
  have hq : localPortRim (s k) b r = q := by
    apply Subtype.ext
    exact eq_of_heq (Sigma.mk.inj hl).2
  have hr : outsideRim s k b r = p := Subtype.ext hp
  have he := full_rim s k b r
  rw [hq,hr] at he
  exact he

def rawPoint : C(Exterior s,FiniteKinkPlumbing.Space s) :=
  ⟨fun x => x.val.val, continuous_subtype_val.comp continuous_subtype_val⟩

def outsidePart : Set (Exterior s) := rawPoint s ⁻¹' range (FiniteKinkPlumbing.outsideInclusion s)

def localPart (k : Fin n) : Set (Exterior s) := rawPoint s ⁻¹' range (FiniteKinkPlumbing.localInclusion s k)

def outsideRead : C(outsidePart s,OutsideExterior s) := by
  let e := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).isEmbedding.toHomeomorph
  let m : C(outsidePart s,range (FiniteKinkPlumbing.outsideInclusion s)) :=
    ⟨fun x => ⟨rawPoint s x.val,x.property⟩,
      ((rawPoint s).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let g := (⟨e.symm,e.symm.continuous⟩ : C(range (FiniteKinkPlumbing.outsideInclusion s),Outside n)).comp m
  have hg (x : outsidePart s) : g x ∈ outsideExteriorSet s := by
    refine ⟨x.val,?_⟩
    exact (congrArg Subtype.val (e.apply_symm_apply (m x))).symm
  exact ⟨fun x => ⟨g x,hg x⟩,g.continuous.subtype_mk hg⟩

theorem outsideRead_eq (x : outsidePart s) :
    FiniteKinkPlumbing.outsideInclusion s (outsideRead s x).val = rawPoint s x.val :=
  congrArg Subtype.val
    ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).isEmbedding.toHomeomorph.apply_symm_apply
      ⟨rawPoint s x.val,x.property⟩)

def localRead (k : Fin n) : C(localPart s k,LocalBoundary (s k)) := by
  let e := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion s k).isEmbedding.toHomeomorph
  let m : C(localPart s k,range (FiniteKinkPlumbing.localInclusion s k)) :=
    ⟨fun x => ⟨rawPoint s x.val,x.property⟩,
      ((rawPoint s).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let g := (⟨e.symm,e.symm.continuous⟩ : C(range (FiniteKinkPlumbing.localInclusion s k),LocalPatch (s k))).comp m
  have hg (x : localPart s k) : g x ∈ GlobalPlumbingBoundaryDefs.localBoundary (s k) := by
    apply (FiniteKinkBoundary.localInclusion_mem_iff s k (g x)).mp
    rw [show FiniteKinkPlumbing.localInclusion s k (g x) = rawPoint s x.val from
      congrArg Subtype.val (e.apply_symm_apply (m x))]
    exact x.val.val.property
  exact ⟨fun x => ⟨g x,hg x⟩,g.continuous.subtype_mk hg⟩

theorem localRead_eq (k : Fin n) (x : localPart s k) :
    FiniteKinkPlumbing.localInclusion s k (localRead s k x).val = rawPoint s x.val :=
  congrArg Subtype.val
    ((FiniteKinkPlumbing.isClosedEmbedding_localInclusion s k).isEmbedding.toHomeomorph.apply_symm_apply
      ⟨rawPoint s x.val,x.property⟩)

def part : Option (Fin n) → Set (Exterior s)
  | none => outsidePart s
  | some k => localPart s k

def partMap : ∀ i, C(part s i,Circle)
  | none => (outsideMap s).comp (outsideRead s)
  | some k => (localMap s k).comp (localRead s k)

theorem part_cover : (⋃ i, part s i) = univ := by
  apply eq_univ_of_forall
  intro x
  have hc : rawPoint s x ∈ range (FiniteKinkPlumbing.localsInclusion s) ∪ range (FiniteKinkPlumbing.outsideInclusion s) := by
    rw [FiniteKinkPlumbing.inclusions_cover]
    exact mem_univ _
  rcases hc with ⟨⟨k,q⟩,hq⟩ | ⟨p,hp⟩
  · exact mem_iUnion.mpr ⟨some k,⟨q,hq⟩⟩
  · exact mem_iUnion.mpr ⟨none,⟨p,hp⟩⟩

theorem part_closed (i : Option (Fin n)) : IsClosed (part s i) := by
  cases i with
  | none =>
    exact (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).isClosed_range.preimage
      (rawPoint s).continuous
  | some k =>
    exact (FiniteKinkPlumbing.isClosedEmbedding_localInclusion s k).isClosed_range.preimage
      (rawPoint s).continuous

theorem part_compatible (i j : Option (Fin n)) (x : Exterior s)
    (hi : x ∈ part s i) (hj : x ∈ part s j) :
    partMap s i ⟨x,hi⟩ = partMap s j ⟨x,hj⟩ := by
  have mixed (k : Fin n) (hL : x ∈ localPart s k) (hO : x ∈ outsidePart s) :=
    maps_on_actual_overlap s k (localRead s k ⟨x,hL⟩) (outsideRead s ⟨x,hO⟩)
      ((localRead_eq s k ⟨x,hL⟩).trans (outsideRead_eq s ⟨x,hO⟩).symm)
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some k => exact (mixed k hj hi).symm
  | some k =>
    cases j with
    | none => exact mixed k hi hj
    | some j =>
      obtain ⟨u,hu⟩ := hi
      obtain ⟨v,hv⟩ := hj
      have h : (⟨k,u⟩ : FiniteKinkPlumbing.LocalPatches s) = ⟨j,v⟩ :=
        (FiniteKinkPlumbing.isClosedEmbedding_localsInclusion s).injective (hu.trans hv.symm)
      have hk : k = j := congrArg Sigma.fst h
      subst j
      rfl

def detector : C(Exterior s,Circle) :=
  ContinuousMap.liftClosedCover (part s) (partMap s) (part_compatible s)
    (part_cover s) (part_closed s) (locallyFinite_of_finite _)

theorem detector_on_part (i : Option (Fin n)) (x : part s i) :
    detector s x.val = partMap s i x :=
  ContinuousMap.liftClosedCover_coe (S:=part s) (φ:=partMap s)
    (hφ:=part_compatible s) (hcov:=part_cover s) (hclosed:=part_closed s)
    (hfinite:=locallyFinite_of_finite _) x

theorem detector_outside (p : OutsideExterior s) :
    detector s (outsideToExterior s p) = outsideMap s p := by
  have hm : outsideToExterior s p ∈ part s none := ⟨p.val,rfl⟩
  rw [detector_on_part s none ⟨_,hm⟩]
  change outsideMap s (outsideRead s ⟨_,hm⟩) = _
  congr 1
  apply Subtype.ext
  apply (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).injective
  exact outsideRead_eq s _

def localToRaw (k : Fin n) : C(LocalBoundary (s k),Exterior s) := by
  let f := FiniteKinkPlumbing.localInclusion s k
  have hb (q : LocalBoundary (s k)) : f q.val ∈ FiniteKinkBoundary.boundarySet s :=
    (FiniteKinkBoundary.localInclusion_mem_iff s k q.val).mpr q.property
  have hc (q : LocalBoundary (s k)) :
      (⟨f q.val,hb q⟩ : ActualFiniteRawBoundaryFilling.RawBoundary s) ∉ outerCoreSet s := by
    rintro ⟨θ,hθ⟩
    exact disjoint_left.mp (FiniteKinkPlumbing.disjoint_outerMark_locals s)
      ⟨_,rfl⟩ ⟨⟨k,q.val⟩,(congrArg Subtype.val hθ).symm⟩
  exact ⟨fun q => ⟨⟨f q.val,hb q⟩,hc q⟩,
    (((FiniteKinkPlumbing.isClosedEmbedding_localInclusion s k).continuous.comp
      continuous_subtype_val).subtype_mk hb).subtype_mk hc⟩

theorem detector_local (k : Fin n) (q : LocalBoundary (s k)) :
    detector s (localToRaw s k q) = localMap s k q := by
  have hm : localToRaw s k q ∈ part s (some k) := ⟨q.val,rfl⟩
  rw [detector_on_part s (some k) ⟨_,hm⟩]
  change localMap s k (localRead s k ⟨_,hm⟩) = _
  congr 1
  apply Subtype.ext
  apply (FiniteKinkPlumbing.isClosedEmbedding_localInclusion s k).injective
  exact localRead_eq s _ _

def detectorBase : Circle :=
  baseProduct s (outerOutsideLift s (0,positiveNormal)).val.1

def basedCircle : C(Exterior s,Circle) where
  toFun x := detector s x / detectorBase s
  continuous_toFun := by
    simp only [div_eq_mul_inv]
    exact (detector s).continuous.mul continuous_const.inv

def angleDetector : C(Exterior s,loopCircle) :=
  (FiniteOuterTorusTwist.phaseCoordinate.symm : C(Circle,loopCircle)).comp (basedCircle s)

theorem angleDetector_meridian (θ : loopCircle) :
    angleDetector s (meridianMap s θ) = θ := by
  let w := rotatedNormal normalRadius 1 positiveNormal θ
  have hout : meridianMap s θ = outsideToExterior s (outerOutsideLift s (0,w)) :=
    (outsideToExterior_outerOutsideLift s (0,w)).symm
  apply FiniteOuterTorusTwist.phaseCoordinate.injective
  change FiniteOuterTorusTwist.phaseCoordinate
    (FiniteOuterTorusTwist.phaseCoordinate.symm (detector s (meridianMap s θ) / detectorBase s)) = _
  rw [Homeomorph.apply_symm_apply,hout,detector_outside]
  change normalPhase normalRadius w * detectorBase s / detectorBase s = _
  rw [mul_div_cancel_right]
  simp [w,normalPhase_rotatedNormal,positiveNormal,normalPhase_positivePoint]

end Poincare4D.B7ArbitraryDetector
