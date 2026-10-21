import ActualDetectorPortCompatibilityProof

/-! Actual closed-cover descent of the two explicit detector pieces to the
same original one-kink boundary with its outer core deleted. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.PreferredFramingTraceObligation
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing FramingInvariant unitInterval

def rawExteriorPoint (s : Bool) : C(Exterior (oneSign s),FiniteKinkPlumbing.Space (oneSign s)) :=
  ⟨fun x => x.val.val,continuous_subtype_val.comp continuous_subtype_val⟩

def outsidePiece (s : Bool) : Set (Exterior (oneSign s)) :=
  rawExteriorPoint s ⁻¹' range (FiniteKinkPlumbing.outsideInclusion (oneSign s))

def localPiece (s : Bool) : Set (Exterior (oneSign s)) :=
  rawExteriorPoint s ⁻¹' range (FiniteKinkPlumbing.localInclusion (oneSign s) 0)

theorem isClosed_outsidePiece (s : Bool) : IsClosed (outsidePiece s) :=
  (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion (oneSign s)).isClosed_range.preimage
    (rawExteriorPoint s).continuous

theorem isClosed_localPiece (s : Bool) : IsClosed (localPiece s) :=
  (FiniteKinkPlumbing.isClosedEmbedding_localInclusion (oneSign s) 0).isClosed_range.preimage
    (rawExteriorPoint s).continuous

def outsideRawRead (s : Bool) : C(outsidePiece s,FiniteKinkPorts.Outside 1) :=
  ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion (oneSign s)).isEmbedding.toHomeomorph.symm :
      C(range (FiniteKinkPlumbing.outsideInclusion (oneSign s)),FiniteKinkPorts.Outside 1)).comp
    ⟨fun x => ⟨rawExteriorPoint s x.val,x.property⟩,
      ((rawExteriorPoint s).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem outsideRawRead_original (s : Bool) (x : outsidePiece s) :
    FiniteKinkPlumbing.outsideInclusion (oneSign s) (outsideRawRead s x) = rawExteriorPoint s x.val :=
  congrArg Subtype.val
    ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion (oneSign s)).isEmbedding.toHomeomorph.apply_symm_apply
      ⟨rawExteriorPoint s x.val,x.property⟩)

def outsideRead (s : Bool) : C(outsidePiece s,OutsideExterior (oneSign s)) :=
  ⟨fun x => ⟨outsideRawRead s x,⟨x.val,(outsideRawRead_original s x).symm⟩⟩,
    (outsideRawRead s).continuous.subtype_mk _⟩

def localRawRead (s : Bool) : C(localPiece s,LocalPatch s) := by
  change C(localPiece s,LocalPatch (oneSign s 0))
  exact ((FiniteKinkPlumbing.isClosedEmbedding_localInclusion (oneSign s) 0).isEmbedding.toHomeomorph.symm :
      C(range (FiniteKinkPlumbing.localInclusion (oneSign s) 0),LocalPatch (oneSign s 0))).comp
    ⟨fun x => ⟨rawExteriorPoint s x.val,x.property⟩,
      ((rawExteriorPoint s).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem localRawRead_original (s : Bool) (x : localPiece s) :
    FiniteKinkPlumbing.localInclusion (oneSign s) 0 (localRawRead s x) = rawExteriorPoint s x.val :=
  congrArg Subtype.val
    ((FiniteKinkPlumbing.isClosedEmbedding_localInclusion (oneSign s) 0).isEmbedding.toHomeomorph.apply_symm_apply
      ⟨rawExteriorPoint s x.val,x.property⟩)

theorem localRawRead_boundary (s : Bool) (x : localPiece s) :
    localRawRead s x ∈ GlobalPlumbingBoundaryDefs.localBoundary s := by
  apply (FiniteKinkBoundary.localInclusion_mem_iff (oneSign s) 0 _).mp
  rw [localRawRead_original]
  exact x.val.val.property

def localRead (s : Bool) : C(localPiece s,LocalBoundary s) :=
  ⟨fun x => ⟨localRawRead s x,localRawRead_boundary s x⟩,
    (localRawRead s).continuous.subtype_mk _⟩

theorem outsideRead_point (s : Bool) (x : outsidePiece s) :
    outsideToExterior (oneSign s) (outsideRead s x) = x.val := by
  apply Subtype.ext
  apply Subtype.ext
  exact outsideRawRead_original s x

theorem localRead_point (s : Bool) (x : localPiece s) :
    localToExterior s (localRead s x) = x.val := by
  apply Subtype.ext
  apply Subtype.ext
  exact localRawRead_original s x

theorem detector_overlap (s : Bool) (p : OutsideExterior (oneSign s)) (q : LocalBoundary s)
    (h : outsideToExterior (oneSign s) p = localToExterior s q) :
    outsideDetector s p = localDetector s q := by
  have hraw := congrArg (fun x : Exterior (oneSign s) => x.val.val) h
  obtain ⟨a,ha,hp⟩ := (FiniteKinkPlumbing.locals_eq_outside_iff (oneSign s)
    ⟨0,q.val⟩ p.val).mp hraw.symm
  rcases a with ⟨⟨k,b⟩,z,w⟩
  have hk : k = (0 : Fin 1) := Fin.eq_zero k
  subst k
  have hboundary : FiniteKinkPlumbing.localPorts (oneSign s)
      ⟨((0 : Fin 1),b),(z,w)⟩ ∈ FiniteKinkBoundary.localBoundary (oneSign s) := by
    rw [ha]
    exact q.property
  have hw := (FiniteKinkBoundary.localPorts_mem_boundary_iff (oneSign s)
    ⟨((0 : Fin 1),b),(z,w)⟩).mp hboundary
  change ‖(w : Plane)‖ = normalRadius at hw
  let r : PortRim := (z,⟨w,mem_sphere_zero_iff_norm.mpr hw⟩)
  have hq : localPortRim s b r = q := by
    apply Subtype.ext
    exact eq_of_heq (Sigma.mk.inj ha).2
  have hp' : outsidePortRim s b r = p := by
    apply Subtype.ext
    exact hp
  have he := actual_detector_port_compatibility s b r
  rw [hq,hp'] at he
  exact he.symm

def detectorPiece (s : Bool) : Bool → Set (Exterior (oneSign s))
  | false => outsidePiece s
  | true => localPiece s

def detectorPieceMap (s : Bool) : (b : Bool) → C(detectorPiece s b,Circle)
  | false => (outsideDetector s).comp (outsideRead s)
  | true => (localDetector s).comp (localRead s)

theorem detectorPiece_cover (s : Bool) : (⋃ b,detectorPiece s b) = univ := by
  apply eq_univ_of_forall
  intro x
  have hc : rawExteriorPoint s x ∈ range (FiniteKinkPlumbing.localsInclusion (oneSign s)) ∪
      range (FiniteKinkPlumbing.outsideInclusion (oneSign s)) := by
    rw [FiniteKinkPlumbing.inclusions_cover]
    exact mem_univ _
  rcases hc with ⟨⟨k,q⟩,hq⟩ | ⟨p,hp⟩
  · have hk : k = (0 : Fin 1) := Fin.eq_zero k
    subst k
    exact mem_iUnion.mpr ⟨true,⟨q,hq⟩⟩
  · exact mem_iUnion.mpr ⟨false,⟨p,hp⟩⟩

theorem isClosed_detectorPiece (s b : Bool) : IsClosed (detectorPiece s b) := by
  cases b
  · exact isClosed_outsidePiece s
  · exact isClosed_localPiece s

theorem detectorPiece_compatible (s i j : Bool) (x : Exterior (oneSign s))
    (hi : x ∈ detectorPiece s i) (hj : x ∈ detectorPiece s j) :
    detectorPieceMap s i ⟨x,hi⟩ = detectorPieceMap s j ⟨x,hj⟩ := by
  cases i <;> cases j
  · rfl
  · exact detector_overlap s (outsideRead s ⟨x,hi⟩) (localRead s ⟨x,hj⟩)
      ((outsideRead_point s ⟨x,hi⟩).trans (localRead_point s ⟨x,hj⟩).symm)
  · exact (detector_overlap s (outsideRead s ⟨x,hj⟩) (localRead s ⟨x,hi⟩)
      ((outsideRead_point s ⟨x,hj⟩).trans (localRead_point s ⟨x,hi⟩).symm)).symm
  · rfl

/-- A continuous detector on the SAME original actual punctured boundary.
Both signs and both full quotient pieces are constructed, with no gluing input. -/
def wholeDetector (s : Bool) : C(Exterior (oneSign s),Circle) :=
  ContinuousMap.liftClosedCover (detectorPiece s) (detectorPieceMap s)
    (detectorPiece_compatible s) (detectorPiece_cover s) (isClosed_detectorPiece s)
    (locallyFinite_of_finite _)

theorem wholeDetector_on_piece (s b : Bool) (x : detectorPiece s b) :
    wholeDetector s x.val = detectorPieceMap s b x :=
  ContinuousMap.liftClosedCover_coe (S:=detectorPiece s) (φ:=detectorPieceMap s)
    (hφ:=detectorPiece_compatible s) (hcov:=detectorPiece_cover s)
    (hclosed:=isClosed_detectorPiece s) (hfinite:=locallyFinite_of_finite _) x

theorem wholeDetector_outside (s : Bool) (p : OutsideExterior (oneSign s)) :
    wholeDetector s (outsideToExterior (oneSign s) p) = outsideDetector s p := by
  have hm : outsideToExterior (oneSign s) p ∈ detectorPiece s false := ⟨p.val,rfl⟩
  rw [wholeDetector_on_piece s false ⟨_,hm⟩]
  change outsideDetector s (outsideRead s ⟨_,hm⟩) = _
  congr 1
  apply Subtype.ext
  apply (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion (oneSign s)).injective
  exact outsideRawRead_original s _

theorem wholeDetector_local (s : Bool) (q : LocalBoundary s) :
    wholeDetector s (localToExterior s q) = localDetector s q := by
  have hm : localToExterior s q ∈ detectorPiece s true := ⟨q.val,rfl⟩
  rw [wholeDetector_on_piece s true ⟨_,hm⟩]
  change localDetector s (localRead s ⟨_,hm⟩) = _
  congr 1
  apply Subtype.ext
  apply (FiniteKinkPlumbing.isClosedEmbedding_localInclusion (oneSign s) 0).injective
  exact localRawRead_original s _

theorem actual_whole_detector_exists (s : Bool) : ActualWholeDetectorQuestion s :=
  ⟨wholeDetector s,wholeDetector_outside s,wholeDetector_local s⟩

end Poincare4D.PreferredFramingTraceObligation
