import I3CAnchoredFamily

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open Path.Homotopic.Quotient (mk_trans mk_symm trans_assoc symm_trans trans_symm refl_trans trans_refl)

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3DiskSource I3Collar I3Middle I3SmoothMiddle I3UpperSide I3AttachingCircle I3AttachingAnnulus
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
variable {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
  {s : Side} {p q : W U} {γ δ : Path p q} {Δ : γ.Homotopy δ}

private abbrev diskIso : ℂ ≃ₗᵢ[ℝ] Disk 2 := Complex.orthonormalBasisOneI.repr

theorem relative_result_reads_actual_annulus {C : I3A.CollaredDisk R m b X N s γ δ Δ}
    (D : ActualAdmittedCollar C) (G : DGP.RelativeDiskResult D.diskTwo)
    (z : ClosedDisk) (hz : diskRadius z = 1) :
    G.read (diskIso z.val) = D.annulus.collar
      (diskInAnnulus z (D.annulus.r_lt_one.le.trans_eq hz.symm)) := by
  have hD : z.val ∈ closedBall (0 : ℂ) 1 := z.property
  have hG : diskIso z.val ∈ DGP.shell (Disk 2) G.radius := by
    refine ⟨DGP.diskMap diskIso hD,?_⟩
    change G.radius ≤ ‖diskIso z.val‖
    rw [diskIso.norm_map]
    change G.radius ≤ diskRadius z
    rw [hz]
    exact G.radius_lt_one.le
  rw [G.exact_shell hG]
  change DGP.diskTotal D.fill (diskIso.symm (diskIso z.val)) = _
  rw [diskIso.symm_apply_apply,DGP.diskTotal_val]
  exact D.exact_fill z (D.below_one.le.trans_eq hz.symm)

/-- The replacement still represents the original marked path. This is
the actual filled square with its two edges read on the retained annulus. -/
theorem retained_anchored_square {C : I3A.CollaredDisk R m b X N s γ δ Δ}
    (D : ActualAdmittedCollar C) (G : DGP.RelativeDiskResult D.diskTwo)
    (hRet : MapsTo G.read (closedBall 0 1) X) :
    ∃ H : ((C.left.trans γ).trans C.right).Homotopy (longitudePath D.upper.upper),
      ∀ z, H z ∈ X := by
  let F (z : ClosedDisk) := G.read (diskIso z.val)
  have hf : Continuous F :=
    continuousOn_iff_continuous_domRestrict.mp
      (G.smooth.continuousOn.comp diskIso.continuous.continuousOn (DGP.diskMap diskIso))
  have hL (t : unitInterval) : F (lowerSemicircle t) = longitudePath C.E.improved.lower t :=
    (relative_result_reads_actual_annulus D G _ (lower_diskRadius t)).trans (D.annulus.lower_read C.E D.upper t)
  have hU (t : unitInterval) : F (upperSemicircle t) = longitudePath D.upper.upper t :=
    (relative_result_reads_actual_annulus D G _ (upper_diskRadius t)).trans (D.annulus.upper_read C.E D.upper t)
  let S : (longitudePath C.E.improved.lower).Homotopy (longitudePath D.upper.upper) :=
    { toFun := F ∘ diskQuotient
      continuous_toFun := hf.comp diskQuotient.continuous
      map_zero_left := hL
      map_one_left := hU
      prop' := by
        intro v t ht
        have he := (diskQuotient_eq_iff (v,t) (0,t)).mpr ⟨rfl,Or.inr (by simpa using ht)⟩
        exact (congrArg F he).trans (hL t) }
  have hSX (z : I3DiskSource.Square) : S z ∈ X := hRet (DGP.diskMap diskIso (diskQuotient z).property)
  let L := C.ηL.trans ((C.T.lowerHom.trans C.E.improved.homotopy).trans
    (longitudeHom C.E.improved.lower))
  have hLX : ∀ z, L z ∈ X := I3Collar.trans_mem _ _ (fun z => (C.ηL_mem z).1)
    (I3Collar.trans_mem _ _ (fun z => (C.E.improved.old_class z).1)
      (longitudeHom_mem _ (fun t => (neat_interior_eq N).symm ▸
        (show C.E.improved.lower t ∈ {w | N.c < N.ρ w} from
          (C.E.improved.lower_in_strict_band t).1)) |> fun h => fun z => interior_subset (h z)))
  exact ⟨L.trans S,I3Collar.trans_mem L S hLX hSX⟩

private theorem homotopy_subtype {Y : Type} [TopologicalSpace Y] {A : Set Y} {p q : A}
    {l r : Path p q}
    (H : (l.map continuous_subtype_val).Homotopy (r.map continuous_subtype_val))
    (hH : ∀ z, H z ∈ A) : l.Homotopic r := by
  refine ⟨{
    toFun := fun z => ⟨H z,hH z⟩
    continuous_toFun := H.continuous.subtype_mk _
    map_zero_left := fun t => Subtype.ext (H.map_zero_left t)
    map_one_left := fun t => Subtype.ext (H.map_one_left t)
    prop' := fun u t ht => Subtype.ext (H.prop' u t ht) }⟩

theorem retained_anchored_batch_gives_relations {A : Presentation X}
    (F : AnchoredEmbeddedBatch R m b N A)
    (hRet : ∀ i, MapsTo (F.disk i).read (closedBall 0 1) X) :
    MarkedRelations (Subset.rfl : X ⊆ X) A := by
  intro i
  let M := A.mark i
  let C := F.collars.raw i
  let D := F.collars.admitted i
  obtain ⟨H,hH⟩ := retained_anchored_square D (F.disk i) (hRet i)
  have hp : C.p' ∈ X ∩ sideSet U M.side := C.left.source ▸ (C.left_mem 0).1
  have hq : C.q' ∈ X ∩ sideSet U M.side := C.right.target ▸ (C.right_mem 1).1
  let p' : SidePart M.side X := ⟨C.p',hp⟩
  let q' : SidePart M.side X := ⟨C.q',hq⟩
  let l : Path p' M.left :=
    ⟨⟨fun t => ⟨C.left t,(C.left_mem t).1⟩,C.left.continuous.subtype_mk _⟩,
      Subtype.ext C.left.source,Subtype.ext C.left.target⟩
  let r : Path M.right q' :=
    ⟨⟨fun t => ⟨C.right t,(C.right_mem t).1⟩,C.right.continuous.subtype_mk _⟩,
      Subtype.ext C.right.source,Subtype.ext C.right.target⟩
  let u := longitudePath D.upper.upper
  have huX (t : unitInterval) : u t ∈ X := by
    have h := hH (1,t)
    change H.toFun (1,t) ∈ X at h
    rwa [H.map_one_left t] at h
  have huSide (t : unitInterval) : u t ∈ sideSet U M.side := (D.upper.upper_side_band (longitude t)).1
  let up : Path p' q' :=
    ⟨⟨fun t => ⟨u t,huX t,huSide t⟩,u.continuous.subtype_mk _⟩,
      Subtype.ext u.source,Subtype.ext u.target⟩
  let e := (intoTail M.side X).continuous
  let ls := l.map e
  let rs := r.map e
  let us := up.map e
  have hStart : (((ls.trans M.path).trans rs).map continuous_subtype_val) =
      ((C.left.trans (A.ambientMark i)).trans C.right) := by
    apply Path.ext
    simp only [Path.map_trans]
    rfl
  have hEnd : us.map continuous_subtype_val = u := Path.ext (funext (fun _ => rfl))
  have hHom : ((ls.trans M.path).trans rs).Homotopic us :=
    homotopy_subtype (H.cast hStart.symm hEnd.symm) (fun z => hH z)
  let out := (l.symm.trans up).trans r.symm
  have hC : M.path.Homotopic (out.map e) := by
    have hq : Path.Homotopic.Quotient.mk ((ls.trans M.path).trans rs) =
      Path.Homotopic.Quotient.mk us := Quotient.sound hHom
    apply Path.Homotopic.Quotient.eq.mp
    change Path.Homotopic.Quotient.mk M.path = Path.Homotopic.Quotient.mk (out.map e)
    unfold out
    rw [Path.map_trans,Path.map_trans,← Path.map_symm,← Path.map_symm]
    change Path.Homotopic.Quotient.mk M.path =
      Path.Homotopic.Quotient.mk ((ls.symm.trans us).trans rs.symm)
    simp only [mk_trans,mk_symm] at hq ⊢
    rw [← hq]
    rw [← trans_assoc (Path.Homotopic.Quotient.mk ls).symm,
      ← trans_assoc (Path.Homotopic.Quotient.mk ls).symm,symm_trans,refl_trans,
      trans_assoc,trans_symm,trans_refl]
  refine ⟨out.map (intoSide M.side (Subset.rfl : X ⊆ X)).continuous,?_⟩
  have hP : M.path.map (inc X X Subset.rfl).continuous = M.path := Path.ext rfl
  have hO : ((out.map (intoSide M.side (Subset.rfl : X ⊆ X)).continuous).map e) = out.map e := Path.ext rfl
  change (M.path.map (inc X X Subset.rfl).continuous).Homotopic _
  rw [hP,hO]
  exact hC

end Poincare4D.H1.Handle.I3C
