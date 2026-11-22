import B7ParentPatches

/-! The actual closed parent patch in circle and normal coordinates. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Metric Topology
namespace Poincare4D.B7Parent
open FiniteBranchingPlumbingTower (LevelTree)
open SmoothStageLead
open DifferentialGeometry.Topology (loopCircle)

variable {Q : LevelTree} {m : ℕ} {B : StageBase Q m} {s : SeamIndex Q m}
variable {r : ℝ}

abbrev NormalDisk (r : ℝ) := ↑(closedBall (0 : ℂ) r)

section Coordinates
variable (C : SeamCollar B s) (hr : r < s.delta + C.ε)

private theorem zeroRead_mem_closedImage (t : ℝ) (z : NormalDisk r) :
    zeroRead C (t, z.val) ∈ closedImage C r :=
  ⟨(t, z.val), mem_closedBall_zero_iff.mp z.property, rfl⟩

private def patchFromLift (p : ℝ × NormalDisk r) : closedPatch C r := by
  let h := zeroRead_mem_closedImage C p.1 p.2
  let hb := closedImage_subset_boundary C hr h
  exact ⟨hb.choose, ⟨(p.1, p.2.val), mem_closedBall_zero_iff.mp p.2.property, hb.choose_spec.symm⟩⟩

private theorem boundaryIn_patchFromLift (p : ℝ × NormalDisk r) :
    boundaryIn s (patchFromLift C hr p).val = zeroRead C (p.1, p.2.val) :=
  (closedImage_subset_boundary C hr (zeroRead_mem_closedImage C p.1 p.2)).choose_spec

private def patchIn (r : ℝ) (x : closedPatch C r) := boundaryIn s x.val

private theorem isEmbedding_patchIn : IsEmbedding (patchIn C r) :=
  (isEmbedding_boundaryIn s).comp IsEmbedding.subtypeVal

private theorem continuous_patchFromLift : Continuous (patchFromLift C hr) := by
  apply (isEmbedding_patchIn C (r := r)).continuous_iff.mpr
  have he : patchIn C r ∘ patchFromLift C hr = fun p => zeroRead C (p.1, p.2.val) :=
    funext (boundaryIn_patchFromLift C hr)
  rw [he]
  exact (continuousOn_zeroRead C).comp_continuous
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    (fun p => (mem_closedBall_zero_iff.mp p.2.property).trans_lt hr)

private theorem periodic_patchFromLift (z : NormalDisk r) :
    Function.Periodic (fun t : ℝ => patchFromLift C hr (t, z)) 1 := by
  intro t
  apply (isEmbedding_patchIn C (r := r)).injective
  change boundaryIn s (patchFromLift C hr (t + 1, z)).val =
    boundaryIn s (patchFromLift C hr (t, z)).val
  rw [boundaryIn_patchFromLift, boundaryIn_patchFromLift]
  exact zeroRead_periodic C ((mem_closedBall_zero_iff.mp z.property).trans_lt hr) t

private def circleRead (p : loopCircle × NormalDisk r) : closedPatch C r :=
  (periodic_patchFromLift C hr p.2).lift p.1

private theorem continuous_circleRead : Continuous (circleRead C hr) := by
  let q : ℝ × NormalDisk r → loopCircle × NormalDisk r := Prod.map ((↑) : ℝ → loopCircle) id
  have hq : IsQuotientMap q := by
    have ho : IsOpenMap ((↑) : ℝ → loopCircle) := QuotientAddGroup.isOpenMap_coe
    have hc : Continuous ((↑) : ℝ → loopCircle) := AddCircle.continuous_mk' (1 : ℝ)
    have hs : Function.Surjective ((↑) : ℝ → loopCircle) := QuotientAddGroup.mk_surjective
    exact (ho.prodMap IsOpenMap.id).isQuotientMap (hc.prodMap continuous_id)
      (hs.prodMap Function.surjective_id)
  exact hq.continuous_iff.mpr (continuous_patchFromLift C hr)

private theorem bijective_circleRead : Function.Bijective (circleRead C hr) := by
  have hs : Function.Surjective ((↑) : ℝ → loopCircle) := QuotientAddGroup.mk_surjective
  constructor
  · rintro ⟨θ, z⟩ ⟨θ', z'⟩ he
    obtain ⟨t, rfl⟩ := hs θ
    obtain ⟨u, rfl⟩ := hs θ'
    have h := congrArg (patchIn C r) he
    change boundaryIn s (patchFromLift C hr (t, z)).val =
      boundaryIn s (patchFromLift C hr (u, z')).val at h
    rw [boundaryIn_patchFromLift, boundaryIn_patchFromLift] at h
    obtain ⟨hn, _, n, hphase⟩ := C.inj _ (zeroCoord_mem_model C
      ((mem_closedBall_zero_iff.mp z.property).trans_lt hr)) _
      (zeroCoord_mem_model C ((mem_closedBall_zero_iff.mp z'.property).trans_lt hr)) h
    apply Prod.ext
    · have hu : u = t + n := by simpa only [Complex.ofReal_re] using hphase
      change (t : loopCircle) = (u : loopCircle)
      have hn₀ : ((n : ℝ) : loopCircle) = 0 :=
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n, zsmul_one n⟩
      rw [hu, AddCircle.coe_add, hn₀, add_zero]
    · exact Subtype.ext hn.symm
  · intro b
    obtain ⟨⟨t, z⟩, hz, he⟩ := b.property
    let z' : NormalDisk r := ⟨z, mem_closedBall_zero_iff.mpr hz⟩
    refine ⟨((t : loopCircle), z'), (isEmbedding_patchIn C (r := r)).injective ?_⟩
    change boundaryIn s (patchFromLift C hr (t, z')).val = boundaryIn s b.val
    exact (boundaryIn_patchFromLift C hr _).trans he

/-- The literal actual parent patch, parametrized by phase modulo one and the closed normal disk. -/
def patchCoordinates : (loopCircle × NormalDisk r) ≃ₜ closedPatch C r := by
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let : CompactSpace (NormalDisk r) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (circleRead C hr) (bijective_circleRead C hr))
    (continuous_circleRead C hr)

theorem boundaryIn_patchCoordinates (t : ℝ) (z : NormalDisk r) :
    boundaryIn s (patchCoordinates C hr ((t : loopCircle), z)).val = zeroRead C (t, z.val) :=
  boundaryIn_patchFromLift C hr (t, z)

theorem patchCoordinates_mem_open (p : loopCircle × NormalDisk r) :
    (patchCoordinates C hr p).val ∈ openPatch C r ↔ ‖p.2.val‖ < r := by
  obtain ⟨t, ht⟩ := (QuotientAddGroup.mk_surjective (α := ℝ)
    (s := AddSubgroup.zmultiples (1 : ℝ))) p.1
  change (t : loopCircle) = p.1 at ht
  rcases p with ⟨θ, z⟩
  change (t : loopCircle) = θ at ht
  subst θ
  change boundaryIn s (patchCoordinates C hr ((t : loopCircle), z)).val ∈ openImage C r ↔ _
  rw [boundaryIn_patchCoordinates C hr t z]
  constructor
  · rintro ⟨⟨u, w⟩, hw, he⟩
    have hn := (C.inj _ (zeroCoord_mem_model C (hw.trans hr)) _
      (zeroCoord_mem_model C ((mem_closedBall_zero_iff.mp z.property).trans_lt hr)) he).1
    change z.val = w at hn
    rwa [hn]
  · intro hz
    exact ⟨(t, z.val), hz, rfl⟩

end Coordinates
end Poincare4D.B7Parent
