import R11FCanonical
import R11FActualDisk

noncomputable section

namespace Poincare4D.R11F

open Set Function Topology Metric TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition Section10Skeleton H2R5Port
open FiniteBranchingPlumbingTower ReferenceWhitneyIsotopy

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {S₀ S₁ : Set (W U)} {Q : LevelTree}
  {ρ : ThreadingRequestR3 R S₀ S₁ Q}

/-- The remaining geometry is a common adapted product for an already
constructed disk and its literal returned handle. No independent perimeter
or sheet-contact premise is included. -/
structure MarkedProductFit (c : ReturnedChartR3 ρ)
    (g : C(disk (2 * rootR Q),S₁)) (D A : Set S₁) (p q : S₁) where
  adapted : AdaptedPair S₁ D A p q
  param : OpenPartialHomeomorph (ℂ × ℂ) Standard
  domain : closedBall (0 : ℂ) (2 * rootR Q) ×ˢ closedBall (0 : ℂ) ρ.radius ⊆ param.source
  in_room : MapsTo param (closedBall (0 : ℂ) (2 * rootR Q) ×ˢ closedBall (0 : ℂ) ρ.radius)
    (whitneyDom 4 adapted.η)
  normal_read : ∀ (z w : ℂ),
    (z,w) ∈ closedBall (0 : ℂ) (2 * rootR Q) ×ˢ closedBall (0 : ℂ) ρ.radius →
    coordN (param (z,w)) 2 = w.re ∧ coordN (param (z,w)) 3 = w.im
  model_disk : (fun z : ℂ => param (z,0)) '' closedBall (0 : ℂ) (2 * rootR Q) = referenceDisk
  handle_read : ∀ z : ThreadingContract.CompactHandle Q ρ.radius,
    adapted.chart (param (z.1.val,z.2.val)) = c.returned.chart z
  center_read : ∀ z : disk (2 * rootR Q), adapted.chart (param (z.val,0)) = g z

private theorem actual_radial_read {S : Type} [TopologicalSpace S] (a : AttachmentRead S Q) (d : RootRead (rootR Q))
    (hr : ∀ t, d.root t = (a.root t).1.val) (s t : unitInterval) :
    shadowRadius a (2 * rootR Q) s t = d.radial (s,t) := by
  have hpos : 0 < rootR Q := d.positive
  have h : (2 * rootR Q) / rootR Q = 2 := (div_eq_iff hpos.ne').mpr rfl
  unfold shadowRadius RootRead.radial
  rw [h,hr]
  norm_num

private theorem center_image_eq {c : ReturnedChartR3 ρ}
    {g : C(disk (2 * rootR Q),S₁)} {D A : Set S₁} {p q : S₁}
    (d : MarkedProductFit c g D A p q) :
    (fun z : ℂ => d.adapted.chart (d.param (z,0))) '' closedBall 0 (2 * rootR Q) = range g := by
  ext y
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨⟨z,hz⟩,(d.center_read ⟨z,hz⟩).symm.trans h⟩
  · rintro ⟨z,h⟩
    exact ⟨z.val,z.property,(d.center_read z).trans h⟩

private theorem boundary_image_eq {c : ReturnedChartR3 ρ}
    {g : C(disk (2 * rootR Q),S₁)} {D A : Set S₁} {p q : S₁}
    (d : MarkedProductFit c g D A p q) :
    (fun z : ℂ => d.adapted.chart (d.param (z,0))) '' sphere 0 (2 * rootR Q) =
    g '' {z : disk (2 * rootR Q) | ‖z.val‖ = 2 * rootR Q} := by
  ext y
  constructor
  · rintro ⟨z,hz,h⟩
    let w : disk (2 * rootR Q) := ⟨z,sphere_subset_closedBall hz⟩
    exact ⟨w,mem_sphere_zero_iff_norm.mp hz,(d.center_read w).symm.trans h⟩
  · rintro ⟨z,hz,h⟩
    exact ⟨z.val,mem_sphere_zero_iff_norm.mpr hz,(d.center_read z).trans h⟩

def markedDiskOfFit {c : ReturnedChartR3 ρ}
    {a : AttachmentRead S₁ Q} {D A sheets : Set S₁} {p q : S₁}
    (d : CoreShadowInput S₁ (rootR Q))
    (root_eq : ∀ t, d.root.root t = (a.root t).1.val)
    (shadow_eq : d.shadow = a.shadow)
    (loop_eq : ∀ t, a.shadow (1,t) = a.loop t)
    (contact : range d.glue ∩ sheets = range a.loop)
    (h : MarkedProductFit c d.glue D A p q) : MarkedDisk c a D A sheets p q := by
  have readShadow (s t : unitInterval) :
      h.adapted.chart (h.param (shadowRadius a (2 * rootR Q) s t,0)) = a.shadow (s,t) := by
    let z := annulusInDisk (d.root.annulusMap (s,t))
    have hz : shadowRadius a (2 * rootR Q) s t = z.val := actual_radial_read a d.root root_eq s t
    rw [hz,h.center_read z]
    exact (d.glue_shadow (s,t)).trans (congrArg (fun v => v (s,t)) shadow_eq)
  refine ⟨h.adapted,2 * rootR Q,by linarith [d.root.positive],h.param,h.domain,h.in_room,
    h.normal_read,h.model_disk,h.handle_read,readShadow,?_,?_,?_⟩
  · intro t
    exact (readShadow 1 t).trans (loop_eq t)
  · rw [boundary_image_eq h,d.glue_boundary,shadow_eq]
    exact congrArg range (funext loop_eq)
  · rw [center_image_eq h]
    exact contact

section Actual
variable {seed : OriginalRealization U} (C : CanonicalReturns seed)

abbrev canonicalBGlue (i : ℕ) (j : C.BIndex i) :=
  bCoreShadowOfReturn C.h3.toR3 i j (C.bReturn i j)

abbrev canonicalXGlue (i : ℕ) (j : C.XIndex i) :=
  xCoreShadowOfReturn C.h3.toR3 i j (C.xReturn i j)

def canonicalBProductFitLeaf (i : ℕ) (j : C.BIndex i) : Prop :=
  Nonempty (MarkedProductFit (C.bReturn i j) (canonicalBGlue C i j).glue
    (range (C.bD i j)) (range (C.bA i j)) (C.bFirst i j) (C.bSecond i j))

def canonicalXProductFitLeaf (i : ℕ) (j : C.XIndex i) : Prop :=
  Nonempty (MarkedProductFit (C.xReturn i j) (canonicalXGlue C i j).glue
    (range (C.xD i j)) (range (C.xA i j)) (C.xFirst i j) (C.xSecond i j))

/-- The exact glued embedded disk and its original sheet intersection, on
the canonical retained-R4 minus return. -/
theorem canonicalB_glued_read (i : ℕ) (j : C.BIndex i) :
    IsClosedEmbedding (canonicalBGlue C i j).glue ∧
      range (canonicalBGlue C i j).glue ∩ C.bSheets i = range (C.bRead i j).loop :=
  ⟨(bDisk_embedded_of_return C.h3.toR3 i j (C.bReturn i j)).1,
    bDisk_contacts_of_return C.h3.toR3 i j (C.bReturn i j)⟩

theorem canonicalX_glued_read (i : ℕ) (j : C.XIndex i) :
    IsClosedEmbedding (canonicalXGlue C i j).glue ∧
      range (canonicalXGlue C i j).glue ∩ C.xSheets i = range (C.xRead i j).loop :=
  ⟨(xDisk_embedded_of_return C.h3.toR3 i j (C.xReturn i j)).1,
    xDisk_contacts_of_return C.h3.toR3 i j (C.xReturn i j)⟩

theorem canonicalB_marked_of_fit (i : ℕ) (j : C.BIndex i) :
    canonicalBProductFitLeaf C i j → canonicalBMarkedDiskLeaf C i j := by
  rintro ⟨h⟩
  let d := canonicalBGlue C i j
  let att := C.h3.toR3.d.base.minus_attachment i j
  exact ⟨markedDiskOfFit d (fun _ => rfl) rfl att.shadow_loop (canonicalB_glued_read C i j).2 h⟩

theorem canonicalX_marked_of_fit (i : ℕ) (j : C.XIndex i) :
    canonicalXProductFitLeaf C i j → canonicalXMarkedDiskLeaf C i j := by
  rintro ⟨h⟩
  let d := canonicalXGlue C i j
  let att := C.h3.toR3.X.attachment i j
  exact ⟨markedDiskOfFit d (fun _ => rfl) rfl att.shadow_loop (canonicalX_glued_read C i j).2 h⟩

end Actual

end Poincare4D.R11F
