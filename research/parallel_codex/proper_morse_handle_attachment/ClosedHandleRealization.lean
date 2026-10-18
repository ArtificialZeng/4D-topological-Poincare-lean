import MorseHandleCharts

/-! Closed native model handles in arbitrary-universe interior Morse charts.
The maps below are literally `χ ∘ modelHandleMap`; no flow is supplied as input.
The separate old Type-0 manifold consumer is not changed. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ProperMorseHandleAttachment
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment

variable {n k : ℕ} {hk : k≤n} {c : ℝ}
variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
variable {I : ModelWithCorners ℝ (MorseModel n) H} {f : X → ℝ}

/-- A uniformly smaller, positive handle height, chosen from the actual chart. -/
def handleHeight (D : MorseChart n k hk c I f) : ℝ := (min D.R D.smoothRadius)^2/16
/-- This radius makes the entire model handle lie in half the chart radius. -/
def handleRadius (D : MorseChart n k hk c I f) : ℝ := min D.R D.smoothRadius/4

private theorem height_pos (D : MorseChart n k hk c I f) : 0<handleHeight D := by
  have hR := lt_min D.radius_pos D.smoothRadius_pos
  dsimp [handleHeight]; positivity
private theorem radius_pos (D : MorseChart n k hk c I f) : 0<handleRadius D := by
  exact div_pos (lt_min D.radius_pos D.smoothRadius_pos) (by norm_num)
private theorem model_half_bound (D : MorseChart n k hk c I f) :
    Real.sqrt (2*handleHeight D+2*handleRadius D^2)≤min D.R D.smoothRadius/2 := by
  apply Real.sqrt_le_iff.mpr
  have hR := lt_min D.radius_pos D.smoothRadius_pos
  refine ⟨(half_pos hR).le,?_⟩
  dsimp [handleHeight,handleRadius]
  nlinarith [sq_nonneg (min D.R D.smoothRadius)]
private theorem model_bound (D : MorseChart n k hk c I f) :
    Real.sqrt (2*handleHeight D+2*handleRadius D^2)≤D.R := by
  refine (model_half_bound D).trans ?_
  exact (half_le_self (lt_min D.radius_pos D.smoothRadius_pos).le).trans (min_le_left _ _)

/-- The full closed native handle, including both index-extreme cases. -/
def closedHandle (D : MorseChart n k hk c I f) : StandardHandle k (n-k) → X :=
  fun p => D.χ (modelHandleMap hk (handleHeight D) (handleRadius D) p)

theorem closedHandle_mem_target (D : MorseChart n k hk c I f)
    (p : StandardHandle k (n-k)) : closedHandle D p∈D.χ.target := by
  apply D.χ.map_source
  exact D.closedBall_subset_source _
    ((modelHandleMap_norm_le hk _ _ (height_pos D).le p).trans (model_bound D))

theorem closedHandle_value (D : MorseChart n k hk c I f)
    (p : StandardHandle k (n-k)) :
    f (closedHandle D p)=c+(1/2)*
      (-((2*handleHeight D+handleRadius D^2*‖(p.2:EuclideanSpace ℝ (Fin (n-k)))‖^2)*
        ‖(p.1:EuclideanSpace ℝ (Fin k))‖^2)+
        handleRadius D^2*‖(p.2:EuclideanSpace ℝ (Fin (n-k)))‖^2) := by
  change f (D.χ _) = _
  rw [D.normalForm_on _
    ((modelHandleMap_norm_le hk _ _ (height_pos D).le p).trans (model_bound D))]
  exact modelHandleMap_f_value hk c _ _ (height_pos D).le p

private theorem continuous_closedHandle (D : MorseChart n k hk c I f) :
    Continuous (closedHandle D) := by
  have hproj : Continuous (fun p : StandardHandle k (n-k) =>
      ((p.1:EuclideanSpace ℝ (Fin k)),(p.2:EuclideanSpace ℝ (Fin (n-k))))) := by
    fun_prop
  have hm : Continuous (fun p : StandardHandle k (n-k) =>
      modelHandleMap hk (handleHeight D) (handleRadius D) p) := by
    exact ((modelHandleMap_contDiff hk _ _ (height_pos D)).continuous.comp hproj).congr
      (fun _ => rfl)
  apply continuousOn_univ.mp
  exact D.χ.continuousOn_toFun.comp hm.continuousOn (by
    intro p _
    exact D.closedBall_subset_source _
      ((modelHandleMap_norm_le hk _ _ (height_pos D).le p).trans (model_bound D)))

/-- At every point of the full closed handle the literal ambient formula is
smooth on a neighborhood. This covers index 0 and index n without an artificial
boundaryless atlas on the closed product. -/
theorem closedHandle_ambient_smooth (D : MorseChart n k hk c I f)
    (p : StandardHandle k (n-k)) :
    ContMDiffAt 𝓘(ℝ,EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n-k))) I ∞
      (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n-k)) =>
        D.χ (recombine hk
          ((Real.sqrt (2*handleHeight D+handleRadius D^2*‖q.2‖^2)) • q.1)
          (handleRadius D • q.2)))
      ((p.1:EuclideanSpace ℝ (Fin k)),(p.2:EuclideanSpace ℝ (Fin (n-k)))) := by
  have hb : modelHandleMap hk (handleHeight D) (handleRadius D) p∈
      Metric.ball (0:MorseModel n) D.smoothRadius := by
    rw [Metric.mem_ball,dist_zero_right]
    refine (supNorm_le_morseNorm _).trans
      ((modelHandleMap_norm_le hk _ _ (height_pos D).le p).trans (model_half_bound D)) |>.trans_lt ?_
    exact (half_lt_self (lt_min D.radius_pos D.smoothRadius_pos)).trans_le (min_le_right _ _)
  exact (D.contMDiffOn.contMDiffAt (Metric.isOpen_ball.mem_nhds hb)).comp
    ((p.1:EuclideanSpace ℝ (Fin k)),(p.2:EuclideanSpace ℝ (Fin (n-k))))
    (modelHandleMap_contDiff hk (handleRadius D) (handleHeight D) (height_pos D)).contMDiff.contMDiffAt

theorem isClosedEmbedding_closedHandle [T2Space X] (D : MorseChart n k hk c I f) :
    IsClosedEmbedding (closedHandle D) := by
  apply (continuous_closedHandle D).isClosedEmbedding
  intro p q heq
  apply modelHandleMap_injective hk _ _ (height_pos D) (radius_pos D).ne'
  exact D.χ.injOn
    (D.closedBall_subset_source _
      ((modelHandleMap_norm_le hk _ _ (height_pos D).le p).trans (model_bound D)))
    (D.closedBall_subset_source _
      ((modelHandleMap_norm_le hk _ _ (height_pos D).le q).trans (model_bound D))) heq

/-- The lower sublevel meets the whole handle in exactly its attaching face. -/
theorem closedHandle_lower_iff (D : MorseChart n k hk c I f)
    (p : StandardHandle k (n-k)) :
    f (closedHandle D p)≤c-handleHeight D ↔
      ‖(p.1:EuclideanSpace ℝ (Fin k))‖=1 := by
  have hv : f (closedHandle D p)=
      morseNormalForm hk c (modelHandleMap hk (handleHeight D) (handleRadius D) p) :=
    D.normalForm_on _
      ((modelHandleMap_norm_le hk _ _ (height_pos D).le p).trans (model_bound D))
  rw [hv]
  constructor
  · intro h
    exact (modelHandleMap_f_eq_lower_iff hk c _ _ (height_pos D) p).mp
      (le_antisymm h (modelHandleMap_f_ge hk c _ _ (height_pos D).le p))
  · intro h
    exact ((modelHandleMap_f_eq_lower_iff hk c _ _ (height_pos D) p).mpr h).le

/-- The actual whole core disk. -/
def handleCore (D : MorseChart n k hk c I f) : ClosedCell k → X :=
  fun u => closedHandle D (u,⟨0,by simp⟩)

theorem handleCore_value (D : MorseChart n k hk c I f) (u : ClosedCell k) :
    f (handleCore D u)=c-handleHeight D*‖(u:EuclideanSpace ℝ (Fin k))‖^2 := by
  have h := closedHandle_value D (u,⟨0,by simp⟩)
  simpa [handleCore] using h.trans (by simp; ring)

theorem isClosedEmbedding_handleCore [T2Space X] (D : MorseChart n k hk c I f) :
    IsClosedEmbedding (handleCore D) := by
  apply ((continuous_closedHandle D).comp (by fun_prop)).isClosedEmbedding
  intro u v h
  exact congrArg Prod.fst ((isClosedEmbedding_closedHandle D).injective h)

/-- The complete attaching region, not just the zero-normal attaching sphere. -/
def handleAttaching (D : MorseChart n k hk c I f) : AttachingRegion k (n-k) → X :=
  fun p => closedHandle D (attachingInclusion k (n-k) p)

theorem handleAttaching_value (D : MorseChart n k hk c I f)
    (p : AttachingRegion k (n-k)) : f (handleAttaching D p)=c-handleHeight D := by
  change f (D.χ _) = _
  rw [D.normalForm_on _
    ((modelHandleMap_norm_le hk _ _ (height_pos D).le _).trans (model_bound D))]
  exact modelHandleMap_f_boundary hk c _ _ (height_pos D).le p.1 p.2

theorem isClosedEmbedding_handleAttaching [T2Space X] (D : MorseChart n k hk c I f) :
    IsClosedEmbedding (handleAttaching D) := by
  apply ((continuous_closedHandle D).comp (by
    unfold attachingInclusion cellBoundaryInclusion
    fun_prop)).isClosedEmbedding
  intro u v h
  have he := (isClosedEmbedding_closedHandle D).injective h
  apply Prod.ext
  · exact Subtype.ext (congrArg (fun p : StandardHandle k (n-k) =>
      (p.1:EuclideanSpace ℝ (Fin k))) he)
  · exact congrArg (fun p : StandardHandle k (n-k)=>p.2) he

theorem handleAttaching_core_boundary (D : MorseChart n k hk c I f) (u : CellBoundary k) :
    handleAttaching D (u,⟨0,by simp⟩)=handleCore D (cellBoundaryInclusion k u) := rfl

/-- The native attaching map, with its actual lower-sublevel target proved. -/
def attachingToLower (D : MorseChart n k hk c I f) :
    AttachingRegion k (n-k) → {x:X // f x≤c-handleHeight D} :=
  fun p => ⟨handleAttaching D p,(handleAttaching_value D p).le⟩

private theorem handle_interior_disjoint_lower (D : MorseChart n k hk c I f) :
    Disjoint (closedHandle D '' (univ \ attachingRegion k (n-k)))
      {x:X | f x≤c-handleHeight D} := by
  rw [disjoint_left]
  rintro x ⟨p,⟨_,hp⟩,rfl⟩ hx
  exact hp ((closedHandle_lower_iff D p).mp hx)

/-- A genuine native handle-adjunction realization in the SAME manifold.
Its target is precisely the old lower sublevel UNION this complete handle;
no claim is made that this union already equals a whole higher sublevel. -/
def handleAdjunctionHomeomorph [T2Space X] (D : MorseChart n k hk c I f)
    (hf : Continuous f) :
    DifferentialGeometry.Topology.Handle.AdjunctionSpace k (n-k) (attachingToLower D) ≃ₜ
      {x:X // f x≤c-handleHeight D ∨ x∈range (closedHandle D)} :=
  adjunctionHomeomorphUnionImage (attachingToLower D) (closedHandle D) (fun _=>rfl)
    (isClosedEmbedding_closedHandle D).injective (continuous_closedHandle D)
    (handle_interior_disjoint_lower D) (isClosed_Iic.preimage hf)

theorem handleAdjunctionHomeomorph_lower [T2Space X] (D : MorseChart n k hk c I f)
    (hf : Continuous f) (x : {x:X // f x≤c-handleHeight D}) :
    handleAdjunctionHomeomorph D hf
      (DifferentialGeometry.Topology.Handle.lower (attachingToLower D) x)=⟨x,Or.inl x.2⟩ :=
  adjunctionHomeomorphUnionImage_lower _ _ _ _ _ _ _ x

theorem handleAdjunctionHomeomorph_handle [T2Space X] (D : MorseChart n k hk c I f)
    (hf : Continuous f) (p : StandardHandle k (n-k)) :
    handleAdjunctionHomeomorph D hf
      (DifferentialGeometry.Topology.Handle.cell (attachingToLower D) p)=
      ⟨closedHandle D p,Or.inr ⟨p,rfl⟩⟩ :=
  adjunctionHomeomorphUnionImage_cell _ _ _ _ _ _ _ p

/-- Actual finite collections give entire closed handles, cores, attaching
regions, and disjoint handle images inside the specified real open band. -/
theorem exists_finite_handles_in_band [T2Space X] [IsManifold I ∞ X]
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (A : Set X) (hA : A.Finite)
    (hi : ∀p∈A,I.IsInteriorPoint p)
    (hnd : ∀p∈A,IsNondegenerateCriticalPointAt I f p)
    (a b : ℝ) (hband : ∀p∈A,a<f p ∧ f p<b) :
    ∃ (k : A→ℕ) (hk : ∀p,k p≤n)
      (D : (p:A)→MorseChart n (k p) (hk p) (f p.val) I f),
      (∀p,(D p).p=p.val ∧
        IsClosedEmbedding (closedHandle (D p)) ∧
        (∀q,a<f (closedHandle (D p) q) ∧ f (closedHandle (D p) q)<b)) ∧
      Pairwise (fun p q:A=>Disjoint (range (closedHandle (D p))) (range (closedHandle (D q)))) := by
  obtain ⟨k,hk,D,hD,hd⟩ :=
    ProperMorseHandleCharts.exists_finite_disjoint_handle_charts I hf A hA hi hnd
      (f ⁻¹' Ioo a b) (isOpen_Ioo.preimage hf.continuous) hband
  refine ⟨k,hk,D,?_,?_⟩
  · intro p
    exact ⟨(hD p).1,isClosedEmbedding_closedHandle (D p),
      fun q=>(hD p).2.2.2.1 (closedHandle_mem_target (D p) q)⟩
  · intro p q hpq
    exact (hd hpq).mono (range_subset_iff.mpr (closedHandle_mem_target (D p)))
      (range_subset_iff.mpr (closedHandle_mem_target (D q)))
end Poincare4D.ProperMorseHandleAttachment
