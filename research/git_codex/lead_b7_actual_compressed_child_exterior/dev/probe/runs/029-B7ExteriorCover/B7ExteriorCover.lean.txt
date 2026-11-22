import B7ExteriorShell

/-! The actual open exterior cover and the safe positive-depth radial interface. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7Exterior
open FiniteBranchingPlumbingTower (LevelTree rootVertex)
open PlacementContractR3 (Stage GeometricTower RootTorus rootMark physicalBoundary)
open SmoothStageLead SeamCompression B7BBranch Row4Design

variable {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
variable {h lam : ℝ}
local notation "R" => branchSet Q m (seamPort s)
local notation "oldInto" => B7A.into Q (seamPort s) m

variable (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε) (hp : 0 < lam) (hl : lam < 1) (hs : s.d = 0)
variable (D : Set ↥(Stage (B7A.tree Q (seamPort s)) m))
variable (hmeet : (D ∩ (physicalBoundary (B7A.tree Q (seamPort s)) m : Set ↥(Stage (B7A.tree Q (seamPort s)) m)) : Set ↥(Stage (B7A.tree Q (seamPort s)) m)) = range (rootMark (B7A.tree Q (seamPort s)) m))

include D in
/-- The full original child and its exact compressed image in the same host. -/
def oldChild : Set ↥(Stage Q (m + 1)) :=
  @Set.image ↥(Stage (B7A.tree Q (seamPort s)) m) ↥(Stage Q (m+1)) (fun x => oldInto x) D

include C hh hhε hp hl hs D in
def newChild : Set ↥(Stage Q (m + 1)) :=
  @Set.image ↥(Stage (B7A.tree Q (seamPort s)) m) ↥(Stage Q (m+1)) (fun x => canonical C hh hhε hp hl hs x) D

include D in
def oldExterior : Set (Stage Q (m + 1)) := R \ oldChild D

include C hh hhε hp hl hs D in
def exterior : Set (Stage Q (m + 1)) := R \ newChild C hh hhε hp hl hs D

include C hh hhε hp hl hs D in
def imageExterior : Set (Stage Q (m + 1)) :=
  range (canonical C hh hhε hp hl hs) \ newChild C hh hhε hp hl hs D

include C hh hhε hp hl hs D in
def cutExterior : Set (Stage Q (m + 1)) := exterior C hh hhε hp hl hs D \ zeroRing C lam

include hs in
/-- The original canonical child marking is the entire literal zero-depth seam. -/
theorem canonical_oldMark_range : range ((oldInto).comp (rootMark (B7A.tree Q (seamPort s)) m)) = range s.childMark := by
  let a := seamPort s
  let r : SeamIndex Q (m + 1) := ⟨0,Nat.zero_lt_succ m,B7A.vertex Q a 0 (rootVertex (B7A.tree Q (seamPort s)))⟩
  have hr : r = s := by
    obtain ⟨d,hd,w⟩ := s
    change d = 0 at hs
    subst d
    change (⟨0,_,B7A.vertex Q (Q.children 0 w) 0 (rootVertex _)⟩ : SeamIndex Q (m + 1)) = ⟨0,hd,w⟩
    rw [B7A.root_vertex, Equiv.symm_apply_apply]
  have he (u : RootTorus (B7A.tree Q (seamPort s))) : oldInto (rootMark (B7A.tree Q (seamPort s)) m u) = r.childMark u :=
    B7A.into_block Q a m 0 (Nat.zero_le m) (rootVertex (B7A.tree Q (seamPort s))) _
  exact (congrArg range (funext he)).trans (congrArg (fun r : SeamIndex Q (m+1) => range r.childMark) hr)

include hs hmeet in
theorem oldMark_subset_oldChild : range s.childMark ⊆ oldChild D := by
  rw [← canonical_oldMark_range hs]
  rintro _ ⟨p,rfl⟩
  have hx : rootMark (B7A.tree Q (seamPort s)) m p ∈ D ∩ physicalBoundary (B7A.tree Q (seamPort s)) m := hmeet.symm ▸ mem_range_self p
  exact ⟨rootMark (B7A.tree Q (seamPort s)) m p,hx.1,rfl⟩

include hhε hs hmeet in
/-- The original rim at positive depth is genuine host physical boundary,
so the old reembedding can meet it only if it is on the original root mark. -/
theorem old_rim_avoids_child {q : ℂ × ℂ} (hq : q ∈ strip s.delta h)
    (ht : 0 < q.1.im) (hn : ‖q.2‖ = s.delta) : C.Γ q ∉ oldChild D := by
  rintro ⟨x,hxD,hx⟩
  have hqm := strip_subset_seamModel C hhε hq
  have hb : C.Γ q ∈ physicalBoundary Q (m + 1) := (C.boundary q hqm).2 (Or.inr ⟨ht.le,hn⟩)
  have hx' : x ∈ physicalBoundary (B7A.tree Q (seamPort s)) m :=
    into_boundary_pullback Q (seamPort s) m (by
      rw [show oldInto x = C.Γ q from hx]
      exact hb)
  have hxmeet : x ∈ D ∩ physicalBoundary (B7A.tree Q (seamPort s)) m := ⟨hxD,hx'⟩
  rw [hmeet] at hxmeet
  obtain ⟨p,he⟩ := hxmeet
  have hroot : C.Γ q ∈ range ((oldInto).comp (rootMark (B7A.tree Q (seamPort s)) m)) :=
    ⟨p,(congrArg oldInto he).trans hx⟩
  rw [canonical_oldMark_range hs] at hroot
  exact ht.ne' (C.off_seams q hqm (mem_iUnion.mpr ⟨s,hroot⟩)).1

theorem pasted_gamma {q : ℂ × ℂ} (hq : q ∈ strip s.delta h) :
    (pasted C hh hhε hp hl hs ⟨C.Γ q,closedStripImage_subset_branch C hs hhε ⟨q,hq,rfl⟩⟩).val =
      C.Γ (compressCoord h lam q) :=
  (pasted_on_strip C hh hhε hp hl hs _ ⟨q,hq,rfl⟩).trans (compressionMap_apply C hh hhε hp hl hq)

theorem canonical_eq_of_into_gamma {q : ℂ × ℂ} (hq : q ∈ strip s.delta h)
    {x : Stage (B7A.tree Q (seamPort s)) m} (hx : oldInto x = C.Γ q) :
    canonical C hh hhε hp hl hs x = C.Γ (compressCoord h lam q) := by
  let r : R := ⟨oldInto x, (B7A.into_range Q (seamPort s) m) ▸ mem_range_self x⟩
  change (pasted C hh hhε hp hl hs r).val = _
  exact (congrArg (fun z => (pasted C hh hhε hp hl hs z).val) (Subtype.ext hx)).trans
    (pasted_gamma C hh hhε hp hl hs hq)

/-- At each collar point, membership in the new child is transported by the
actual compression embedding and the same old canonical inclusion. -/
theorem compress_mem_newChild_iff {q : ℂ × ℂ} (hq : q ∈ strip s.delta h) :
    C.Γ (compressCoord h lam q) ∈ newChild C hh hhε hp hl hs D ↔ C.Γ q ∈ oldChild D := by
  obtain ⟨y,hy⟩ : C.Γ q ∈ range oldInto := by
    rw [B7A.into_range]
    exact closedStripImage_subset_branch C hs hhε ⟨q,hq,rfl⟩
  have hcan := canonical_eq_of_into_gamma C hh hhε hp hl hs hq hy
  constructor
  · rintro ⟨x,hxD,hx⟩
    have he : x = y := (isEmbedding_canonical C hh hhε hp hl hs).injective (hx.trans hcan.symm)
    exact ⟨x,hxD,(congrArg oldInto he).trans hy⟩
  · rintro ⟨x,hxD,hx⟩
    exact ⟨x,hxD,canonical_eq_of_into_gamma C hh hhε hp hl hs hq hx⟩

private def unscaleCoord (h lam : ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  (q.1,(scale h lam q.1.im)⁻¹ • q.2)

include hh hp hl in
private theorem unscale_norm {q : ℂ × ℂ} (hq : q ∈ strip s.delta h) :
    ‖(unscaleCoord h lam q).2‖ = ‖q.2‖ / scale h lam q.1.im := by
  have hr := (scale_bounds hh hp hl hq.1 hq.2.1).1
  change ‖(scale h lam q.1.im)⁻¹ • q.2‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), div_eq_inv_mul]

include hh hp hl in
private theorem compress_unscale {q : ℂ × ℂ} (hq : q ∈ strip s.delta h) :
    compressCoord h lam (unscaleCoord h lam q) = q := by
  have hr := (scale_bounds hh hp hl hq.1 hq.2.1).1
  refine Prod.ext ?_ ?_
  · rfl
  change scale h lam q.1.im • ((scale h lam q.1.im)⁻¹ • q.2) = q.2
  rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]

include hmeet in
/-- Positive depth on the compressed radial interface stays outside the child. -/
theorem compressed_interface_avoids_child {q : ℂ × ℂ} (hq : q ∈ strip s.delta h)
    (ht : 0 < q.1.im) (hn : ‖q.2‖ = scale h lam q.1.im * s.delta) :
    C.Γ q ∉ newChild C hh hhε hp hl hs D := by
  let p := unscaleCoord h lam q
  have hr := (scale_bounds hh hp hl hq.1 hq.2.1).1
  have hpn : ‖p.2‖ = s.delta := by
    rw [unscale_norm hh hp hl hq, hn, mul_comm, mul_div_cancel_right₀ _ hr.ne']
  have hps : p ∈ strip s.delta h := ⟨hq.1,hq.2.1,hpn.le⟩
  intro hx
  have hc := compress_unscale hh hp hl hq
  exact old_rim_avoids_child C hhε hs D hmeet hps ht hpn
    ((compress_mem_newChild_iff C hh hhε hp hl hs D hps).1 (hc.symm ▸ hx))

include hmeet in
/-- Every compressed zero-depth point within the full normal bound is in the selected child. -/
theorem compressed_zero_mem_child {q : ℂ × ℂ} (hq : q ∈ strip s.delta h)
    (ht : q.1.im = 0) (hn : ‖q.2‖ ≤ lam * s.delta) :
    C.Γ q ∈ newChild C hh hhε hp hl hs D := by
  let p := unscaleCoord h lam q
  have hpn : ‖p.2‖ ≤ s.delta := by
    rw [unscale_norm hh hp hl hq, ht, scale_at_zero, div_le_iff₀ hp, mul_comm]
    exact hn
  have hps : p ∈ strip s.delta h := ⟨hq.1,hq.2.1,hpn⟩
  have hpm := strip_subset_seamModel C hhε hps
  obtain ⟨a,_,_,ha⟩ := C.seam p hpm ht hpn
  have hc := compress_unscale hh hp hl hq
  rw [← hc]
  exact (compress_mem_newChild_iff C hh hhε hp hl hs D hps).2
    (oldMark_subset_oldChild hs D hmeet ⟨a,ha.symm⟩)

/-- The compressed exterior of the old range is a literal inclusion in the new exterior. -/
theorem imageExterior_subset : imageExterior C hh hhε hp hl hs D ⊆ exterior C hh hhε hp hl hs D := by
  rintro x ⟨hx,hn⟩
  refine ⟨?_,hn⟩
  rw [range_canonical C hh hhε hp hl hs] at hx
  exact hx.elim
    (fun he => closedStripImage_subset_branch C hs hhε (image_mono (compressed_subset_strip C hh hp hl) he))
    (fun he => he.1)

theorem shell_subset_exterior : shell C h lam ⊆ exterior C hh hhε hp hl hs D := by
  rw [← branch_diff_range C hh hhε hp hl hs]
  exact fun _ hx => ⟨hx.1,fun ⟨x,_,he⟩ => hx.2 ⟨x,he⟩⟩

theorem exterior_eq_union : exterior C hh hhε hp hl hs D =
    imageExterior C hh hhε hp hl hs D ∪ shell C h lam := by
  apply Subset.antisymm
  · intro y hy
    by_cases hz : y ∈ range (canonical C hh hhε hp hl hs)
    · exact Or.inl ⟨hz,hy.2⟩
    · exact Or.inr ((branch_diff_range C hh hhε hp hl hs) ▸ (show y ∈ R \ _ from ⟨hy.1,hz⟩))
  · exact union_subset (imageExterior_subset C hh hhε hp hl hs D) (shell_subset_exterior C hh hhε hp hl hs D)

include hmeet in
theorem imageExterior_subset_cut : imageExterior C hh hhε hp hl hs D ⊆ cutExterior C hh hhε hp hl hs D := by
  intro y hy
  refine ⟨imageExterior_subset C hh hhε hp hl hs D hy, ?_⟩
  rintro ⟨q,hq,rfl⟩
  have hqs : q ∈ strip s.delta h := zeroRingCoords_subset_strip hh hq
  have hn := (gamma_mem_canonical_range_iff C hh hhε hp hl hs hqs).1 hy.1
  rw [hq.1,scale_at_zero] at hn
  exact hy.2 (compressed_zero_mem_child C hh hhε hp hl hs D hmeet hqs hq.1 hn)

theorem cutExterior_inter_shell : cutExterior C hh hhε hp hl hs D ∩ shell C h lam = positiveShell C h lam := by
  rw [← shell_diff_zeroRing C hh hhε]
  ext y
  exact ⟨fun hy => ⟨hy.2,hy.1.2⟩,
    fun hy => ⟨⟨shell_subset_exterior C hh hhε hp hl hs D hy.1,hy.2⟩,hy.1⟩⟩

include hmeet in
theorem exterior_open_cover :
    let A := exterior C hh hhε hp hl hs D
    let U0 : Set A := Subtype.val ⁻¹' cutExterior C hh hhε hp hl hs D
    let U1 : Set A := Subtype.val ⁻¹' shell C h lam
    IsOpen U0 ∧ IsOpen U1 ∧ U0 ∪ U1 = univ := by
  dsimp only
  let A := exterior C hh hhε hp hl hs D
  have h0 : (Subtype.val ⁻¹' cutExterior C hh hhε hp hl hs D : Set A) =
      Subtype.val ⁻¹' (zeroRing C lam)ᶜ := by
    ext x
    exact ⟨fun h => h.2, fun h => ⟨x.property,h⟩⟩
  have h1 : (Subtype.val ⁻¹' shell C h lam : Set A) =
      Subtype.val ⁻¹' (range (canonical C hh hhε hp hl hs))ᶜ := by
    rw [← branch_diff_range C hh hhε hp hl hs]
    ext x
    exact ⟨fun h => h.2, fun h => ⟨x.property.1,h⟩⟩
  refine ⟨by rw [h0]; exact (isCompact_zeroRing C hh hhε).isClosed.isOpen_compl.preimage continuous_subtype_val,
    by rw [h1]; exact (isCompact_range (canonical C hh hhε hp hl hs).continuous).isClosed.isOpen_compl.preimage continuous_subtype_val,
    eq_univ_of_forall ?_⟩
  intro x
  have hx := (congrArg (fun S : Set (Stage Q (m + 1)) => x.val ∈ S)
    (exterior_eq_union C hh hhε hp hl hs D)).mp x.property
  exact hx.elim (fun h => Or.inl (imageExterior_subset_cut C hh hhε hp hl hs D hmeet h)) Or.inr

end Poincare4D.B7Exterior
