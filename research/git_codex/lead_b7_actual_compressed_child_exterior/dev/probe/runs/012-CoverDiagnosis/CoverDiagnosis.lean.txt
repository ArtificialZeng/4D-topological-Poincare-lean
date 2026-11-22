import B7ExteriorShell

/-! The actual open exterior cover and the safe positive-depth radial interface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 4096

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7Exterior
open FiniteBranchingPlumbingTower (LevelTree rootVertex)
open PlacementContractR3 (Stage GeometricTower RootTorus rootMark physicalBoundary)
open SmoothStageLead SeamCompression B7BBranch Row4Design
open Thm51Rows34 (castTorus)

variable {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
variable {h lam : ℝ}
local notation "T" => B7A.tree Q (seamPort s)
local notation "R" => branchSet Q m (seamPort s)
local notation "oldInto" => B7A.into Q (seamPort s) m

variable (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε) (hp : 0 < lam) (hl : lam < 1) (hs : s.d = 0)
variable {G : GeometricTower T m} {n : ℕ} (J : Reembedding G n)

include J in
/-- The full original child and its exact compressed image in the same host. -/
def oldChild : Set (Stage Q (m + 1)) := range (fun x : Stage J.tree n => oldInto (J.into.into x))

include C hh hhε hp hl hs J in
def newChild : Set (Stage Q (m + 1)) := range (fun x : Stage J.tree n => canonical C hh hhε hp hl hs (J.into.into x))

include J in
def oldExterior : Set (Stage Q (m + 1)) := R \ oldChild J

include C hh hhε hp hl hs J in
def exterior : Set (Stage Q (m + 1)) := R \ newChild C hh hhε hp hl hs J

include C hh hhε hp hl hs J in
def imageExterior : Set (Stage Q (m + 1)) :=
  range (canonical C hh hhε hp hl hs) \ newChild C hh hhε hp hl hs J

include C hh hhε hp hl hs J in
def cutExterior : Set (Stage Q (m + 1)) := exterior C hh hhε hp hl hs J \ zeroRing C lam

include hs in
/-- The original canonical child marking is the entire literal zero-depth seam. -/
theorem canonical_oldMark_range : range ((oldInto).comp (rootMark T m)) = range s.childMark := by
  let a := seamPort s
  let r : SeamIndex Q (m + 1) := ⟨0,Nat.zero_lt_succ m,B7A.vertex Q a 0 (rootVertex T)⟩
  have hr : r = s := by
    obtain ⟨d,hd,w⟩ := s
    change d = 0 at hs
    subst d
    change (⟨0,_,B7A.vertex Q (Q.children 0 w) 0 (rootVertex _)⟩ : SeamIndex Q (m + 1)) = ⟨0,hd,w⟩
    rw [B7A.root_vertex, Equiv.symm_apply_apply]
  have he (u : RootTorus T) : oldInto (rootMark T m u) = r.childMark u :=
    B7A.into_block Q a m 0 (Nat.zero_le m) (rootVertex T) _
  exact (congrArg range (funext he)).trans (congrArg (fun r : SeamIndex Q (m+1) => range r.childMark) hr)

include hs in
theorem oldMark_subset_oldChild : range s.childMark ⊆ oldChild J := by
  rw [← canonical_oldMark_range hs]
  rintro _ ⟨p,rfl⟩
  let e := J.into.rootKinks_eq
  refine ⟨rootMark J.tree n (castTorus e.symm p), ?_⟩
  exact congrArg oldInto ((J.into.root_eq (castTorus e.symm p)).trans
    (congrArg (rootMark T m) (Row4Design.castTorus_symm e p)))

include hhε hs in
/-- The original rim at positive depth is genuine host physical boundary,
so the old reembedding can meet it only if it is on the original root mark. -/
theorem old_rim_avoids_child {q : ℂ × ℂ} (hq : q ∈ strip s.delta h)
    (ht : 0 < q.1.im) (hn : ‖q.2‖ = s.delta) : C.Γ q ∉ oldChild J := by
  rintro ⟨x,hx⟩
  have hqm := strip_subset_seamModel C hhε hq
  have hb : C.Γ q ∈ physicalBoundary Q (m + 1) := (C.boundary q hqm).2 (Or.inr ⟨ht.le,hn⟩)
  have hx' : J.into.into x ∈ physicalBoundary T m :=
    into_boundary_pullback Q (seamPort s) m (hx.symm ▸ hb)
  have hmeet : J.into.into x ∈ range J.into.into ∩ physicalBoundary T m := ⟨mem_range_self _,hx'⟩
  rw [J.into.boundary_meet] at hmeet
  obtain ⟨p,he⟩ := hmeet
  have hroot : C.Γ q ∈ range ((oldInto).comp (rootMark T m)) :=
    ⟨p,(congrArg oldInto he).trans hx⟩
  rw [canonical_oldMark_range hs] at hroot
  exact ht.ne' (C.off_seams q hqm (mem_iUnion.mpr ⟨s,hroot⟩)).1

theorem pasted_gamma {q : ℂ × ℂ} (hq : q ∈ strip s.delta h) :
    (pasted C hh hhε hp hl hs ⟨C.Γ q,closedStripImage_subset_branch C hs hhε ⟨q,hq,rfl⟩⟩).val =
      C.Γ (compressCoord h lam q) :=
  (pasted_on_strip C hh hhε hp hl hs _ ⟨q,hq,rfl⟩).trans (compressionMap_apply C hh hhε hp hl hq)

theorem canonical_eq_of_into_gamma {q : ℂ × ℂ} (hq : q ∈ strip s.delta h)
    {x : Stage T m} (hx : oldInto x = C.Γ q) :
    canonical C hh hhε hp hl hs x = C.Γ (compressCoord h lam q) := by
  let r : R := ⟨oldInto x, (B7A.into_range Q (seamPort s) m) ▸ mem_range_self x⟩
  change (pasted C hh hhε hp hl hs r).val = _
  exact (congrArg (fun z => (pasted C hh hhε hp hl hs z).val) (Subtype.ext hx)).trans
    (pasted_gamma C hh hhε hp hl hs hq)

/-- At each collar point, membership in the new child is transported by the
actual compression embedding and the same old canonical inclusion. -/
theorem compress_mem_newChild_iff {q : ℂ × ℂ} (hq : q ∈ strip s.delta h) :
    C.Γ (compressCoord h lam q) ∈ newChild C hh hhε hp hl hs J ↔ C.Γ q ∈ oldChild J := by
  obtain ⟨y,hy⟩ : C.Γ q ∈ range oldInto := by
    rw [B7A.into_range]
    exact closedStripImage_subset_branch C hs hhε ⟨q,hq,rfl⟩
  have hcan := canonical_eq_of_into_gamma C hh hhε hp hl hs hq hy
  constructor
  · rintro ⟨x,hx⟩
    have he : J.into.into x = y := (isEmbedding_canonical C hh hhε hp hl hs).injective (hx.trans hcan.symm)
    exact ⟨x,(congrArg oldInto he).trans hy⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,canonical_eq_of_into_gamma C hh hhε hp hl hs hq hx⟩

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

/-- Positive depth on the compressed radial interface stays outside the child. -/
theorem compressed_interface_avoids_child {q : ℂ × ℂ} (hq : q ∈ strip s.delta h)
    (ht : 0 < q.1.im) (hn : ‖q.2‖ = scale h lam q.1.im * s.delta) :
    C.Γ q ∉ newChild C hh hhε hp hl hs J := by
  let p := unscaleCoord h lam q
  have hr := (scale_bounds hh hp hl hq.1 hq.2.1).1
  have hpn : ‖p.2‖ = s.delta := by
    rw [unscale_norm hh hp hl hq, hn, mul_comm, mul_div_cancel_right₀ _ hr.ne']
  have hps : p ∈ strip s.delta h := ⟨hq.1,hq.2.1,hpn.le⟩
  intro hx
  have hc := compress_unscale hh hp hl hq
  exact old_rim_avoids_child C hhε hs J hps ht hpn
    ((compress_mem_newChild_iff C hh hhε hp hl hs J hps).1 (hc.symm ▸ hx))

/-- Every compressed zero-depth point within the full normal bound is in the selected child. -/
theorem compressed_zero_mem_child {q : ℂ × ℂ} (hq : q ∈ strip s.delta h)
    (ht : q.1.im = 0) (hn : ‖q.2‖ ≤ lam * s.delta) :
    C.Γ q ∈ newChild C hh hhε hp hl hs J := by
  let p := unscaleCoord h lam q
  have hpn : ‖p.2‖ ≤ s.delta := by
    rw [unscale_norm hh hp hl hq, ht, scale_at_zero, div_le_iff₀ hp, mul_comm]
    exact hn
  have hps : p ∈ strip s.delta h := ⟨hq.1,hq.2.1,hpn⟩
  have hpm := strip_subset_seamModel C hhε hps
  obtain ⟨a,_,_,ha⟩ := C.seam p hpm ht hpn
  have hc := compress_unscale hh hp hl hq
  rw [← hc]
  exact (compress_mem_newChild_iff C hh hhε hp hl hs J hps).2
    (oldMark_subset_oldChild hs J ⟨a,ha.symm⟩)

/-- The compressed exterior of the old range is a literal inclusion in the new exterior. -/
theorem imageExterior_subset : imageExterior C hh hhε hp hl hs J ⊆ exterior C hh hhε hp hl hs J := by
  rintro x ⟨hx,hn⟩
  refine ⟨?_,hn⟩
  rw [range_canonical C hh hhε hp hl hs] at hx
  exact hx.elim
    (fun he => closedStripImage_subset_branch C hs hhε (image_mono (compressed_subset_strip C hh hp hl) he))
    (fun he => he.1)

theorem shell_subset_exterior : shell C h lam ⊆ exterior C hh hhε hp hl hs J := by
  rw [← branch_diff_range C hh hhε hp hl hs]
  exact fun _ hx => ⟨hx.1,fun ⟨x,he⟩ => hx.2 ⟨J.into.into x,he⟩⟩

theorem exterior_eq_union : exterior C hh hhε hp hl hs J =
    imageExterior C hh hhε hp hl hs J ∪ shell C h lam := by
  apply Subset.antisymm
  · intro y hy
    by_cases hz : y ∈ range (canonical C hh hhε hp hl hs)
    · exact Or.inl ⟨hz,hy.2⟩
    · exact Or.inr ((branch_diff_range C hh hhε hp hl hs) ▸ (show y ∈ R \ _ from ⟨hy.1,hz⟩))
  · exact union_subset (imageExterior_subset C hh hhε hp hl hs J) (shell_subset_exterior C hh hhε hp hl hs J)

theorem imageExterior_subset_cut : imageExterior C hh hhε hp hl hs J ⊆ cutExterior C hh hhε hp hl hs J := by
  intro y hy
  refine ⟨imageExterior_subset C hh hhε hp hl hs J hy, ?_⟩
  rintro ⟨q,hq,rfl⟩
  have hqs : q ∈ strip s.delta h := zeroRingCoords_subset_strip hh hq
  have hn := (gamma_mem_canonical_range_iff C hh hhε hp hl hs hqs).1 hy.1
  rw [hq.1,scale_at_zero] at hn
  exact hy.2 (compressed_zero_mem_child C hh hhε hp hl hs J hqs hq.1 hn)

theorem cutExterior_inter_shell : cutExterior C hh hhε hp hl hs J ∩ shell C h lam = positiveShell C h lam := by
  rw [← shell_diff_zeroRing C hh hhε]
  ext y
  exact ⟨fun hy => ⟨hy.2,hy.1.2⟩,
    fun hy => ⟨⟨shell_subset_exterior C hh hhε hp hl hs J hy.1,hy.2⟩,hy.1⟩⟩

theorem exterior_open_cover :
    let A := exterior C hh hhε hp hl hs J
    let U0 : Set A := Subtype.val ⁻¹' cutExterior C hh hhε hp hl hs J
    let U1 : Set A := Subtype.val ⁻¹' shell C h lam
    IsOpen U0 ∧ IsOpen U1 ∧ U0 ∪ U1 = univ := by
  dsimp only
  let A := exterior C hh hhε hp hl hs J
  have h0 : (Subtype.val ⁻¹' cutExterior C hh hhε hp hl hs J : Set A) =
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
  have hx := x.property
  rw [exterior_eq_union C hh hhε hp hl hs J] at hx
  exact hx.elim (fun h => Or.inl (imageExterior_subset_cut C hh hhε hp hl hs J h)) Or.inr

end Poincare4D.B7Exterior
