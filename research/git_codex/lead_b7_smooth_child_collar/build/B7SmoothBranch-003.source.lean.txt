import B7SmoothProfile
import B7BBranchBoundary
import B7ProtectedSpines

/-! Smooth-profile sibling of the original actual B7 whole-branch embedding. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7SmoothChild

open FiniteBranchingPlumbingTower (LevelTree rootVertex)
open PlacementContractR3 (Stage RootTorus rootMark physicalBoundary GeometricTower lowerSpine)
open GlobalSelfPlumbing (normalRadius)
open SmoothStageLead SeamCompression Row4Design B7BBranch

-- These generic geometry lemmas are private in the legacy pinned module.
-- The names resolve to its actual kernel declarations, using its source-bound receipt.
open Lean in
local macro "seamGeometry%" n:ident : term =>
  pure (mkIdent (mkPrivateNameCore `B7BSeamCollarCompression
    (`Poincare4D.SmoothStageLead.SeamCompression ++ n.getId)))

variable {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
variable {h lam : ℝ}

local notation "T" => B7A.tree Q (seamPort s)
local notation "R" => branchSet Q m (seamPort s)
local notation "F" => B7A.into Q (seamPort s) m

/-- The literal normal radius bound in the compressed closed strip. -/
def imageStrip (δ h lam : ℝ) : Set (ℂ × ℂ) :=
  {q | 0 ≤ q.1.im ∧ q.1.im ≤ h ∧ ‖q.2‖ ≤ ρ h lam q.1.im * δ}

theorem normal_mem_imageStrip (hp : 0 < lam) (hl : lam < 1) {δ : ℝ} {q : ℂ × ℂ}
    (hq : q ∈ strip δ h) : normal h lam q ∈ imageStrip δ h lam := by
  refine ⟨hq.1, hq.2.1, ?_⟩
  change ‖ρ h lam q.1.im • q.2‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (profile_pos hp hl _)]
  exact mul_le_mul_of_nonneg_left hq.2.2 (profile_pos hp hl _).le

theorem imageStrip_subset (hδ : 0 ≤ s.delta) (hp : 0 < lam) (hl : lam < 1) :
    imageStrip s.delta h lam ⊆ strip s.delta h := by
  intro q hq
  refine ⟨hq.1, hq.2.1, hq.2.2.trans ?_⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (profile_bounds hp hl q.1.im).2.2 hδ

theorem reciprocal_mem_strip (hp : 0 < lam) (hl : lam < 1) {δ : ℝ} {q : ℂ × ℂ}
    (hq : q ∈ imageStrip δ h lam) : reciprocal h lam q ∈ strip δ h := by
  refine ⟨hq.1, hq.2.1, ?_⟩
  have hr := profile_pos (h := h) hp hl q.1.im
  change ‖(ρ h lam q.1.im)⁻¹ • q.2‖ ≤ δ
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  calc
    _ ≤ (ρ h lam q.1.im)⁻¹ * (ρ h lam q.1.im * δ) :=
      mul_le_mul_of_nonneg_left hq.2.2 (inv_nonneg.mpr hr.le)
    _ = δ := by rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

variable (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
variable (hp : 0 < lam) (hl : lam < 1)

include C hp hl in
private theorem normal_mem_strip {q : ℂ × ℂ} (hq : q ∈ strip s.delta h) :
    normal h lam q ∈ strip s.delta h :=
  imageStrip_subset (lt_trans C.ε_pos C.ε_lt).le hp hl (normal_mem_imageStrip hp hl hq)

private def stripValue : Stage Q (m + 1) → Stage Q (m + 1) :=
  (seamGeometry% descend) C (strip s.delta h) (ρ h lam)

include hhε hp hl in
private theorem stripValue_apply {q : ℂ × ℂ} (hq : q ∈ strip s.delta h) :
    stripValue (lam := lam) C (h := h) (C.Γ q) = C.Γ (normal h lam q) :=
  (seamGeometry% descend_apply) C (strip_subset_seamModel C hhε)
    (fun _ hq => strip_subset_seamModel C hhε (normal_mem_strip C hp hl hq)) hq

include hhε hp hl in
private theorem continuousOn_stripValue :
    ContinuousOn (stripValue (lam := lam) C (h := h)) (closedStripImage C h) := by
  apply (seamGeometry% continuousOn_descend) C (strip_subset_seamModel C hhε)
    _ _ (normal_smooth h lam).continuous.continuousOn
  · intro p q hq hz ht
    simpa only [strip, mem_ofPred_eq, hz, ht] using hq
  · exact fun _ hq => strip_subset_seamModel C hhε (normal_mem_strip C hp hl hq)

/-- The actual ambient branch map before composing with the original parametrization. -/
def paste (x : Stage Q (m + 1)) : Stage Q (m + 1) := by
  classical
  exact if x ∈ closedStripImage C h then stripValue (lam := lam) C (h := h) x else x

include hhε hp hl in
theorem paste_strip {q : ℂ × ℂ} (hq : q ∈ strip s.delta h) :
    paste (lam := lam) C (h := h) (C.Γ q) = C.Γ (normal h lam q) := by
  unfold paste
  rw [ite_eq_left (show C.Γ q ∈ closedStripImage C h from ⟨q, hq, rfl⟩)]
  exact stripValue_apply C hhε hp hl hq

theorem paste_off_strip {x : Stage Q (m + 1)} (hx : x ∉ closedStripImage C h) :
    paste (lam := lam) C (h := h) x = x := by
  unfold paste
  rw [ite_eq_right hx]

include hh hhε hp hl in
theorem paste_outside {x : Stage Q (m + 1)} (hx : x ∉ collarBelow C h) :
    paste (lam := lam) C (h := h) x = x := by
  by_cases hk : x ∈ closedStripImage C h
  · have ho := (show x ∈ closedStripImage C h ∩ (collarBelow C h)ᶜ from ⟨hk, hx⟩)
    rw [strip_overlap_cutoff C hh hhε] at ho
    obtain ⟨q, ⟨ht, hn⟩, rfl⟩ := ho
    rw [paste_strip C hhε hp hl (show q ∈ strip s.delta h from ⟨ht ▸ hh.le, ht.le, hn⟩)]
    congr 1
    exact Prod.ext rfl (by simp only [normal, radial, profile_high hh ht.ge, one_smul])
  · exact paste_off_strip C hk

include hhε hp hl in
theorem paste_normal_zero {q : ℂ × ℂ} (hq : q ∈ strip s.delta h) (hz : q.2 = 0) :
    paste (lam := lam) C (h := h) (C.Γ q) = C.Γ q := by
  rw [paste_strip C hhε hp hl hq]
  congr 1
  exact Prod.ext rfl (by simp [normal, radial, hz])

include hh hhε hp hl in
theorem continuousOn_paste_branch (hs : s.d = 0) :
    ContinuousOn (paste (lam := lam) C (h := h)) R := by
  have hk : ContinuousOn (paste (lam := lam) C (h := h)) (closedStripImage C h) :=
    (continuousOn_stripValue C hhε hp hl).congr (fun x hx => by unfold paste; rw [ite_eq_left hx])
  have hv : ContinuousOn (paste (lam := lam) C (h := h)) (collarBelow C h)ᶜ :=
    continuous_id.continuousOn.congr (fun _ hx => paste_outside C hh hhε hp hl hx)
  exact (hk.union_of_isClosed hv (isCompact_closedStripImage C hhε).isClosed
    (isOpen_collarBelow C h).isClosed_compl).mono (branch_subset_closed_cover C hs hhε)

include hhε hp hl in
theorem paste_mem_below_iff (x : Stage Q (m + 1)) :
    paste (lam := lam) C (h := h) x ∈ collarBelow C h ↔ x ∈ collarBelow C h := by
  by_cases hk : x ∈ closedStripImage C h
  · obtain ⟨q, hq, rfl⟩ := hk
    rw [paste_strip C hhε hp hl hq,
      (gamma_mem_collarBelow_iff C h (strip_subset_seamModel C hhε (normal_mem_strip C hp hl hq))),
      (gamma_mem_collarBelow_iff C h (strip_subset_seamModel C hhε hq))]
    rfl
  · rw [paste_off_strip C hk]

include C hh hhε hp hl in
theorem injOn_paste_branch (hs : s.d = 0) : InjOn (paste (lam := lam) C (h := h)) R := by
  intro x hx y hy he
  have hb : x ∈ collarBelow C h ↔ y ∈ collarBelow C h := by
    rw [← paste_mem_below_iff C hhε hp hl x, ← paste_mem_below_iff C hhε hp hl y, he]
  by_cases hv : x ∈ collarBelow C h
  · have hk (z : Stage Q (m + 1)) (hz : z ∈ R) (hb' : z ∈ collarBelow C h) :
        z ∈ closedStripImage C h :=
      (branch_subset_closed_cover C hs hhε hz).resolve_right (fun hn => hn hb')
    obtain ⟨q, hq, rfl⟩ := hk x hx hv
    obtain ⟨r, hr, rfl⟩ := hk y hy (hb.mp hv)
    rw [paste_strip C hhε hp hl hq, paste_strip C hhε hp hl hr] at he
    obtain ⟨hn, ht, n, hphase⟩ := C.inj _
      (strip_subset_seamModel C hhε (normal_mem_strip C hp hl hq)) _
      (strip_subset_seamModel C hhε (normal_mem_strip C hp hl hr)) he
    change r.1.im = q.1.im at ht
    change ρ h lam r.1.im • r.2 = ρ h lam q.1.im • q.2 at hn
    rw [ht] at hn
    have hn' := congrArg (fun z : ℂ => (ρ h lam q.1.im)⁻¹ • z) hn
    simp only [smul_smul, inv_mul_cancel₀ (profile_pos hp hl q.1.im).ne', one_smul] at hn'
    exact ((seamGeometry% gamma_eq_of_coordinates) C
      (strip_subset_seamModel C hhε hq) hn' ht hphase).symm
  · simpa only [paste_outside C hh hhε hp hl hv, paste_outside C hh hhε hp hl (mt hb.mpr hv)] using he

/-- The whole embedding in the original source and host stages. -/
def canonical (hs : s.d = 0) : C(Stage T m, Stage Q (m + 1)) :=
  ⟨paste (lam := lam) C (h := h) ∘ F,
    (continuousOn_paste_branch C hh hhε hp hl hs).comp_continuous (B7A.into Q (seamPort s) m).continuous
      (by intro x; rw [← B7A.into_range]; exact mem_range_self x)⟩

theorem isEmbedding_canonical (hs : s.d = 0) :
    IsEmbedding (canonical C hh hhε hp hl hs) := by
  apply ((canonical C hh hhε hp hl hs).continuous.isClosedEmbedding ?_).isEmbedding
  intro x y he
  apply (B7A.into_embedding Q (seamPort s) m).injective
  apply injOn_paste_branch C hh hhε hp hl hs _ _ he <;>
    rw [← B7A.into_range] <;> exact mem_range_self _

theorem range_canonical (hs : s.d = 0) :
    range (canonical C hh hhε hp hl hs) =
      (C.Γ '' imageStrip s.delta h lam) ∪ (R \ closedStripImage C h) := by
  have he : range (canonical C hh hhε hp hl hs) =
      paste (lam := lam) C (h := h) '' R := by
    rw [← B7A.into_range, ← range_comp]
    rfl
  rw [he]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases hk : x ∈ closedStripImage C h
    · obtain ⟨q, hq, rfl⟩ := hk
      rw [paste_strip C hhε hp hl hq]
      exact Or.inl ⟨normal h lam q, normal_mem_imageStrip hp hl hq, rfl⟩
    · rw [paste_off_strip C hk]
      exact Or.inr ⟨hx, hk⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨hy, hk⟩)
    · have hr := reciprocal_mem_strip hp hl hq
      refine ⟨C.Γ (reciprocal h lam q), closedStripImage_subset_branch C hs hhε ⟨_, hr, rfl⟩, ?_⟩
      rw [paste_strip C hhε hp hl hr, (reciprocal_inverse hp hl).2 q]
    · exact ⟨y, hy, paste_off_strip C hk⟩

theorem canonical_off_strip (hs : s.d = 0) (x : Stage T m)
    (hx : F x ∉ closedStripImage C h) :
    canonical C hh hhε hp hl hs x = F x :=
  paste_off_strip C hx

theorem canonical_outside (hs : s.d = 0) (x : Stage T m)
    (hx : F x ∉ collarBelow C h) :
    canonical C hh hhε hp hl hs x = F x :=
  paste_outside C hh hhε hp hl hx

include hh hhε hp hl in
/-- The formula also holds above the cutoff, where the smooth scale is one. -/
theorem paste_positive_model {q : ℂ × ℂ} (hq : q ∈ seamModel s.delta C.ε)
    (h₀ : 0 < q.1.im) (hn : ‖q.2‖ ≤ s.delta) :
    paste (lam := lam) C (h := h) (C.Γ q) = C.Γ (normal h lam q) := by
  by_cases ht : q.1.im ≤ h
  · exact paste_strip C hhε hp hl ⟨h₀.le, ht, hn⟩
  · have he : normal h lam q = q :=
      Prod.ext rfl (by simp only [normal, radial, profile_high hh (le_of_not_ge ht), one_smul])
    rw [he]
    exact paste_outside C hh hhε hp hl (mt (gamma_mem_collarBelow_iff C h hq).mp
      (not_lt_of_ge (le_of_not_ge ht)))

include hh hhε hp hl in
theorem paste_below_avoids_boundary (hs : s.d = 0) {x : Stage Q (m + 1)}
    (hx : x ∈ R) (hb : x ∈ collarBelow C h) :
    paste (lam := lam) C (h := h) x ∉ physicalBoundary Q (m + 1) := by
  have hi : x ∈ R ∩ collarBelow C h := ⟨hx, hb⟩
  rw [branch_inter_collarBelow C hs hhε] at hi
  obtain ⟨q, ⟨h₀, ht, hn⟩, rfl⟩ := hi
  have hq : q ∈ strip s.delta h := ⟨h₀, ht.le, hn⟩
  rw [paste_strip C hhε hp hl hq]
  have hnorm : ‖(normal h lam q).2‖ < s.delta := by
    rw [normal, radial, norm_smul, Real.norm_eq_abs, abs_of_pos (profile_pos hp hl _)]
    exact (mul_le_mul_of_nonneg_left hn (profile_pos hp hl _).le).trans_lt
      (mul_lt_of_lt_one_left (lt_trans C.ε_pos C.ε_lt) (profile_lt_one hh hl ht))
  intro hb'
  rcases (C.boundary _ (strip_subset_seamModel C hhε (normal_mem_strip C hp hl hq))).mp hb' with ha | ha
  · exact (not_le.mpr hnorm) ha.2
  · exact hnorm.ne ha.2

theorem canonical_boundary_pullback (hs : s.d = 0) {x : Stage T m}
    (hy : canonical C hh hhε hp hl hs x ∈ physicalBoundary Q (m + 1)) :
    x ∈ physicalBoundary T m := by
  by_cases hx : F x ∈ collarBelow C h
  · have hx' : F x ∈ R := by rw [← B7A.into_range]; exact mem_range_self _
    exact (paste_below_avoids_boundary C hh hhε hp hl hs hx' hx hy).elim
  · rw [canonical_outside C hh hhε hp hl hs x hx] at hy
    exact into_boundary_pullback Q (seamPort s) m hy

include hh hhε in
theorem paste_childMark (p : FiniteKinkPorts.OuterTorus s.count) :
    paste (lam := lam) C (h := h) (s.childMark p) = s.childMark (compressMark lam hp hl p) ∧
    ‖((compressMark lam hp hl p).2 : ℂ)‖ < normalRadius ∧
    s.childMark (compressMark lam hp hl p) ∉ physicalBoundary Q (m + 1) := by
  obtain ⟨q, ht, hn, he⟩ := (seamGeometry% mark_lift) C p
  have hq : q ∈ strip s.delta h := ⟨ht.ge, ht ▸ hh.le, hn⟩
  obtain ⟨ha, ha', hnorm, havoid⟩ := compressionMap_childMark C hh hhε hp hl p
  have harg : (⟨s.childMark p, ha⟩ : closedStripImage C h) = ⟨C.Γ q, q, hq, rfl⟩ :=
    Subtype.ext he.symm
  rw [harg, compressionMap_apply C hh hhε hp hl hq] at ha'
  refine ⟨?_, hnorm, havoid⟩
  rw [← he, paste_strip C hhε hp hl hq]
  simpa only [normal, radial, ht, profile_low hh (show 0 ≤ h / 3 by linarith),
    scale, mul_zero, zero_div, add_zero] using ha'

theorem canonical_rootMark (hs : s.d = 0) (p : RootTorus T) :
    canonical C hh hhε hp hl hs (rootMark T m p) = F (rootMark T m (compressMark lam hp hl p)) ∧
    canonical C hh hhε hp hl hs (rootMark T m p) ∉ physicalBoundary Q (m + 1) := by
  let r : SeamIndex Q (m + 1) := ⟨0, Nat.zero_lt_succ m, B7A.vertex Q (seamPort s) 0 (rootVertex T)⟩
  have hr : r = s := by
    obtain ⟨d, hd, w⟩ := s
    change d = 0 at hs
    subst d
    change (⟨0, _, B7A.vertex Q (Q.children 0 w) 0 (rootVertex _)⟩ : SeamIndex Q (m + 1)) = ⟨0, hd, w⟩
    rw [B7A.root_vertex, Equiv.symm_apply_apply]
  have hm (r' : SeamIndex Q (m + 1)) (hr' : r' = s) (p' : FiniteKinkPorts.OuterTorus r'.count) :
      paste (lam := lam) C (h := h) (r'.childMark p') = r'.childMark (compressMark lam hp hl p') ∧
        r'.childMark (compressMark lam hp hl p') ∉ physicalBoundary Q (m + 1) := by
    subst r'
    have he := paste_childMark C hh hhε hp hl p'
    exact ⟨he.1, he.2.2⟩
  have he (u : RootTorus T) : F (rootMark T m u) = r.childMark u :=
    B7A.into_block Q (seamPort s) m 0 (Nat.zero_le m) (rootVertex T) _
  change paste C (h := h) (lam := lam) (F (rootMark T m p)) = F (rootMark T m (compressMark lam hp hl p)) ∧
    paste C (h := h) (lam := lam) (F (rootMark T m p)) ∉ physicalBoundary Q (m + 1)
  simp only [he]
  obtain ⟨hmap, havoid⟩ := hm r hr p
  exact ⟨hmap, hmap.symm ▸ havoid⟩

end Poincare4D.B7SmoothChild
