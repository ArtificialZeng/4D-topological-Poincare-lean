import B7ExteriorRadial

/-! The actual clamp on the unchanged original root-core complement. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7Exterior
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage GeometricTower lowerSpine)
open SmoothStageLead SeamCompression B7BBranch Row4Design

variable {Q : LevelTree} {m : ℕ} {B : StageBase Q (m+1)} {s : SeamIndex Q (m+1)}
variable {h lam : ℝ}
local notation "R" => branchSet Q m (seamPort s)
local notation "oldInto" => B7A.into Q (seamPort s) m

variable (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε) (hp : 0 < lam) (hl : lam < 1) (hs : s.d = 0)

private theorem core_pasted_gamma {q : ℂ × ℂ} (hq : q ∈ strip s.delta h) :
    (pasted C hh hhε hp hl hs ⟨C.Γ q,closedStripImage_subset_branch C hs hhε ⟨q,hq,rfl⟩⟩).val =
      C.Γ (compressCoord h lam q) :=
  (pasted_on_strip C hh hhε hp hl hs _ ⟨q,hq,rfl⟩).trans (compressionMap_apply C hh hhε hp hl hq)

private theorem core_canonical_eq {q : ℂ × ℂ} (hq : q ∈ strip s.delta h)
    {x : Stage (B7A.tree Q (seamPort s)) m} (hx : oldInto x = C.Γ q) :
    canonical C hh hhε hp hl hs x = C.Γ (compressCoord h lam q) := by
  let r : R := ⟨oldInto x, (B7A.into_range Q (seamPort s) m) ▸ mem_range_self x⟩
  change (pasted C hh hhε hp hl hs r).val = _
  exact (congrArg (fun z => (pasted C hh hhε hp hl hs z).val) (Subtype.ext hx)).trans
    (core_pasted_gamma C hh hhε hp hl hs hq)

/-- The original child root core as a subset of the actual host branch. -/
def rootCore (G : GeometricTower (B7A.tree Q (seamPort s)) m) : Set (Stage Q (m+1)) :=
  oldInto '' lowerSpine G.spines 0

/-- The supplied protected strip meets the old core only on the fixed normal line. -/
def CoreAxis (h : ℝ) (N : Set (Stage Q (m+1))) : Prop :=
  ∀ q ∈ strip s.delta h, C.Γ q ∈ N → q.2 = 0

variable (N : Set (Stage Q (m+1))) (hN : CoreAxis C h N)

include hh hhε hp hl hN in
theorem clampValue_avoids_core (u : unitInterval) {y : Stage Q (m+1)} (hy : y ∉ N) :
    clampValue C h lam (u,y) ∉ N := by
  by_cases hk : y ∈ closedStripImage C h
  · obtain ⟨q,hq,rfl⟩ := hk
    rw [clampValue_gamma C hh hhε hp hl hq]
    intro hc
    let p := clampCoord s.delta h lam (u,q)
    have hps : p ∈ strip s.delta h := clamp_in_strip (delta_pos C) hh hp hl hq u
    have hz := (clamp_normal_zero_iff (delta_pos C) hh hp hl hq u).1 (hN p hps hc)
    have he : p = q := clamp_fixed (delta_pos C) hh hp hl hq (by
      rw [hz,norm_zero]; exact (inner_pos (delta_pos C) hh hp hl hq).le) u
    exact hy (he ▸ hc)
  · rwa [clampValue_off C hk]

include hh hhε hp hl hs in
theorem clampValue_mem_branch (u : unitInterval) {y : Stage Q (m+1)} (hy : y ∈ R) :
    clampValue C h lam (u,y) ∈ R := by
  by_cases hk : y ∈ closedStripImage C h
  · obtain ⟨q,hq,rfl⟩ := hk
    rw [clampValue_gamma C hh hhε hp hl hq]
    exact closedStripImage_subset_branch C hs hhε ⟨_,clamp_in_strip (delta_pos C) hh hp hl hq u,rfl⟩
  · rwa [clampValue_off C hk]

/-- This clamp is valid down to depth zero in the complement of the old core. -/
def coreRetraction : RetractionTrack (R \ N) (range (canonical C hh hhε hp hl hs) \ N) := by
  let A := R \ N
  let f := fun p : unitInterval × A => clampValue C h lam (p.1,p.2.val)
  have hin : range (canonical C hh hhε hp hl hs) \ N ⊆ A := by
    intro y hy
    refine ⟨?_,hy.2⟩
    have hr := hy.1
    rw [range_canonical C hh hhε hp hl hs] at hr
    exact hr.elim (fun he => closedStripImage_subset_branch C hs hhε
      (image_mono (compressed_subset_strip C hh hp hl) he)) (fun he => he.1)
  have hf : Continuous f := (continuousOn_clampValue C hh hhε hp hl hs).comp_continuous
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    (fun p => ⟨mem_univ _,p.2.property.1⟩)
  have hm (p : unitInterval × A) : f p ∈ A :=
    ⟨clampValue_mem_branch C hh hhε hp hl hs p.1 p.2.property.1,
      clampValue_avoids_core C hh hhε hp hl N hN p.1 p.2.property.2⟩
  refine ⟨hin,⟨fun p => ⟨f p,hm p⟩,hf.subtype_mk hm⟩,?_,?_,?_⟩
  · exact fun x => Subtype.ext (clampValue_zero C hh hhε hp hl x.val)
  · exact fun x => ⟨clampValue_finish C hh hhε hp hl hs x.property.1,(hm (1,x)).2⟩
  · exact fun x hx u => Subtype.ext (clampValue_fixed C hh hhε hp hl hs u hx.1)

include hN in
/-- Compression takes an old branch point into the old core exactly when that point already lay on it. -/
theorem canonical_core_iff (x : Stage (B7A.tree Q (seamPort s)) m) :
    canonical C hh hhε hp hl hs x ∈ N ↔ oldInto x ∈ N := by
  by_cases hk : oldInto x ∈ closedStripImage C h
  · obtain ⟨q,hq,he⟩ := hk
    have hc := core_canonical_eq C hh hhε hp hl hs hq he.symm
    rw [hc,← he]
    have hr := scale_bounds hh hp hl hq.1 hq.2.1
    have hq' : compressCoord h lam q ∈ strip s.delta h := by
      refine ⟨hq.1,hq.2.1,?_⟩
      change ‖scale h lam q.1.im • q.2‖ ≤ s.delta
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr.1]
      exact (mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)).trans (by simpa using hq.2.2)
    constructor
    · intro hn
      have hez : scale h lam q.1.im • q.2 = 0 := hN _ hq' hn
      have hz := (smul_eq_zero.mp hez).resolve_left hr.1.ne'
      rwa [compressCoord_normal_zero h lam hz] at hn
    · intro hn
      rw [compressCoord_normal_zero h lam (hN _ hq hn)]
      exact hn
  · rw [canonical_off_strip C hh hhε hp hl hs x hk]

include hN in
theorem canonical_fixed_on_core (x : Stage (B7A.tree Q (seamPort s)) m) (hx : oldInto x ∈ N) :
    canonical C hh hhε hp hl hs x = oldInto x := by
  by_cases hk : oldInto x ∈ closedStripImage C h
  · obtain ⟨q,hq,he⟩ := hk
    rw [core_canonical_eq C hh hhε hp hl hs hq he.symm,← he,
      compressCoord_normal_zero h lam (hN _ hq (he.symm ▸ hx))]
  · exact canonical_off_strip C hh hhε hp hl hs x hk

end Poincare4D.B7Exterior
