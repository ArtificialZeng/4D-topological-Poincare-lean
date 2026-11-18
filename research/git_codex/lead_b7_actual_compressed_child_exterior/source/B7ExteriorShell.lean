import B7ExteriorCharts

/-! Exact shell and compact depth-zero cut in the actual branch. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Topology
namespace Poincare4D.B7Exterior
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage)
open SmoothStageLead SeamCompression B7BBranch Row4Design

variable {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
variable {h lam : ℝ}
local notation "R" => branchSet Q m (seamPort s)

/-- All phase lifts of the portion of the branch omitted by the compression. -/
def shellCoords (δ h lam : ℝ) : Set (ℂ × ℂ) :=
  {q | 0 ≤ q.1.im ∧ q.1.im < h ∧ scale h lam q.1.im * δ < ‖q.2‖ ∧ ‖q.2‖ ≤ δ}

def zeroRingCoords (δ lam : ℝ) : Set (ℂ × ℂ) :=
  {q | q.1.im = 0 ∧ lam * δ ≤ ‖q.2‖ ∧ ‖q.2‖ ≤ δ}

def shell (C : SeamCollar B s) (h lam : ℝ) : Set (Stage Q (m + 1)) :=
  C.Γ '' shellCoords s.delta h lam

def zeroRing (C : SeamCollar B s) (lam : ℝ) : Set (Stage Q (m + 1)) :=
  C.Γ '' zeroRingCoords s.delta lam

def positiveShell (C : SeamCollar B s) (h lam : ℝ) : Set (Stage Q (m + 1)) :=
  C.Γ '' (shellCoords s.delta h lam ∩ {q | 0 < q.1.im})

theorem delta_pos (C : SeamCollar B s) : 0 < s.delta := lt_trans C.ε_pos C.ε_lt

theorem shellCoords_subset_strip (δ h lam : ℝ) : shellCoords δ h lam ⊆ strip δ h :=
  fun _ hq => ⟨hq.1,hq.2.1.le,hq.2.2.2⟩

theorem compressed_subset_strip (C : SeamCollar B s) (hh : 0 < h) (hp : 0 < lam) (hl : lam < 1) :
    compressedStrip s.delta h lam ⊆ strip s.delta h := by
  rintro q ⟨h₀,ht,hn⟩
  refine ⟨h₀,ht,hn.trans ?_⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (scale_bounds hh hp hl h₀ ht).2 (delta_pos C).le

theorem zeroRingCoords_subset_strip {δ : ℝ} (hh : 0 < h) :
    zeroRingCoords δ lam ⊆ strip δ h := by
  rintro q ⟨ht,_,hn⟩
  exact ⟨ht.ge,ht ▸ hh.le,hn⟩

variable (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε) (hp : 0 < lam) (hl : lam < 1) (hs : s.d = 0)

include hh hhε in
theorem gamma_mem_zeroRing_iff {q : ℂ × ℂ} (hq : q ∈ strip s.delta h) :
    C.Γ q ∈ zeroRing C lam ↔ q ∈ zeroRingCoords s.delta lam := by
  constructor
  · rintro ⟨w,hw,he⟩
    have hwm := strip_subset_seamModel C hhε (zeroRingCoords_subset_strip hh hw)
    obtain ⟨hz,ht,_⟩ := C.inj w hwm q (strip_subset_seamModel C hhε hq) he
    exact ⟨ht.trans hw.1,hz.symm ▸ hw.2⟩
  · exact fun h => ⟨q,h,rfl⟩

include hh hhε in
/-- The entire zero-depth ring, including the inner boundary, is compact in the host. -/
theorem isCompact_zeroRing : IsCompact (zeroRing C lam) := by
  let K := closedStripImage C h
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedStripImage C hhε)
  let f := fun p : PUnit × (ℂ × ℂ) => (p.2.1.im, ‖p.2.2‖)
  let d := fun y : K => descend C (strip s.delta h) f (PUnit.unit,y.val)
  have hinv ⦃p q : ℂ × ℂ⦄ (hq : p ∈ strip s.delta h) (hz : q.2 = p.2)
      (ht : q.1.im = p.1.im) : q ∈ strip s.delta h := by
    simpa only [strip, mem_ofPred_eq, ht, hz] using hq
  have heq (t : PUnit) ⦃p q : ℂ × ℂ⦄ (h₁ : p ∈ strip s.delta h) (h₂ : q ∈ strip s.delta h)
      (he : C.Γ p = C.Γ q) : f (t,p) = f (t,q) := by
    obtain ⟨hz,ht,_⟩ := C.inj _ (strip_subset_seamModel C hhε h₁) _ (strip_subset_seamModel C hhε h₂) he
    exact Prod.ext ht.symm (congrArg norm hz.symm)
  have hf : Continuous f := (Complex.continuous_im.comp (continuous_fst.comp continuous_snd)).prodMk
    (continuous_snd.comp continuous_snd).norm
  have hd : Continuous d :=
    (continuousOn_descend C (strip_subset_seamModel C hhε) hinv heq hf.continuousOn).comp_continuous
      (continuous_const.prodMk continuous_subtype_val) (fun y : K => ⟨mem_univ _,y.property⟩)
  let D : Set K := d ⁻¹' (({0} : Set ℝ) ×ˢ Icc (lam * s.delta) s.delta)
  have hD : IsCompact D := ((isClosed_singleton.prod isClosed_Icc).preimage hd).isCompact
  have hread {q : ℂ × ℂ} (hq : q ∈ strip s.delta h) :
      d ⟨C.Γ q,q,hq,rfl⟩ = (q.1.im,‖q.2‖) := descend_apply C heq PUnit.unit hq
  have he : Subtype.val '' D = zeroRing C lam := by
    ext y
    constructor
    · rintro ⟨⟨_,q,hq,rfl⟩,hy,rfl⟩
      change d ⟨C.Γ q,q,hq,rfl⟩ ∈ ({0} : Set ℝ) ×ˢ Icc _ _ at hy
      rw [hread hq] at hy
      exact ⟨q,hy,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      have hq' := zeroRingCoords_subset_strip hh hq
      refine ⟨⟨C.Γ q,q,hq',rfl⟩,?_ ,rfl⟩
      change d ⟨C.Γ q,q,hq',rfl⟩ ∈ ({0} : Set ℝ) ×ˢ Icc _ _
      rw [hread hq']
      exact hq
  rw [← he]
  exact hD.image continuous_subtype_val

/-- On the actual strip the range of the whole branch is precisely the compressed normal bound. -/
theorem gamma_mem_canonical_range_iff {q : ℂ × ℂ} (hq : q ∈ strip s.delta h) :
    C.Γ q ∈ range (canonical C hh hhε hp hl hs) ↔ ‖q.2‖ ≤ scale h lam q.1.im * s.delta := by
  rw [range_canonical C hh hhε hp hl hs]
  constructor
  · rintro (⟨w,hw,he⟩ | hw)
    · obtain ⟨hz,ht,_⟩ := C.inj w (strip_subset_seamModel C hhε (compressed_subset_strip C hh hp hl hw))
        q (strip_subset_seamModel C hhε hq) he
      simpa only [hz,ht] using hw.2.2
    · exact (hw.2 ⟨q,hq,rfl⟩).elim
  · exact fun hn => Or.inl ⟨q,⟨hq.1,hq.2.1,hn⟩,rfl⟩

/-- The newly exposed part of the old branch is exactly the literal affine shell. -/
theorem branch_diff_range : R \ range (canonical C hh hhε hp hl hs) = shell C h lam := by
  ext y
  constructor
  · rintro ⟨hy,hn⟩
    have hy' : y ∈ closedStripImage C h := by
      by_contra he
      apply hn
      rw [range_canonical C hh hhε hp hl hs]
      exact Or.inr ⟨hy,he⟩
    obtain ⟨q,hq,rfl⟩ := hy'
    have hr := lt_of_not_ge (fun hr => hn ((gamma_mem_canonical_range_iff C hh hhε hp hl hs hq).2 hr))
    have ht : q.1.im < h := by
      rcases lt_or_eq_of_le hq.2.1 with ht | he
      · exact ht
      · rw [he,scale_at_cutoff hh,one_mul] at hr
        exact (not_lt_of_ge hq.2.2 hr).elim
    exact ⟨q,⟨hq.1,ht,hr,hq.2.2⟩,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    have hq' := shellCoords_subset_strip s.delta h lam hq
    exact ⟨closedStripImage_subset_branch C hs hhε ⟨q,hq',rfl⟩,
      fun hr => (not_lt_of_ge ((gamma_mem_canonical_range_iff C hh hhε hp hl hs hq').1 hr)) hq.2.2.1⟩

include hh hhε in
theorem shell_diff_zeroRing : shell C h lam \ zeroRing C lam = positiveShell C h lam := by
  ext y
  constructor
  · rintro ⟨⟨q,hq,rfl⟩,hy⟩
    have ht : 0 < q.1.im := by
      rcases lt_or_eq_of_le hq.1 with ht | he
      · exact ht
      · exfalso
        apply hy
        refine ⟨q,⟨he.symm,?_,hq.2.2.2⟩,rfl⟩
        simpa only [← he,scale_at_zero] using hq.2.2.1.le
    exact ⟨q,⟨hq,ht⟩,rfl⟩
  · rintro ⟨q,⟨hq,ht⟩,rfl⟩
    exact ⟨⟨q,hq,rfl⟩,fun hy => (show 0 < q.1.im from ht).ne' ((gamma_mem_zeroRing_iff C hh hhε
      (shellCoords_subset_strip s.delta h lam hq)).1 hy).1⟩

end Poincare4D.B7Exterior
