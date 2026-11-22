import B7ASpines
import B7BSeamCollarCompression

/-! The compact child strip and its open cutoff inside the actual root branch. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Metric Topology
open scoped Topology

namespace Poincare4D.B7BBranch
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage blockIn)
open SmoothStageLead SeamCompression Row4Design
open CassonDesignRealization.ArbitraryTree (nodeBlock region node_overlap)

variable {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
variable {h : ℝ}

/-- The original root port below the chosen seam. -/
def seamPort (s : SeamIndex Q (m + 1)) : PortIndex Q 0 :=
  rootPortOf Q s.d s.w

/-- The actual image of the closed collar strip. -/
def closedStripImage (C : SeamCollar B s) (h : ℝ) : Set (Stage Q (m + 1)) :=
  C.Γ '' strip s.delta h

/-- The open collar neighborhood below the cutoff, including its parent part. -/
def collarBelow (C : SeamCollar B s) (h : ℝ) : Set (Stage Q (m + 1)) :=
  C.Γ '' (seamModel s.delta C.ε ∩ {q | q.1.im < h})

/-- All phase lifts of the child strip below the cutoff. -/
def strictStrip (δ h : ℝ) : Set (ℂ × ℂ) :=
  {q | 0 ≤ q.1.im ∧ q.1.im < h ∧ ‖q.2‖ ≤ δ}

theorem strip_subset_seamModel (C : SeamCollar B s) (hhε : h < C.ε) :
    strip s.delta h ⊆ seamModel s.delta C.ε := by
  rintro q ⟨h₀, hq, hn⟩
  exact ⟨by rw [abs_of_nonneg h₀]; exact hq.trans_lt hhε,
    hn.trans_lt (lt_add_of_pos_right _ C.ε_pos), Or.inr hn⟩

private theorem mem_own_window (q : ℂ × ℂ) : q ∈ phaseWindow q.1.re := by
  change |q.1.re - q.1.re| < 1 / 4
  norm_num

private theorem continuousOn_gamma (C : SeamCollar B s) :
    ContinuousOn C.Γ (seamModel s.delta C.ε) := by
  intro q hq
  have hw : IsOpen (phaseWindow q.1.re) :=
    isOpen_lt ((Complex.continuous_re.comp continuous_fst).sub continuous_const).abs continuous_const
  have hc : ContinuousOn C.Γ (seamModel s.delta C.ε ∩ phaseWindow q.1.re) :=
    continuousOn_iff_continuous_domRestrict.mpr (C.emb _).continuous
  exact (hc q ⟨hq, mem_own_window q⟩).mono_of_mem_nhdsWithin
    (Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (hw.mem_nhds (mem_own_window q))))

private def phaseStrip (δ h : ℝ) : Set (ℂ × ℂ) :=
  strip δ h ∩ {q | q.1.re ∈ Icc (0 : ℝ) 1}

private theorem isCompact_phaseStrip (δ h : ℝ) : IsCompact (phaseStrip δ h) := by
  let A := (Icc (0 : ℝ) 1 ×ˢ Icc 0 h) ×ˢ closedBall (0 : ℂ) δ
  let f (u : (ℝ × ℝ) × ℂ) : ℂ × ℂ :=
    ((u.1.1 : ℂ) + (u.1.2 : ℂ) * Complex.I, u.2)
  have hf : Continuous f :=
    ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).add
      ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).mul
        continuous_const)).prodMk continuous_snd
  have hA : IsCompact A := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  have hr (u : (ℝ × ℝ) × ℂ) : (f u).1.re = u.1.1 := by simp [f, Complex.mul_re]
  have hi (u : (ℝ × ℝ) × ℂ) : (f u).1.im = u.1.2 := by simp [f, Complex.mul_im]
  have he : f '' A = phaseStrip δ h := by
    ext q; constructor
    · rintro ⟨u, hu, rfl⟩
      change (u.1.1 ∈ Icc (0 : ℝ) 1 ∧ u.1.2 ∈ Icc 0 h) ∧ u.2 ∈ closedBall (0 : ℂ) δ at hu
      refine ⟨⟨(hi u).symm ▸ hu.1.2.1, (hi u).symm ▸ hu.1.2.2,
        mem_closedBall_zero_iff.mp hu.2⟩, ?_⟩
      change (f u).1.re ∈ Icc (0 : ℝ) 1
      rw [hr]
      exact hu.1.1
    · rintro ⟨⟨h₀, hh, hn⟩, hrq⟩
      let u : (ℝ × ℝ) × ℂ := ((q.1.re, q.1.im), q.2)
      refine ⟨u, ⟨⟨hrq, h₀, hh⟩, mem_closedBall_zero_iff.mpr hn⟩, ?_⟩
      exact Prod.ext (Complex.ext (hr u) (hi u)) rfl
  rw [← he]
  exact hA.image hf

private theorem gamma_fract (C : SeamCollar B s) {q : ℂ × ℂ}
    (hq : q ∈ seamModel s.delta C.ε) :
    C.Γ (⟨Int.fract q.1.re, q.1.im⟩, q.2) = C.Γ q := by
  let f := fun t : ℝ => C.Γ (⟨t, q.1.im⟩, q.2)
  have hp : Function.Periodic f 1 := by
    intro t
    have he : (⟨t, q.1.im⟩ : ℂ) + 1 = ⟨t + 1, q.1.im⟩ :=
      Complex.ext (by simp) (by simp)
    have hm : (⟨t, q.1.im⟩, q.2) ∈ seamModel s.delta C.ε := hq
    simpa only [f, he] using C.periodic _ hm
  have he := hp.sub_int_mul_eq (x := q.1.re) (Int.floor q.1.re)
  simpa only [f, mul_one, Complex.eta, Int.fract] using he

/-- The unbounded real phase contributes only one compact period to the actual closed image. -/
theorem isCompact_closedStripImage (C : SeamCollar B s) (hhε : h < C.ε) :
    IsCompact (closedStripImage C h) := by
  have he : closedStripImage C h = C.Γ '' phaseStrip s.delta h := by
    apply Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨(⟨Int.fract q.1.re, q.1.im⟩, q.2), ⟨hq, ?_⟩,
        gamma_fract C (strip_subset_seamModel C hhε hq)⟩
      exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    · exact image_mono inter_subset_left
  rw [he]
  exact (isCompact_phaseStrip s.delta h).image_of_continuousOn
    ((continuousOn_gamma C).mono (inter_subset_left.trans (strip_subset_seamModel C hhε)))

/-- Each phase window supplies an open piece of the actual cutoff neighborhood. -/
theorem isOpen_collarBelow (C : SeamCollar B s) (h : ℝ) : IsOpen (collarBelow C h) := by
  let V (u : ℝ) := (fun q : ↑(seamModel s.delta C.ε ∩ phaseWindow u) => C.Γ q) ''
    {q | q.val.1.im < h}
  have hv : collarBelow C h = ⋃ u : ℝ, V u := by
    ext y
    constructor
    · rintro ⟨q, ⟨hq, hh⟩, rfl⟩
      exact mem_iUnion.mpr ⟨q.1.re, ⟨q, hq, mem_own_window q⟩, hh, rfl⟩
    · intro hy
      obtain ⟨u, q, hq, rfl⟩ := mem_iUnion.mp hy
      exact ⟨q, ⟨q.property.1, hq⟩, rfl⟩
  rw [hv]
  exact isOpen_iUnion fun u => (C.emb u).isOpenMap _
    (isOpen_lt (Complex.continuous_im.comp (continuous_fst.comp continuous_subtype_val))
      continuous_const)

/-- Within the model, membership below the cutoff is independent of the chosen lift. -/
theorem gamma_mem_collarBelow_iff (C : SeamCollar B s) (h : ℝ)
    {q : ℂ × ℂ} (hq : q ∈ seamModel s.delta C.ε) :
    C.Γ q ∈ collarBelow C h ↔ q.1.im < h := by
  constructor
  · rintro ⟨p, ⟨hp, ht⟩, he⟩
    exact (C.inj p hp q hq he).2.1.symm ▸ ht
  · exact fun ht => ⟨q, ⟨hq, ht⟩, rfl⟩

/-- Every point of the first child block belongs to the whole actual branch. -/
private theorem child_block_subset_branch (hs : s.d = 0) :
    range (blockIn Q (m + 1) (s.d + 1) s.hd s.w) ⊆ branchSet Q m (seamPort s) := by
  intro x hx
  obtain ⟨d, hd, w⟩ := s
  change d = 0 at hs
  subst d
  exact mem_iUnion.mpr ⟨(0 : Fin (m + 1)), mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨rfl, hx⟩⟩⟩

/-- Arbitrary-stage branch membership in the collar reads as nonnegative depth and closed disk. -/
theorem gamma_mem_branch_iff (C : SeamCollar B s) (hs : s.d = 0)
    {q : ℂ × ℂ} (hq : q ∈ seamModel s.delta C.ε) :
    C.Γ q ∈ branchSet Q m (seamPort s) ↔ 0 ≤ q.1.im ∧ ‖q.2‖ ≤ s.delta := by
  constructor
  · intro hbranch
    by_cases ht : 0 < q.1.im
    · exact ⟨ht.le, hq.2.2.resolve_left (not_le_of_gt ht)⟩
    · obtain ⟨p, hp⟩ := C.parent q hq (le_of_not_gt ht)
      have hr : (C.Γ q).val ∈ region Q (s.d + 1) s.w := by
        obtain ⟨x, hx⟩ : C.Γ q ∈ range (B7A.into Q (seamPort s) m) := by
          rwa [B7A.into_range]
        rw [← hx]
        obtain ⟨d, hd, w⟩ := s
        change d = 0 at hs
        subst d
        have hreg := B7A.into_mem_region Q (Q.children 0 w) m x
        rwa [Equiv.symm_apply_apply] at hreg
      have hreg : nodeBlock Q s.d s.parent p ∈ region Q (s.d + 1) s.w := by
        change (blockIn Q (m + 1) s.d (le_of_lt s.hd) s.parent p).val ∈ _
        rwa [hp]
      obtain ⟨a, ha⟩ := (node_overlap Q s.d s.w p).mp hreg
      have hclosed : C.Γ q ∈ closedSeam Q (m + 1) s := by
        refine ⟨a, ?_⟩
        rw [SSLeafCarrier.childMark_eq_parentMark Q (m + 1)]
        exact (congrArg (blockIn Q (m + 1) s.d (le_of_lt s.hd) s.parent) ha).trans hp
      have hc := C.off_seams q hq (mem_iUnion.mpr ⟨s, hclosed⟩)
      exact ⟨hc.1.ge, hc.2⟩
  · rintro ⟨ht, hn⟩
    apply child_block_subset_branch hs
    rcases lt_or_eq_of_le ht with hp | hz
    · obtain ⟨o, _, ho⟩ := C.child q hq hp
      exact ⟨_, ho.symm⟩
    · obtain ⟨a, _, _, ha⟩ := C.seam q hq hz.symm hn
      exact ⟨_, ha.symm⟩

theorem closedStripImage_subset_branch (C : SeamCollar B s) (hs : s.d = 0) (hhε : h < C.ε) :
    closedStripImage C h ⊆ branchSet Q m (seamPort s) := by
  rintro _ ⟨q, hq, rfl⟩
  exact (gamma_mem_branch_iff C hs (strip_subset_seamModel C hhε hq)).mpr ⟨hq.1, hq.2.2⟩

/-- The collar below the cutoff intersects the whole branch in the actual strict child strip. -/
theorem branch_inter_collarBelow (C : SeamCollar B s) (hs : s.d = 0) (hhε : h < C.ε) :
    branchSet Q m (seamPort s) ∩ collarBelow C h = C.Γ '' strictStrip s.delta h := by
  ext y
  constructor
  · rintro ⟨hb, q, ⟨hq, ht⟩, rfl⟩
    obtain ⟨h₀, hn⟩ := (gamma_mem_branch_iff C hs hq).1 hb
    exact ⟨q, ⟨h₀, ht, hn⟩, rfl⟩
  · rintro ⟨q, ⟨h₀, ht, hn⟩, rfl⟩
    have hq := strip_subset_seamModel C hhε (show q ∈ strip s.delta h from ⟨h₀, ht.le, hn⟩)
    exact ⟨(gamma_mem_branch_iff C hs hq).2 ⟨h₀, hn⟩, ⟨q, ⟨hq, ht⟩, rfl⟩⟩

/-- The branch is covered by the closed strip and the closed complement of the open cutoff. -/
theorem branch_subset_closed_cover (C : SeamCollar B s) (hs : s.d = 0) (hhε : h < C.ε) :
    branchSet Q m (seamPort s) ⊆ closedStripImage C h ∪ (collarBelow C h)ᶜ := by
  intro y hy
  by_cases hv : y ∈ collarBelow C h
  · have hi : y ∈ branchSet Q m (seamPort s) ∩ collarBelow C h := ⟨hy, hv⟩
    rw [branch_inter_collarBelow C hs hhε] at hi
    obtain ⟨q, ⟨h₀, ht, hn⟩, rfl⟩ := hi
    exact Or.inl ⟨q, ⟨h₀, ht.le, hn⟩, rfl⟩
  · exact Or.inr hv

end Poincare4D.B7BBranch
