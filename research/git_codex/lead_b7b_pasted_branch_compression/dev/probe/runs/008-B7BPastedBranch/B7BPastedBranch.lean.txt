import B7BBranchStrip

/-! The actual whole-branch compression obtained by closed pasting. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7BBranch
open FiniteBranchingPlumbingTower (LevelTree rootVertex)
open PlacementContractR3 (Stage RootTorus rootMark blockIn physicalBoundary)
open SmoothStageLead SeamCompression Row4Design
open GlobalSelfPlumbing (normalRadius)

variable {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
variable {h lam : ℝ}

local notation "R" => branchSet Q m (seamPort s)

theorem strip_overlap_cutoff (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε) :
    closedStripImage C h ∩ (collarBelow C h)ᶜ =
      C.Γ '' {q | q.1.im = h ∧ ‖q.2‖ ≤ s.delta} := by
  ext y
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hv⟩
    have hm := strip_subset_seamModel C hhε hq
    have ht : q.1.im = h := le_antisymm hq.2.1
      (le_of_not_gt (fun ht => hv ((gamma_mem_collarBelow_iff C h hm).2 ht)))
    exact ⟨q, ⟨ht, hq.2.2⟩, rfl⟩
  · rintro ⟨q, ⟨ht, hn⟩, rfl⟩
    have hq : q ∈ strip s.delta h := ⟨ht ▸ hh.le, ht.le, hn⟩
    exact ⟨⟨q, hq, rfl⟩, fun hv => (ne_of_lt
      ((gamma_mem_collarBelow_iff C h (strip_subset_seamModel C hhε hq)).1 hv)) ht⟩

private theorem compressedStrip_subset_strip (C : SeamCollar B s)
    (hh : 0 < h) (hpos : 0 < lam) (hlt : lam < 1) :
    compressedStrip s.delta h lam ⊆ strip s.delta h := by
  rintro q ⟨h₀, ht, hn⟩
  have hδ := (lt_trans C.ε_pos C.ε_lt).le
  refine ⟨h₀, ht, hn.trans ?_⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (scale_bounds hh hpos hlt h₀ ht).2 hδ

section Paste
variable (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε) (hpos : 0 < lam) (hlt : lam < 1)

private def pastedValue (x : R) : Stage Q (m + 1) := by
  classical
  exact if hx : x.val ∈ closedStripImage C h then compressionMap C hh hhε hpos hlt ⟨x.val, hx⟩
  else x.val

private theorem pastedValue_on {x : R} (hx : x.val ∈ closedStripImage C h) :
    pastedValue C hh hhε hpos hlt x = compressionMap C hh hhε hpos hlt ⟨x.val, hx⟩ :=
  dite_eq_left hx

private theorem pastedValue_off {x : R} (hx : x.val ∉ closedStripImage C h) :
    pastedValue C hh hhε hpos hlt x = x.val :=
  dite_eq_right hx

private theorem pastedValue_outside {x : R} (hx : x.val ∉ collarBelow C h) :
    pastedValue C hh hhε hpos hlt x = x.val := by
  by_cases hk : x.val ∈ closedStripImage C h
  · rw [pastedValue_on C hh hhε hpos hlt hk]
    have ho : x.val ∈ closedStripImage C h ∩ (collarBelow C h)ᶜ := ⟨hk, hx⟩
    rw [strip_overlap_cutoff C hh hhε] at ho
    obtain ⟨q, ⟨ht, hn⟩, he⟩ := ho
    have hq : q ∈ strip s.delta h := ⟨ht ▸ hh.le, ht.le, hn⟩
    have he' : (⟨x.val, hk⟩ : ↑(closedStripImage C h)) =
        ⟨C.Γ q, q, hq, rfl⟩ := Subtype.ext he.symm
    exact (congrArg (compressionMap C hh hhε hpos hlt) he').trans
      ((compressionMap_at_cutoff C hh hhε hpos hlt hq ht).trans he)
  · exact pastedValue_off C hh hhε hpos hlt hk

private theorem continuous_pastedValue (hs : s.d = 0) :
    Continuous (pastedValue C hh hhε hpos hlt) := by
  let K' : Set R := Subtype.val ⁻¹' closedStripImage C h
  let V' : Set R := Subtype.val ⁻¹' (collarBelow C h)ᶜ
  have hK : IsClosed K' := (isCompact_closedStripImage C hhε).isClosed.preimage continuous_subtype_val
  have hV : IsClosed V' := (isOpen_collarBelow C h).isClosed_compl.preimage continuous_subtype_val
  have hcK : ContinuousOn (pastedValue C hh hhε hpos hlt) K' := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let k (x : K') : closedStripImage C h := ⟨x.val.val, x.property⟩
    have hk : Continuous k := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hc := (isEmbedding_compressionMap C hh hhε hpos hlt).continuous.comp hk
    convert hc using 1
    funext x
    exact pastedValue_on C hh hhε hpos hlt x.property
  have hcV : ContinuousOn (pastedValue C hh hhε hpos hlt) V' :=
    continuous_subtype_val.continuousOn.congr fun _ hx => pastedValue_outside C hh hhε hpos hlt hx
  refine continuousOn_univ.mp ((hcK.union_of_isClosed hcV hK hV).mono ?_)
  exact fun x _ => branch_subset_closed_cover C hs hhε x.property

private theorem pastedValue_mem_branch (hs : s.d = 0) (x : R) :
    pastedValue C hh hhε hpos hlt x ∈ R := by
  by_cases hx : x.val ∈ closedStripImage C h
  · rw [pastedValue_on C hh hhε hpos hlt hx]
    have hm := mem_range_self (f := compressionMap C hh hhε hpos hlt) ⟨x.val, hx⟩
    rw [range_compressionMap C hh hhε hpos hlt] at hm
    exact closedStripImage_subset_branch C hs hhε
      (image_mono (compressedStrip_subset_strip C hh hpos hlt) hm)
  · rw [pastedValue_off C hh hhε hpos hlt hx]
    exact x.property

private theorem pastedValue_mem_below_iff (x : R) :
    pastedValue C hh hhε hpos hlt x ∈ collarBelow C h ↔ x.val ∈ collarBelow C h := by
  by_cases hx : x.val ∈ closedStripImage C h
  · obtain ⟨q, hq, he⟩ := hx
    have hy : x.val ∈ closedStripImage C h := ⟨q, hq, he⟩
    rw [pastedValue_on C hh hhε hpos hlt hy]
    have he' : (⟨x.val, hy⟩ : ↑(closedStripImage C h)) =
        ⟨C.Γ q, q, hq, rfl⟩ := Subtype.ext he.symm
    have hmap : compressionMap C hh hhε hpos hlt ⟨x.val, hy⟩ =
        C.Γ (compressCoord h lam q) :=
      (congrArg (compressionMap C hh hhε hpos hlt) he').trans
        (compressionMap_apply C hh hhε hpos hlt hq)
    calc
      _ ↔ C.Γ (compressCoord h lam q) ∈ collarBelow C h :=
        iff_of_eq (congrArg (fun y => y ∈ collarBelow C h) hmap)
      _ ↔ q.1.im < h :=
        gamma_mem_collarBelow_iff C h (compressCoord_mem_model C hh hhε hpos hlt hq)
      _ ↔ C.Γ q ∈ collarBelow C h :=
        (gamma_mem_collarBelow_iff C h (strip_subset_seamModel C hhε hq)).symm
      _ ↔ x.val ∈ collarBelow C h := by rw [he]
  · rw [pastedValue_off C hh hhε hpos hlt hx]

private theorem injective_pastedValue (hs : s.d = 0) :
    Function.Injective (pastedValue C hh hhε hpos hlt) := by
  intro x y he
  have hxy : x.val ∈ collarBelow C h ↔ y.val ∈ collarBelow C h := by
    rw [← pastedValue_mem_below_iff C hh hhε hpos hlt x,
      ← pastedValue_mem_below_iff C hh hhε hpos hlt y, he]
  have hK (z : R) (hz : z.val ∈ collarBelow C h) : z.val ∈ closedStripImage C h :=
    (branch_subset_closed_cover C hs hhε z.property).resolve_right (fun hn => hn hz)
  apply Subtype.ext
  by_cases hx : x.val ∈ collarBelow C h
  · rw [pastedValue_on C hh hhε hpos hlt (hK x hx),
      pastedValue_on C hh hhε hpos hlt (hK y (hxy.mp hx))] at he
    exact congrArg (fun z : ↑(C.Γ '' strip s.delta h) => z.val)
      ((isEmbedding_compressionMap C hh hhε hpos hlt).injective he)
  · rwa [pastedValue_outside C hh hhε hpos hlt hx,
      pastedValue_outside C hh hhε hpos hlt (fun hy => hx (hxy.mpr hy))] at he

/-- The pasted compression acts on the subtype of the original whole branch. -/
def pasted (hs : s.d = 0) : C(R, R) :=
  ⟨fun x => ⟨pastedValue C hh hhε hpos hlt x, pastedValue_mem_branch C hh hhε hpos hlt hs x⟩,
    (continuous_pastedValue C hh hhε hpos hlt hs).subtype_mk _⟩

theorem isEmbedding_pasted (hs : s.d = 0) : IsEmbedding (pasted C hh hhε hpos hlt hs) := by
  let : CompactSpace R := isCompact_iff_compactSpace.mp (by
    rw [← B7A.into_range]; exact isCompact_range (B7A.into Q (seamPort s) m).continuous)
  have hinj : Function.Injective (pasted C hh hhε hpos hlt hs) := by
    intro x y he
    exact injective_pastedValue C hh hhε hpos hlt hs (congrArg Subtype.val he)
  exact ((pasted C hh hhε hpos hlt hs).continuous.isClosedEmbedding hinj).isEmbedding

theorem pasted_on_strip (hs : s.d = 0) (x : R) (hx : x.val ∈ closedStripImage C h) :
    (pasted C hh hhε hpos hlt hs x).val = compressionMap C hh hhε hpos hlt ⟨x.val, hx⟩ :=
  pastedValue_on C hh hhε hpos hlt hx

theorem pasted_off_strip (hs : s.d = 0) (x : R) (hx : x.val ∉ closedStripImage C h) :
    pasted C hh hhε hpos hlt hs x = x :=
  Subtype.ext (pastedValue_off C hh hhε hpos hlt hx)

theorem pasted_outside (hs : s.d = 0) (x : R) (hx : x.val ∉ collarBelow C h) :
    pasted C hh hhε hpos hlt hs x = x :=
  Subtype.ext (pastedValue_outside C hh hhε hpos hlt hx)

theorem range_pasted (hs : s.d = 0) :
    range (fun x : R => (pasted C hh hhε hpos hlt hs x).val) =
      (C.Γ '' compressedStrip s.delta h lam) ∪ (R \ closedStripImage C h) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x.val ∈ closedStripImage C h
    · left
      change (pasted C hh hhε hpos hlt hs x).val ∈ _
      rw [pasted_on_strip C hh hhε hpos hlt hs x hx, ← range_compressionMap C hh hhε hpos hlt]
      exact mem_range_self _
    · right
      change (pasted C hh hhε hpos hlt hs x).val ∈ _
      rw [pasted_off_strip C hh hhε hpos hlt hs x hx]
      exact ⟨x.property, hx⟩
  · rintro (hy | ⟨hy, hk⟩)
    · rw [← range_compressionMap C hh hhε hpos hlt] at hy
      obtain ⟨x, rfl⟩ := hy
      let z : R := ⟨x.val, closedStripImage_subset_branch C hs hhε x.property⟩
      exact ⟨z, pasted_on_strip C hh hhε hpos hlt hs z x.property⟩
    · exact ⟨⟨y, hy⟩, congrArg Subtype.val (pasted_off_strip C hh hhε hpos hlt hs ⟨y, hy⟩ hk)⟩

theorem pasted_at_cutoff (hs : s.d = 0) {q : ℂ × ℂ} (hq : q ∈ strip s.delta h)
    (ht : q.1.im = h) (hx : C.Γ q ∈ R) :
    pasted C hh hhε hpos hlt hs ⟨C.Γ q, hx⟩ = ⟨C.Γ q, hx⟩ := by
  apply Subtype.ext
  exact (pasted_on_strip C hh hhε hpos hlt hs _ ⟨q, hq, rfl⟩).trans
    (compressionMap_at_cutoff C hh hhε hpos hlt hq ht)

theorem pasted_normal_zero (hs : s.d = 0) {q : ℂ × ℂ} (hq : q ∈ strip s.delta h)
    (hz : q.2 = 0) (hx : C.Γ q ∈ R) :
    pasted C hh hhε hpos hlt hs ⟨C.Γ q, hx⟩ = ⟨C.Γ q, hx⟩ := by
  apply Subtype.ext
  exact (pasted_on_strip C hh hhε hpos hlt hs _ ⟨q, hq, rfl⟩).trans
    (compressionMap_normal_zero C hh hhε hpos hlt hq hz)

theorem pasted_below_avoids_boundary (hs : s.d = 0) (x : R) (hx : x.val ∈ collarBelow C h) :
    (pasted C hh hhε hpos hlt hs x).val ∉ physicalBoundary Q (m + 1) := by
  have hi : x.val ∈ R ∩ collarBelow C h := ⟨x.property, hx⟩
  rw [branch_inter_collarBelow C hs hhε] at hi
  obtain ⟨q, ⟨h₀, ht, hn⟩, he⟩ := hi
  have hq : q ∈ strip s.delta h := ⟨h₀, ht.le, hn⟩
  have hk : x.val ∈ closedStripImage C h := ⟨q, hq, he⟩
  rw [pasted_on_strip C hh hhε hpos hlt hs x hk]
  have he' : (⟨x.val, hk⟩ : ↑(closedStripImage C h)) =
      ⟨C.Γ q, q, hq, rfl⟩ := Subtype.ext he.symm
  let p := compressCoord h lam q
  have hmap : compressionMap C hh hhε hpos hlt ⟨x.val, hk⟩ = C.Γ p :=
    (congrArg (compressionMap C hh hhε hpos hlt) he').trans
      (compressionMap_apply C hh hhε hpos hlt hq)
  rw [hmap]
  have hm : p ∈ seamModel s.delta C.ε := compressCoord_mem_model C hh hhε hpos hlt hq
  have hρ := (scale_bounds hh hpos hlt h₀ ht.le).1
  have hρ' : scale h lam q.1.im < 1 := by
    have hdiv : q.1.im / h < 1 := (div_lt_iff₀ hh).2 (by simpa only [one_mul] using ht)
    have h := mul_lt_mul_of_pos_left hdiv (sub_pos.mpr hlt)
    rw [scale, mul_div_assoc]
    linarith
  have hδ := lt_trans C.ε_pos C.ε_lt
  have hp : ‖p.2‖ < s.delta := by
    change ‖scale h lam q.1.im • q.2‖ < s.delta
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    exact (mul_le_mul_of_nonneg_left hn hρ.le).trans_lt (mul_lt_of_lt_one_left hδ hρ')
  change C.Γ p ∉ physicalBoundary Q (m + 1)
  intro hb
  rcases (C.boundary p hm).mp hb with he | he
  · exact (not_le.mpr hp) he.2
  · exact hp.ne he.2

theorem pasted_moved_avoids_boundary (hs : s.d = 0) (x : R) (hx : pasted C hh hhε hpos hlt hs x ≠ x) :
    (pasted C hh hhε hpos hlt hs x).val ∉ physicalBoundary Q (m + 1) :=
  pasted_below_avoids_boundary C hh hhε hpos hlt hs x
    (not_not.mp (fun hv => hx (pasted_outside C hh hhε hpos hlt hs x hv)))

/-- The whole-branch map acts on every original child parameter by normal compression. -/
theorem pasted_childMark (hs : s.d = 0) (p : FiniteKinkPorts.OuterTorus s.count) :
    ∃ hx : s.childMark p ∈ R,
      (pasted C hh hhε hpos hlt hs ⟨s.childMark p, hx⟩).val =
        s.childMark (compressMark lam hpos hlt p) ∧
      s.childMark (compressMark lam hpos hlt p) ∉ physicalBoundary Q (m + 1) := by
  obtain ⟨hp, hmap, _, havoid⟩ := compressionMap_childMark C hh hhε hpos hlt p
  let hx := closedStripImage_subset_branch C hs hhε hp
  exact ⟨hx, (pasted_on_strip C hh hhε hpos hlt hs ⟨s.childMark p, hx⟩ hp).trans hmap, havoid⟩

private def intoBranch (Q : LevelTree) (m : ℕ) (s : SeamIndex Q (m + 1)) :
    C(Stage (B7A.tree Q (seamPort s)) m, branchSet Q m (seamPort s)) :=
  ⟨fun x => ⟨B7A.into Q (seamPort s) m x, by rw [← B7A.into_range]; exact mem_range_self x⟩,
    (B7A.into Q (seamPort s) m).continuous.subtype_mk _⟩

/-- The whole compressed branch parametrized by the actual original B7a inclusion. -/
def canonical (hs : s.d = 0) : C(Stage (B7A.tree Q (seamPort s)) m, Stage Q (m + 1)) :=
  ⟨fun x => (pasted C hh hhε hpos hlt hs (intoBranch Q m s x)).val,
    continuous_subtype_val.comp ((pasted C hh hhε hpos hlt hs).continuous.comp
      (intoBranch Q m s).continuous)⟩

theorem isEmbedding_canonical (hs : s.d = 0) : IsEmbedding (canonical C hh hhε hpos hlt hs) := by
  have hi : IsEmbedding (intoBranch Q m s) :=
    IsEmbedding.of_comp (intoBranch Q m s).continuous continuous_subtype_val
      (B7A.into_embedding Q (seamPort s) m)
  exact IsEmbedding.subtypeVal.comp ((isEmbedding_pasted C hh hhε hpos hlt hs).comp hi)

theorem range_canonical (hs : s.d = 0) :
    range (canonical C hh hhε hpos hlt hs) =
      (C.Γ '' compressedStrip s.delta h lam) ∪ (R \ closedStripImage C h) := by
  rw [← range_pasted C hh hhε hpos hlt hs]
  apply Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨intoBranch Q m s x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    have hx : x.val ∈ range (B7A.into Q (seamPort s) m) := by
      rw [B7A.into_range]
      exact x.property
    obtain ⟨y, hy⟩ := hx
    have he : intoBranch Q m s y = x := Subtype.ext hy
    exact ⟨y, congrArg (fun z => (pasted C hh hhε hpos hlt hs z).val) he⟩

theorem canonical_off_strip (hs : s.d = 0) (x : Stage (B7A.tree Q (seamPort s)) m)
    (hx : B7A.into Q (seamPort s) m x ∉ closedStripImage C h) :
    canonical C hh hhε hpos hlt hs x = B7A.into Q (seamPort s) m x :=
  congrArg Subtype.val (pasted_off_strip C hh hhε hpos hlt hs (intoBranch Q m s x) hx)

theorem canonical_outside (hs : s.d = 0) (x : Stage (B7A.tree Q (seamPort s)) m)
    (hx : B7A.into Q (seamPort s) m x ∉ collarBelow C h) :
    canonical C hh hhε hpos hlt hs x = B7A.into Q (seamPort s) m x :=
  congrArg Subtype.val (pasted_outside C hh hhε hpos hlt hs (intoBranch Q m s x) hx)

theorem canonical_below_avoids_boundary (hs : s.d = 0) (x : Stage (B7A.tree Q (seamPort s)) m)
    (hx : B7A.into Q (seamPort s) m x ∈ collarBelow C h) :
    canonical C hh hhε hpos hlt hs x ∉ physicalBoundary Q (m + 1) :=
  pasted_below_avoids_boundary C hh hhε hpos hlt hs (intoBranch Q m s x) hx

/-- The pointwise compressed root mark in the canonical original branch parametrization. -/
theorem canonical_rootMark (hs : s.d = 0) (p : RootTorus (B7A.tree Q (seamPort s))) :
    let T := B7A.tree Q (seamPort s)
    canonical C hh hhε hpos hlt hs (rootMark T m p) =
      B7A.into Q (seamPort s) m (rootMark T m (compressMark lam hpos hlt p)) ∧
    canonical C hh hhε hpos hlt hs (rootMark T m p) ∉ physicalBoundary Q (m + 1) := by
  let a := seamPort s
  let T := B7A.tree Q a
  let r : SeamIndex Q (m + 1) := ⟨0, Nat.zero_lt_succ m, B7A.vertex Q a 0 (rootVertex T)⟩
  have hr : r = s := by
    obtain ⟨d, hd, w⟩ := s
    change d = 0 at hs
    subst d
    change (⟨0, _, B7A.vertex Q (Q.children 0 w) 0 (rootVertex _)⟩ : SeamIndex Q (m + 1)) =
      ⟨0, hd, w⟩
    rw [B7A.root_vertex, Equiv.symm_apply_apply]
  have hm (r' : SeamIndex Q (m + 1)) (hr' : r' = s) (p' : FiniteKinkPorts.OuterTorus r'.count) :
      ∃ hx : r'.childMark p' ∈ R,
        (pasted C hh hhε hpos hlt hs ⟨r'.childMark p', hx⟩).val =
          r'.childMark (compressMark lam hpos hlt p') ∧
        r'.childMark (compressMark lam hpos hlt p') ∉ physicalBoundary Q (m + 1) := by
    subst r'
    exact pasted_childMark C hh hhε hpos hlt hs p'
  have he (u : RootTorus T) : B7A.into Q a m (rootMark T m u) = r.childMark u :=
    B7A.into_block Q a m 0 (Nat.zero_le m) (rootVertex T) _
  obtain ⟨hx, hmap, havoid⟩ := hm r hr p
  have harg : intoBranch Q m s (rootMark T m p) = ⟨r.childMark p, hx⟩ := Subtype.ext (he p)
  change (pasted C hh hhε hpos hlt hs (intoBranch Q m s (rootMark T m p))).val =
      B7A.into Q a m (rootMark T m (compressMark lam hpos hlt p)) ∧
    (pasted C hh hhε hpos hlt hs (intoBranch Q m s (rootMark T m p))).val ∉
      physicalBoundary Q (m + 1)
  rw [harg, hmap, he]
  exact ⟨rfl, havoid⟩

end Paste
end Poincare4D.B7BBranch
