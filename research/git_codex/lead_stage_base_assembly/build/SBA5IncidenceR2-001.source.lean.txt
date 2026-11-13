import SBA5TransportR2
import Poincare4D.ExplicitFiniteTubeProtection
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.SBA5.R2
open GlobalSelfPlumbing (Ambient)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage blockIn)
open SmoothStageLead SSLeafCarrier
open CassonDesignRealization.ArbitraryTree
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected

/-- A closed seam can meet only its two incident blocks. -/
theorem seam_incident {T : LevelTree} {m d : ℕ} (hd : d ≤ m) (v : Vertex T d)
    (p : SBase.Block (T.sign d v)) (s : SeamIndex T m) (a : FiniteKinkPorts.OuterTorus s.count)
    (h : blockIn T m d hd v p = s.childMark a) :
    (⟨d,v⟩ : Index T) = ⟨s.d,s.parent⟩ ∨ (⟨d,v⟩ : Index T) = ⟨s.d+1,s.w⟩ := by
  cases s with
  | mk e he w =>
    have hh := congrArg Subtype.val h
    change nodeBlock T d v p = nodeBlock T (e+1) w (FiniteCorrectedOuterMark.correctedMark _ a) at hh
    rcases lt_trichotomy d (e+1) with hlt | heq | hgt
    · by_cases hde : d = e
      · subst d
        have hp := congrArg Subtype.val (childMark_eq_parentMark T m (⟨e,he,w⟩ : SeamIndex T m) a)
        have hv : v = (T.children e w).1 := same_level_vertex T (hh.trans hp)
        subst v
        exact Or.inl rfl
      · have hm : nodeBlock T (e+1) w (FiniteCorrectedOuterMark.correctedMark _ a) ∈ levelSet T (e+1) :=
          mem_iUnion.mpr ⟨w,_,rfl⟩
        have hle : d+2 ≤ e+1 := by omega
        exact False.elim (block_not_mem_two_levels T d v p (hh ▸ antitone_levelSet T hle hm))
    · subst d
      have hv := same_level_vertex T hh
      subst v
      exact Or.inr rfl
    · by_cases hde : d = e+2
      · subst d
        have hv : w = (T.children (e+1) v).1 := by
          by_contra hv
          exact disjoint_left.mp (disjoint_regions T (e+1) hv) ⟨_,rfl⟩
            (region_nested T (e+1) v ⟨block (T.sign (e+2) v) p,hh⟩)
        subst w
        obtain ⟨b,hb,_⟩ := (adjacent_block_equal_iff T (e+1) v (FiniteCorrectedOuterMark.correctedMark _ a) p).mp hh.symm
        exact False.elim (correctedMark_ne_attach (T.sign (e+1) (T.children (e+1) v).1)
          (fun _ => T.kinkCount (e+2) v) (T.children (e+1) v).2 a b hb)
      · have hm : nodeBlock T d v p ∈ levelSet T d := mem_iUnion.mpr ⟨v,_,rfl⟩
        have hle : e+1+2 ≤ d := by omega
        exact False.elim (block_not_mem_two_levels T (e+1) w _ (hh.symm ▸ antitone_levelSet T hle hm))

theorem block_off_seams {T : LevelTree} {m d : ℕ} (hd : d ≤ m) (v : Vertex T d)
    (p : SBase.Block (T.sign d v))
    (hout : ∀ a, p ≠ FiniteCorrectedOuterMark.correctedMark (T.sign d v) a)
    (htube : ∀ (count : Fin (T.kinkCount d v) → ℕ) k a,
      p ≠ CoreFramedTubeBridge.explicitAttachMap (T.sign d v) count k a) :
    blockIn T m d hd v p ∉ seamLocus T m := by
  intro hx
  obtain ⟨s,a,ha⟩ := mem_iUnion.mp hx
  have h : blockIn T m d hd v p = s.childMark a := ha.symm
  rcases seam_incident hd v p s a h with hp | hc
  · rw [childMark_eq_parentMark T m] at h
    cases hp
    exact htube (fun _ => s.count) s.port a
      (blockIn_injective T m s.d (le_of_lt s.hd) s.parent h)
  · cases hc
    exact hout a (blockIn_injective T m (s.d+1) s.hd s.w h)

theorem child_mem_outerCollar {n : ℕ} (sign : Fin n → Bool) {δ : ℝ} (C : ChildHalf sign δ)
    {q : Ambient} (hq : q ∈ SBase.childClosed δ C.ε) :
    C.G q ∈ range (FiniteChildOuterCollar.collar sign) := by
  obtain ⟨o,ho,hG⟩ := C.coordinates.1 q hq
  have hR := FiniteKinkPorts.outerRadius_pos n
  let z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius n) :=
    ⟨FiniteKinkPorts.outerRadius n • eArg q.1.re,by
      rw [mem_sphere_zero_iff_norm,norm_smul,eArg_norm,mul_one,Real.norm_eq_abs,abs_of_pos hR]⟩
  let t : unitInterval := ⟨q.1.im,hq.1,by linarith [hq.2.1,C.ε_small]⟩
  refine ⟨((z,o.2),t),?_⟩
  rw [hG]
  apply congrArg (FiniteKinkPlumbing.outsideInclusion sign)
  apply Prod.ext
  · apply Subtype.ext
    have hb : (o.1 : ℂ) = (FiniteKinkPorts.outerRadius n-q.1.im) • eArg q.1.re := congrArg Prod.fst ho
    change (1-q.1.im/FiniteKinkPorts.outerRadius n) •
      (FiniteKinkPorts.outerRadius n • eArg q.1.re) = (o.1 : ℂ)
    rw [hb,smul_smul]
    congr 1
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hR.ne']
  · rfl

theorem child_ne_attach {n : ℕ} (sign : Fin n → Bool) {δ : ℝ} (C : ChildHalf sign δ)
    {q : Ambient} (hq : q ∈ SBase.childClosed δ C.ε)
    (count : Fin n → ℕ) (k : Fin n) (a : FiniteKinkPorts.OuterTorus (count k)) :
    C.G q ≠ CoreFramedTubeBridge.explicitAttachMap sign count k a := by
  intro he
  have ht : CoreFramedTubeBridge.explicitAttachMap sign count k a ∈ range (ExplicitFiniteGeneratorTubes.tube sign k) :=
    ⟨_,rfl⟩
  exact disjoint_left.mp (ExplicitFiniteGeneratorTubes.disjoint_tube_outerCollar sign k)
    (he.symm ▸ ht) (child_mem_outerCollar sign C hq)
end Poincare4D.SBA5.R2
