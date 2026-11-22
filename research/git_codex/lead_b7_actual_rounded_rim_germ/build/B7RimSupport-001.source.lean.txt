import B7RimEmbedding
import B7GraftStage
import SSLeafCarrier

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
namespace Poincare4D.B7RimGerm
open FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex rootVertex_unique childCount)
open PlacementContractR3 (Stage RootTorus rootMark blockIn)
open CassonDesignRealization.ArbitraryTree (isClosedEmbedding_nodeBlock)
open GlobalSelfPlumbing (Ambient)
open SmoothStageLead SSRimCharts
open SSLeafCrossing (crossingSrc crossingSrc_model)

section Relative
variable {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
  {s' : SeamIndex S n} {s : SeamIndex Q m}

private theorem parentMark_not_rootMark {T : LevelTree} {k : ℕ} (t : SeamIndex T k)
    (ht : t.d = 0) (x : FiniteKinkPorts.OuterTorus t.count) :
    t.parentMark x ∉ range (rootMark T k) := by
  obtain ⟨d,hd,w⟩ := t
  change d = 0 at ht
  subst d
  have read (a : PortIndex T 0) :
      blockIn T k 0 (Nat.zero_le _) a.1
        (CoreFramedTubeBridge.explicitAttachMap (T.sign 0 a.1)
          (fun _ => T.kinkCount 1 w) a.2 x) ∉ range (rootMark T k) := by
    rcases a with ⟨v,p⟩
    have hv := rootVertex_unique T v
    subst v
    rintro ⟨y,hy⟩
    apply SSLeafCarrier.correctedMark_ne_attach (T.sign 0 (rootVertex T))
      (fun _ => T.kinkCount 1 w) p y x
    exact (isClosedEmbedding_nodeBlock T 0 (rootVertex T)).injective (congrArg Subtype.val hy)
  exact read (T.children 0 w)

private theorem seam_not_rootMark {T : LevelTree} {k : ℕ} {A : StageBase T k} {t : SeamIndex T k}
    (D : SeamCollar A t) (ht : t.d = 0) {q : Ambient}
    (hq : q ∈ seamModel t.delta D.ε) (hσ : q.1.im = 0) (hρ : ‖q.2‖ ≤ t.delta) :
    D.Γ q ∉ range (rootMark T k) := by
  obtain ⟨x,_,_,hx⟩ := D.seam q hq hσ hρ
  rw [hx, SSLeafCarrier.childMark_eq_parentMark]
  exact parentMark_not_rootMark t ht x

/-- The actual normal-zero section of the chosen collar window. -/
def normalZeroSection {T : LevelTree} {k : ℕ} {A : StageBase T k} {t : SeamIndex T k}
    (D : SeamCollar A t) : Set (Stage T k) :=
  D.Γ '' (seamModel t.delta D.ε ∩ {q | q.2 = 0})

theorem source_avoids_normalZero (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
    (x : sourceDomain C' C τ θ r c) : (x : Stage S n) ∉ normalZeroSection C' := by
  have hx := x.property.1
  rw [rimChart_source] at hx
  obtain ⟨q,hq,hread⟩ := hx
  rintro ⟨z,hz,he⟩
  have hh := (C'.inj q hq.1.1 z hz.1 (hread.trans he.symm)).1
  exact rimSrc_normal_ne_zero C' hq (hh.symm.trans hz.2)

theorem target_avoids_normalZero (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
    (x : sourceDomain C' C τ θ r c) : localMap C' C τ θ r c x ∉ normalZeroSection C := by
  let q := targetModel C' C τ θ r c x
  have hq := (crossingSrc_model C τ (targetModel_mem C' C τ θ r c x)).1
  have hpos : 0 < targetRadius r c (rimChart C' τ θ x).val := x.property.2.1.1
  have hn : ‖q.2‖ = targetRadius r c (rimChart C' τ θ x).val := norm_polar hpos.le _
  have hnz : q.2 ≠ 0 := norm_pos_iff.mp (hn.symm ▸ hpos)
  rintro ⟨z,hz,he⟩
  have hh := (C.inj q hq z hz.1 he.symm).1
  exact hnz (hh.symm.trans hz.2)

/-- At depth zero the local source and target supports may both be chosen
away from the original negative marks and the actual normal-zero sections. -/
theorem exists_relative_support (C' : SeamCollar B' s') (C : SeamCollar B s)
    (hs' : s'.d = 0) (hs : s.d = 0) (τ θ r c : ℝ)
    (hr : 0 < r) (hrs : r < s.delta) (hc : c ≠ 0) :
    ∃ U : Set (Stage S n), IsOpen U ∧ C'.Γ (rimPoint s'.delta τ θ) ∈ U ∧
      ∃ hU : U ⊆ sourceDomain C' C τ θ r c, ∀ x (hx : x ∈ U),
        x ∉ range (rootMark S n) ∧ x ∉ normalZeroSection C' ∧
        localMap C' C τ θ r c ⟨x,hU hx⟩ ∉ range (rootMark Q m) ∧
        localMap C' C τ θ r c ⟨x,hU hx⟩ ∉ normalZeroSection C := by
  let D := sourceDomain C' C τ θ r c
  let f : Stage S n → Stage Q m := fun x => C.Γ (forward r c (rimChart C' τ θ x).val)
  let x₀ := C'.Γ (rimPoint s'.delta τ θ)
  have hx : x₀ ∈ D := rimPoint_mem_domain C' C τ θ r c hr hrs
  have hcont : ContinuousOn f D :=
    continuousOn_iff_continuous_domRestrict.mpr (localMap_embedding C' C τ θ r c hc).continuous
  have hS : IsClosed (range (rootMark S n)) := (isCompact_range (rootMark S n).continuous).isClosed
  have hQ : IsClosed (range (rootMark Q m)) := (isCompact_range (rootMark Q m).continuous).isClosed
  let U := (D ∩ f ⁻¹' (range (rootMark Q m))ᶜ) ∩ (range (rootMark S n))ᶜ
  have hU : IsOpen U := (hcont.isOpen_inter_preimage (sourceDomain_open C' C τ θ r c)
    hQ.isOpen_compl).inter hS.isOpen_compl
  have hrho : ‖(rimPoint s'.delta τ θ).2‖ = s'.delta :=
    norm_polar (lt_trans C'.ε_pos C'.ε_lt).le θ
  have hxS : x₀ ∉ range (rootMark S n) :=
    seam_not_rootMark C' hs' (rimPoint_mem C' τ θ).1.1 (Complex.ofReal_im τ) hrho.le
  have hq : rimPoint r τ θ ∈ seamModel s.delta C.ε := by
    have hw := (rimCoordinates_mem_window C τ θ r c hr hrs).2
    change forward r c (rimCoordinates τ θ) ∈ crossingSrc C τ at hw
    rw [forward_rimCoordinates] at hw
    exact (crossingSrc_model C τ hw).1
  have hxQ : f x₀ ∉ range (rootMark Q m) := by
    change C.Γ (forward r c (rimChart C' τ θ x₀).val) ∉ _
    rw [rimPoint_chart C' τ θ, forward_rimCoordinates]
    exact seam_not_rootMark C hs hq (Complex.ofReal_im τ) ((norm_polar hr.le θ).trans_le hrs.le)
  refine ⟨U,hU,⟨⟨hx,hxQ⟩,hxS⟩,fun _ h => h.1.1,?_⟩
  intro x hx
  exact ⟨hx.2,source_avoids_normalZero C' C τ θ r c ⟨x,hx.1.1⟩,hx.1.2,
    target_avoids_normalZero C' C τ θ r c ⟨x,hx.1.1⟩⟩

end Relative

section Graft
open B7GraftSource (tree vertex rootPortEquiv children_root kinkCount_vertex)

def originalPortSeam (Q : LevelTree) (m : ℕ) (a : PortIndex Q 0) : SeamIndex Q (m+1) :=
  ⟨0,Nat.zero_lt_succ _,(Q.children 0).symm a⟩

def graftPortSeam (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (n : ℕ) (a : PortIndex Q 0) :
    SeamIndex (tree Q T) (n+1) :=
  ⟨0,Nat.zero_lt_succ _,vertex Q T a 0 (rootVertex (T a))⟩

theorem graftPortSeam_radius (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (m n : ℕ)
    (a : PortIndex Q 0) : (graftPortSeam Q T n a).delta = (originalPortSeam Q m a).delta := by
  let rad (p : PortIndex Q 0) := ExplicitFiniteGeneratorTubes.radius (Q.sign 0 p.1) p.2
  change rad ((tree Q T).children 0 (vertex Q T a 0 (rootVertex (T a)))) =
    rad (Q.children 0 ((Q.children 0).symm a))
  rw [children_root, Equiv.apply_symm_apply]
  rfl

/-- The actual local map can be taken on the very graft source and the original
host seam selected by the same original port. -/
theorem graftPort_localEmbedding (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (m n : ℕ)
    (a : PortIndex Q 0) {B' : StageBase (tree Q T) (n+1)} {B : StageBase Q (m+1)}
    (C' : SeamCollar B' (graftPortSeam Q T n a)) (C : SeamCollar B (originalPortSeam Q m a))
    (τ θ r c : ℝ) (hr : 0 < r) (hrs : r < (originalPortSeam Q m a).delta) (hc : 0 < c) :
    C'.Γ (rimPoint (graftPortSeam Q T n a).delta τ θ) ∈ sourceDomain C' C τ θ r c ∧
      IsOpen (sourceDomain C' C τ θ r c) ∧ IsEmbedding (localMap C' C τ θ r c) :=
  ⟨rimPoint_mem_domain C' C τ θ r c hr hrs, sourceDomain_open C' C τ θ r c,
    localMap_embedding C' C τ θ r c hc.ne'⟩

end Graft
end Poincare4D.B7RimGerm
