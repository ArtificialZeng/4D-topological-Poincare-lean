import ActualEndStandardTubeBasis

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Filter Function
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualSignedRamifiedDesignBridge (Parameters)
open ActualDesignComplement (standardEnds)
open ActualDepthDesign (stdPath stdTubes continuous_stdPath disjoint_stdPath stdPath_succ)
open ActualDesignComponents (std_child_interior)
open CassonGeometricControl (End)

def UnarySignedTail (T : LevelTree) (b : End T) (d : ℕ) : Prop :=
  ∀ n ≥ d, T.kinkCount n (b.val n) = 1

theorem signedTube_antitone (T : LevelTree) (b : End T) :
    Antitone (signedTube T b) :=
  antitone_nat_of_succ_le fun n => (signedTube_succ_interior T b n).trans interior_subset

theorem signedTube_compact (T : LevelTree) (b : End T) (n : ℕ) :
    IsCompact (signedTube T b n) :=
  isCompact_range (continuous_stdPath T n _)

/-- A vertex over the same parent on the actual unary tail is the genuine
next address of the selected branch. -/
theorem successor_eq_of_unary {T : LevelTree} {b : End T} {n : ℕ}
    (hu : T.kinkCount n (b.val n) = 1) (w : Vertex T (n+1))
    (hw : (T.children n w).1 = b.val n) : w = b.val (n+1) := by
  apply (T.children n).injective
  have hparent : (T.children n w).1 = (T.children n (b.val (n+1))).1 := hw.trans (b.property n).symm
  generalize h₁ : T.children n w = p at hw hparent ⊢
  generalize h₂ : T.children n (b.val (n+1)) = q at hparent ⊢
  rcases p with ⟨v,k⟩
  rcases q with ⟨v',k'⟩
  change v = v' at hparent
  subst v'
  change v = b.val n at hw
  subst v
  have hsub : Subsingleton (Fin (T.kinkCount n (b.val n))) := by
    rw [hu]
    infer_instance
  rw [@Subsingleton.elim _ hsub k k']

/-- The signed tube beginning at an eventual unary level contains exactly
one end fiber. The original sibling exclusion uses the actual port order. -/
theorem standardEnds_inter_signedTube_eq {T : LevelTree} {b : End T} {d : ℕ}
    (hu : UnarySignedTail T b d) :
    standardEnds T ∩ signedTube T b d = ⋂ n, signedTube T b n := by
  ext x
  constructor
  · rintro ⟨hx,hd⟩
    have hdeep (k : ℕ) : x ∈ signedTube T b (d+k) := by
      induction k with
      | zero => exact hd
      | succ k hk =>
        have hxn : x ∈ stdTubes T (d+k+1) := mem_iInter.mp hx (d+k+1)
        obtain ⟨w,hw⟩ := mem_iUnion.mp hxn
        have hi := std_child_interior T (d+k) w hw
        have hparent : (T.children (d+k) w).1 = b.val (d+k) := by
          by_contra hne
          exact disjoint_left.mp (disjoint_stdPath T (d+k) hne) (interior_subset hi) hk
        have he := successor_eq_of_unary (hu (d+k) (Nat.le_add_right d k)) w hparent
        rw [he] at hw
        exact hw
    apply mem_iInter.mpr
    intro n
    by_cases hn : n ≤ d
    · exact signedTube_antitone T b hn hd
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hn)
      rw [hk]
      exact hdeep k
  · intro hx
    have hh := mem_iInter.mp hx
    exact ⟨mem_iInter.mpr fun n => mem_iUnion.mpr ⟨b.val n,hh n⟩,hh d⟩

/-- A genuine closed shell containing the two physical boundary tori. -/
def signedClosedShell (T : LevelTree) (b : End T) (n : ℕ) : Set Parameters :=
  signedTube T b n \ interior (signedTube T b (n+1))

/-- A finite consecutive region between the outer and inner tori. -/
def signedFiniteShell (T : LevelTree) (b : End T) (d e : ℕ) : Set Parameters :=
  signedTube T b d \ interior (signedTube T b (d+e+1))

theorem isCompact_signedClosedShell (T : LevelTree) (b : End T) (n : ℕ) :
    IsCompact (signedClosedShell T b n) :=
  (signedTube_compact T b n).diff isOpen_interior

theorem signedFiniteShell_succ (T : LevelTree) (b : End T) (d e : ℕ) :
    signedFiniteShell T b d (e+1) =
      signedFiniteShell T b d e ∪ signedClosedShell T b (d+e+1) := by
  ext x
  constructor
  · intro hx
    by_cases h : x ∈ interior (signedTube T b (d+e+1))
    · exact Or.inr ⟨interior_subset h,hx.2⟩
    · exact Or.inl ⟨hx.1,h⟩
  · rintro (hx | hx)
    · exact ⟨hx.1,fun h => hx.2
        (interior_mono (signedTube_antitone T b (Nat.le_succ (d+e+1))) h)⟩
    · exact ⟨signedTube_antitone T b (by omega) hx.1,hx.2⟩

theorem signedFiniteShell_eq_union (T : LevelTree) (b : End T) (d e : ℕ) :
    signedFiniteShell T b d e = ⋃ k : Fin (e+1), signedClosedShell T b (d+k.val) := by
  induction e with
  | zero =>
    ext x
    rw [mem_iUnion]
    constructor
    · exact fun h => ⟨0,h⟩
    · rintro ⟨k,h⟩
      have hk : k.val = 0 := by omega
      rw [hk] at h
      exact h
  | succ e he =>
    rw [signedFiniteShell_succ,he]
    ext x
    simp only [mem_union,mem_iUnion]
    constructor
    · rintro (⟨k,hk⟩ | hx)
      · exact ⟨⟨k.val,by omega⟩,hk⟩
      · exact ⟨⟨e+1,by omega⟩,show x ∈ signedClosedShell T b (d+(e+1)) from
          by rw [← Nat.add_assoc]; exact hx⟩
    · rintro ⟨k,hk⟩
      by_cases h : k.val < e+1
      · exact Or.inl ⟨⟨k.val,h⟩,hk⟩
      · have hval : k.val = e+1 := by omega
        rw [hval,← Nat.add_assoc] at hk
        exact Or.inr hk

/-- A compact set disjoint from the actual complete fiber already misses
one whole later closed tube, with arbitrarily large chosen depth. -/
theorem exists_deep_signedTube_disjoint_compact {T : LevelTree} {b : End T}
    {K : Set Parameters} (hK : IsCompact K) (hdis : Disjoint K (⋂ n, signedTube T b n))
    (d : ℕ) : ∃ n ≥ d, Disjoint K (signedTube T b n) := by
  have hi : (⋂ n, signedTube T b n) ⊆ Kᶜ := by
    intro x hx h
    exact disjoint_left.mp hdis h hx
  have hc := signedTube_compact T b
  have hanti := signedTube_antitone T b
  obtain ⟨n,hn⟩ := exists_subset_nhds_of_isCompact' (V := signedTube T b)
    (fun i j => ⟨max i j,hanti (le_max_left i j),hanti (le_max_right i j)⟩) hc
    (fun n => (hc n).isClosed) (hK.isClosed.isOpen_compl.mem_nhdsSet.mpr hi)
  refine ⟨max n d,le_max_right _ _,?_⟩
  exact disjoint_left.mpr (fun x hx hy => hn (hanti (le_max_left _ _) hy) hx)

end Poincare4D.ActualFrontier
