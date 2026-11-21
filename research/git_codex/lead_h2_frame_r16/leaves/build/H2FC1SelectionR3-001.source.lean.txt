import H2FC1WindowsR3

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition H2R5
open DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {O : AnchoredOutput seed} {w : Windows O}

theorem c1_shell_lift_mono_R3 (O : AnchoredOutput seed) {n m m' : ℕ} (hm : m ≤ m')
    (x : integralRelativeHomology 3 (C1ShellAtLowerR3 O n m)) :
    ∃ y, C1ShellAtMapR3 O n m' y = C1ShellAtMapR3 O n m x := by
  have htail : O.ends.raw.tail m' ⊆ O.ends.raw.tail m :=
    antitone_nat_of_succ_le (fun i => (O.ends.raw.nested i).trans interior_subset) hm
  let f : C(C1ShellAtR3 O n m,C1ShellAtR3 O n m') :=
    inc _ _ (fun _ h => ⟨h.1,fun h' => h.2 (interior_mono htail h')⟩)
  let hf : MapsTo f (C1ShellAtLowerR3 O n m) (C1ShellAtLowerR3 O n m') := fun _ h => h
  let g := C1ShellAtInclusionR3 O n m'
  let hg : MapsTo g (C1ShellAtLowerR3 O n m') (tailLower O.ends.raw n) := fun _ h => h
  refine ⟨integralRelativeHomologyMap 3 f hf x, ?_⟩
  change (integralRelativeHomologyMap 3 g hg)
    (integralRelativeHomologyMap 3 f hf x) = _
  rw [← LinearMap.comp_apply,← integralRelativeHomologyMap_comp]
  rfl

theorem c1Target_iff_fixed_window_threshold_R3 (G : ∀ i, CarriedBasis w i) :
    C1Target w G ↔ C1FixedWindowThresholdSupplyR3 w G := by
  constructor
  · intro h i
    refine ⟨w.middle i,le_rfl,?_⟩
    intro m hm k
    obtain ⟨x,hx⟩ := h i k
    obtain ⟨y,hy⟩ := c1_shell_lift_mono_R3 O hm x
    exact ⟨y,hy.trans hx⟩
  · exact c1Target_of_fixed_window_threshold_R3

/-- Open finite-basis producer on the actual tail groups. The compact-pair
comparison determines a geometric place to construct it. -/
def C1TailBasisSupplyR3 (O : AnchoredOutput seed) : Prop :=
  ∀ n, ∃ r : ℕ, Nonempty (Module.Basis (Fin r) ℤ
    (integralRelativeHomology 3 (tailLower O.ends.raw n)))

/-- If the windows can be selected after choosing the finite bases, no
further lift hypothesis is needed. This numerical thinning respects the
frozen E1 parity, consecutive cuts, and the odd Q width. -/
theorem c1_select_windows_of_tail_basis_R3 (O : AnchoredOutput seed)
    (h : C1TailBasisSupplyR3 O) :
    ∃ w : Windows O, ∃ G : ∀ i, CarriedBasis w i,
      E1SelectionR2 w ∧ H6ConsecutiveWindows w ∧ C1Target w G := by
  classical
  choose r bs using h
  let b (n : ℕ) := Classical.choice (bs n)
  choose threshold lifting using fun n =>
    c1_tail_finite_classes_eventually_lift_R3 O n (r n) (b n)
  let k := O.ends.selected.index
  let advance (j : ℕ) := j + 2 * (threshold (k j) + 1) + 1
  let sel : ℕ → ℕ := Nat.rec 0 (fun _ j => advance j)
  have hsSucc (i : ℕ) : sel (i+1) = sel i + 2*(threshold (k (sel i))+1)+1 := rfl
  have hStrict : StrictMono sel := strictMono_nat_of_lt_succ (fun i => by
    rw [hsSucc]
    omega)
  have hParity (i : ℕ) : sel i % 2 = i % 2 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change sel (i+1) % 2 = (i+1) % 2
      rw [hsSucc]
      omega
  let first (i : ℕ) := k (sel i)
  let finish (i : ℕ) := first (i+1)
  let w : Windows O := ⟨sel,fun i => finish i - 1,finish,first,finish⟩
  let G (i : ℕ) : CarriedBasis w i := ⟨r (first i),b (first i)⟩
  have gap (i : ℕ) : first i + 2 ≤ finish i := by
    have hb := O.ends.selected.buffer (sel i)
    have hm := O.ends.selected.strict.monotone (Nat.succ_le_of_lt (hStrict (Nat.lt_succ_self i)))
    exact hb.trans hm
  have width (i : ℕ) : threshold (first i) ≤ w.middle i := by
    have hb := O.ends.selected.strict.id_le (sel (i+1))
    change sel (i+1) ≤ finish i at hb
    rw [hsSucc] at hb
    change threshold (k (sel i)) ≤ finish i - 1
    omega
  refine ⟨w,G,⟨⟨hStrict,rfl,?_,?_,?_⟩,hParity⟩,fun _ => rfl,?_⟩
  · intro i
    change first i < finish i - 1 ∧ finish i - 1 < finish i ∧
      Odd (finish i - (finish i - 1))
    have hi := gap i
    have h1 : finish i - (finish i - 1) = 1 := by omega
    rw [h1]
    exact ⟨by omega,by omega,⟨0,rfl⟩⟩
  · exact fun _ => ⟨le_rfl,le_rfl⟩
  · intro c
    exact ⟨c,fun i hi => hi.trans ((hStrict.id_le i).trans
      (O.ends.selected.strict.id_le (sel i)))⟩
  · intro i k'
    exact lifting (first i) (w.middle i) (width i) k'

end Poincare4D.H2F
