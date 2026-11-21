import H2FC1ReturnR31
import H2FC1WallTrackR31
import H2FC1FixedShellR3

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}

/-- One bound for the whole literal inclusion map in degree three. No
finite generation or choice of a relative class is needed to choose it. -/
theorem c1_shell_surjective_eventually_R31 (O : AnchoredOutput seed) (n : ℕ) :
    ∃ M : ℕ, ∀ m, M ≤ m → Surjective (C1ShellAtMapR3 O n m) := by
  let T := O.ends.raw.tail n
  let A := tailLower O.ends.raw n
  obtain ⟨K,hK,hret⟩ := c1_controlled_wall_return_R31 O n
  obtain ⟨M,hM⟩ := O.ends.raw.cofinal K hK
  refine ⟨M,?_⟩
  intro m hm
  let Y : Set T := Subtype.val ⁻¹' (interior (O.ends.raw.tail m))ᶜ
  let C : Set T := Subtype.val ⁻¹' K
  have ht : O.ends.raw.tail m ⊆ O.ends.raw.tail M :=
    antitone_nat_of_succ_le (fun k => (O.ends.raw.nested k).trans interior_subset) hm
  have hs : (Subtype.val ⁻¹' (O.ends.raw.tail M)ᶜ : Set T) ⊆ Y :=
    fun _ hx hy => hx (ht (interior_subset hy))
  have ho : IsOpen (Subtype.val ⁻¹' (O.ends.raw.tail M)ᶜ : Set T) :=
    (O.ends.raw.closed M).isOpen_compl.preimage continuous_subtype_val
  have hCY : C ⊆ interior Y := fun x hx => interior_maximal hs ho ((disjoint_left.mp hM) hx)
  have hY := relativeMap_surjective_of_return_R31 A C Y
    (hK.isClosed.preimage continuous_subtype_val) hCY hret 3
  let f : C(Y,C1ShellAtR3 O n m) :=
    ⟨fun x => ⟨x.val.val,⟨x.val.property,x.property⟩⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let hf : MapsTo f (Subtype.val ⁻¹' A : Set Y) (C1ShellAtLowerR3 O n m) := fun _ hx => hx
  let g := C1ShellAtInclusionR3 O n m
  let hg : MapsTo g (C1ShellAtLowerR3 O n m) A := fun _ hx => hx
  intro a
  obtain ⟨b,hb⟩ := hY a
  refine ⟨integralRelativeHomologyMap 3 f hf b,?_⟩
  change integralRelativeHomologyMap 3 g hg (integralRelativeHomologyMap 3 f hf b) = a
  rw [← LinearMap.comp_apply,← integralRelativeHomologyMap_comp]
  exact hb

def c1ShellThresholdR31 (O : AnchoredOutput seed) (n : ℕ) : ℕ :=
  Classical.choose (c1_shell_surjective_eventually_R31 O n)

theorem c1ShellThreshold_spec_R31 (O : AnchoredOutput seed) (n m : ℕ)
    (h : c1ShellThresholdR31 O n ≤ m) : Surjective (C1ShellAtMapR3 O n m) :=
  Classical.choose_spec (c1_shell_surjective_eventually_R31 O n) m h

/-- Sufficient explicit width check if a consumer already named its windows. -/
def C1WindowClearanceSupplyR31 {O : AnchoredOutput seed} (w : Windows O) : Prop :=
  ∀ i, c1ShellThresholdR31 O (w.first i) ≤ w.middle i

theorem c1_fixed_shell_of_clearance_R31 {O : AnchoredOutput seed} {w : Windows O}
    (h : C1WindowClearanceSupplyR31 w) : C1FixedShellSurjectiveSupplyR3 w :=
  fun i => c1ShellThreshold_spec_R31 O (w.first i) (w.middle i) (h i)

/-- A single choice of windows works for all classes on each selected tail.
The selection is structural recursion and satisfies the R3.1 E1 checks. -/
theorem c1_select_fixed_shells_R31 (O : AnchoredOutput seed) :
    ∃ w : Windows O, E1SelectionR2 w ∧ H6ConsecutiveWindows w ∧ C1FixedShellSurjectiveSupplyR3 w := by
  let k := O.ends.selected.index
  let advance (j : ℕ) := j + 2 * (c1ShellThresholdR31 O (k j) + 1) + 1
  let sel : ℕ → ℕ := Nat.rec 0 (fun _ j => advance j)
  have hstep (i : ℕ) : sel (i+1) = sel i + 2*(c1ShellThresholdR31 O (k (sel i))+1)+1 := rfl
  have hStrict : StrictMono sel := strictMono_nat_of_lt_succ (fun i => by rw [hstep]; omega)
  have hParity (i : ℕ) : sel i % 2 = i % 2 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change sel (i+1) % 2 = (i+1) % 2
      rw [hstep]
      omega
  let first (i : ℕ) := k (sel i)
  let finish (i : ℕ) := first (i+1)
  let w : Windows O := ⟨sel,fun i => finish i - 1,finish,first,finish⟩
  have gap (i : ℕ) : first i + 2 ≤ finish i :=
    (O.ends.selected.buffer (sel i)).trans
      (O.ends.selected.strict.monotone (Nat.succ_le_of_lt (hStrict (Nat.lt_succ_self i))))
  have width : C1WindowClearanceSupplyR31 w := by
    intro i
    have hb := O.ends.selected.strict.id_le (sel (i+1))
    change sel (i+1) ≤ finish i at hb
    rw [hstep] at hb
    change c1ShellThresholdR31 O (k (sel i)) ≤ finish i - 1
    omega
  refine ⟨w,⟨⟨hStrict,rfl,?_,?_,?_⟩,hParity⟩,fun _ => rfl,c1_fixed_shell_of_clearance_R31 width⟩
  · intro i
    change first i < finish i - 1 ∧ finish i - 1 < finish i ∧ Odd (finish i - (finish i - 1))
    have hi := gap i
    have h1 : finish i - (finish i - 1) = 1 := by omega
    rw [h1]
    exact ⟨by omega,by omega,⟨0,rfl⟩⟩
  · exact fun _ => ⟨le_rfl,le_rfl⟩
  · intro c
    exact ⟨c,fun i hi => hi.trans ((hStrict.id_le i).trans (O.ends.selected.strict.id_le (sel i)))⟩

/-- Name the checked window choice independently of a choice of basis. -/
def c1WindowsR31 (O : AnchoredOutput seed) : Windows O :=
  Classical.choose (c1_select_fixed_shells_R31 O)

theorem c1WindowsR31_checked (O : AnchoredOutput seed) :
    E1SelectionR2 (c1WindowsR31 O) ∧ H6ConsecutiveWindows (c1WindowsR31 O) ∧
    C1FixedShellSurjectiveSupplyR3 (c1WindowsR31 O) :=
  Classical.choose_spec (c1_select_fixed_shells_R31 O)

theorem c1Target_on_chosen_windows_R31 (O : AnchoredOutput seed)
    (G : ∀ i, CarriedBasis (c1WindowsR31 O) i) : C1Target (c1WindowsR31 O) G :=
  (c1Target_iff_fixed_shell_surjective_R3 G).2 (c1WindowsR31_checked O).2.2

end Poincare4D.H2F
