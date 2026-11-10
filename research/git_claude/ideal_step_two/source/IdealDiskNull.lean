import IdealDiskNullTarget
import IdealStepOne
import DiskShrink

/-!
# Step 2 for a path design: the images of the disks in the Step 1 quotient (proof)

Proof of the frozen `idealDiskNullTarget`.

* Injectivity on the union of the disks: two points with one image lie in one piece of every stage, and an element
  of the decomposition contains at most one point of the disks (`one_disk_point`).
* Disjoint images: injectivity and the disjointness of the placed disks (`idealDiskDisjoint_holds`).
* Nullity: a disk over a word longer than `n` lies in one piece of depth `n` (`disk_subset_piece`: the capsule of a
  longer path lies in the open tube of its ancestor, and the heights of the disk lie in the cell of its word); the
  images of the components of deep stages are small (`DefiningSequenceData.small`, from `idealStepOne_holds`); and
  there are finitely many disks over words of length at most `n`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set
open Poincare4D.BingShrinking (DefiningSequenceData)
open Poincare4D.BingShrinking.Whitehead (stageT Ambient spanMap spanDomain truncDisk truncDisk_subset_spanDomain)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

variable {P : List Bool → Set (List Step)} {ρ ε κ : List Bool → ℝ} {W : List Bool → List Step → ℝ}
  {θ : List Bool → List Step → ℝ × ℝ → ℝ}

/-- A disk over a word longer than `n` lies in one piece of depth `n`. -/
theorem disk_subset_piece (hP : IsPathDesign P) (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e)
    (hF : IsDiskFamily P ρ ε κ W θ) {e : List Bool} {p : List Step} (hp : p ∈ P e) {n : ℕ}
    (hn : n < e.length) : ∃ q ∈ P (e.take n), placedDisk p (θ e p) ⊆ piece4 (e.take n) q := by
  have hw : e.drop n ≠ [] := by
    intro h
    have h1 := congrArg List.length h
    rw [List.length_drop, List.length_nil] at h1
    omega
  have hp' : p ∈ P (e.take n ++ e.drop n) := by
    rw [List.take_append_drop]
    exact hp
  obtain ⟨q, hq, r, hpr, hr, -⟩ := hP.ancestor (e.take n) (e.drop n) p hp'
  refine ⟨q, hq, ?_⟩
  intro X hX
  obtain ⟨x, hx, rfl⟩ := mem_placedDisk hX
  have hxd := truncDisk_subset_spanDomain 2 hx
  have h1 : placeOf p (spanMap x) ∈ pathMap q '' openT := by
    rw [hpr]
    exact (later_capsule q r (hr hw)).1 ⟨_, ⟨x, hxd, rfl⟩, rfl⟩
  have h2 : placeOf p (spanMap x) ∈ pathMap q '' stageT := image_mono openT_subset_stageT h1
  exact ⟨h2, cellN_take_subset e n (disk_height_mem_cellN hρ hF hp x)⟩

/-- **The images of the disks in the Step 1 quotient: injectivity, disjointness, nullity.** -/
theorem idealDiskNull_holds : idealDiskNullTarget := by
  intro P hP hne ρ ε κ W θ hρ hF Q _ π hπ
  have hinj : InjOn π (⋃ e : List Bool, ⋃ p ∈ P e, placedDisk p (θ e p)) := by
    intro x hx y hy hxy
    rcases (hπ.2.2.2 x y).1 hxy with h | h
    · exact h
    · exact one_disk_point hP hne hρ hF h hx hy
  refine ⟨hinj, ?_, ?_⟩
  · intro e p hp e' p' hp' hne'
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
    have hxU : x ∈ ⋃ e : List Bool, ⋃ p ∈ P e, placedDisk p (θ e p) :=
      mem_iUnion.2 ⟨e, mem_iUnion₂.2 ⟨p, hp, hx⟩⟩
    have hx'U : x' ∈ ⋃ e : List Bool, ⋃ p ∈ P e, placedDisk p (θ e p) :=
      mem_iUnion.2 ⟨e', mem_iUnion₂.2 ⟨p', hp', hx'⟩⟩
    have heq : x' = x := hinj hx'U hxU hxx'
    rw [heq] at hx'
    exact Set.disjoint_left.1 ((idealDiskDisjoint_holds P hP hne ρ ε κ W θ hρ hF).2 e p hp e' p' hp' hne')
      hx hx'
  · intro δ hδ
    obtain ⟨hdef, -⟩ := (idealStepOne_holds P hP).2 π hπ
    obtain ⟨n, hn⟩ := hdef.small δ hδ
    have hfin : {i : List Bool × List Step | i.1.length ≤ n ∧ i.2 ∈ P i.1}.Finite := by
      have h : (⋃ m ∈ {m : ℕ | m ≤ n}, stageIdx P m).Finite :=
        (finite_le_nat n).biUnion fun m _ => finite_stageIdx hP m
      refine h.subset ?_
      rintro ⟨e, p⟩ ⟨h1, h2⟩
      exact mem_biUnion (show e.length ∈ {m : ℕ | m ≤ n} from h1) ⟨rfl, h2⟩
    refine hfin.subset ?_
    rintro ⟨e, p⟩ ⟨hp, x, hx, x', hx', hd⟩
    refine ⟨?_, hp⟩
    by_contra hlen
    have hlen' : n < e.length := not_le.1 hlen
    obtain ⟨q, hq, hsub⟩ := disk_subset_piece hP hρ hF hp hlen'
    have hl : (e.take n).length = n := by
      rw [List.length_take]
      exact min_eq_left hlen'.le
    have hxs : x ∈ stage4 P n := mem_stage4.2 ⟨e.take n, hl, q, hq, hsub hx⟩
    have hcomp : x' ∈ connectedComponentIn (stage4 P n) x :=
      (isConnected_piece4 (e.take n) q).isPreconnected.subset_connectedComponentIn (hsub hx)
        (fun Y hY => mem_stage4.2 ⟨e.take n, hl, q, hq, hY⟩) (hsub hx')
    exact absurd (hn x hxs x' hcomp) (not_lt.2 hd)

end Poincare4D.IdealDesign
