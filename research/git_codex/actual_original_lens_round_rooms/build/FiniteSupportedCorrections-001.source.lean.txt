import OriginalFiniteCenters
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Manifold
namespace Poincare4D.ActualOriginalLensRoundRooms
open ActualFiniteRoundRoomTransport

theorem supported_mapsTo_own_room {V : Set ℂ} (F : Supported V) : MapsTo F.f V V := by
  intro x hx
  by_contra hn
  have hnot : F.f x ∉ F.carrier := fun hh => hn (F.inside hh)
  have hf : x = F.f x := by simpa using F.outside_inv hnot
  exact hn (hf ▸ hx)

theorem supported_fixes_outside_room {V : Set ℂ} (F : Supported V) {x : ℂ}
    (hx : x ∉ V) : F.f x = x := F.outside (fun h => hx (F.inside h))

def supportedCorrectionFold {ι : Type*} {V : ι → Set ℂ} {U : Set ℂ}
    (F : ∀ i, Supported (V i)) (hVU : ∀ i, V i ⊆ U) (t : List ι) : Supported U :=
  t.foldr (fun i G => (F i |>.mono (hVU i)).trans G) (Supported.refl U)

theorem correctionFold_fix_other {ι : Type*} [DecidableEq ι]
    {V : ι → Set ℂ} {U : Set ℂ} (F : ∀ i, Supported (V i)) (hVU : ∀ i, V i ⊆ U)
    (hdis : Pairwise (fun i j => Disjoint (V i) (V j)))
    (t : List ι) (i : ι) (hi : i ∉ t) {x : ℂ} (hx : x ∈ V i) :
    (supportedCorrectionFold F hVU t).f x = x := by
  induction t with
  | nil => rfl
  | cons j t ih =>
    have hij : i ≠ j := fun h => hi (List.mem_cons.mpr (Or.inl h))
    have hxt : x ∉ V j := fun h => Set.disjoint_left.mp (hdis hij) hx h
    change (supportedCorrectionFold F hVU t).f ((F j).f x) = x
    rw [supported_fixes_outside_room (F j) hxt]
    exact ih (fun h => hi (List.mem_cons.mpr (Or.inr h)))

theorem correctionFold_eq_on_room {ι : Type*} [DecidableEq ι]
    {V : ι → Set ℂ} {U : Set ℂ} (F : ∀ i, Supported (V i)) (hVU : ∀ i, V i ⊆ U)
    (hdis : Pairwise (fun i j => Disjoint (V i) (V j)))
    (t : List ι) (ht : t.Nodup) (i : ι) (hi : i ∈ t) {x : ℂ} (hx : x ∈ V i) :
    (supportedCorrectionFold F hVU t).f x = (F i).f x := by
  induction t with
  | nil => simp at hi
  | cons j t ih =>
    change (supportedCorrectionFold F hVU t).f ((F j).f x) = (F i).f x
    rcases List.mem_cons.mp hi with hij | hit
    · subst j
      exact correctionFold_fix_other F hVU hdis t i (List.nodup_cons.mp ht).1
        (supported_mapsTo_own_room (F i) hx)
    · by_cases hij : i = j
      · subst j
        exact False.elim ((List.nodup_cons.mp ht).1 hit)
      · have hxj : x ∉ V j := fun h => Set.disjoint_left.mp (hdis hij) hx h
        rw [supported_fixes_outside_room (F j) hxj]
        exact ih (List.nodup_cons.mp ht).2 hit

/-- A genuine finite composition retains every full room equation and one compact support. -/
theorem finite_disjoint_supported_corrections {ι : Type*} [Fintype ι]
    {V : ι → Set ℂ} {U : Set ℂ} (F : ∀ i, Supported (V i))
    (hVU : ∀ i, V i ⊆ U) (hdis : Pairwise (fun i j => Disjoint (V i) (V j))) :
    ∃ G : Supported U, ∀ i, EqOn G.f (F i).f (V i) := by
  classical
  let t := (Finset.univ : Finset ι).toList
  refine ⟨supportedCorrectionFold F hVU t, ?_⟩
  intro i x hx
  exact correctionFold_eq_on_room F hVU hdis t (Finset.nodup_toList _)
    i (by simp [t]) hx
end Poincare4D.ActualOriginalLensRoundRooms
