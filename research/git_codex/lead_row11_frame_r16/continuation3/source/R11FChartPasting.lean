import R11FReturnedInterior

noncomputable section

namespace Poincare4D.R11F

open Set Function Filter Topology TopologicalSpace

open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A local normal-product chart is a homeomorphism on an open patch.
Agreement on both domains gives a single-valued chart and inverse. -/
structure CompatibleCharts (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] where
  patch : ℕ → OpenPartialHomeomorph X Y
  agree : ∀ i j x, x ∈ (patch i).source → x ∈ (patch j).source → patch i x = patch j x
  inverse_agree : ∀ i j y, y ∈ (patch i).target → y ∈ (patch j).target →
    (patch i).symm y = (patch j).symm y

namespace CompatibleCharts

variable (A : CompatibleCharts X Y)

private def chooseForward (x : X) : Y := by
  classical
  exact if h : ∃ i, x ∈ (A.patch i).source then A.patch h.choose x else A.patch 0 x

private def chooseInverse (y : Y) : X := by
  classical
  exact if h : ∃ i, y ∈ (A.patch i).target then (A.patch h.choose).symm y else (A.patch 0).symm y

private theorem chooseForward_eq (i : ℕ) {x : X} (hx : x ∈ (A.patch i).source) :
    A.chooseForward x = A.patch i x := by
  classical
  let h : ∃ i, x ∈ (A.patch i).source := ⟨i,hx⟩
  rw [chooseForward,dite_eq_left h]
  exact A.agree _ _ _ h.choose_spec hx

private theorem chooseInverse_eq (i : ℕ) {y : Y} (hy : y ∈ (A.patch i).target) :
    A.chooseInverse y = (A.patch i).symm y := by
  classical
  let h : ∃ i, y ∈ (A.patch i).target := ⟨i,hy⟩
  rw [chooseInverse,dite_eq_left h]
  exact A.inverse_agree _ _ _ h.choose_spec hy

/-- Paste the transitions only after they agree as whole charts, including the
off-zero normal coordinates. -/
def paste : OpenPartialHomeomorph X Y where
  toFun := A.chooseForward
  invFun := A.chooseInverse
  source := ⋃ i, (A.patch i).source
  target := ⋃ i, (A.patch i).target
  map_source' := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [A.chooseForward_eq i hi]
    exact mem_iUnion.mpr ⟨i,(A.patch i).map_source hi⟩
  map_target' := by
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    rw [A.chooseInverse_eq i hi]
    exact mem_iUnion.mpr ⟨i,(A.patch i).map_target hi⟩
  left_inv' := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [A.chooseForward_eq i hi,A.chooseInverse_eq i ((A.patch i).map_source hi)]
    exact (A.patch i).left_inv hi
  right_inv' := by
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    rw [A.chooseInverse_eq i hi,A.chooseForward_eq i ((A.patch i).map_target hi)]
    exact (A.patch i).right_inv hi
  open_source := isOpen_iUnion (fun i => (A.patch i).open_source)
  open_target := isOpen_iUnion (fun i => (A.patch i).open_target)
  continuousOn_toFun := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have hn := (A.patch i).open_source.mem_nhds hi
    have hc := (A.patch i).continuousOn.continuousAt hn
    have he : A.patch i =ᶠ[𝓝 x] A.chooseForward :=
      Filter.mem_of_superset hn (fun _ hy => (A.chooseForward_eq i hy).symm)
    exact (hc.congr he).continuousWithinAt
  continuousOn_invFun := by
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    have hn := (A.patch i).open_target.mem_nhds hi
    have hc := (A.patch i).symm.continuousOn.continuousAt hn
    have he : (A.patch i).symm =ᶠ[𝓝 y] A.chooseInverse :=
      Filter.mem_of_superset hn (fun _ hx => (A.chooseInverse_eq i hx).symm)
    exact (hc.congr he).continuousWithinAt

theorem paste_eq (i : ℕ) {x : X} (hx : x ∈ (A.patch i).source) :
    A.paste x = A.patch i x := A.chooseForward_eq i hx

theorem paste_symm_eq (i : ℕ) {y : Y} (hy : y ∈ (A.patch i).target) :
    A.paste.symm y = (A.patch i).symm y := A.chooseInverse_eq i hy

/-- A chart can be treated as a compatible atlas with repeated identical patches. -/
def singleton (e : OpenPartialHomeomorph X Y) : CompatibleCharts X Y :=
  ⟨fun _ => e,fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩

theorem singleton_paste_source (e : OpenPartialHomeomorph X Y) :
    (singleton e).paste.source = e.source := by
  change (⋃ _ : ℕ, e.source) = e.source
  ext x
  exact ⟨fun h => (mem_iUnion.mp h).choose_spec, fun h => mem_iUnion.mpr ⟨0,h⟩⟩

end CompatibleCharts
end Poincare4D.R11F
