
import RegularRayHomeomorphTransport
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`RegularRayHomeomorphTransport]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 liftIO <| IO.println s!"MAIN\t{env.header.mainModule}"
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 for idx in [:env.header.moduleNames.size] do
  let m := env.header.moduleNames[idx]!
  if targets.contains m then
   for ci in env.header.moduleData[idx]!.constants do
    let n := ci.name
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected safety {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{ci.isAxiom}\t{ci.isUnsafe}\t{ci.isPartial}\t{axs.toList}"
 let mut stored : Array Name := #[]
 let mut indexed : Array Name := #[]
 for idx in [:env.header.moduleNames.size] do
  if env.header.moduleNames[idx]! == `RegularRayHomeomorphTransport then
   for ci in env.header.moduleData[idx]!.constants do stored := stored.push ci.name
 for (n, _) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   if env.header.moduleNames[i.toNat]! == `RegularRayHomeomorphTransport then indexed := indexed.push n
 unless stored.size == indexed.size && stored.all indexed.contains do
  throwError "Native declaration coverage mismatch"
 liftIO <| IO.println s!"COVERAGE\t{stored.size}\t{indexed.size}"
open Set Topology LashofTubeAssembly.AnchoredFlatChartFamily
open RegularRayChart
-- exact literal images, including the WHOLE chart domain and tube
example {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {k : ℕ}
 (r : RegularRayChart M k) (H : M ≃ₜ N) (x : ℝ × EuclideanSpace ℝ (Fin k)) :
 (r.mapHomeomorph H).F x = H (r.F x) := rfl
example {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {k : ℕ}
 (r : RegularRayChart M k) (H : M ≃ₜ N) (t : Set.Ici (0 : ℝ)) :
 (r.mapHomeomorph H).ray t = H (r.ray t) := rfl
example {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {k : ℕ}
 (r : RegularRayChart M k) (H : M ≃ₜ N) :
 (r.mapHomeomorph H).center = H r.center := rfl
example {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {k : ℕ}
 (r : RegularRayChart M k) (H : M ≃ₜ N) :
 (r.mapHomeomorph H).chartDomain = H '' r.chartDomain :=
 mapHomeomorph_chartDomain r H
example {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {k : ℕ}
 (r : RegularRayChart M k) (H : M ≃ₜ N) :
 (r.mapHomeomorph H).tube = H '' r.tube := mapHomeomorph_tube r H
example {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {k : ℕ}
 (r : RegularRayChart M k) (H : M ≃ₜ N) :
 Set.range (r.mapHomeomorph H).F = H '' Set.range r.F := mapHomeomorph_range r H
-- generic arbitrary-index inverse-center + full-domain LF/disjointness consumer
example {M : Type*} [TopologicalSpace M] {ι : Type*}
 (H : M ≃ₜ M) (q : ι → M) (r : ι → RegularRayChart M 3)
 (hr : ∀ i, (r i).center = H (q i))
 (hLF : LocallyFinite fun i => (r i).chartDomain)
 (hd : ∀ i j, i ≠ j → Disjoint (r i).chartDomain (r j).chartDomain) :
 (∀ i, ((r i).mapHomeomorph H.symm).center = q i) ∧
 LocallyFinite (fun i => ((r i).mapHomeomorph H.symm).chartDomain) ∧
 (∀ i j, i ≠ j → Disjoint ((r i).mapHomeomorph H.symm).chartDomain
   ((r j).mapHomeomorph H.symm).chartDomain) :=
 ⟨fun i => mapHomeomorph_symm_center_of_eq (r i) H (q i) (hr i),
  locallyFinite_mapHomeomorph_chartDomain r H.symm hLF,
  disjoint_mapHomeomorph_chartDomain r H.symm hd⟩
-- full-domain (not tube-only) LF also transfers to tubes
example {M : Type*} [TopologicalSpace M] {ι : Type*}
 (H : M ≃ₜ M) (r : ι → RegularRayChart M 3)
 (h : LocallyFinite fun i => (r i).tube) :
 LocallyFinite fun i => ((r i).mapHomeomorph H).tube :=
 locallyFinite_mapHomeomorph_tube r H h
-- same-space construction is the pre-existing ambientExtend, not new geometry
example {M : Type*} [TopologicalSpace M] {k : ℕ} (r : RegularRayChart M k) (H : M ≃ₜ M) :
 r.mapHomeomorph H = r.ambientExtend H := mapHomeomorph_eq_ambientExtend r H
-- genuinely nonidentity translating model: center (1,0) -> (3,0) and back
example (k : ℕ) :
 ((modelRegularRayChart k).mapHomeomorph
  (Homeomorph.addRight ((2 : ℝ), (0 : EuclideanSpace ℝ (Fin k))))).center =
 (3, 0) := translated_model_center k
example (k : ℕ) :
 ((modelRegularRayChart k).mapHomeomorph
  (Homeomorph.addRight ((2 : ℝ), (0 : EuclideanSpace ℝ (Fin k))))).center ≠
 (modelRegularRayChart k).center := translated_model_center_ne_original k
example (k : ℕ) :
 (((modelRegularRayChart k).mapHomeomorph
  (Homeomorph.addRight ((2 : ℝ), (0 : EuclideanSpace ℝ (Fin k))))).mapHomeomorph
  (Homeomorph.addRight ((2 : ℝ), (0 : EuclideanSpace ℝ (Fin k)))).symm).center =
 (modelRegularRayChart k).center := by
 rw [mapHomeomorph_center, mapHomeomorph_center]
 exact Homeomorph.symm_apply_apply _ _
-- inverse bound with R = S (equality), exterior fixation only, actual P0
open RegularRayHomeomorphTransport in
example (x : P0) (hx : ‖(x : E4)‖ ≤ 1) :
 ‖((Homeomorph.refl P0).symm x : E4)‖ ≤ 1 :=
 norm_symm_le_of_fixed_exterior (Homeomorph.refl P0) (le_refl (1 : ℝ))
  (fun _ _ => rfl) x hx
-- generic full-range inverse bound and the literal 5/16 -> 1 consumer
open RegularRayHomeomorphTransport in
example {ι : Type*} {k : ℕ} (r : ι → RegularRayChart P0 k) (H : P0 ≃ₜ P0) {R S : ℝ}
 (hRS : R ≤ S) (hfix : ∀ x : P0, R ≤ ‖(x : E4)‖ → H x = x)
 (hb : ∀ i x, ‖((r i).F x : E4)‖ ≤ S) :
 ∀ i x, ‖(((r i).mapHomeomorph H.symm).F x : E4)‖ ≤ S :=
 mapHomeomorph_symm_full_bound r H hRS hfix hb
open RegularRayHomeomorphTransport in
example {ι : Type*} (r : ι → RegularRayChart P0 3) (H : P0 ≃ₜ P0)
 (hf : ∀ x : P0, 5 / 16 ≤ ‖(x : E4)‖ → H x = x)
 (hb : ∀ i x, ‖((r i).F x : E4)‖ ≤ 1) :
 ∀ i x, ‖(((r i).mapHomeomorph H.symm).F x : E4)‖ ≤ 1 :=
 mapHomeomorph_symm_unit_margin r H hf hb
#check RegularRayChart.mapHomeomorph
#check RegularRayChart.mapHomeomorph_symm_center_of_eq
#check RegularRayChart.locallyFinite_mapHomeomorph_chartDomain
#check RegularRayChart.disjoint_mapHomeomorph_chartDomain
#check RegularRayHomeomorphTransport.norm_symm_le_of_fixed_exterior
#print axioms RegularRayHomeomorphTransport.mapHomeomorph_symm_unit_margin
#print axioms RegularRayChart.disjoint_mapHomeomorph_chartDomain
#print axioms RegularRayChart.mapHomeomorph_symm_center_of_eq
