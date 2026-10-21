import ActualSubtreeRelativeExtension
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualSubtreeRelativeExtension]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency: {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Forbidden owned declaration: {n}"
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{axs}"
  for m in owned do
    let c := counts.getD m 0
    if c == 0 then throwError "Empty coverage: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{c}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

open Poincare4D.ActualSubtreeRelativeExtension in
section
#check @liftParent
#check @liftParent_outer
#check @liftParent_cap
#check @extendSubtree
#check @extendSubtree_root
#check @extendSubtree_node
#check @extendSubtree_outer
#check @extendSubtree_rootOuter
#check @extendSubtree_outside
#check @extendSubtree_symm_node
#check @extendSubtree_symm_outside
#check @root_homeomorph_ext
#check @extendSubtree_symm
#check @extendSubtree_range
#check @extendSubtree_trans
#check @extendSubtree_refl
#check @extendSubtree_disjoint
#check @extendSubtree_same_level
#check @ancestorAt
#check @region_subset_ancestorAt
#check @extendSubtree_deeper_incomparable
#check @extendSubtree_shallower_incomparable
end

#print axioms Poincare4D.ActualSubtreeRelativeExtension.liftParent
#print axioms Poincare4D.ActualSubtreeRelativeExtension.extendSubtree
#print axioms Poincare4D.ActualSubtreeRelativeExtension.extendSubtree_root
#print axioms Poincare4D.ActualSubtreeRelativeExtension.extendSubtree_node
#print axioms Poincare4D.ActualSubtreeRelativeExtension.extendSubtree_outer
#print axioms Poincare4D.ActualSubtreeRelativeExtension.extendSubtree_rootOuter
#print axioms Poincare4D.ActualSubtreeRelativeExtension.extendSubtree_outside
#print axioms Poincare4D.ActualSubtreeRelativeExtension.extendSubtree_symm
#print axioms Poincare4D.ActualSubtreeRelativeExtension.extendSubtree_range
#print axioms Poincare4D.ActualSubtreeRelativeExtension.extendSubtree_trans
#print axioms Poincare4D.ActualSubtreeRelativeExtension.extendSubtree_refl
#print axioms Poincare4D.ActualSubtreeRelativeExtension.extendSubtree_same_level
#print axioms Poincare4D.ActualSubtreeRelativeExtension.region_subset_ancestorAt
#print axioms Poincare4D.ActualSubtreeRelativeExtension.extendSubtree_deeper_incomparable
#print axioms Poincare4D.ActualSubtreeRelativeExtension.extendSubtree_shallower_incomparable
