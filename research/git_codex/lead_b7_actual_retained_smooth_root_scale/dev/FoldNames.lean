import B7RetainedRoot
import Lean
open Lean
local macro "rawFold" : term =>
  pure (mkIdent (((`_private.B7RootMotion).num 0 |>.str "Poincare4D" |>.str "B7Thinning").str "composeList"))
local macro "rawFoldOn" : term =>
  pure (mkIdent (((`_private.B7RootMotion).num 0 |>.str "Poincare4D" |>.str "B7Thinning").str "composeList_on"))
#check rawFold
#check rawFoldOn
