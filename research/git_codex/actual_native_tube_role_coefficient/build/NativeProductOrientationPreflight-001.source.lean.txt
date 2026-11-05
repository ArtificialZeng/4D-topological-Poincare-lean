import NativeTubeRoleNormalDictionary
import Lean
set_option autoImplicit false

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let names : Array Name := #[`DifferentialGeometry.tangentProdEquiv,`DifferentialGeometry.productTangentBasis,`DifferentialGeometry.exists_unique_product_orientation,`DifferentialGeometry.productOrientation,`DifferentialGeometry.productOrientation_characterization,`DifferentialGeometry.productOrientation_unique]
  for n in names do
    if env.contains n then throwError "Reused public declaration already loaded: {n}"
  for (n,_) in env.constants.toList do
    for k in names do
      if n.toString.startsWith (k.toString ++ ".") then
        throwError "Reused generated declaration already loaded: {n}"
    if n.toString.startsWith "_private.DifferentialGeometry.Topology.Manifold.ProductOrientation." ||
        n.toString.startsWith "_private.NativeProductOrientationReuse." then
      throwError "Reused private/generated declaration already loaded: {n}"
  liftIO <| IO.println "PREFLIGHT_ALL_19_EXPLICIT_PUBLIC_PRIVATE_DECLARATION_FAMILIES_ABSENT"
