import Lean
open Lean

-- The proposition variables precede the proof variables. Bit n+1 selects
-- which proof is returned. Two further bits change binder metadata.
def probe (n w : Nat) : Declaration := Id.run do
  let label := if w.testBit (n+2) then `u else `v
  let bi := if w.testBit (n+3) then BinderInfo.implicit else .default
  let mut ty := mkBVar (n + (w.testBit n).toNat)
  let mut val := mkBVar (if n == 3 && w.testBit (n+4) then 2 else (w.testBit (n+1)).toNat)
  for j in [:n] do
    let domain := mkBVar (n-1-j + (w.testBit j).toNat)
    ty := mkForall `h .default domain ty
    val := mkLambda label bi domain val
  for _ in [:2] do
    ty := mkForall `P .default (mkSort .zero) ty
    val := mkLambda label bi (mkSort .zero) val
  return .thmDecl {name := `ProjectionProbe, levelParams := [], type := ty, value := val}

run_cmd do
  let env ← getEnv
  for n in [2,3] do
    for w in [:(if n == 2 then 64 else 256)] do
      match env.addDeclCore 1000000 1000 (probe n w) none with
      | .ok _ => IO.println s!"{n} {w} 1"
      | .error (.declTypeMismatch ..) => IO.println s!"{n} {w} 0"
      | .error _ => throwError "unexpected kernel error at {n} {w}"
