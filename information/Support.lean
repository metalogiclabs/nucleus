import Std
namespace Support
variable {I V D : Type}

/-- Worlds vary independently. A coordinate matters if it can change the
decision while every other coordinate remains fixed. -/
def Matters (judge : (I → V) → D) (i : I) : Prop :=
  ∃ x y, judge x ≠ judge y ∧ ∀ j, j ≠ i → x j = y j

def Determines (judge : (I → V) → D) (s : List I) : Prop :=
  ∀ x y, (∀ j ∈ s, x j = y j) → judge x = judge y

private theorem replace (judge : (I → V) → D) (s : List I)
    (covers : ∀ i, Matters judge i → i ∈ s)
    (diff : List I) (x y : I → V) (same : ∀ j ∈ s, x j = y j)
    (outside : ∀ j, j ∉ diff → x j = y j) : judge x = judge y := by
  classical
  induction diff generalizing x with
  | nil =>
    have eq : x = y := funext fun j => outside j (by simp)
    rw [eq]
  | cons i rest ih =>
    let z := fun j => if j = i then y j else x j
    have step : judge x = judge z := by
      apply Classical.byContradiction
      intro ne
      have hi := covers i ⟨x,z,ne,by intro j hj; simp [z,hj]⟩
      have eq : x = z := by
        funext j
        unfold z
        split
        · subst j; exact same i hi
        · rfl
      exact ne (congrArg judge eq)
    rw [step]
    apply ih z
    · intro j hj
      simp [z,same j hj]
    · intro j hj
      unfold z
      split
      · rfl
      · rename_i h
        exact outside j (by simp [h,hj])

theorem exactSupport (judge : (I → V) → D) (all : List I)
    (complete : ∀ i, i ∈ all) (s : List I) :
    Determines judge s ↔ ∀ i, Matters judge i → i ∈ s := by
  classical
  constructor
  · intro h i hi
    obtain ⟨x,y,ne,same⟩ := hi
    apply Classical.byContradiction
    intro missing
    exact ne (h x y fun j hj => same j fun e => missing (e ▸ hj))
  · intro covers x y same
    exact replace judge s covers all x y same fun j hj => False.elim (hj (complete j))

def discover [DecidableEq I] [DecidableEq V] [DecidableEq D]
    (judge : (I → V) → D) (coords : List I) (worlds : List (I → V)) : List I :=
  coords.filter fun i => worlds.any fun x => worlds.any fun y =>
    judge x != judge y && coords.all fun j => j == i || x j == y j

theorem discoveredLeast [DecidableEq I] [DecidableEq V] [DecidableEq D]
    (judge : (I → V) → D) (coords : List I) (worlds : List (I → V))
    (hc : ∀ i, i ∈ coords) (hw : ∀ x, x ∈ worlds) :
    Determines judge (discover judge coords worlds) ∧
    ∀ s, Determines judge s → discover judge coords worlds ⊆ s := by
  have spec (i : I) : i ∈ discover judge coords worlds ↔ Matters judge i := by
    simp [discover, List.any_eq_true, List.all_eq_true,hc,hw,Matters]
    constructor
    · rintro ⟨x,y,h,d⟩
      exact ⟨x,y,h,fun j hj => (d j).resolve_left hj⟩
    · rintro ⟨x,y,h,d⟩
      refine ⟨x,y,h,?_⟩
      intro j
      by_cases e : j = i
      · exact .inl e
      · exact .inr (d j e)
  exact ⟨(exactSupport judge coords hc _).mpr fun i => (spec i).mpr,
    fun s h i hi => (exactSupport judge coords hc s).mp h i ((spec i).mp hi)⟩
#print axioms exactSupport
#print axioms discoveredLeast
end Support

-- If a pair of fields is constrained to be equal, no single-coordinate
-- change is admissible. The empty observation still cannot decide the answer.
example : (∀ x y : Bool, x ≠ y → (x,x).1 ≠ (y,y).1 ∧ (x,x).2 ≠ (y,y).2) ∧
    (¬ ∀ x y : Bool, x = y) := by decide

def replay (width : Nat) (answers : Array Bool) : List Nat :=
  let coords := List.finRange width
  let worlds := (List.range (2^width)).map fun n (i : Fin width) => n.testBit i.val
  let judge := fun x : Fin width → Bool =>
    answers[coords.foldl (fun k i => if x i then k + 2^i.val else k) 0]!
  (Support.discover judge coords worlds).map Fin.val

def main : IO Unit := do
  let rows := (← IO.FS.readFile "observations").trimAscii.toString.splitOn "\n"
  for (n,width) in [(2,6),(3,8)] do
    let mut answers := #[]
    for row in rows do
      let fields := row.splitOn " "
      if fields[0]! == toString n then
        unless fields[1]! == toString answers.size && ["0","1"].contains fields[2]! do
          throw <| IO.userError "invalid kernel observation"
        answers := answers.push (fields[2]! == "1")
    unless answers.size == 2^width do throw <| IO.userError "missing observations"
    let fixed := replay width answers
    IO.println s!"{n} hypotheses require fixed coordinates {fixed}"
    unless fixed == (if n == 2 then [0,1,2,3] else [0,1,2,3,4,7]) do
      throw <| IO.userError "support mismatch"
