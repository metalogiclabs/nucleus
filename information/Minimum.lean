import Std
namespace MathGraph
variable {W I V D : Type}

/-- A fixed list of raw observations determines the required decision. -/
def Enough (read : W → I → V) (judge : W → D) (s : List I) :=
  ∀ x y, (∀ i ∈ s, read x i = read y i) → judge x = judge y

theorem separates (read : W → I → V) (judge : W → D) (s : List I) :
    Enough read judge s ↔
    ∀ x y, judge x ≠ judge y → ∃ i ∈ s, read x i ≠ read y i := by
  classical
  constructor
  · intro h x y hxy
    apply Classical.byContradiction; intro hn
    apply hxy
    apply h
    intro i hi
    exact Classical.byContradiction fun ne => hn ⟨i,hi,ne⟩
  · intro h x y same
    apply Classical.byContradiction; intro ne
    obtain ⟨i,hmem,diff⟩ := h x y ne
    exact diff (same i hmem)

/-- One-coordinate counterexamples force each retained reading. -/
theorem least (read : W → I → V) (judge : W → D) (s : List I)
    (ok : Enough read judge s)
    (witness : ∀ i ∈ s, ∃ x y, judge x ≠ judge y ∧
      ∀ j, j ≠ i → read x j = read y j) :
    Enough read judge s ∧ ∀ t, Enough read judge t → s ⊆ t := by
  classical
  refine ⟨ok, ?_⟩
  intro t ht i hi
  obtain ⟨x,y,diff,same⟩ := witness i hi
  apply Classical.byContradiction; intro absent
  exact diff (ht x y fun j hj => same j (fun e => absent (e ▸ hj)))

-- A leaf of any adaptive decision tree must separate the actual input
-- from every alternative with an incompatible verdict.
def Local (read : W → I → V) (judge : W → D) (x : W) (s : List I) :=
  ∀ y, (∀ i ∈ s, read x i = read y i) → judge x = judge y

theorem localLower (read : W → I → V) (judge : W → D) (x : W) (s : List I)
    (ok : Local read judge x s) (i : I)
    (w : ∃ y, judge x ≠ judge y ∧ ∀ j, j ≠ i → read x j = read y j) :
    i ∈ s := by
  classical
  obtain ⟨y,diff,same⟩ := w
  apply Classical.byContradiction; intro h
  exact diff (ok y fun j hj => same j (fun e => h (e ▸ hj)))

-- Any number of hypotheses, arbitrary choice of proposition labels.
-- The context, index and target are supplied directly as typed fields.
structure Projection (α β : Type) where
  context : α → β
  selected : α
  target : β

inductive Field (α : Type) where
  | hypothesis (i : α)
  | index
  | goal

variable {α β : Type}
def observe (x : Projection α β) : Field α → Sum α β
  | .hypothesis i => .inr (x.context i)
  | .index => .inl x.selected
  | .goal => .inr x.target

def checks (x : Projection α β) : Prop := x.context x.selected = x.target

theorem projection (x : Projection α β) :
    Local observe checks x [.index, .hypothesis x.selected, .goal] := by
  intro y h
  have a : x.selected = y.selected := Sum.inl.inj (h .index (by simp))
  have b : x.context x.selected = y.context x.selected :=
    Sum.inr.inj (h (.hypothesis x.selected) (by simp))
  have c : x.target = y.target := Sum.inr.inj (h .goal (by simp))
  unfold checks
  rw [b,c,a]

theorem threeNecessary (x : Projection α β) (other : β) (fresh : other ≠ x.target)
    (alt : α) (flip : (x.context alt = x.target) ≠ checks x)
    (s : List (Field α)) (h : Local observe checks x s) :
    [.index, .hypothesis x.selected, .goal] ⊆ s := by
  classical
  let change := if checks x then other else x.target
  have hc : checks x ≠ (change = x.target) := by
    unfold change
    split <;> simp_all
  have hi := localLower observe checks x s h .index
    ⟨{x with selected := alt}, Ne.symm flip, by intro j hj; cases j <;> simp_all [observe]⟩
  have hh := localLower observe checks x s h (.hypothesis x.selected)
    ⟨{x with context := fun i => if i = x.selected then change else x.context i},
      by simpa [checks] using hc, by
        intro j hj
        cases j <;> simp_all [observe]⟩
  have hg := localLower observe checks x s h .goal
    ⟨{x with target := if checks x then other else x.context x.selected}, by
        change checks x ≠ (x.context x.selected = _)
        split
        · rename_i he
          rw [show x.context x.selected = x.target from he]
          simp [he,Ne.symm fresh]
        · simp_all
      , by intro j hj; cases j <;> simp_all [observe]⟩
  simp [hi,hh,hg]
#print axioms least
#print axioms projection
#print axioms threeNecessary
end MathGraph
