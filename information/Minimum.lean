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

theorem required (x : Projection α β) (other : β) (fresh : other ≠ x.target)
    (s : List (Field α)) (h : Local observe checks x s) :
    Field.goal ∈ s ∧ Field.hypothesis x.selected ∈ s ∧
    (Field.index ∈ s ∨ ∀ i, Field.hypothesis i ∈ s) := by
  classical
  let change := if checks x then other else x.target
  have hc : checks x ≠ (change = x.target) := by
    unfold change
    split <;> simp_all
  have all : ∀ i, (i = x.selected ∨ Field.index ∉ s) → Field.hypothesis i ∈ s := by
    intro i hi
    apply Classical.byContradiction
    intro absent
    let y : Projection α β :=
      ⟨fun j => if j = i then change else x.context j, i, x.target⟩
    have agreed : ∀ j ∈ s, observe x j = observe y j := by
      intro j hj
      cases j with
      | goal => rfl
      | index =>
        have he := hi.resolve_right (by simp [hj])
        simp [observe,y,he]
      | hypothesis k =>
        have ne : k ≠ i := by intro he; exact absent (he ▸ hj)
        simp [observe,y,ne]
    apply hc
    exact (h y agreed).trans (by simp [checks,y])
  refine ⟨?_, all x.selected (.inl rfl), ?_⟩
  · apply localLower observe checks x s h .goal
    refine ⟨{x with target := if checks x then other else x.context x.selected}, ?_, ?_⟩
    · change checks x ≠ (x.context x.selected = _)
      split
      · rename_i he
        rw [show x.context x.selected = x.target from he]
        simp [he,Ne.symm fresh]
      · simp_all
    · intro j hj; cases j <;> simp_all [observe]
  · by_cases hmiss : Field.index ∈ s
    · exact .inl hmiss
    · exact .inr fun i => all i (.inr hmiss)

private theorem three {T : Type} {a b c : T} (s : List T)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) : 3 ≤ s.length := by
  cases s with
  | nil => simp at ha
  | cons x xs =>
    cases xs with
    | nil => simp_all
    | cons y ys =>
      cases ys with
      | nil => simp at ha hb hc; grind
      | cons => simp

theorem minimumThree (x : Projection α β) (other : β) (fresh : other ≠ x.target)
    (alt : α) (different : alt ≠ x.selected) (s : List (Field α))
    (h : Local observe checks x s) : 3 ≤ s.length := by
  obtain ⟨hg,hh,hi | ha⟩ := required x other fresh s h
  · exact three s hg hh hi (by simp) (by simp) (by simp)
  · exact three s hg hh (ha alt) (by simp) (by simp [Ne.symm different]) (by simp)

-- A single set chosen before the input is known must cover all hypotheses.
theorem fixedFields (p q : β) (ne : p ≠ q) (i j : α) (ij : i ≠ j)
    (s : List (Field α)) (h : Enough observe (@checks α β) s) :
    ∀ k, k ∈ s := by
  classical
  have every (a : α) := required (Projection.mk (fun _ : α => p) a p) q
    (Ne.symm ne) s (h _)
  intro k
  cases k with
  | goal => exact (every i).1
  | hypothesis a => exact (every a).2.1
  | index =>
    let x : Projection α β := ⟨fun k => if k = i then p else q, i, p⟩
    exact localLower observe checks x s (h x) .index
      ⟨{x with selected := j}, by simp [checks,x,Ne.symm ij,Ne.symm ne],
        by intro k hk; cases k <;> simp_all [observe]⟩
#print axioms least
#print axioms projection
#print axioms minimumThree
#print axioms fixedFields
end MathGraph
