import Game.Doc.Connectives

namespace TextII

/-- 0より大きく1より小さい実数であるという命題関数。 -/
def inside (x : ℝ) : Prop := x > 0 ∧ x < 1

/-- 連言の否定に関する De Morgan の法則。順方向は古典論理を使用する。 -/
theorem deMorganAnd (P Q : Prop) : ¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q) := by
  constructor
  intro h
  by_cases hp : P
  right
  intro hq
  apply h
  constructor
  exact hp
  exact hq
  left
  exact hp
  intro h hpq
  rcases hpq with ⟨hp, hq⟩
  rcases h with hnp | hnq
  apply hnp
  exact hp
  apply hnq
  exact hq

/-- 選言の否定に関する De Morgan の法則。排中律は不要。 -/
theorem deMorganOr (P Q : Prop) : ¬ (P ∨ Q) ↔ (¬ P ∧ ¬ Q) := by
  constructor
  intro h
  constructor
  intro hp
  apply h
  left
  exact hp
  intro hq
  apply h
  right
  exact hq
  intro h
  rcases h with ⟨hnp, hnq⟩
  intro hpq
  rcases hpq with hp | hq
  apply hnp
  exact hp
  apply hnq
  exact hq

end TextII

/-- `TextII.inside x` は `x > 0 ∧ x < 1` を表す命題関数です。 -/
DefinitionDoc TextII.inside as "開区間の条件（TextII.inside）"
/-- `TextII.deMorganAnd P Q` は `¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q)` を示します。 -/
TheoremDoc TextII.deMorganAnd as "連言の否定（TextII.deMorganAnd）"
/-- `TextII.deMorganOr P Q` は `¬ (P ∨ Q) ↔ (¬ P ∧ ¬ Q)` を示します。 -/
TheoremDoc TextII.deMorganOr as "選言の否定（TextII.deMorganOr）"
