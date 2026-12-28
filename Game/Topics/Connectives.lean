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

/-- `TextII.inside x = (x > 0 ∧ x < 1)`

実数 x が 0 と 1 の間にあるという条件です。`h : TextII.inside x` があれば `h.1` から下側、`h.2` から上側の不等式が得られます。 -/
DefinitionDoc TextII.inside as "開区間の条件（TextII.inside）"
/-- `TextII.deMorganAnd P Q : ¬ (P ∧ Q) ↔ ¬ P ∨ ¬ Q`

`h : ¬ (P ∧ Q)` に `(TextII.deMorganAnd P Q).mp h` を使うと、どちらか一方が成り立たないという選言を得ます。この向きで排中律を使います。逆向きは選言の各場合で矛盾を導けます。 -/
TheoremDoc TextII.deMorganAnd as "連言の否定（TextII.deMorganAnd）"
/-- `TextII.deMorganOr P Q : ¬ (P ∨ Q) ↔ ¬ P ∧ ¬ Q`

`rw [TextII.deMorganOr] at h` で選言の否定を二つの否定に分けると、`h.1` と `h.2` を別々に使えます。どちらの向きも排中律を使わずに示せます。 -/
TheoremDoc TextII.deMorganOr as "選言の否定（TextII.deMorganOr）"
