import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 20
Title "半開区間には最小元がない"

Introduction "
第19問で同じ区間に戻ってきた点を、最小元の候補と比べるとどうなりますか。
"

/-- 半開区間には最小元がない。 -/
Statement : ¬ ∃ m ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Set.Ioc (0 : ℝ) 1, m ≤ x := by
  Hint "まず最小元が存在すると仮定します。"
  Hint (hidden := true) "入力例　`intro he`"
  intro he
  Hint "候補、その所属、すべての元との比較を分けましょう。"
  Hint (hidden := true) "入力例　`rcases {he} with ⟨m, hm, hmin⟩`"
  rcases he with ⟨m, hm, hmin⟩
  Hint (strict := true) "第19問のどの結果を使えば、候補より小さい比較相手を用意できますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hhalf : {m} / 2 ∈ Set.Ioc (0 : ℝ) 1 := TextII.positiveHalfMem {m} {hm}`"
  have hhalf : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := TextII.positiveHalfMem m hm
  Hint (strict := true) "最小性をその比較相手に適用すると、どちら向きの不等式が出ますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hle : {m} ≤ {m} / 2 := {hmin} ({m} / 2) {hhalf}`"
  have hle : m ≤ m / 2 := hmin (m / 2) hhalf
  Hint "左端が開いていることを表す `{hm}.1` を使って矛盾を示します。"
  Hint (hidden := true) "入力例　`linarith [{hm}.1]`"
  linarith [hm.1]

NewTheorem TextII.positiveIntervalNoLeast
DisabledTheorem TextII.positiveIntervalNoLeast

Conclusion "
### 紙の証明
`m` が `(0, 1]` の最小元だとします。第19問より `m / 2` もこの区間に属するので、`m ≤ m / 2` です。一方、`m` は正ですから `m / 2 < m` です。よって最小元は存在しません。
"
