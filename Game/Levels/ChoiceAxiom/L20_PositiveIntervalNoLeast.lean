import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 20
Title "半開区間には最小元がない"

Introduction "
整列順序では空でないどの部分集合にも最小元があります。この条件を否定するには、どの候補よりもさらに小さい元を取れる部分集合を一つ探しましょう。

途中で `m / 2 ∈ Ioc 0 1` が分かると、どの条件に使えるでしょうか。
"

/-- 半開区間には最小元がない。 -/
Statement : ¬ ∃ m ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Set.Ioc (0 : ℝ) 1, m ≤ x := by
  Hint (strict := true) "最小元が存在すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro he`"
  intro he
  Hint (strict := true) "最小元と所属と最小性を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {he} with ⟨m, hm, hmin⟩`"
  rcases he with ⟨m, hm, hmin⟩
  Hint (strict := true) "半分も同じ集合に属することを示します。途中で使う `{m} / 2 ∈ Ioc 0 1` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hhalf : {m} / 2 ∈ Set.Ioc (0 : ℝ) 1 := TextII.positiveHalfMem {m} {hm}`"
  have hhalf : m / 2 ∈ Set.Ioc (0 : ℝ) 1 := TextII.positiveHalfMem m hm
  Hint (strict := true) "最小性を半分の値に適用します。途中で使う `{m} ≤ {m} / 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hle : {m} ≤ {m} / 2 := {hmin} ({m} / 2) {hhalf}`"
  have hle : m ≤ m / 2 := hmin (m / 2) hhalf
  Hint (strict := true) "正の値が自分の半分以下になることはありません。"
  Hint (hidden := true) (strict := true) "入力例　`linarith [{hm}.1]`"
  linarith [hm.1]

NewTheorem TextII.positiveHalfMem

Conclusion "
### 紙の証明
最小元 m があれば 0 < m ≤ 1 である。m/2 も正で 1 以下なので同じ半開区間に属するが、m より小さい。最小性に反するので、この区間に最小元は存在しない。
"
