import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 21
Title "閉区間の中で比較相手を作る"

Introduction "
第19問で考えた実数を、今度は `[0, 1]` という型の元として扱います。半分にした値を同じ型に戻すには、何を示す必要がありますか。

`m.val` は画面では `↑m` と表示されます。`m.property` はその値が閉区間に属する証明です。
"

/-- 閉区間の中で比較相手を作る。 -/
Statement (m : TextII.ClosedInterval) (hm : 0 < m.val) : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  Hint (strict := true) "`{m}.property` から、値を両側から押さえる不等式を取り出しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hbound : (0 : ℝ) ≤ {m}.val ∧ {m}.val ≤ 1 := {m}.property`"
  have hbound : (0 : ℝ) ≤ m.val ∧ m.val ≤ 1 := m.property
  Hint "半分にした値の所属を二つの不等式に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "もとの値が正という仮定から、半分が非負だと分かります。"
  Hint (hidden := true) "入力例　`linarith [{hm}]`"
  linarith [hm]
  Hint "取り出した上端の不等式 `{hbound}.2` を使います。"
  Hint (hidden := true) "入力例　`linarith [{hbound}.2]`"
  linarith [hbound.2]

NewTheorem TextII.unitIntervalHalfMem
DisabledTheorem TextII.unitIntervalHalfMem

Conclusion "
### 証明を振り返る
`m.val / 2` が両端の間にあることを確かめました。この所属の証明を値と組にすると `TextII.ClosedInterval` の元ができます。次の問題で正の元だけを考えるときは、`0 ≤ m.val / 2` に加えて `0 < m.val / 2` を確かめます。
"
