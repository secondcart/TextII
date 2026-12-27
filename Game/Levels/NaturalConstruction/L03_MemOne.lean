import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 3
Title "1 の唯一の元は 0"

Introduction "
空集合 `z` を 0、その後者 `s z` を 1 と呼びます。第1・2問の二通りの入り方のうち、1 ではどちらが残りますか。

`hz : TextII.EmptySpec E z` は `∀ x, ¬ E x z` という仮定です。
"

/-- 1 の唯一の元は 0。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.oneOf z s) ↔ x = z := by
  Hint "`TextII.oneOf` の定義を使って、所属先を `{s} {z}` と読み替えます。"
  Hint (hidden := true) "入力例　`change {E} {x} ({s} {z}) ↔ {x} = {z}`"
  change E x (s z) ↔ x = z
  Hint "`{hs}` で後者への所属を書き換えましょう。"
  Hint (hidden := true) "入力例　`rw [{hs} {z} {x}]`"
  rw [hs z x]
  Hint (strict := true) "選言の一方を消すため、`{hz}` を `{x}` に適用して名前を付けます。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : ¬ {E} {x} {z} := {hz} {x}`"
  have hn : ¬ E x z := hz x
  Hint "今得た否定を使い、あり得ない側を簡約してください。"
  Hint (hidden := true) "入力例　`simp [{hn}]`"
  simp [hn]

NewDefinition TextII.oneOf
NewTheorem TextII.memOne
DisabledTheorem TextII.memOne

Conclusion "
### 証明を振り返る
`z` には元がないので、`s z` に入るのは `z` だけです。集合として書くと `1 = {0} = {∅}` です。
"
