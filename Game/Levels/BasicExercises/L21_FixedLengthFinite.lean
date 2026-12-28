import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 21
Title "長さを固定したビット列は有限"

Introduction "
ビットを一つから `n` 個に増やしましょう。各位置を `Fin n` で表すとき、`Fin n → Bool` という型の元はいくつありますか。長さが 0 の場合も考えてください。
"

/-- 長さを固定したビット列は有限。 -/
Statement (n : ℕ) : Finite (Fin n → Bool) := by
  Hint "位置の型と各位置の値の型はともに有限です。関数型の有限性を Lean の型クラス探索に任せてみましょう。"
  Hint (hidden := true) "入力例　`infer_instance`"
  infer_instance

NewTheorem TextII.parityBijective

Conclusion "
### 紙の証明
各位置で二通りの値を選べるので、長さ `n` の列は `2 ^ n` 個です。長さ 0 でも空列が一つあり、`2 ^ 0 = 1` と一致します。`infer_instance` が関数の型の有限性を導くとき、`Fin n` と `Bool` の有限性はそれぞれ何を保証していたか、位置と値に分けて説明してみましょう。
"
