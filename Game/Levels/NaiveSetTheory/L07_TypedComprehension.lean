import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 7
Title "型が決める範囲　非負整数全体"

Introduction "
上端の 3 を外して `{x : ℤ | 0 ≤ x}` と書くと、第6問の 4 は入ります。では、正の数である 1/2 も候補でしょうか。
"

/-- 型が決める範囲　非負整数全体。 -/
Statement (x : ℤ) : x ∈ TextII.allNonnegativeInts ↔ 0 ≤ x := by
  Hint "`{x}` はすでに整数です。`TextII.allNonnegativeInts` の定義では、どの条件だけが残りますか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.allNonnegativeInts

Conclusion "
### 証明を振り返る
1/2 は整数ではありません。`Set ℤ` では整数についてだけ所属を問えます。範囲を示す `x ∈ A` が式に現れないときも、変数の型が候補を決めています。
"
