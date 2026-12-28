import Game.Topics.Sets

World "Sets"
Level 16
Title "混合集合：数の符号の所属"

Introduction "
C は数 1 と一点集合 {1} を元に持ちます。Lean では元の型を統一するため、数・一点集合・空集合の符号を `TextII.Obj` という型にまとめます。

- `TextII.Obj.num n` は整数 n の符号です。
- `TextII.Obj.single x` は符号 x を一つだけ含む一点集合の符号です。
- 空集合は `TextII.Obj.empty` と書きます。数 0 の符号 `TextII.Obj.num 0` と区別しましょう。

このゲームでは包む順序が分かるように、`TextII.Obj.single x` を前置の形で表示します。通常の Lean では `x.single` と表示されることもあります。`(TextII.Obj.num 1).single.single` は `TextII.Obj.single (TextII.Obj.single (TextII.Obj.num 1))` と同じ符号で、数 1 の符号を内側から二重に包んだものです。

`TextII.mixedC` は `TextII.Obj.num 1` と `TextII.Obj.single (TextII.Obj.num 1)` の集合です。`Obj` はこの区別を練習するための簡易的な型です。一般の集合論を実装した型ではありません。

第1問と同じように、所属を列挙された候補との等号に直してから選言を証明します。
"

/-- 混合集合：数の符号の所属。 -/
Statement : TextII.Obj.num 1 ∈ TextII.mixedC := by
  Hint "`TextII.mixedC` の定義を開き、列挙された二つの元を表示しましょう。"
  Hint (hidden := true) "入力例　`unfold TextII.mixedC`"
  unfold TextII.mixedC
  Hint "追加された元との等号と残りの一点集合への所属を、二つの等号の選言に直しましょう。"
  Hint (hidden := true) "入力例　`rw [Set.mem_insert_iff, Set.mem_singleton_iff]`"
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  Hint "数の符号と一致する候補を探し、その等号の側を選びましょう。"
  Hint (hidden := true) "入力例　`left`"
  left
  Hint "今の等号では両辺が同じ符号です。反射性を使いましょう。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.Obj TextII.mixedC

Conclusion "
### 証明を振り返る
`TextII.mixedC` に列挙した一方は数 1 の符号です。もう一方は数 1 を一重に包んだ符号で、二つは異なる対象です。`unfold` で集合の定義を開き、二つの所属の定理を `rw` で使うと、どの候補と等しいかを表す選言になります。今回は左側の等号を証明しました。
"
