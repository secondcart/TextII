import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 48
Title "有理数の切断：さらに大きい元"

Introduction "
有理数 r より小さい数の集合を考えます。切断の四条件は、空でないこと、全体でないこと、下に閉じること、最大元を持たないことです。

式を整理して `(x + r) / 2 < r` という形で考えてみましょう。
"

/-- 有理数の切断：さらに大きい元。 -/
Statement (r : ℚ) : ∀ x ∈ TextII.rationalCut r, ∃ y ∈ TextII.rationalCut r, x < y := by
  Hint (strict := true) "任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "境目より小さいことを展開します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change {x} < {r} at {hx}`"
  change x < r at hx
  Hint (strict := true) "境目との中点を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨({x} + {r}) / 2, ?_, ?_⟩`"
  refine ⟨(x + r) / 2, ?_, ?_⟩
  Hint (strict := true) "中点の所属を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change ({x} + {r}) / 2 < {r}`"
  change (x + r) / 2 < r
  Hint (strict := true) "中点は境目より小さいです。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith
  Hint (strict := true) "中点は {x} より大きいです。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.rationalCutDownward

Conclusion "
### 証明を振り返る
x < r なら x と r の中点は有理数で、x より大きく r より小さい点です。どの元にもより大きな元があり、最大元は存在しません。
"
