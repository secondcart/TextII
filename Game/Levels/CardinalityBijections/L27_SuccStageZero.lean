import Game.Doc.Support
import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 27
Title "自然数の例：A₀ は0だけ"

Introduction "
f と g にどちらも後者写像を使うと、一往復で番号は 2 増えます。最初に届かない点から何が生成されるか調べます。

Lean の自然数は0始まりです。正の自然数の例を1だけずらしています。
"

/-- 自然数の例：A₀ は0だけ。 -/
Statement : TextII.sbStage Nat.succ Nat.succ 0 = ({0} : Set ℕ) := by
  Hint (strict := true) "集合の外延性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の自然数 a を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro a`"
  intro a
  Hint (strict := true) "出発点と一点集合の定義を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change (¬ ∃ b : ℕ, Nat.succ b = {a}) ↔ {a} = 0`"
  change (¬ ∃ b : ℕ, Nat.succ b = a) ↔ a = 0
  Hint (strict := true) "同値を二方向に分けます。最初は `(¬∃ b, b.succ = {a}) → {a} = 0` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "{a} に前の自然数がないと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "{a} が0でないと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`by_contra hn`"
  by_contra hn
  Hint (strict := true) "前の自然数が存在することを示せば矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`apply {h}`"
  apply h
  Hint (strict := true) "{a}-1 を選び、後続が {a} になることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{a} - 1, by omega⟩`"
  exact ⟨a - 1, by omega⟩
  Hint (strict := true) "{a}=0 と原像の存在を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h ha`"
  intro h ha
  Hint (strict := true) "後続が {a} となる b を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {ha} with ⟨b, hb⟩`"
  rcases ha with ⟨b, hb⟩
  Hint (strict := true) "後続が0になることはないので矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.schroederBernstein Nat.add_zero

Conclusion "
### 証明を振り返る
後続写像の像に入らない自然数は 0 だけです。したがって二つの単射に後続写像を選ぶと、最初の段階は {0} になります。
"
