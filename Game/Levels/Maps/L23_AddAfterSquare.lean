import Game.Topics.Maps

World "Maps"
Level 23
Title "二乗してから足す"

Introduction "
第22問の二つの写像を入れ替えます。今度は、どの段階で 1 が加わりますか。二つの合成で値が変わる入力があるかも考えてみましょう。
"

/-- 二乗してから足す。 -/
Statement (x : ℝ) : (TextII.addOne ∘ TextII.squareMap) x = x ^ 2 + 1 := by
  Hint "第22問と比べて、最後に働く写像はどちらに変わりましたか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

Conclusion "
### 紙の証明
x を先に二乗してから 1 を足すと x² + 1 です。第22問の (x + 1)² を展開した式と比べると、こちらには 2x の項がありません。
"
