import Game.Topics.Maps

World "Maps"
Level 23
Title "二乗してから足す"

Introduction "
今度は squareMap を先に適用します。x = 1 で試し、前の問題の答えと比べましょう。
"

/-- 二乗してから足す。 -/
Statement (x : ℝ) : (TextII.addOne ∘ TextII.squareMap) x = x ^ 2 + 1 := by
  Hint (strict := true) "最初の出力は x² です。その出力に 1 を足す順番を、合成の定義と照らしてください。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

Conclusion "
### 紙の証明
入力 x を二乗して x² を得てから 1 を足すので、合成の値は x²+1 です。x=1 ではこちらの値が 2、先に 1 を足す合成の値が 4 となり、順序の違いが分かります。
"
