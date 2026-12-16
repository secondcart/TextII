import Game.Topics.Maps

World "Maps"
Level 8
Title "無限列を写像として表す"

Introduction "
無限列は自然数から値の型への写像です。Leanの添字は0始まりです。alternating は偶数番目に0、奇数番目に1を返します。
"

/-- 無限列を写像として表す。 -/
Statement (n : ℕ) (h : n % 2 = 0) : TextII.alternating n = 0 := by
  Hint (strict := true) "交互に0と1を返す写像の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.alternating`"
  unfold TextII.alternating
  Hint (strict := true) "仮定を使い条件分岐を簡約します。"
  Hint (hidden := true) (strict := true) "入力例　`simp [{h}]`"
  simp [h]

NewDefinition TextII.alternating

Conclusion "
### 証明を振り返る
列を自然数からの写像と見ると、偶数番目の値を求める作業は、添字を 2 で割った余りが 0 の枝を選ぶことです。
"
