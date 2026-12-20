import Game.Topics.Maps

World "Maps"
Level 8
Title "無限列を写像として表す"

Introduction "
二つの値を交互に並べる無限列は、添字を入力とする写像 `ℕ → Fin 2` です。`TextII.alternating` は 0 番目から始まります。仮定から、定義のどの分岐を使えるでしょうか。
"

/-- 無限列を写像として表す。 -/
Statement (n : ℕ) (h : n % 2 = 0) : TextII.alternating n = 0 := by
  Hint "交互に0と1を返す写像の定義を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.alternating`"
  unfold TextII.alternating
  Hint "仮定を使い条件分岐を簡約します。"
  Hint (hidden := true) "入力例　`simp [{h}]`"
  simp [h]

NewDefinition TextII.alternating

Conclusion "
### 証明を振り返る
列を自然数からの写像と見ると、偶数番目の値を求める作業は、添字を 2 で割った余りが 0 の枝を選ぶことです。
"
