import Game.Topics.Bijections

World "Bijections"
Level 23
Title "片側逆写像の反例：右の合成は異なる"

Introduction "
第22問と同じ二つの写像で、今度は `Bool` から出発します。途中で `Unit` を通ると、元の二つの値を区別して復元できるでしょうか。恒等写像と違う値になる入力を探しましょう。
"

/-- 片側逆写像の反例：右の合成は異なる。 -/
Statement : TextII.oneToTwo ∘ TextII.twoToOne ≠ id := by
  Hint "右側の合成が恒等写像であると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "どちらの入力で元の値に戻りませんか。等式 {h} をその入力で評価し、矛盾する等式を作りましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : false = true := congrFun {h} true`"
  have hbad : false = true := congrFun h true
  Hint "`Bool` の異なるコンストラクタの等号は成立しないため矛盾します。"
  Hint (hidden := true) "入力例　`cases {hbad}`"
  cases hbad

Conclusion "
### 証明を振り返る
二元の型から一元の型を通ると二つの入力が同じ値にまとめられます。実際に `true` が `false` に戻るため、この向きは恒等写像になりません。
"
