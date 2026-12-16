import Game.Topics.Bijections

World "Bijections"
Level 23
Title "片側逆写像の反例：右の合成は異なる"

Introduction "
出力が重ならない写像でも、終域に届かない元があるかもしれません。反例にはそのような元が一つあれば十分です。

左側の合成は成立しましたが、右側の合成も成立するとは限りません。
"

/-- 片側逆写像の反例：右の合成は異なる。 -/
Statement : TextII.oneToTwo ∘ TextII.twoToOne ≠ id := by
  Hint (strict := true) "右側の合成が恒等写像であると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "入力 true に対する二つの値を比較します。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : false = true := congrArg (fun k : Bool → Bool => k true) {h}`"
  have hbad : false = true := congrArg (fun k : Bool → Bool => k true) h
  Hint (strict := true) "Bool の異なるコンストラクタの等号は成立しないため矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`cases {hbad}`"
  cases hbad

Conclusion "
### 証明を振り返る
二元の型から一元の型を通ると二つの入力が同じ値にまとめられます。実際に true が false に戻るため、この向きは恒等写像になりません。
"
