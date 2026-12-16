import Game.Topics.Bijections

World "Bijections"
Level 27
Title "終域を変えても非単射"

Introduction "
平方写像について定義域と終域を別々に変えます。負の出力を除くことと、符号だけ違う二つの入力を除くことの効果を比べます。

終域を非負実数に変更した平方写像について、単射性の否定を証明します。
"

/-- 終域を変えても非単射。 -/
Statement : ¬ Function.Injective TextII.squareToNonneg := by
  Hint (strict := true) "単射性を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hf`"
  intro hf
  Hint (strict := true) "前問の出力の等号から入力の等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : (1 : ℝ) = -1 := {hf} TextII.nonnegCodomainEqual`"
  have hbad : (1 : ℝ) = -1 := hf TextII.nonnegCodomainEqual
  Hint (strict := true) "1 = -1 は矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {hbad}`"
  norm_num at hbad

NewTheorem TextII.nonnegCodomainEqual

Conclusion "
### 紙の証明
1 と −1 を二乗した値はともに 1 です。非負であるという証明を添えても、値が同じなら部分型の元として一致します。よって終域だけを変えても単射にはなりません。
"
