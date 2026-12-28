import Game.Topics.Bijections

World "Bijections"
Level 27
Title "終域を変えても非単射"

Introduction "
第26問の二つの入力は、終域を狭めた後も区別できるでしょうか。第7問で単射性を否定したときの論法を使ってみましょう。
"

/-- 終域を変えても非単射。 -/
Statement : ¬ Function.Injective TextII.squareToNonneg := by
  Hint "単射性を仮定します。"
  Hint (hidden := true) "入力例　`intro hf`"
  intro hf
  Hint (strict := true) "第26問の `TextII.nonnegCodomainEqual` が表す出力の等号に、単射性を使いましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad := {hf} TextII.nonnegCodomainEqual`"
  have hbad := hf TextII.nonnegCodomainEqual
  Hint "単射性から得た等式 {hbad} は成り立つでしょうか。"
  Hint (hidden := true) "入力例　`norm_num at {hbad}`"
  norm_num at hbad

NewTheorem TextII.nonnegCodomainEqual

Conclusion "
### 紙の証明
1 と −1 を二乗した値はともに 1 です。非負であるという証明を添えても、値が同じなら部分型の元として一致します。よって終域だけを変えても単射にはなりません。
"
