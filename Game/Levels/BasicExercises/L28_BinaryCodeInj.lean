import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 28
Title "有限列の符号化は単射"

Introduction "
ゲームでは List.rec で帰納原理を使います。通常の induction を使った別解も補助教材に収録します。
"

/-- 有限列の符号化は単射。 -/
Statement : Function.Injective TextII.binaryCode := by
  Hint (strict := true) "単射の定義を開き、先頭のリストを帰納変数とします。"
  Hint (hidden := true) (strict := true) "入力例　`unfold Function.Injective`"
  unfold Function.Injective
  Hint (strict := true) "空リストの場合と、先頭を付け加える場合に分けます。比較相手は任意のままです。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.listInduction`"
  apply TextII.listInduction
  Hint (strict := true) "空リストと同じ番号を持てるのは空リストだけです。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.binaryCodeNil`"
  exact TextII.binaryCodeNil
  Hint (strict := true) "先頭の一致を確かめ、残りの列に帰納法の仮定を使った結果を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.binaryCodeStep`"
  exact TextII.binaryCodeStep

NewTheorem TextII.binaryCodeStep TextII.listInduction

Conclusion "
### 紙の証明
二つのリストが同じ符号を持つとき、空列と非空列の符号が異なることが基底になる。両方が非空なら先頭の値と残りの符号が一致する。残りに帰納法の仮定を使えば列全体が一致する。
"
