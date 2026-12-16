import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 24
Title "偶数から整数への逆写像も加法を保つ"

Introduction "
整数 n を偶数 2n に送ります。値を偶数の部分型に入れるには偶数である証明が必要です。二つの値を比べるときには整数の等式に戻せます。

一般の逆写像の定理を適用します。
"

/-- 偶数から整数への逆写像も加法を保つ。 -/
Statement : TextII.PreservesAdd TextII.evenEquiv.symm := by
  Hint (strict := true) "一般の逆写像の定理を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.inversePreservesAdd`"
  apply TextII.inversePreservesAdd
  Hint (strict := true) "証明済みの加法保存を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.evenDoubleAdd`"
  exact TextII.evenDoubleAdd

NewDefinition TextII.evenEquiv
NewTheorem TextII.inversePreservesAdd

Conclusion "
### 証明を振り返る
偶数の和を半分にした値は、それぞれを半分にして足した値と一致します。順方向の加法保存と単射性を使って逆方向にも等式を移せます。
"
