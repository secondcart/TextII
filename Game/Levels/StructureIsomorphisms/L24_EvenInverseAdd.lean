import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 24
Title "偶数から整数への逆写像も加法を保つ"

Introduction "
第21問の全単射で偶数を整数に戻すとき、逆写像の式を計算せずに加法の保存を示せるでしょうか。

`TextII.evenEquiv` は `Equiv.ofBijective` で作った全単射です。順方向の写像は `TextII.evenDouble` です。
"

/-- 偶数から整数への逆写像も加法を保つ。 -/
Statement : TextII.PreservesAdd TextII.evenEquiv.symm := by
  Hint "一般の全単射について示した第23問の定理を当てはめましょう。"
  Hint (hidden := true) "入力例　`apply TextII.inversePreservesAdd`"
  apply TextII.inversePreservesAdd
  Hint "順方向の写像が加法を保つことは第22問で分かっています。"
  Hint (hidden := true) "入力例　`exact TextII.evenDoubleAdd`"
  exact TextII.evenDoubleAdd

NewDefinition TextII.evenEquiv
NewTheorem TextII.inversePreservesAdd

Conclusion "
### 証明を振り返る
順方向で和を保つことが分かれば、逆向きは第23問から従います。ここでの `Equiv.ofBijective` は逆写像を得るために古典的選択を使います。偶数の場合は値を 2 で割るという規則も書けます。
"
