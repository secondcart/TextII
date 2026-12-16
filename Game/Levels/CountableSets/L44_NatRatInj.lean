import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 44
Title "自然数から有理数への単射"

Introduction "
有理数は整数の分子と正の分母の組で表せます。重複を許して並べるために必要なのは全射です。逆向きの単射には自然数をそのまま使えます。

二つの入力に対して出力が等しいと仮定します。出力のどの情報から元の入力を復元できるでしょうか。
"

/-- 自然数から有理数への単射。 -/
Statement : Function.Injective (fun n : ℕ => (n : ℚ)) := by
  Hint (strict := true) "有理数として等しい二つの自然数を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b h`"
  intro a b h
  Hint (strict := true) "写像を適用した等号を、有理数への型変換が等しいという形に直します。"
  Hint (hidden := true) (strict := true) "入力例　`change ({a} : ℚ) = ({b} : ℚ) at {h}`"
  change (a : ℚ) = (b : ℚ) at h
  Hint (strict := true) "有理数への型変換を取り除き、自然数の等号を示します。"
  Hint (hidden := true) (strict := true) "入力例　`exact_mod_cast {h}`"
  exact_mod_cast h

NewTheorem TextII.rationalsCountable

Conclusion "
### 証明を振り返る
自然数 n を分母 1 の有理数と見ると、異なる自然数は異なる値に移ります。有理数全体が少なくとも自然数と同じだけ大きいことが分かります。
"
