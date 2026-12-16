import Game.Topics.Connectives

World "Connectives"
Level 11
Title "反例：両方は成り立たないと両方とも成り立たない"

Introduction "
2 は偶数ですが3の倍数ではありません。従って「偶数かつ3の倍数ではない」は真ですが、「偶数でも3の倍数でもない」は偽です。今回は前者と後者の否定を一緒に証明します。
"

/-- 反例：両方は成り立たないと両方とも成り立たない。 -/
Statement : ¬ (Even (2 : ℤ) ∧ 3 ∣ (2 : ℤ)) ∧ ¬ (¬ Even (2 : ℤ) ∧ ¬ (3 ∣ (2 : ℤ))) := by
  Hint (strict := true) "2 は偶数ですが 3 の倍数ではありません。「両方真」と「両方偽」がともに不可能だと示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "まず、2 が偶数であり、しかも 3 の倍数だと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "矛盾の原因は 3 の倍数という条件です。偶数性と切り分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨he, h3⟩`"
  rcases h with ⟨he, h3⟩
  Hint (strict := true) "3 の倍数だという証明に含まれる整数の商を取り出しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h3} with ⟨k, hk⟩`"
  rcases h3 with ⟨k, hk⟩
  Hint (strict := true) "2 が 3 と整数の積になることはありません。整数の等式を調べます。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega
  Hint (strict := true) "次は両方が偽と仮定します。今度は偶数性を使う番です。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "二つの否定のうち、2 が偶数でないという方に注目します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨hne, hn3⟩`"
  rcases h with ⟨hne, hn3⟩
  Hint (strict := true) "偶数性の否定に反するため、2 が偶数だと示します。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hne}`"
  apply hne
  Hint (strict := true) "2 を同じ整数二つの和にするには、1 を選べば十分です。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨1, ?_⟩`"
  refine ⟨1, ?_⟩
  Hint (strict := true) "1 を二つ足すと 2 に戻ります。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

Conclusion "
### 証明を振り返る
2 は偶数であり、3 の倍数ではありません。よって「両方が真というわけではない」は真ですが、「両方が偽」は偽です。条件の一方だけが成り立つとき、二つの否定の違いが見えます。
"
