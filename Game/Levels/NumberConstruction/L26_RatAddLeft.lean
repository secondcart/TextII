import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 26
Title "有理数の加法と第一代表元"

Introduction "
非零の分母に戻り、a/b と c/d を通分して足します。最初の分数だけを同値な表示に替えたとき、和の交差積に分母 d は何回現れますか。
"

/-- 有理数の加法と第一代表元。 -/
Statement (p p' q : TextII.RatPair) (hp : TextII.ratRel p p') : TextII.ratRel (TextII.ratAddPair p q) (TextII.ratAddPair p' q) := by
  Hint "第一項の取り替えを表す `{hp}` を整数の等式に直します。"
  Hint (hidden := true) "入力例　`rw [TextII.ratRel_iff] at {hp}`"
  rw [TextII.ratRel_iff] at hp
  Hint "`TextII.ratAddPair` で通分した二つの和について、交差積まで展開します。"
  Hint (hidden := true) "入力例　`simp only [TextII.ratRel_iff, TextII.ratAddPair]`"
  simp only [TextII.ratRel_iff, TextII.ratAddPair]
  Hint "通分と交差積で、固定した分母を一度ずつ掛けます。仮定の両辺にどの係数を掛ければよいでしょうか。"
  Hint (hidden := true) "入力例　`linear_combination ({q}.2.val ^ 2) * {hp}`"
  linear_combination (q.2.val ^ 2) * hp

NewDefinition TextII.ratAddPair
NewTheorem TextII.rawRatNotTrans

Conclusion "
### 証明を振り返る
通分した分子には d が掛かり、交差積では分母からもう一つ d が現れます。共通する項を除くと、第一項の交差積の等式を d² 倍したものが残ります。
"
