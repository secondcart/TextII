import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 32
Title "冪集合から元の型への単射は存在しない"

Introduction "
第31問で作れる全射の向きを、第8問が禁止している全射の向きと比べてください。どの仮定に無理があったのでしょうか。

ある符号が、それ自身の表す集合に属するかを問う点に、第22回で扱う Russell の逆理と共通の仕組みがあります。
"

/-- 冪集合から元の型への単射は存在しない。 -/
Statement {α : Type*} (i : Set α → α) : ¬ Function.Injective i := by
  Hint "符号を見れば元の集合を区別できると仮定します。"
  Hint (hidden := true) "入力例　`intro hi`"
  intro hi
  Hint (strict := true) "第31問を {hi} に使い、逆方向の写像が全射になることを記録します。"
  Hint (hidden := true) (strict := true) "入力例　`have hs := TextII.cantorDecodeSurj {i} {hi}`"
  have hs := TextII.cantorDecodeSurj i hi
  Hint "第8問に復号写像を渡すと、いま得た全射性 {hs} と矛盾します。"
  Hint (hidden := true) "入力例　`exact TextII.cantorNoSurj (TextII.cantorDecode {i}) {hs}`"
  exact TextII.cantorNoSurj (TextII.cantorDecode i) hs

NewTheorem TextII.cantorDecodeSurj

Conclusion "
### 証明を振り返る
`i : Set α → α` が単射なら、復号写像は `α → Set α` の全射になります。ところがその復号写像にも対角集合があり、必ず値域の外に出ます。この矛盾から `i` は単射ではありえません。
"
