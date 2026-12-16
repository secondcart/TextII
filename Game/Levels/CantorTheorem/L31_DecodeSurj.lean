import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 31
Title "復号写像は全射"

Introduction "
冪集合から元の集合へ単射があると仮定します。符号を元の部分集合に戻す操作が作れれば、禁止されている全射が得られます。

終域の元を先に固定します。それに写る入力を具体的にどう選ぶかがポイントです。
"

/-- 復号写像は全射。 -/
Statement {α : Type*} (i : Set α → α) (hi : Function.Injective i) : Function.Surjective (TextII.cantorDecode i) := by
  Hint (strict := true) "任意の出力 S を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro S`"
  intro S
  Hint (strict := true) "原像として符号 {i} {S} を選び、復元の定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{i} {S}, TextII.cantorDecodeEncode {i} {hi} {S}⟩`"
  exact ⟨i S, TextII.cantorDecodeEncode i hi S⟩

NewTheorem TextII.cantorDecodeEncode

Conclusion "
### 証明を振り返る
どの集合にも、その集合自身を符号化した入力があります。復号すると元に戻るため、この復号写像は全射です。
"
