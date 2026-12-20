import Game.Topics.Relations

World "Relations"
Level 18
Title "整数の整除関係：反射性"

Introduction "
どんな整数も自分自身を割り切るでしょうか。割り算で商を求めようとすると、割る数が零のときに困ります。定義にある掛け算の等式に戻って考えましょう。
"

/-- 整数の整除関係：反射性。 -/
Statement : TextII.RelRefl TextII.dvdRel := by
  Hint "反射性の定義を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.RelRefl`"
  unfold TextII.RelRefl
  Hint "任意の整数 a を取ります。"
  Hint (hidden := true) "入力例　`intro a`"
  intro a
  Hint "整除の定義を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.dvdRel`"
  unfold TextII.dvdRel
  Hint "どんな整数 {a} に掛けても {a} のままになる数は何でしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨1, ?_⟩`"
  refine ⟨1, ?_⟩
  Hint "選んだ倍率で元の整数に戻ることを、積を整理して確かめます。"
  Hint (hidden := true) "入力例　`ring`"
  ring

Conclusion "
### 証明を振り返る
どの整数 a に対しても a = a × 1 です。a = 0 でも同じ式が使えるので、整除関係は整数全体で反射的です。
"
