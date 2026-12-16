import Game.Topics.Relations

World "Relations"
Level 18
Title "整数の整除関係：反射性"

Introduction "
任意の整数 a について a = a*1 です。0 も含めて成立します。

式を整理して `∀ (a : ℤ), TextII.dvdRel a a` という形で考えてみましょう。
"

/-- 整数の整除関係：反射性。 -/
Statement : TextII.RelRefl TextII.dvdRel := by
  Hint (strict := true) "反射性の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.RelRefl`"
  unfold TextII.RelRefl
  Hint (strict := true) "任意の整数 a を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro a`"
  intro a
  Hint (strict := true) "整除の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.dvdRel`"
  unfold TextII.dvdRel
  Hint (strict := true) "証人として 1 を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨1, ?_⟩`"
  refine ⟨1, ?_⟩
  Hint (strict := true) "{a} = {a}*1 を整式の計算で証明します。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

Conclusion "
### 証明を振り返る
どの整数 a に対しても a = a × 1 です。a = 0 でも同じ式が使えるので、整除関係は整数全体で反射的です。
"
