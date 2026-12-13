import Game.Topics.Relations

World "Relations"
Level 18
Title "整数の整除関係：反射性"

Introduction "任意の整数 a について a = a*1 です。0 も含めて成立します。"

/-- 整数の整除関係：反射性。表示された命題を証明してください。 -/
Statement : TextII.RelRefl TextII.dvdRel := by
  Hint "反射性の定義を展開します。"
  unfold TextII.RelRefl
  Hint "任意の整数 a を取ります。"
  intro a
  Hint "整除の定義を展開します。"
  unfold TextII.dvdRel
  Hint "証人として 1 を選びます。"
  refine ⟨1, ?_⟩
  Hint "a = a*1 を整式の計算で証明します。"
  ring


Conclusion "反射性のための証人はいつも 1 です。"
