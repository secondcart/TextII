import Game.Topics.Relations

World "Relations"
Level 23
Title "演習10.2(1)：反射性"

Introduction "a-a は常に偶数です。定義に従って証人を構成しましょう。"

/-- 演習10.2(1)：反射性。表示された命題を証明してください。 -/
Statement : TextII.RelRefl TextII.evenDiff := by
  Hint "反射性の定義を展開します。"
  unfold TextII.RelRefl
  Hint "任意の整数 a を取ります。"
  intro a
  Hint "差が偶数という条件を展開します。"
  unfold TextII.evenDiff
  Hint "a-a = 2*0 なので証人は 0 です。"
  refine ⟨0, ?_⟩
  Hint "残った等式を証明します。"
  ring


Conclusion "反射性は成立します。証人は 0 です。"
