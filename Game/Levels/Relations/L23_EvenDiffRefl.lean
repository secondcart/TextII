import Game.Topics.Relations

World "Relations"
Level 23
Title "反射性"

Introduction "
a-a は常に偶数です。定義に従って証人を構成しましょう。

式を整理して `∀ (a : ℤ), TextII.evenDiff a a` という形で考えてみましょう。
"

/-- 反射性。 -/
Statement : TextII.RelRefl TextII.evenDiff := by
  Hint (strict := true) "反射性の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.RelRefl`"
  unfold TextII.RelRefl
  Hint (strict := true) "任意の整数 a を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro a`"
  intro a
  Hint (strict := true) "差が偶数という条件を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.evenDiff`"
  unfold TextII.evenDiff
  Hint (strict := true) "{a}-{a} = 2*0 なので証人は 0 です。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨0, ?_⟩`"
  refine ⟨0, ?_⟩
  Hint (strict := true) "残った等式を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

Conclusion "
### 紙の証明
どの整数 a でも a−a = 0 = 2×0 です。差が偶数になるための整数として 0 を選べます。したがってどの a も自分自身と関係をもちます。
"
