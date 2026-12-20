import Game.Topics.Relations

World "Relations"
Level 23
Title "差が偶数となる関係：反射性"

Introduction "
同じ整数を関係の両方の引数に入れてみましょう。元の整数が偶数か奇数かによって、差を表す証人を変える必要はあるでしょうか。
"

/-- 差が偶数となる関係：反射性。 -/
Statement : TextII.RelRefl TextII.evenDiff := by
  Hint "反射性の定義を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.RelRefl`"
  unfold TextII.RelRefl
  Hint "任意の整数 a を取ります。"
  Hint (hidden := true) "入力例　`intro a`"
  intro a
  Hint "差が偶数という条件を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.evenDiff`"
  unfold TextII.evenDiff
  Hint "{a} から {a} 自身を引いた差は、どの整数を倍にすれば得られますか。"
  Hint (hidden := true) "入力例　`refine ⟨0, ?_⟩`"
  refine ⟨0, ?_⟩
  Hint "両辺を整理し、選んだ整数で等式が成り立つことを確かめましょう。"
  Hint (hidden := true) "入力例　`ring`"
  ring

Conclusion "
### 紙の証明
どの整数 a でも a−a = 0 = 2×0 です。差が偶数になるための整数として 0 を選べます。したがってどの a も自分自身と関係をもちます。
"
