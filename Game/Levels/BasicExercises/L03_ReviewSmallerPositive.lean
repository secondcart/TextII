import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 3
Title "より小さい正の実数の存在"

Introduction "
対象を先に固定するのか、条件を満たす対象を自分で選ぶのかを確認します。量化の順序が変わると、どの変数を選び方に使えるかも変わります。

存在する実数が正であるという条件も必要です。量化記号への翻訳を確認した後、証明に進みます。
"

/-- より小さい正の実数の存在。 -/
Statement : ∀ ε : ℝ, 0 < ε → ∃ y : ℝ, 0 < y ∧ y < ε := by
  Hint (strict := true) "正の実数を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro ε hε`"
  intro ε hε
  Hint (strict := true) "二つの不等式を満たす証人を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{ε} / 2, ?_, ?_⟩`"
  refine ⟨ε / 2, ?_, ?_⟩
  Hint (strict := true) "選んだ元が正であることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith
  Hint (strict := true) "元の正数より小さいことを示します。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.reviewRealNoMaximum

Conclusion "
### 紙の証明
正の実数 ε が与えられたら y = ε/2 と取る。正の数を 2 で割っても正であり、ε−y も ε/2 で正である。したがって 0 < y < ε の二条件が成り立つ。
"
