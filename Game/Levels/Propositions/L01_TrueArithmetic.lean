import Game.Topics.Propositions

World "Propositions"
Level 1
Title "真な命題：2 + 3 = 5"

Introduction "
### 命題と証明
数学では、対象や意味が定まった、真偽を問える主張を命題といいます。古典数学では命題の真偽が定まることと、その真偽を私たちが知っていることを区別します。
Leanの `Prop` は命題の型です。`(2 : ℕ) + 3 = 5` は自然数の等式という命題であり、ゴールの右側に表示されています。`(2 : ℕ)` は2を自然数として扱う指定です。
前作で使った `norm_num` で数値計算を確かめましょう。`rfl` は、両辺が定義上同じ等号を証明します。今回の自然数の等式は `rfl` でも証明できます。否定 `¬ P` は `P → False` の意味です。
"

/-- 真な命題：2 + 3 = 5。 -/
Statement : (2 : ℕ) + 3 = 5 := by
  Hint (strict := true) "左辺で 2 に 3 を足した数を、右辺の 5 と比べてみましょう。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewTactic norm_num rfl
NewDefinition True False Not

Conclusion "
### 紙の証明
2に3を加えると5なので、等式は成立します。
`norm_num` はこの計算を証明として組み立てます。命題を書くことと、その命題の証明を与えることは別の操作です。
`True : Prop` は特定の真な命題、`False : Prop` は特定の偽な命題です。真な命題がすべて文字どおり `True` という式になるわけではありません。
"
