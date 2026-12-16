import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 31
Title "反対称性から最小元は一意"

Introduction "
空でない集合ごとに最小元が存在するとします。その元が集合に入ること、他のどの元以下でもあること、ただ一つに決まることを分けて扱います。

途中で `r a b` が分かると、どの条件に使えるでしょうか。
"

/-- 反対称性から最小元は一意。 -/
Statement {α : Type*} (r : α → α → Prop) (hanti : TextII.RelAntisymm r) (S : Set α) (a b : α) (ha : a ∈ S) (hb : b ∈ S) (hminA : ∀ x ∈ S, r a x) (hminB : ∀ x ∈ S, r b x) : a = b := by
  Hint (strict := true) "{a} の最小性を {b} に適用します。途中で使う `{r} {a} {b}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hab : {r} {a} {b} := {hminA} {b} {hb}`"
  have hab : r a b := hminA b hb
  Hint (strict := true) "{b} の最小性を {a} に適用します。途中で使う `{r} {b} {a}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hba : {r} {b} {a} := {hminB} {a} {ha}`"
  have hba : r b a := hminB a ha
  Hint (strict := true) "反対称性から等号が従います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hanti} {a} {b} {hab} {hba}`"
  exact hanti a b hab hba

NewTheorem TextII.leastChoiceValid

Conclusion "
### 紙の証明
a も b も同じ集合の最小元だとする。b は集合の元なので a ≤ b であり、a も集合の元なので b ≤ a である。反対称性によって a と b は一致する。
"
