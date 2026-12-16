import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 30
Title "最小元を選ぶと選択関数になる"

Introduction "
空でない集合ごとに最小元が存在するとします。その元が集合に入ること、他のどの元以下でもあること、ただ一つに決まることを分けて扱います。

ここで示すのは `TextII.IsChoiceFunction A (TextII.leastChoice r hw A hA)` です。
"

/-- 最小元を選ぶと選択関数になる。 -/
Statement {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) : TextII.IsChoiceFunction A (TextII.leastChoice r hw A hA) := by
  Hint (strict := true) "任意の添字を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro i`"
  intro i
  Hint (strict := true) "選んだ最小元が集合に属することを使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact (TextII.leastChoiceSpec {r} {hw} {A} {hA} {i}).1`"
  exact (TextII.leastChoiceSpec r hw A hA i).1

NewTheorem TextII.leastChoiceSpec

Conclusion "
### 紙の証明
各添字 i に対して A(i) の最小元を選ぶ。最小元の条件には A(i) に属することが含まれる。その部分だけを各 i で取り出せば、得られた関数は選択関数の条件を満たす。
"
