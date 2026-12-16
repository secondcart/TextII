import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 32
Title "最小元の存在条件から選択関数の存在"

Introduction "
空でない集合ごとに最小元が存在するとします。その元が集合に入ること、他のどの元以下でもあること、ただ一つに決まることを分けて扱います。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。
"

/-- 最小元の存在条件から選択関数の存在。 -/
Statement {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) : ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  Hint (strict := true) "各集合の最小元を選ぶ写像を証人とします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨TextII.leastChoice {r} {hw} {A} {hA}, ?_⟩`"
  refine ⟨TextII.leastChoice r hw A hA, ?_⟩
  Hint (strict := true) "その写像の選択条件を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.leastChoiceValid {r} {hw} {A} {hA}`"
  exact TextII.leastChoiceValid r hw A hA

NewTheorem TextII.choiceLeastUnique

Conclusion "
### 紙の証明
各 A(i) は空でないので、仮定から最小元が存在する。各 i でその証人を返す関数を取る。最小元は A(i) に属するため、この関数は欲しかった選択関数である。

ZF では整列順序による一意な最小元のグラフを分出で作れます。ここでの Lean コードはその構成を表現しますが、Classical.choose に依存します。
"
