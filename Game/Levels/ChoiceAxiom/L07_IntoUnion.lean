import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 7
Title "選んだ元は集合族の和集合に属する"

Introduction "
集合族 A に対する選択関数 c の条件は、すべての添字 i で c(i) ∈ A(i) となることです。空の集合が含まれる場合と、添字が一つもない場合を比べます。

和集合への所属を添字の存在に帰着します。
"

/-- 選んだ元は集合族の和集合に属する。 -/
Statement {ι α : Type*} (A : ι → Set α) (c : ι → α) (hc : TextII.IsChoiceFunction A c) (i : ι) : c i ∈ ⋃ j, A j := by
  Hint (strict := true) "和集合への所属を添字の存在に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.mem_iUnion.mpr`"
  apply Set.mem_iUnion.mpr
  Hint (strict := true) "元を選んだ添字 {i} を証人にします。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{i}, {hc} {i}⟩`"
  exact ⟨i, hc i⟩

NewTheorem TextII.choiceExists

Conclusion "
### 証明を振り返る
c i は A i の元なので、和集合への所属を示す添字として i 自身が使えます。選んだすべての元は同じ和集合に収まります。
"
