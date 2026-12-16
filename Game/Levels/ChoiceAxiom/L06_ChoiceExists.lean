import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 6
Title "一般の選択関数の存在"

Introduction "
集合族 A に対する選択関数 c の条件は、すべての添字 i で c(i) ∈ A(i) となることです。空の集合が含まれる場合と、添字が一つもない場合を比べます。

最初に選ぶ対象と、その選び方が条件を満たすことの証明を分けて考えます。
"

/-- 一般の選択関数の存在。 -/
Statement {ι α : Type*} (A : ι → Set α) (h : ∀ i, (A i).Nonempty) : ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  Hint (strict := true) "一般の選択による写像を証人とします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨TextII.chooseFrom {A} {h}, ?_⟩`"
  refine ⟨TextII.chooseFrom A h, ?_⟩
  Hint (strict := true) "前問の証明で選択条件を満たします。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.chooseFromValid {A} {h}`"
  exact TextII.chooseFromValid A h

NewTheorem TextII.chooseFromValid

Conclusion "
### 証明を振り返る
各添字での非空性を使って元を一つずつ取り、添字を入力する関数にまとめます。個々の存在を一つの関数の存在に移すところが選択の役割です。
"
