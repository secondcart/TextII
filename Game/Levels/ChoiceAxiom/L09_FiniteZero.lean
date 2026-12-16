import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 9
Title "有限選択：帰納法の基底段階"

Introduction "
有限個の集合から一つずつ選びます。先頭の集合で選んだ元と、残りに帰納法の仮定を適用して得た関数を組み合わせます。

0 個の集合族と非空性の仮定を取ります。
"

/-- 有限選択：帰納法の基底段階。 -/
Statement {α : Type*} : ∀ A : Fin 0 → Set α, (∀ i, (A i).Nonempty) → ∃ c : Fin 0 → α, TextII.IsChoiceFunction A c := by
  Hint (strict := true) "0 個の集合族と非空性の仮定を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro A hA`"
  intro A hA
  Hint (strict := true) "空の添字型からの写像を証人とします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨Fin.elim0, ?_⟩`"
  refine ⟨Fin.elim0, ?_⟩
  Hint (strict := true) "選択条件を示すため添字を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro i`"
  intro i
  Hint (strict := true) "Fin 0 には元が存在しません。"
  Hint (hidden := true) (strict := true) "入力例　`exact Fin.elim0 {i}`"
  exact Fin.elim0 i

Conclusion "
### 証明を振り返る
集合の個数が 0 のとき、選ぶ場所はありません。空の添字からの写像がすでに選択関数で、これが有限選択の出発点です。
"
