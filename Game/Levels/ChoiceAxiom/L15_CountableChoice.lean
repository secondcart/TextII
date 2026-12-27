import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 15
Title "可算選択を一般の選択から得る"

Introduction "
第12問の有限個から、`ℕ` を添字とする族に移ります。どの定理なら、すべての番号について同時に一つの関数を与えられますか。
"

/-- 可算選択を一般の選択から得る。 -/
Statement {α : Type*} (A : ℕ → Set α) (hA : ∀ n, (A n).Nonempty) : ∃ c : ℕ → α, TextII.IsChoiceFunction A c := by
  Hint "第6問の存在定理に、自然数で添字付けた族と各集合の非空性を渡しましょう。"
  Hint (hidden := true) "入力例　`exact TextII.choiceExists {A} {hA}`"
  exact TextII.choiceExists A hA

NewTheorem TextII.countableChoice
DisabledTheorem TextII.countableChoice

Conclusion "
### 証明を振り返る
第6問の定理を、添字の型が `ℕ` の場合に適用しました。ここでは一般の選択を通じて `Classical.choose` を使いました。有限部分ごとに選べるという第12問の結論だけでは、それらが一つの関数の制限になるとは限りません。
"
